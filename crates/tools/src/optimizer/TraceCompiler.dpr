program TraceCompiler;
{$APPTYPE CONSOLE}
// Debugger address arithmetic must not inherit the game's experimental options.
{$R-}{$Q-}{$B-}{$X+}
// Debugger hooks for Delphi 7 Enterprise 7.0.4.453.
// Entry filtering runs inside DCC32; selected events go to the JSON journal.
uses
  Windows,
  SysUtils;
const
  Allocator = $45CB80;
  Liveness = $433E44;
  InsertArgument = $461E70;
  // D7 $462154 has a $78-byte frame after saving four registers. The
  // 12-byte argument table starts at frame+$3C; count is at frame+$10.
  // SEH hooks distinguish explicit Try from compiler-managed cleanup setup.
  // Result hooks follow in-place preparation through dependency release.
  EmissionHookAddresses: array[0..9] of Cardinal = (
      $462154, $46247E, $462492, $45C284, $465479,
      $468AEB, $4648F0, $460815, $46490D, $4644B4
  );
  EmissionHookPrefixes: array[0..9] of Cardinal = (
      $55575653, $C033FF33, $438B338B, $4AE860A1, $C38BD78B,
      $448BD58B, $538AD233, $8B18438D, $1824448B, $F08B5653
  );
  PrepareProcedure = $439BCC;
  // Stock D7: expression stack, weighted score additions, normalization,
  // post-sort bonuses, and the eventual allocator entry. No compiler-file edits.
  ScoreAddresses: array[0..19] of Cardinal = (
      $4387B8,
      $4387C6,
      $43893F,
      $438DDA,
      $4382E3,
      $42212E,
      $422296,
      $439BB5,
      $433F27,
      $43406D,
      $4340C4,
      $434158,
      Liveness,
      Allocator,
      $42208A,
      $4388F2,
      $4386BD,
      $421FDC,
      $43401C,
      $431BA0
  );
  ScoreOpcodes: array[0..19] of Byte =
      ($53, $5B, $01, $01, $01, $01, $01, $81, $8D, $81, $81, $81, $53, $53, $81, $89, $89, $89, $C7, $66);
  // Stock D7 instruction sites, verified in the allocator's native code.
  DecisionAddresses: array[0..4] of Cardinal = ($45CCF2, $45CD2A, $45CE45, $45CE5A, $45CEC2);
  DecisionOpcodes: array[0..4] of Byte = ($89, $8B, $85, $89, $89);
type
  TSlot = packed record
    Score: Integer;
    Symbol, Interference, Assigned: Cardinal;
    Constraints, Preferred: Word;
  end;
  TArgumentCall = record
    Frame, Serial: Cardinal;
  end;
  TExpressionPrefix = array[0..6] of Cardinal;
var
  SI: TStartupInfo;
  PI: TProcessInformation;
  Event: TDebugEvent;
  Context: TContext;
  Bytes, Status: Cardinal;
  ReturnByte, TrapByte, ArgumentByte: Byte;
  StepAddress, ReturnAddress, ProcState: Cardinal;
  Cmd, TargetName, CurrentName: string;
  Finished, EmissionEnabled: Boolean;
  HitCount: Integer;
  DecisionsEnabled, AllocationConfigPrinted: Boolean;
  DecisionBytes: array[0..4] of Byte;
  DecisionIndex: Integer;
  ScoresEnabled: Boolean;
  ScoreBytes: array[0..19] of Byte;
  ScoreIndex, ExprDepth, RawCount: Integer;
  ExprNodes, ExprStack: array[0..4095] of Cardinal;
  ExprLines: array[0..4095] of Cardinal;
  ExprKinds: array[0..4095] of Byte;
  ExprWeights: array[0..4095] of Integer;
  RawSymbols, RawFlags: array[0..127] of Cardinal;
  EmissionHookBytes: array[0..9] of Byte;
  EmissionHookIndex, ArgumentCallCount: Integer;
  ArgumentSerial: Cardinal;
  ArgumentCalls: array[0..63] of TArgumentCall;
  Journal: Text;
  GateAddress, GateTrap: Cardinal;
  PressureGateAddress, PressureTrap: Cardinal;
  WatchAddress, CreationGateAddress, CreationTrap: Cardinal;
  ArenaByte, WatchBefore: Byte;
  GuardMapped, GuardStepping, GuardDone: Boolean;
  GuardFault, GuardAccess: Cardinal;
  GuardContext: TContext;

// Optional memory-history trace. Stop only for call nodes whose allocation
// contains the watched byte; ordinary compilation never enters this gate.
procedure CreationGate; assembler;
asm
  pushfd
  pushad
  call @@Start
  dd 0
@@Hit:
  popad
  popfd
  int 3
  jmp @@Original
@@Start:
  pop edi
  mov edi, [edi]
  cmp edi, ebx
  jb @@Skip
  mov ecx, 60
  add ecx, ebx
  cmp edi, ecx
  jb @@Hit
@@Skip:
  popad
  popfd
@@Original:
  mov byte ptr [ebx], $A8
  mov word ptr [ebx + 2], 1
  push $4172D4
  ret
end;

procedure CreationGateEnd; assembler;
asm
  nop
end;

// Copied into DCC32: unselected procedures never enter Wine's debugger.
// Data words: stop-next-entry flag, then the selected routine's name pointer.
procedure EntryGate; assembler;
asm
  pushfd
  pushad
  call @@Start
  dd 0
  dd 0
@@Hit:
  popad
  popfd
  int 3
  jmp @@Original
@@Start:
  pop edi
  cmp byte ptr [edi], 0
  jne @@Hit
  mov esi, dword ptr [$4A7864]
  mov esi, [esi + 12]
  add esi, 32
  mov edi, [edi + 4]
@@Compare:
  mov al, [esi]
  inc esi
  mov dl, [edi]
  inc edi
  cmp al, 'A'
  jb @@Lowered
  cmp al, 'Z'
  ja @@Lowered
  or al, $20
@@Lowered:
  cmp al, dl
  jne @@Skip
  test al, al
  jne @@Compare
  jmp @@Hit
@@Skip:
  popad
  popfd
@@Original:
  // Displaced instructions from prepare_procedure ($439BCC).
  push ebx
  mov ebx, eax
  mov eax, $439A44
  push $439BD4
  ret
end;

procedure EntryGateEnd; assembler;
asm
  nop
end;

// Stop only when a live candidate gains pressure bits. Repeated liveness
// passes stay inside DCC32 instead of round-tripping through Wine's debugger.
procedure PressureGate; assembler;
asm
  pushfd
  pushad
  mov ecx, eax
  and ecx, $7FFFFFFF
  and edx, $FFFF
  mov esi, $4A78FC
@@Next:
  test ecx, ecx
  jz @@Skip
  test cl, 1
  jz @@Advance
  movzx ebx, word ptr [esi + 16]
  not ebx
  test ebx, edx
  jnz @@Hit
@@Advance:
  shr ecx, 1
  add esi, 20
  jmp @@Next
@@Hit:
  popad
  popfd
  int 3
  jmp @@Original
@@Skip:
  popad
  popfd
@@Original:
  // Displaced entry of add_live_set_interference ($433168).
  push ebx
  push ecx
  mov word ptr [esp], dx
  push $43316E
  ret
end;

procedure PressureGateEnd; assembler;
asm
  nop
end;

function JsonString(const Value: WideString): string;
var
  I, C: Integer;
begin
  Result := '"';
  for I := 1 to Length(Value) do begin
    C := Ord(Value[I]);
    if (C = 34) or (C = 92) then
      Result := Result + '\' + Char(C)
    else if (C < 32) or (C > 126) then
      Result := Result + '\u' + IntToHex(C, 4)
    else
      Result := Result + Char(C);
  end;
  Result := Result + '"';
end;

function Number(const Key: string; Value: Int64): string;
begin
  Result := ',' + JsonString(Key) + ':' + IntToStr(Value)
end;

function TextValue(const Key, Value: string): string;
begin
  Result := ',' + JsonString(Key) + ':' + JsonString(Value)
end;

procedure Emit(const Kind, Fields: string);
begin
  Writeln(Journal, '{"version":1,"event":', JsonString(Kind), ',"procedure":', JsonString(CurrentName), Fields, '}');
end;

function Read32(Address: Cardinal): Cardinal;
begin
  Result := 0;
  ReadProcessMemory(PI.hProcess, Pointer(Address), @Result, 4, Bytes);
end;

function Read8(Address: Cardinal): Byte;
begin
  Result := 0;
  ReadProcessMemory(PI.hProcess, Pointer(Address), @Result, 1, Bytes);
end;

function ReadName(Address: Cardinal): string;
var
  B: array[0..127] of Char;
begin
  FillChar(B, SizeOf(B), 0);
  ReadProcessMemory(PI.hProcess, Pointer(Address), @B, 127, Bytes);
  Result := PChar(@B);
end;

procedure Write8(Address: Cardinal; Value: Byte);
begin
  if not WriteProcessMemory(PI.hProcess, Pointer(Address), @Value, 1, Bytes) then
    RaiseLastOSError;
  FlushInstructionCache(PI.hProcess, Pointer(Address), 1);
end;

procedure InstallMemoryTrace;
const
  Entry = $4172CB;
var
  Code: array[0..255] of Byte;
  Size, Offset: Cardinal;
begin
  if (Read32(Entry) <> $66A803C6) or (Read32(Entry + 4) <> $010243C7) then
    raise Exception.Create('Unexpected D7 node constructor');
  Size := Cardinal(@CreationGateEnd) - Cardinal(@CreationGate);
  if Size > SizeOf(Code) then
    raise Exception.Create('Creation gate too large');
  Move(Pointer(@CreationGate)^, Code, Size);
  Move(WatchAddress, Code[7], 4);
  if Code[13] <> $CC then
    raise Exception.Create('Unexpected creation gate layout');
  // Reuse the entry gate's page so enabling a watch does not move the
  // compiler's later arena allocations to different virtual addresses.
  CreationGateAddress := GateAddress + 1024;
  CreationTrap := CreationGateAddress + 13;
  if not WriteProcessMemory(PI.hProcess, Pointer(CreationGateAddress), @Code, Size, Bytes) then
    RaiseLastOSError;
  Code[0] := $E9;
  Offset := CreationGateAddress - Entry - 5;
  Move(Offset, Code[1], 4);
  FillChar(Code[5], 4, $90);
  if not WriteProcessMemory(PI.hProcess, Pointer(Entry), @Code, 9, Bytes) then
    RaiseLastOSError;
  FlushInstructionCache(PI.hProcess, nil, 0);
  ArenaByte := Read8($427145);
  if ArenaByte <> $8B then raise Exception.Create('Unexpected D7 arena allocation');
  Write8($427145, TrapByte);
  Emit('memory', TextValue('phase', 'watch') + Number('address', WatchAddress)
      + TextValue('mechanism', 'page_guard'));
end;

procedure ProtectWatch(Enabled: Boolean);
var
  Previous, Protection: Cardinal;
begin
  if not GuardMapped then Exit;
  Protection := PAGE_READWRITE;
  if Enabled and not GuardDone then Protection := Protection or PAGE_GUARD;
  if not VirtualProtectEx(PI.hProcess, Pointer(WatchAddress and $FFFFF000),
      4096, Protection, Previous) then RaiseLastOSError;
end;

procedure FindWatchPage;
var
  Info: TMemoryBasicInformation;
begin
  FillChar(Info, SizeOf(Info), 0);
  if (VirtualQueryEx(PI.hProcess, Pointer(WatchAddress), Info, SizeOf(Info)) <> 0)
      and (Info.State = MEM_COMMIT) then begin
    GuardMapped := True;
    Emit('memory', TextValue('phase', 'mapped') + Number('address', WatchAddress)
        + Number('arena', Context.Eax));
  end;
end;

procedure DumpMemory(const Phase: string);
var
  I: Integer;
  Stack, Code, Fields, ActiveName: string;
  Active: Cardinal;
begin
  Active := Read32($4A7864);
  ActiveName := ReadName(Read32(Active + 12) + 32);
  Stack := '';
  for I := 0 to 31 do begin
    if I <> 0 then Stack := Stack + ',';
    Stack := Stack + IntToStr(Read32(Context.Esp + Cardinal(I) * 4));
  end;
  Code := '';
  for I := -16 to 3 do
    Code := Code + IntToHex(Read8(Context.Eip + Cardinal(I)), 2);
  Fields := TextValue('phase', Phase)
      + TextValue('active_procedure', ActiveName)
      + Number('address', WatchAddress)
      + Number('value', Read8(WatchAddress))
      + Number('eip', Context.Eip)
      + Number('eax', Context.Eax) + Number('edx', Context.Edx)
      + Number('ecx', Context.Ecx) + Number('ebx', Context.Ebx)
      + Number('esi', Context.Esi) + Number('edi', Context.Edi)
      + Number('ebp', Context.Ebp) + Number('esp', Context.Esp)
      + Number('source_line', Read32($4A8D48))
      + TextValue('code_at_eip_minus_16', Code)
      + ',"stack":[' + Stack + ']';
  if Phase = 'write' then
    Fields := Fields + Number('before', WatchBefore)
        + Number('fault_address', GuardFault) + Number('access', GuardAccess);
  if Phase = 'create' then
    Fields := Fields + Number('node', Context.Ebx) + Number('size', 60)
        + Number('compiler_site', $4172CB)
        + Number('kind', $A8) + Number('target', Context.Edi)
        + TextValue('target_name', ReadName(Context.Edi + 32));
  Emit('memory', Fields);
end;

procedure InstallEntryGate;
const
  DataOffset = 7; // PUSHFD, PUSHAD, CALL rel32, then the data words.
  TrapOffset = 17; // Data words, POPAD, POPFD, then INT3.
var
  Code: array[0..511] of Byte;
  Size, I, NameAddress: Cardinal;
  Target: string;
begin
  Size := Cardinal(@EntryGateEnd) - Cardinal(@EntryGate);
  if Size > SizeOf(Code) then
    raise Exception.Create('Entry gate too large');
  Move(Pointer(@EntryGate)^, Code, Size);
  if (Code[0] <> $9C)
      or (Code[1] <> $60)
      or (Code[2] <> $E8)
      or (Read32(PrepareProcedure) <> $B8D88B53)
      or (Read32(PrepareProcedure + 4) <> $439A44) then
    raise Exception.Create('Unexpected D7 preparation entry');
  GateAddress := Cardinal(VirtualAllocEx(PI.hProcess, nil, 4096, MEM_COMMIT or MEM_RESERVE, PAGE_EXECUTE_READWRITE));
  if GateAddress = 0 then
    RaiseLastOSError;
  Target := TargetName + #0;
  NameAddress := GateAddress + Size;
  Move(NameAddress, Code[DataOffset + 4], 4);
  if Code[TrapOffset] <> $CC then
    raise Exception.Create('Unexpected entry gate layout');
  GateTrap := GateAddress + TrapOffset;
  if not WriteProcessMemory(PI.hProcess, Pointer(GateAddress), @Code, Size, Bytes) then
    RaiseLastOSError;
  if not WriteProcessMemory(PI.hProcess, Pointer(NameAddress), PChar(Target), Length(Target), Bytes) then
    RaiseLastOSError;
  Code[0] := $E9;
  I := GateAddress - PrepareProcedure - 5;
  Move(I, Code[1], 4);
  Code[5] := $90;
  Code[6] := $90;
  Code[7] := $90;
  if not WriteProcessMemory(PI.hProcess, Pointer(PrepareProcedure), @Code, 8, Bytes) then
    RaiseLastOSError;
  FlushInstructionCache(PI.hProcess, nil, 0);
end;

procedure SetPressure(Enabled: Boolean);
const
  Entry = $433168;
  Original: array[0..5] of Byte = ($53, $51, $66, $89, $14, $24);
var
  Code: array[0..255] of Byte;
  Size, I, Offset: Cardinal;
begin
  if Enabled then begin
    if PressureGateAddress = 0 then begin
      Size := Cardinal(@PressureGateEnd) - Cardinal(@PressureGate);
      if Size > SizeOf(Code) then
        raise Exception.Create('Pressure gate too large');
      Move(Pointer(@PressureGate)^, Code, Size);
      PressureGateAddress := Cardinal(VirtualAllocEx(PI.hProcess, nil, 4096,
        MEM_COMMIT or MEM_RESERVE, PAGE_EXECUTE_READWRITE));
      if PressureGateAddress = 0 then RaiseLastOSError;
      for I := 0 to Size - 1 do
        if Code[I] = $CC then PressureTrap := PressureGateAddress + I;
      if PressureTrap = 0 then raise Exception.Create('Missing pressure gate trap');
      if not WriteProcessMemory(PI.hProcess, Pointer(PressureGateAddress), @Code, Size, Bytes) then
        RaiseLastOSError;
      for I := 0 to High(Original) do
        if Read8(Entry + I) <> Original[I] then
          raise Exception.Create('Unexpected D7 interference entry');
    end;
    Code[0] := $E9;
    Offset := PressureGateAddress - Entry - 5;
    Move(Offset, Code[1], 4);
    Code[5] := $90;
  end else
    Move(Original, Code, SizeOf(Original));
  if not WriteProcessMemory(PI.hProcess, Pointer(Entry), @Code, SizeOf(Original), Bytes) then
    RaiseLastOSError;
  FlushInstructionCache(PI.hProcess, nil, 0);
end;

procedure DumpSlots(const Phase: string);
var
  I, Count, SymbolType, Symbol, Parameter: Cardinal;
  Slot: TSlot;
  N: string;
begin
  Count := Read32($4A78F8);

  Emit(
      'table',
      TextValue('phase', Phase)
          + Number('count', Count)
          + Number('frame', Integer(Read32(ProcState + 40)))
          + Number('omit', Read32(ProcState + 64))
  );
  if Count > 32 then
    Count := 32;
  if Count > 0 then
    for I := 0 to Count - 1 do begin
      ReadProcessMemory(PI.hProcess, Pointer($4A78FC + I * 20), @Slot, SizeOf(Slot), Bytes);
      N := ReadName(Slot.Symbol + 32);
      if (N = '') or (Ord(N[1]) < 32) then
        N := '#temp' + IntToStr(Read8(Slot.Symbol + 32));
      SymbolType := Read32(Slot.Symbol + 16);

      Emit(
          'candidate',
          TextValue('phase', Phase)
              + Number('slot', I)
              + TextValue('name', N)
              + Number('score', Slot.Score)
              + Number('conflict', Slot.Interference)
              + Number('reg', Slot.Assigned)
              + Number('constraint', Slot.Constraints)
              + Number('preferred', Slot.Preferred)
              + Number('flags', Read32(Slot.Symbol + 2) and $FFFF)
              + Number('kind', Read8(Slot.Symbol))
              + Number('type', Read8(SymbolType))
              + Number('size', Integer(Read32(SymbolType + 8)))
              + Number('alignment', (Read8(SymbolType + 1) and $F) + 1)
              + Number('location', Integer(Read32(Slot.Symbol + 20)))
              + Number('symbol', Slot.Symbol)
      );
    end;
  if Phase = 'BEFORE' then begin
    AllocationConfigPrinted := False;
    Parameter := Read32(ProcState + 36);
    I := 0;
    while Parameter <> 0 do begin
      if I >= 4096 then
        raise Exception.Create('Invalid incoming parameter list');
      Symbol := Read32(Parameter + 12);

      Emit(
          'parameter',
          Number('slot', Read8(Symbol + 13))
              + Number('symbol', Symbol)
              + Number('code', Read8(Parameter + 16))
              + Number('offset', Integer(Read32(Parameter + 4)))
      );
      Parameter := Read32(Parameter);
      Inc(I);
    end;

    Emit('parameters', Number('count', I));
  end;
end;

function ArgumentGroup(Frame: Cardinal): Cardinal;
var
  I: Integer;
begin
  Result := 0;
  for I := 0 to ArgumentCallCount - 1 do
    if ArgumentCalls[I].Frame = Frame then begin
      Result := ArgumentCalls[I].Serial;
      Exit;
    end;
end;

procedure FinishArgumentGroup(Frame: Cardinal);
var
  I: Integer;
begin
  I := 0;
  while (I < ArgumentCallCount) and (ArgumentCalls[I].Frame <> Frame) do
    Inc(I);
  if I = ArgumentCallCount then
    raise Exception.Create('Missing completed argument call frame');
  Dec(ArgumentCallCount);
  while I < ArgumentCallCount do begin
    ArgumentCalls[I] := ArgumentCalls[I + 1];
    Inc(I);
  end;
end;

function JsonExpression(Node: Cardinal; Depth: Integer): string;
var
  Raw: TExpressionPrefix;
  K: Byte;
begin
  Result := 'null';
  if (Node < $10000) or not ReadProcessMemory(PI.hProcess, Pointer(Node), @Raw, SizeOf(Raw), Bytes) then
    Exit;
  if Bytes <> SizeOf(Raw) then
    Exit;
  K := Raw[0] and $FF;
  Result :=
      '{"node":'
          + IntToStr(Node)
          + Number('kind', K)
          + Number('storage', Raw[3] and $FF)
          + Number('constraint', Raw[3] shr 16)
          + Number('type', Read8(Raw[4]))
          + Number('size', Integer(Read32(Raw[4] + 8)))
          + Number('payload0', Raw[5])
          + Number('payload1', Raw[6]);
  if K <= $12 then
    Result := Result + TextValue('name', ReadName(Node + 32));
  // Follow only verified pointer-bearing operands, never arbitrary payloads.
  // D7 $4323A8/$432D70 unwrap B6 through +$14; $432D30 visits both
  // operands (+$14/+$18) of ordinal comparisons 6E..73.
  if Depth < 4 then begin
    if K in [$1E, $27..$30, $6E..$73, $A9, $B5, $B6] then
      Result := Result + ',"left":' + JsonExpression(Raw[5], Depth + 1);
    if K in [$1A, $1B, $1D, $27..$30, $6E..$73, $B5] then
      Result := Result + ',"right":' + JsonExpression(Raw[6], Depth + 1);
  end;
  Result := Result + '}';
end;

procedure SetEmissionTracing(Enabled: Boolean);
var
  I: Integer;
begin
  if Enabled then
    Write8(InsertArgument, TrapByte)
  else
    Write8(InsertArgument, ArgumentByte);
  for I := 0 to High(EmissionHookAddresses) do
    if Enabled then
      Write8(EmissionHookAddresses[I], TrapByte)
    else
      Write8(EmissionHookAddresses[I], EmissionHookBytes[I]);
  if Enabled then begin
    ArgumentCallCount := 0;
    ArgumentSerial := 0
  end;
  EmissionEnabled := Enabled;
end;

procedure DumpCallResult(Node: Cardinal; const Phase: string);
var
  Target, Code, ResultSymbol: Cardinal;
  TargetName: string;
begin
  Target := Read32(Node + $14);
  Code := Read8(Node + $0C);
  ResultSymbol := Read32(ProcState + 20);
  TargetName := '';
  if (Read8(Target) >= 9) and (Read8(Target) <= 16) then
    TargetName := ReadName(Target + $20);
  Emit('call_result',
      Number('node', Node)
          + TextValue('phase', Phase)
          + Number('flags', Read32(Node) shr 16)
          + Number('result_code', Code)
          + Number('dependencies', Read32($49F2A4 + Code * 4))
          + Number('free', Read32($4AE860))
          + Number('target_kind', Read8(Target))
          + TextValue('module', ReadName(Read32(Read32($4A786C) + $68) + 32))
          + Number('result_type', Read8(Read32(ResultSymbol + 16)))
          + Number('result_symbol', ResultSymbol)
          + TextValue('target', TargetName)
          + Number('last_statement_line', Read32($4A82FC) and $FFFF)
          + Number('output_offset', Read32($4A6C8C) - Read32($4A6C94)));
end;

procedure DumpEmissionHook(Index: Integer);
var
  I, Count: Integer;
  Frame, Table, Node: Cardinal;
  Phase: string;
begin
  if Index = 9 then begin
    DumpCallResult(Context.Eax, 'hidden_result');
    Exit;
  end;
  if Index in [6, 7, 8] then begin
    case Index of
      6: Phase := 'release';
      7: Phase := 'in_place';
      8: Phase := 'released';
    end;
    DumpCallResult(Context.Ebx, Phase);
    Exit;
  end;
  if Index = 5 then begin
    Emit('implicit_setup',
        Number('free', Read32($4AE860))
            + Number('output_offset', Read32($4A6C8C) - Read32($4A6C94)));
    Exit;
  end;
  if Index = 4 then begin
    Node := Context.Esi;
    Emit('try_setup',
        Number('kind', Read8(Node))
            + Number('line', Read32(Node + $24))
            + Number('touched', Read32(Node + $30))
            + Number('live_in', Read32(Node + $34))
            + Number('live_out', Read32(Node + $38))
            + Number('free', Read32($4AE860)));
    Exit;
  end;
  if Index = 3 then begin
    Emit('exception_removal',
        Number('free', Read32($4AE860))
            + Number('last_statement_line', Read32($4A82FC) and $FFFF)
            + Number('caller', Read32(Context.Esp))
            + Number('output_offset', Read32($4A6C8C) - Read32($4A6C94)));
    Exit;
  end;
  if Index = 0 then begin
    Frame := Context.Esp - $88;
    I := 0;
    while (I < ArgumentCallCount) and (ArgumentCalls[I].Frame <> Frame) do
      Inc(I);
    if I = ArgumentCallCount then begin
      if I > High(ArgumentCalls) then
        raise Exception.Create('Argument call frames exceed trace capacity');
      Inc(ArgumentCallCount);
    end;
    Inc(ArgumentSerial);
    ArgumentCalls[I].Frame := Frame;
    ArgumentCalls[I].Serial := ArgumentSerial;

    Emit(
        'arg_call',
        Number('group', ArgumentSerial) + Number('arguments', Context.Eax) + Number('free', Read32($4AE860))
    );

  end
  else if Index = 1 then begin
    Frame := Context.Esp;
    Table := Frame + $3C;
    Count := Integer(Read32(Frame + $10));
    // Three ordinary register arguments plus one auxiliary candidate; the
    // fifth table entry is the zero constraint sentinel, not an argument.
    if (Count < 0) or (Count > 4) or (Context.Ebx <> Table) then
      raise Exception.Create('Unexpected D7 sorted argument table');

    Emit('arg_sort', Number('group', ArgumentGroup(Frame)) + Number('count', Count));
    for I := 0 to Count - 1 do begin
      Node := Read32(Table + Cardinal(I) * 12);

      Emit(
          'arg_order',
          Number('group', ArgumentGroup(Frame))
              + Number('index', I)
              + Number('mask', Read32(Table + Cardinal(I) * 12 + 4))
              + Number('suffix', Read32(Table + Cardinal(I) * 12 + 8) and $FFFF)
              + ',"expression":'
              + JsonExpression(Node, 0)
      );
    end;
    // This table produces no ARGEMIT events. Retire its trace context now,
    // rather than retaining every distinct compiler stack depth indefinitely.
    if Count = 0 then
      FinishArgumentGroup(Frame);
  end
  else begin
    Frame := Context.Esp;
    Node := Read32(Context.Ebx);

    Emit(
        'arg_emit',
        Number('group', ArgumentGroup(Frame))
            + Number('index', Context.Ebp)
            + Number('mask', Read32(Context.Ebx + 4))
            + Number('suffix', Read32(Context.Ebx + 8) and $FFFF)
            + Number('remaining', Read32(Context.Ebx + 20) and $FFFF)
            + Number('free', Read32($4AE860))
            + ',"expression":'
            + JsonExpression(Node, 0)
    );
    // The table is complete before emission starts; after its final entry
    // there can be nested calls but no further events for this group.
    if Context.Ebp + 1 = Read32(Frame + $10) then
      FinishArgumentGroup(Frame);
  end;
end;

procedure DumpArgument;
var
  Symbol, Table: Cardinal;
begin
  Symbol := Context.Ecx;
  Table := Context.Eax - Context.Edx * 12;

  Emit(
      'arg_insert',
      Number('group', ArgumentGroup(Table - $3C))
          + Number('index', Context.Edx)
          + Number('mask', Read32(Context.Esp + 8))
          + Number('priority', Read32(Context.Esp + 4) and $FFFF)
          + Number('free', Read32($4AE860))
          + ',"expression":'
          + JsonExpression(Symbol, 0)
  );
end;

procedure SetDecisions(Enabled: Boolean);
var
  I: Integer;
begin
  for I := 0 to High(DecisionAddresses) do
    if Enabled then
      Write8(DecisionAddresses[I], TrapByte)
    else
      Write8(DecisionAddresses[I], DecisionBytes[I]);
  DecisionsEnabled := Enabled;
end;

procedure DumpDecision(Index: Integer);
var
  SlotIndex: Integer;
  Slot: TSlot;
  N, Phase, Fields: string;
begin
  case Index of
    0: begin
      Phase := 'PARAM';
      SlotIndex := (Context.Esi - $4A78FC) div 20
    end;
    1: begin
      Phase := 'SELECT';
      SlotIndex := Integer(Context.Eax)
    end;
    2: begin
      Phase := 'CHOICE';
      SlotIndex := Integer(Context.Edi)
    end;
    3: begin
      Phase := 'EVICT';
      SlotIndex := Integer(Context.Edi)
    end;
  else
    Phase := 'ASSIGN';
    SlotIndex := Integer(Context.Edi);
  end;
  if (Index = 1) and not AllocationConfigPrinted then begin

    Emit(
        'allocation',
        Number('pool', Read32($4AE868))
            + Number('enabled', Read32($49F220))
            + Number('byte', Read32($49F21C))
            + Number('mode', Read8($4A8F19))
    );
    AllocationConfigPrinted := True;
  end;
  if (Index = 1) and (SlotIndex = -1) then begin

    Emit('decision', TextValue('stage', 'END') + Number('allocated', Read32($4AE448)));
    Exit;
  end;
  if (SlotIndex < 0) or (SlotIndex > 31) then
    Exit;
  ReadProcessMemory(PI.hProcess, Pointer($4A78FC + Cardinal(SlotIndex) * 20), @Slot, SizeOf(Slot), Bytes);
  N := ReadName(Slot.Symbol + 32);
  if (N = '') or (Ord(N[1]) < 32) then
    N := '#temp' + IntToStr(Read8(Slot.Symbol + 32));
  Fields :=
      TextValue('stage', Phase)
          + Number('slot', SlotIndex)
          + TextValue('name', N)
          + Number('score', Slot.Score)
          + Number('constraint', Slot.Constraints)
          + Number('allocated', Read32($4AE448));
  case Index of
    0: Fields := Fields + Number('reg', Context.Eax);
    2:
      Fields :=
          Fields
              + Number('free', Read32($4AE860))
              + Number('allowed', Context.Ebp)
              + Number('type_mask', Read32(Context.Esp));
    3: Fields := Fields + Number('evicted', Context.Eax);
    4: Fields := Fields + Number('reg', Context.Ebp);
  end;
  Emit('decision', Fields);
end;

procedure SetScores(Enabled: Boolean);
var
  I: Integer;
begin
  for I := 0 to High(ScoreAddresses) do
    if Enabled then
      Write8(ScoreAddresses[I], TrapByte)
    else
      Write8(ScoreAddresses[I], ScoreBytes[I]);
  ScoresEnabled := Enabled;
end;

function SymbolName(Symbol: Cardinal): string;
begin
  Result := ReadName(Symbol + 32);
  if (Result = '') or (Ord(Result[1]) < 32) then
    Result := '#temp' + IntToStr(Read8(Symbol + 32));
end;

procedure DumpPressure;
var
  I: Integer;
  Live, Pressure, Slot, Before, Caller, Node, Kind, Target: Cardinal;
  Fields: string;
begin
  Live := Context.Eax;
  Pressure := Context.Edx and $FFFF;
  Caller := Read32(Context.Esp);
  Fields := Number('caller', Caller) + Number('live', Live) + Number('pressure', Pressure);
  // All calls in the statement liveness dispatcher retain the FlowNode in EBX.
  if (Caller >= $433340) and (Caller < $433E44) then begin
    Node := Context.Ebx;
    Kind := Read8(Node);
    Fields := Fields + Number('statement', Node) + Number('kind', Kind)
      + Number('line', Read32(Node + 36));
    if Caller = $433469 then
      Fields := Fields + ',"condition_expression":' + JsonExpression(Node, 0);
    if Kind = $A8 then begin
      Target := Read32(Node + 20);
      Fields := Fields + TextValue('target', SymbolName(Target))
        + Number('target_kind', Read8(Target))
        + Number('target_word', Read32(Target + 12) shr 16);
    end;
  end;
  for I := 0 to 30 do
    if Live and (Cardinal(1) shl I) <> 0 then begin
      Slot := $4A78FC + Cardinal(I) * 20;
      Before := Read32(Slot + 16) and $FFFF;
      if Pressure and not Before <> 0 then
        Emit('pressure', Fields + Number('slot', I)
          + Number('symbol', Read32(Slot + 4))
          + TextValue('name', SymbolName(Read32(Slot + 4)))
          + Number('before', Before) + Number('after', Before or Pressure));
    end;
end;

function FlowSourceLine(Node: Cardinal; Kind: Byte): Cardinal;
var NodeType: Cardinal;
begin
  Result := 0;
  if Kind < $20 then Exit;
  NodeType := Read32(Node + 16);
  // create_binary_ir_node allocates 60 bytes for untyped flow nodes,
  // but only 28 for typed expressions. Only the former own +36.
  if (NodeType <> 0) and (Read8(NodeType) = 0) then
    Result := Read32(Node + 36);
end;

function EnclosingSourceLine: Cardinal;
var I: Integer;
begin
  Result := 0;
  for I := ExprDepth - 1 downto 0 do
    if ExprLines[I] <> 0 then begin
      Result := ExprLines[I];
      Exit;
    end;
end;

procedure DumpScore(Index: Integer);
var
  I, SlotIndex, Before, Weight, Normalized, ScopeLine, CacheUsed: Integer;
  Symbol, SymbolType, Node, Flags, SlotAddress: Cardinal;
  Kind: Byte;
  ScopeJson, CacheJson: string;
begin
  case Index of
    19: begin
      if Read8(Context.Edi) = $A8 then
        DumpCallResult(Context.Edi, 'in_place_selected');
      Exit;
    end;
    18: begin
      // At count >= 31, D7 makes sorted physical slot 31 the untracked
      // liveness tail. At count exactly 31 its owner bytes are not valid.
      if (Context.Eax <> $4A7B68) or (Read32($4A78F8) < 31) or (Read32($4A78F8) > 127) then
        raise Exception.Create('Unexpected D7 liveness cutoff state');
      Symbol := Read32(Context.Eax + 4);

      Emit(
          'cutoff',
          Number('count', Read32($4A78F8)) + Number('symbol', Symbol) + Number('before', Integer(Read32(Context.Eax)))
      );
      Exit;
    end;
    15, 16, 17: begin
      if Index = 15 then begin
        SlotIndex := Integer(Context.Edx);
        Symbol := Context.Ebx;
      end
      else if Index = 16 then begin
        SlotIndex := Integer(Context.Eax);
        Symbol := Context.Esi;
      end
      else begin
        SlotIndex := Integer(Context.Eax);
        Symbol := Context.Ebx;
      end;
      SlotAddress := $4A78FC + Cardinal(SlotIndex) * 20;

      Emit(
          'reset',
          Number('site', ScoreAddresses[Index])
              + Number('slot', SlotIndex)
              + Number('symbol', Symbol)
              + Number('previous_symbol', Read32(SlotAddress + 4))
              + Number('before', Integer(Read32(SlotAddress)))
              + TextValue('name', SymbolName(Symbol))
      );
      Exit;
    end;
    0: begin
      if ExprDepth > High(ExprNodes) then
        raise Exception.Create('Expression stack exceeds trace capacity');
      ExprNodes[ExprDepth] := Context.Eax;
      ExprStack[ExprDepth] := Context.Esp;
      ExprWeights[ExprDepth] := Integer(Read32($4A5FD0));
      Kind := Read8(Context.Eax);
      ExprKinds[ExprDepth] := Kind;
      ExprLines[ExprDepth] := FlowSourceLine(Context.Eax, Kind);
      Inc(ExprDepth);
      if Kind = $A8 then
        Emit(
            'call_ir',
            Number('arguments', Read32(Context.Eax + 24))
                + Number('line', EnclosingSourceLine)
                + TextValue('target', SymbolName(Read32(Context.Eax + 20)))
        );
      Exit;
    end;
    1: begin
      if (ExprDepth = 0) or (ExprStack[ExprDepth - 1] <> Context.Esp + 4) then
        raise Exception.Create('Unbalanced D7 expression dispatcher trace');
      Dec(ExprDepth);
      Exit;
    end;
    12: begin
      // Capture ORIGINAL flags before normalization sets the address bit.
      RawCount := Integer(Read32($4A78F8));
      if (RawCount < 0) or (RawCount > Length(RawSymbols)) then
        raise Exception.Create('Unexpected D7 score-table size');
      for I := 0 to RawCount - 1 do begin
        RawSymbols[I] := Read32($4A7900 + Cardinal(I) * 20);
        RawFlags[I] := Read32(RawSymbols[I] + 2) and $FFFF;
      end;
      SetPressure(True);
      Exit;
    end;
    13: begin
      SetPressure(False);
      DumpSlots('BEFORE');
      SetDecisions(True);
      ReturnAddress := Read32(Context.Esp);
      ReturnByte := Read8(ReturnAddress);
      Write8(ReturnAddress, TrapByte);
      Exit;
    end;
    8: begin
      Symbol := Context.Ebx;
      I := 0;
      while (I < RawCount) and (RawSymbols[I] <> Symbol) do
        Inc(I);
      if I = RawCount then
        raise Exception.Create('Missing original score flags');
      Flags := RawFlags[I];
      Before := Integer(Read32(Read32(Context.Esp + $14) - 4));
      Normalized := Integer(Read32(Context.Esp + $10));
      SymbolType := Read32(Symbol + 16);

      Emit(
          'normalize',
          Number('symbol', Symbol)
              + Number('raw', Before)
              + Number('normalized', Normalized)
              + Number('flags', Flags)
              + Number('kind', Read8(Symbol))
              + Number('type', Read8(SymbolType))
              + Number('size', Integer(Read32(SymbolType + 8)))
              + Number('depth', Read8(Symbol + 5))
              + Number('proc_depth', Read8($4A7858))
              + Number('name_byte', Read8(Symbol + 32))
      );
      Exit;
    end;
  end;
  if Index in [6, 9, 10] then
    SlotIndex := Integer(Context.Edx)
  else
    SlotIndex := Integer(Context.Eax);
  if (SlotIndex < 0) or (SlotIndex > 127) then
    raise Exception.Create('Unexpected D7 score-add slot');
  if Index in [7, 9, 10, 11, 14] then
    Weight := 256
  else if Index = 6 then
    Weight := Integer(Context.Eax)
  else
    Weight := Integer(Context.Ecx);
  Symbol := Read32($4A7900 + Cardinal(SlotIndex) * 20);
  Before := Integer(Read32($4A78FC + Cardinal(SlotIndex) * 20));
  Node := 0;
  ScopeLine := EnclosingSourceLine;
  if ExprDepth > 0 then
    Node := ExprNodes[ExprDepth - 1];
  ScopeJson := '';
  for I := 0 to ExprDepth - 1 do begin
    Kind := ExprKinds[I];
    if Kind in [$AD..$B2] then begin
      if ScopeJson <> '' then
        ScopeJson := ScopeJson + ',';
      ScopeJson :=
          ScopeJson
              + '{"kind":'
              + IntToStr(Kind)
              + Number('line', ExprLines[I])
              + Number('weight', ExprWeights[I])
              + '}';
    end;
  end;

  CacheJson := '';
  if Index = 4 then begin
    // The wrapper's copied operand is still the pre-allocation expression.
    // Its +14 word is a cache index at this stage, not register pressure.
    CacheUsed := 0;
    for I := 0 to Integer(Read32($4A8AF4)) - 1 do
      if Read32($4A8AF8 + Cardinal(I) * 8) <> 0 then Inc(CacheUsed);
    CacheJson := ',"cached_expression":' + JsonExpression(Read32(Context.Ebx + 24), 0)
        + Number('cache_count', Read32($4A8AF4)) + Number('cache_used', CacheUsed);
  end;
  Emit(
      'score',
      Number('site', ScoreAddresses[Index])
          + Number('slot', SlotIndex)
          + Number('symbol', Symbol)
          + Number('weight', Weight)
          + Number('before', Before)
          + Number('after', Before + Weight)
          + Number('node', Node)
          + Number('scope_line', ScopeLine)
          + ',"scope":['
          + ScopeJson
          + ']'
          + CacheJson
  );
end;

begin
  if (ParamCount < 3) or (ParamCount > 4) then begin
    Writeln('TraceCompiler "compiler command" "routine" "journal" [watch-address]');
    Halt(1);
  end;
  Cmd := ParamStr(1);
  TargetName := LowerCase(ParamStr(2));
  if ParamCount = 4 then WatchAddress := StrToInt(ParamStr(4));
  AssignFile(Journal, ParamStr(3));
  Rewrite(Journal);
  FillChar(SI, SizeOf(SI), 0);
  SI.cb := SizeOf(SI);
  if not CreateProcess(nil, PChar(Cmd), nil, nil, False, DEBUG_ONLY_THIS_PROCESS, nil, nil, SI, PI) then
    RaiseLastOSError;
  TrapByte := $CC;
  repeat
    if not WaitForDebugEvent(Event, INFINITE) then
      RaiseLastOSError;
    Status := DBG_CONTINUE;
    case Event.dwDebugEventCode of
      CREATE_PROCESS_DEBUG_EVENT: begin
        InstallEntryGate;
        if WatchAddress <> 0 then InstallMemoryTrace;
        ArgumentByte := Read8(InsertArgument);
        if Read32(InsertArgument) <> $53EC8B55 then
          raise Exception.Create('Unexpected D7 argument insertion');
        for EmissionHookIndex := 0 to High(EmissionHookAddresses) do begin
          EmissionHookBytes[EmissionHookIndex] := Read8(EmissionHookAddresses[EmissionHookIndex]);
          if Read32(EmissionHookAddresses[EmissionHookIndex]) <> EmissionHookPrefixes[EmissionHookIndex] then
            raise Exception.Create('Unexpected D7 argument opcode');
        end;
        for DecisionIndex := 0 to High(DecisionAddresses) do begin
          DecisionBytes[DecisionIndex] := Read8(DecisionAddresses[DecisionIndex]);
          if DecisionBytes[DecisionIndex] <> DecisionOpcodes[DecisionIndex] then
            raise Exception.Create('Unexpected D7 allocator opcode');
        end;
        for ScoreIndex := 0 to High(ScoreAddresses) do begin
          ScoreBytes[ScoreIndex] := Read8(ScoreAddresses[ScoreIndex]);
          if ScoreBytes[ScoreIndex] <> ScoreOpcodes[ScoreIndex] then
            raise Exception.Create('Unexpected D7 score opcode');
        end;
        if Event.CreateProcessInfo.hFile <> 0 then
          CloseHandle(Event.CreateProcessInfo.hFile);
      end;
      LOAD_DLL_DEBUG_EVENT:
        if Event.LoadDll.hFile <> 0 then
          CloseHandle(Event.LoadDll.hFile);
      EXCEPTION_DEBUG_EVENT: begin
        // Debugger reads must not themselves consume the guard. Re-arm after
        // handling the event, or after executing one faulting instruction.
        ProtectWatch(False);
        FillChar(Context, SizeOf(Context), 0);
        Context.ContextFlags := CONTEXT_FULL;
        GetThreadContext(PI.hThread, Context);
        DecisionIndex := High(DecisionAddresses);
        while (DecisionIndex >= 0) and (Context.Eip - 1 <> DecisionAddresses[DecisionIndex]) do
          Dec(DecisionIndex);
        ScoreIndex := High(ScoreAddresses);
        while (ScoreIndex >= 0) and (Context.Eip - 1 <> ScoreAddresses[ScoreIndex]) do
          Dec(ScoreIndex);
        EmissionHookIndex := High(EmissionHookAddresses);
        while (EmissionHookIndex >= 0) and (Context.Eip - 1 <> EmissionHookAddresses[EmissionHookIndex]) do
          Dec(EmissionHookIndex);
        if Event.Exception.ExceptionRecord.ExceptionCode = EXCEPTION_BREAKPOINT then begin
          if Context.Eip - 1 = GateTrap then begin
            Write8(GateAddress + 7, 0);
            if EmissionEnabled then begin
              SetEmissionTracing(False);
              GuardDone := True;
              if WatchAddress <> 0 then Write8($427145, ArenaByte);
            end;
            Inc(HitCount);
            ProcState := Read32($4A7864);
            CurrentName := ReadName(Read32(ProcState + 12) + 32);
            if SameText(CurrentName, TargetName) then begin
              ExprDepth := 0;
              RawCount := 0;
              SetScores(True);
              Emit('prepare', Number('proc_depth', Read8($4A7858)));
            end;
          end
          else if (CreationTrap <> 0) and (Context.Eip - 1 = CreationTrap) then
            DumpMemory('create')
          else if (WatchAddress <> 0) and (Context.Eip - 1 = $427145) then begin
            FindWatchPage;
            Write8($427145, ArenaByte);
            Context.Eip := $427145;
            if not GuardMapped then begin
              StepAddress := $427145;
              Context.EFlags := Context.EFlags or $100;
            end;
            SetThreadContext(PI.hThread, Context);
          end
          else if (PressureTrap <> 0) and (Context.Eip - 1 = PressureTrap) then
            DumpPressure
          else if ScoresEnabled and (ScoreIndex >= 0) then begin
            DumpScore(ScoreIndex);
            StepAddress := ScoreAddresses[ScoreIndex];
            Write8(StepAddress, ScoreBytes[ScoreIndex]);
            Context.Eip := StepAddress;
            Context.EFlags := Context.EFlags or $100;
            SetThreadContext(PI.hThread, Context);
          end
          else if DecisionsEnabled and (DecisionIndex >= 0) then begin
            DumpDecision(DecisionIndex);
            StepAddress := DecisionAddresses[DecisionIndex];
            Write8(StepAddress, DecisionBytes[DecisionIndex]);
            Context.Eip := StepAddress;
            Context.EFlags := Context.EFlags or $100;
            SetThreadContext(PI.hThread, Context);
          end
          else if EmissionEnabled and (Context.Eip - 1 = InsertArgument) then begin
            DumpArgument;
            StepAddress := InsertArgument;
            Write8(StepAddress, ArgumentByte);
            Context.Eip := StepAddress;
            Context.EFlags := Context.EFlags or $100;
            SetThreadContext(PI.hThread, Context);
          end
          else if EmissionEnabled and (EmissionHookIndex >= 0) then begin
            DumpEmissionHook(EmissionHookIndex);
            StepAddress := EmissionHookAddresses[EmissionHookIndex];
            Write8(StepAddress, EmissionHookBytes[EmissionHookIndex]);
            Context.Eip := StepAddress;
            Context.EFlags := Context.EFlags or $100;
            SetThreadContext(PI.hThread, Context);
          end
          else if (ReturnAddress <> 0) and (Context.Eip - 1 = ReturnAddress) then begin
            SetScores(False);
            if ExprDepth <> 0 then
              raise Exception.Create('Unclosed expression dispatcher');
            SetDecisions(False);
            DumpSlots('AFTER');
            SetEmissionTracing(True);
            Write8(GateAddress + 7, 1);
            Write8(ReturnAddress, ReturnByte);
            Context.Eip := ReturnAddress;
            ReturnAddress := 0;
            SetThreadContext(PI.hThread, Context);
          end;
        end
        else if (Event.Exception.ExceptionRecord.ExceptionCode = $80000001) and GuardMapped then begin
          GuardFault := Event.Exception.ExceptionRecord.ExceptionInformation[1];
          GuardAccess := Event.Exception.ExceptionRecord.ExceptionInformation[0];
          WatchBefore := Read8(WatchAddress);
          GuardContext := Context;
          GuardStepping := True;
          Context.EFlags := Context.EFlags or $100;
          SetThreadContext(PI.hThread, Context);
        end
        else if (Event.Exception.ExceptionRecord.ExceptionCode = EXCEPTION_SINGLE_STEP)
            and (GuardStepping or (StepAddress <> 0)) then begin
          if GuardStepping then begin
            if Read8(WatchAddress) <> WatchBefore then begin
              Context := GuardContext;
              DumpMemory('write');
            end;
            GuardStepping := False;
          end;
          if StepAddress <> 0 then begin
            Write8(StepAddress, TrapByte);
            StepAddress := 0;
          end;
        end
        else
          Status := DBG_EXCEPTION_NOT_HANDLED;
        if not GuardStepping then ProtectWatch(True);
      end;
      EXIT_PROCESS_DEBUG_EVENT: begin
        Writeln('Compiler exit=', Event.ExitProcess.dwExitCode, ' traced routine entries=', HitCount);
        Emit('exit', Number('status', Event.ExitProcess.dwExitCode));
        Finished := True;
      end;
    end;
    ContinueDebugEvent(Event.dwProcessId, Event.dwThreadId, Status);
  until Finished;
  CloseHandle(PI.hThread);
  CloseHandle(PI.hProcess);
  CloseFile(Journal);
  Halt(Event.ExitProcess.dwExitCode);
end.
