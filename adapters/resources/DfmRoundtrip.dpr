program DfmRoundtrip;

{$APPTYPE CONSOLE}

uses SysUtils, Classes;

var
  Search: TSearchRec;
  Source, Target: TFileStream;
  InputDirectory, OutputDirectory, Name: string;
  Status: Integer;
begin
  if ParamCount <> 2 then
  begin
    Writeln('Usage: DfmRoundtrip input-directory output-directory');
    Halt(2);
  end;
  InputDirectory := IncludeTrailingPathDelimiter(ParamStr(1));
  OutputDirectory := IncludeTrailingPathDelimiter(ParamStr(2));
  ForceDirectories(OutputDirectory);
  Status := FindFirst(InputDirectory + '*.dfm', faAnyFile, Search);
  try
    while Status = 0 do
    begin
      if Search.Attr and faDirectory = 0 then
      begin
        Name := Search.Name;
        Source := TFileStream.Create(InputDirectory + Name, fmOpenRead or fmShareDenyWrite);
        try
          Target := TFileStream.Create(OutputDirectory + Name + '.bin', fmCreate);
          try
            try
              ObjectTextToBinary(Source, Target);
            except
              on E: Exception do
              begin
                Writeln(Name, ': ERROR: ', E.Message);
                Halt(1);
              end;
            end;
            Writeln(Name, ': ', Target.Size);
          finally
            Target.Free;
          end;
        finally
          Source.Free;
        end;
      end;
      Status := FindNext(Search);
    end;
  finally
    FindClose(Search);
  end;
end.
