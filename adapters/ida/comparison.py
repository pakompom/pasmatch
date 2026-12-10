"""Apply names from assigned cross-version matches, retaining native IDA types."""
from collections import Counter


def apply_names(request):
    import ida_auto
    import ida_bytes
    import ida_funcs
    import ida_idaapi
    import ida_nalt
    import ida_name

    if ida_nalt.retrieve_input_file_sha256().hex() != request["sha256"].lower():
        raise ValueError("Comparison target does not match this IDA input")
    ida_auto.auto_wait()
    entries = request["entries"]
    targets = [entry["target"] for entry in entries]
    if len(set(targets)) != len(targets):
        raise ValueError("Duplicate target functions in name transfer")
    # Check every boundary before editing anything. Reindex after boundary changes.
    for ea in targets:
        function = ida_funcs.get_func(ea)
        if function is None or function.start_ea != ea:
            raise ValueError(f"No function starts at {ea:#x}; refresh the comparison index")
    plan = []
    reserved = set()
    for entry in entries:
        ea = entry["target"]
        previous = ida_name.get_name(ea)
        manual = ida_bytes.has_user_name(ida_bytes.get_full_flags(ea))
        name = ida_name.validate_name(entry["name"], ida_name.VNT_IDENT)
        if not name:
            raise ValueError(f"Invalid function name: {entry['name']!r}")
        stem = name
        suffix = 0
        while (ida_name.get_name_ea(ida_idaapi.BADADDR, name) not in (ida_idaapi.BADADDR, ea)
               or name in reserved):
            suffix += 1
            name = f"{stem}__{ea:08X}" + (f"_{suffix}" if suffix > 1 else "")
        if not manual:
            reserved.add(name)
        plan.append((entry, previous, manual, name))
    rows = []
    for entry, previous, manual, name in plan:
        ea = entry["target"]
        status = "kept existing name" if manual else "named"
        if request.get("apply"):
            if not manual and not ida_name.set_name(ea, name, ida_name.SN_AUTO | ida_name.SN_NOWARN):
                status = "rename failed"
            function = ida_funcs.get_func(ea)
            # Replace our own provenance, preserving unrelated user comments.
            old = ida_funcs.get_func_cmt(function, True) or ""
            lines = [line for line in old.splitlines() if not line.startswith(("[pasmatch compare]", "[decomp compare]"))]
            lines.append(entry["comment"])
            if not ida_funcs.set_func_cmt(function, "\n".join(lines), True):
                raise RuntimeError(f"Could not set match comment at {ea:#x}")
            actual = ida_name.get_name(ea)
        else:
            actual = previous if manual else name
            if not manual:
                status = "would name"
        rows.append({"target": ea, "name": actual, "previous": previous, "status": status})
    return {"sha256": request["sha256"], "counts": dict(Counter(row["status"] for row in rows)), "rows": rows}
