"""IDAPython request dispatch, usable from IDA batch mode or its Python console."""
import json
import os
import traceback
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))


def run(request):
    if sys.version_info < (3, 9):
        raise RuntimeError("The IDA adapter requires Python 3.9 or newer")
    operation = request["operation"]
    if operation == "ctree":
        from adapters.ida.ctree import collect
        return collect(request)
    if operation == "comparison_apply":
        from adapters.ida.comparison import apply_names
        return apply_names(request)
    if operation == 'vmt_facts':
        import ida_bytes, ida_nalt, ida_segment, idautils
        return {'input': ida_nalt.get_input_file_path(), 'names': dict(idautils.Names()),
                'code': [ea for start in idautils.Segments()
                         for ea in idautils.Heads(start, ida_segment.getseg(start).end_ea)
                         if ida_bytes.is_code(ida_bytes.get_full_flags(ea))]}
    if operation != "sync":
        from adapters.ida import snapshot as ida_snapshot
        collectors = {"coverage": ida_snapshot.coverage,
                      "comparison": ida_snapshot.comparison,
                      "native_size": ida_snapshot.native_size,
                      "signatures": ida_snapshot.signatures}
        if operation not in collectors:
            raise ValueError(f"Unknown IDA operation: {operation}")
        return collectors[operation](request)
    from adapters.ida.ida_backend import synchronize
    apply = request.get("apply", False)
    return synchronize(request["manifest"], apply=apply, take_headers=request.get("take_headers", []))


def batch(request_path, response_path):
    """Execute one request; the host publishes the saved copy only on success."""
    import ida_auto
    import ida_loader

    try:
        request = json.loads(Path(request_path).read_text(encoding="utf-8"))
        ida_auto.auto_wait()
        result = run(request)
        saved = bool(request.get("save")) and not (isinstance(result, dict) and result.get("applied") is False)
        if saved and not ida_loader.save_database(request["database"], 0):
            raise RuntimeError("IDA could not save the database")
        response = {"ok": True, "result": result, "saved": saved}
    except Exception:
        response = {"ok": False, "error": traceback.format_exc()}
    Path(response_path).write_text(json.dumps(response), encoding="utf-8")
    return 0 if response["ok"] else 1


if __name__ == "__main__":
    import ida_pro
    ida_pro.qexit(batch(os.environ["PASMATCH_IDA_REQUEST"], os.environ["PASMATCH_IDA_RESPONSE"]))
