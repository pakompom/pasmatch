"""Structured operator/operand snapshots for offline decompiler comparisons."""

import ida_funcs
import ida_hexrays as hx
import ida_lines
import ida_nalt
import idc


def flag(value):
    return bool(value() if callable(value) else value)


def expression(expr, function):
    op = hx.get_ctype_name(expr.op)
    row = {"op": op, "ea": expr.ea, "type": str(expr.type), "size": expr.type.get_size()}
    if expr.type.is_ptr():
        row["pointee_size"] = expr.type.get_pointed_object().get_size()
    for operand, used in (("x", hx.op_uses_x), ("y", hx.op_uses_y), ("z", hx.op_uses_z)):
        if used(expr.op):
            row[operand] = expression(getattr(expr, operand), function)
    if expr.op == hx.cot_var:
        row["var"] = expr.v.idx
    elif expr.op == hx.cot_obj:
        row.update(address=expr.obj_ea, name=idc.get_name(expr.obj_ea))
    elif expr.op == hx.cot_num:
        row["value"] = expr.numval()
    elif expr.op in (hx.cot_fnum, hx.cot_helper, hx.cot_str):
        row["text"] = ida_lines.tag_remove(expr.print1(function))
    elif expr.op == hx.cot_call:
        row["args"] = [expression(arg, function) for arg in expr.a]
    elif expr.op in (hx.cot_memptr, hx.cot_memref):
        row["offset"] = expr.m
    return row


def statement(insn, function):
    row = {"op": hx.get_ctype_name(insn.op), "ea": insn.ea, "label": insn.label_num}
    if insn.op == hx.cit_block:
        row["body"] = [statement(i, function) for i in insn.cblock]
    elif insn.op == hx.cit_expr:
        row["expr"] = expression(insn.cexpr, function)
    elif insn.op == hx.cit_if:
        node = insn.cif
        row.update(expr=expression(node.expr, function), then=statement(node.ithen, function))
        if node.ielse:
            row["else"] = statement(node.ielse, function)
    elif insn.op in (hx.cit_for, hx.cit_while, hx.cit_do):
        node = {hx.cit_for: "cfor", hx.cit_while: "cwhile", hx.cit_do: "cdo"}[insn.op]
        node = getattr(insn, node)
        row.update(expr=expression(node.expr, function), body=statement(node.body, function))
        if insn.op == hx.cit_for:
            row.update(init=expression(node.init, function), step=expression(node.step, function))
    elif insn.op == hx.cit_return:
        row["expr"] = expression(insn.creturn.expr, function)
    elif insn.op == hx.cit_goto:
        row["target"] = insn.cgoto.label_num
    elif insn.op == hx.cit_switch:
        row.update(expr=expression(insn.cswitch.expr, function), cases=[
            {"values": list(case.values), "body": statement(case, function)} for case in insn.cswitch.cases
        ])
    return row


def collect(request):
    digest = ida_nalt.retrieve_input_file_sha256().hex()
    if request.get("sha256") and request["sha256"] != digest:
        raise ValueError("IDA input differs from the selected target")
    results = []
    for address in request["addresses"]:
        try:
            function = hx.decompile(address)
            if function is None:
                raise ValueError("Hex-Rays produced no function")
            native = ida_funcs.get_func(address)
            variables = []
            for index, variable in enumerate(function.get_lvars()):
                row = {"index": index, "name": variable.name, "type": str(variable.type()),
                       "size": variable.width, "argument": flag(variable.is_arg_var), "defea": variable.defea}
                if variable.is_stk_var():
                    row["frame_offset"] = variable.location.stkoff() - function.get_stkoff_delta() - native.frsize
                variables.append(row)
            results.append({"address": address, "name": idc.get_name(address), "locals": variables,
                            "body": statement(function.body, function)})
        except Exception as exc:
            results.append({"address": address, "error": str(exc)})
    return {"version": 3, "sha256": digest, "functions": results}
