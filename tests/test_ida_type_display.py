from copy import deepcopy

import unittest

from adapters.ida.ida_backend import normalize_anonymous_struct_display


def callback_snapshots():
    fields = [
        {"name": "Code", "bit_offset": 0, "bit_size": 32,
         "type": "void (__usercall *)(void *Context@<eax>)", "comment": ""},
        {"name": "Data", "bit_offset": 32, "bit_size": 32,
         "type": "void *", "comment": ""},
    ]
    current = {"declaration": "struct TEvent\n{\nvoid *Code;\nvoid *Data;\n}\n",
               "size": 8, "fields": fields}
    desired = deepcopy(current)
    desired["declaration"] = "typedef struct $0123456789ABCDEF TEvent\n"
    return desired, current


class AnonymousStructDisplay(unittest.TestCase):
    def test_anonymous_callback_alias_is_unchanged(self):
        desired, current = callback_snapshots()
        self.assertEqual(normalize_anonymous_struct_display(desired, current, "TEvent"), current)
        self.assertTrue(desired["declaration"].startswith("typedef"))

    def test_callback_changes_are_preserved(self):
        for change in ("size", "offset", "type", "comment", "named_alias"):
            with self.subTest(change=change):
                desired, current = callback_snapshots()
                if change == "size":
                    desired["size"] = 12
                elif change == "offset":
                    desired["fields"][1]["bit_offset"] = 64
                elif change == "type":
                    desired["fields"][0]["type"] = "void (__usercall *)(void *Context@<edx>)"
                elif change == "comment":
                    desired["fields"][0]["comment"] = "updated callback"
                else:
                    desired["declaration"] = "typedef struct NamedRecord TEvent\n"
                self.assertEqual(normalize_anonymous_struct_display(desired, current, "TEvent"), desired)
