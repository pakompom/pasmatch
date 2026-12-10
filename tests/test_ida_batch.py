"""Batch transport tests using fake IDA modules; no IDA installation required."""
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from adapters.ida import entry


class Batch(unittest.TestCase):
    def request(self, request, result=None, error=None, save_ok=True):
        self.wait = Mock()
        self.save = Mock(return_value=save_ok)
        modules = {
            "ida_auto": SimpleNamespace(auto_wait=self.wait),
            "ida_loader": SimpleNamespace(save_database=self.save),
        }
        with tempfile.TemporaryDirectory() as folder:
            request_path = Path(folder) / "request.json"
            response_path = Path(folder) / "response.json"
            request_path.write_text(json.dumps(request), encoding="utf-8")
            with patch.dict("sys.modules", modules), patch.object(entry, "run", return_value=result, side_effect=error):
                status = entry.batch(request_path, response_path)
            return status, json.loads(response_path.read_text(encoding="utf-8"))

    def test_read_only_request_does_not_save(self):
        status, response = self.request({"save": False}, {"count": 12})
        self.assertEqual(status, 0)
        self.assertEqual(response, {"ok": True, "saved": False, "result": {"count": 12}})
        self.wait.assert_called_once_with()
        self.save.assert_not_called()

    def test_apply_saves_before_success_receipt(self):
        status, response = self.request({"save": True, "database": "copy.i64"}, {"applied": True})
        self.assertEqual(status, 0)
        self.assertTrue(response["saved"])
        self.save.assert_called_once_with("copy.i64", 0)

    def test_conflicted_sync_does_not_save(self):
        status, response = self.request({"save": True, "database": "copy.i64"}, {"applied": False})
        self.assertEqual(status, 0)
        self.assertFalse(response["saved"])
        self.save.assert_not_called()

    def test_exception_never_saves_partial_changes(self):
        status, response = self.request({"save": True, "database": "copy.i64"}, error=ValueError("invalid target"))
        self.assertEqual(status, 1)
        self.assertFalse(response["ok"])
        self.assertIn("invalid target", response["error"])
        self.save.assert_not_called()

    def test_save_failure_is_an_error(self):
        status, response = self.request({"save": True, "database": "copy.i64"}, save_ok=False)
        self.assertEqual(status, 1)
        self.assertFalse(response["ok"])
        self.assertIn("could not save", response["error"])

    def test_console_dispatch_rejects_unknown_operations(self):
        with self.assertRaisesRegex(ValueError, "Unknown IDA operation"):
            entry.run({"operation": "bad-operation"})


if __name__ == "__main__":
    unittest.main()
