"""The shared launcher preserves project selection and honors build overrides."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class Launcher(unittest.TestCase):
    def test_symlink_and_overrides_preserve_caller_and_arguments(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary).resolve()
            checkout = base / "pasmatch checkout"
            checkout.mkdir()
            shutil.copy2(ROOT / "pasmatch", checkout / "pasmatch")
            (base / "launch").symlink_to("pasmatch checkout/pasmatch")
            project = base / "project"
            project.mkdir()
            env = {key: value for key, value in os.environ.items()
                   if key not in {"PASMATCH_HOME", "PASMATCH_BIN", "CARGO_TARGET_DIR"}}
            for overrides in ({}, {"PASMATCH_HOME": str(base / "other checkout")},
                              {"CARGO_TARGET_DIR": str(base / "build output")},
                              {"PASMATCH_BIN": str(base / "custom-cli")}):
                with self.subTest(overrides=overrides):
                    selected = dict(env, **overrides)
                    home = Path(selected.get("PASMATCH_HOME", checkout))
                    target = Path(selected.get("CARGO_TARGET_DIR", home / "target"))
                    binary = Path(selected.get("PASMATCH_BIN", target / "release/pasmatch"))
                    binary.parent.mkdir(parents=True, exist_ok=True)
                    binary.write_text('#!/bin/sh\nprintf "%s\\n" "$PWD" "$PASMATCH_HOME" "$@"\n')
                    binary.chmod(0o755)
                    args = ["-C", "project with spaces", "match", "A.B"]
                    result = subprocess.run([str(base / "launch"), *args], cwd=project,
                                            env=selected, text=True, capture_output=True, check=True)
                    self.assertEqual(result.stdout.splitlines(), [str(project), str(home), *args])
