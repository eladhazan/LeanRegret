"""Simulate a toolchain bump without writing inside the checkout."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_books import ORIGINAL, check_changes, differences, pins


class Baselines(unittest.TestCase):
    def test_protected_records(self):
        original = {"x": ("6.2", "theorem", "before")}
        for bad in [{}, {"x": ("6.2", "def", "after")}, {"x": ("6.3", "theorem", "after")}]:
            with self.assertRaises(SystemExit):
                differences("exercise", original, bad)
        with self.assertRaises(SystemExit):
            check_changes(ORIGINAL, [], propose=True)
        with self.assertRaises(SystemExit):
            check_changes(ORIGINAL, [("book", "x", "before", "after")])

    def test_upgrade(self):
        pair = ("v4.99.0", "a" * 40)
        changes = differences("book", {"x": ("before",)}, {"x": ("after",)})
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:" + pair[0])
            data = {"packages": [{"name": "mathlib", "rev": pair[1]}]}
            (root / "lake-manifest.json").write_text(json.dumps(data))
            self.assertEqual(pins(root), pair)
            check_changes(pair, changes, propose=True, root=root)
            with self.assertRaises(FileExistsError):
                check_changes(pair, changes, propose=True, root=root)
            with self.assertRaises(SystemExit):
                check_changes(pair, changes, root=root)
            (root / "tests").mkdir()
            (root / "build").rename(root / "tests/baselines")
            check_changes(pair, changes, root=root)
            with self.assertRaises(SystemExit):
                check_changes(pair, [], root=root)
            with self.assertRaises(SystemExit):
                check_changes((pair[0], "b" * 40), changes, root=root)


if __name__ == "__main__":
    unittest.main()
