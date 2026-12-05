"""Tests for the case-insensitive checkout guard."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check_portable_paths import collisions


class PortablePathsTest(unittest.TestCase):

  def test_file_and_directory_entries(self):
    self.assertEqual(collisions(["A.lean", "a.lean"]), [("A.lean", "a.lean")])
    self.assertEqual(collisions(["P/Q/A", "P/q/B"]), [("P/Q", "P/q")])
    self.assertEqual(collisions(["P/Q", "P/q/B"]), [("P/Q", "P/q")])

  def test_canonical_equivalence_without_compatibility_folding(self):
    self.assertEqual(collisions(["É", "E\u0301"]), [("E\u0301", "É")])
    self.assertEqual(collisions(["①.lean", "1.lean"]), [])

  def test_distinct_names_and_shared_directories(self):
    self.assertEqual(collisions(["A/b", "A/c", "A/b", "AA/b", "bb/B"]), [])

  def test_complete_index_without_checkout(self):
    script = Path(__file__).with_name("check_portable_paths.py").resolve()
    # The test repository must remain isolated when a contributor runs the
    # suite with a custom index or inside a Git hook.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    with tempfile.TemporaryDirectory() as cwd:
      def git(*args, data=b""):
        return subprocess.check_output(["git", *args], cwd=cwd, input=data, env=env)

      git("init", "-q")
      git("config", "core.ignoreCase", "false")
      oid = git("hash-object", "-w", "--stdin").strip()
      # Construct the index directly, so this also runs on a case-insensitive host.
      def stage(path):
        git("update-index", "-z", "--index-info", data=b"100644 " + oid + b"\t" + path + b"\0")

      subdir = Path(cwd) / "untracked-directory"
      subdir.mkdir()

      def run():
        return subprocess.run([sys.executable, script], cwd=subdir, capture_output=True, env=env)

      stage(b"one odd\n\tname/A")
      self.assertEqual(run().returncode, 0)
      stage(b"ONE ODD\n\tNAME/B")
      result = run()
      self.assertEqual(result.returncode, 1)
      self.assertIn(b"'one odd\\n\\tname'", result.stderr)
