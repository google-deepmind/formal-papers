#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Unit tests for ``scripts/prune_guard.py``."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import prune_guard  # noqa: E402

KEEP_BEFORE = """module

public section

namespace PaperLib.Keep

theorem stays : True := trivial

theorem goes_away : True := trivial

private theorem hidden : True := trivial

end PaperLib.Keep
"""

KEEP_AFTER = """module

public section

namespace PaperLib.Keep

theorem stays : True := trivial

end PaperLib.Keep
"""

GONE = """module

public section

namespace PaperLib.Gone

/-- A cited result. -/
megatheorem big_result : True

end PaperLib.Gone
"""

MOVED = """module

public section

namespace PaperLib.Gone

/-- A cited result, now somewhere else. -/
megatheorem moved_result : True

end PaperLib.Gone
"""

LAKEFILE = """name = "w"

[[require]]
name = "PaperLib"
git = "https://github.com/google-deepmind/formal-papers.git"
rev = "v4.36.0"
"""


def _git(repo: Path, *args: str) -> None:
  subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)


def _manifest(axioms: list[str]) -> str:
  body = "".join(f'    - "{a}"\n' for a in axioms)
  return f"status:\n  axioms:\n{body}  sorry_count: 0\n"


class PruneGuardTest(unittest.TestCase):

  def setUp(self) -> None:
    self._tmp = tempfile.TemporaryDirectory()
    root = Path(self._tmp.name)
    self.repo = root / "fp"
    lib = self.repo / "PaperLib"
    lib.mkdir(parents=True)
    _git(self.repo, "init", "-q")
    _git(self.repo, "config", "user.email", "t@example.com")
    _git(self.repo, "config", "user.name", "t")
    (lib / "Keep.lean").write_text(KEEP_BEFORE)
    (lib / "Gone.lean").write_text(GONE)
    (lib / "Moved.lean").write_text(MOVED)
    _git(self.repo, "add", "-A")
    _git(self.repo, "commit", "-qm", "before")
    _git(self.repo, "tag", "before")
    # The change: drop one public theorem, delete one module, rename another (its megatheorem
    # moves with it, so works citing it by name are fine but importers of the old path break).
    (lib / "Keep.lean").write_text(KEEP_AFTER)
    (lib / "Gone.lean").unlink()
    (lib / "Moved.lean").rename(lib / "Renamed.lean")
    _git(self.repo, "add", "-A")
    _git(self.repo, "commit", "-qm", "after")

    self.works = root / "formal-papers-2099"
    self._work("broken_import", ["PaperLib.Gone.big_result"], "public import PaperLib.Gone\n")
    self._work("uses_name", [], "import PaperLib.Keep\n\nexample : True := PaperLib.Keep.goes_away\n")
    self._work("fine", ["PaperLib.Gone.moved_result"], "import PaperLib.Keep\n-- import PaperLib.Gone\n"
               "\n/-- not `goes_away` -/\nexample : True := PaperLib.Keep.stays\n")
    self._work("renamed_import", [], "import PaperLib.Moved\n")

  def tearDown(self) -> None:
    self._tmp.cleanup()

  def _work(self, name: str, axioms: list[str], lean: str) -> None:
    w = self.works / "arxiv" / name
    (w / "Papers").mkdir(parents=True)
    (w / "formalization.yaml").write_text(_manifest(["propext", *axioms]))
    (w / "lakefile.toml").write_text(LAKEFILE)
    (w / "Papers" / "Main.lean").write_text(lean)

  def _run(self, *extra: str) -> tuple[int, dict]:
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
      rc = prune_guard.main(["--repo-root", str(self.repo), "--base", "before", "--papers", str(self.works),
                             "--format", "json", *extra])
    return rc, json.loads(out.getvalue())

  def test_change_between(self) -> None:
    change = prune_guard.change_between(self.repo, "before")
    self.assertEqual(change.removed_modules, {"PaperLib.Gone", "PaperLib.Moved"})
    self.assertEqual(change.removed_decls, {"PaperLib.Keep.goes_away": "PaperLib.Keep"})

  def test_dropping_one_copy_of_a_duplicate_removes_nothing(self) -> None:
    lib = self.repo / "PaperLib"
    (lib / "Other.lean").write_text(KEEP_AFTER.replace("stays", "copied"))
    (lib / "Keep.lean").write_text(KEEP_AFTER.replace("theorem stays", "theorem copied : True := trivial\n\ntheorem stays"))
    _git(self.repo, "add", "-A")
    _git(self.repo, "commit", "-qm", "duplicate")
    (lib / "Keep.lean").write_text(KEEP_AFTER)
    _git(self.repo, "add", "-A")
    _git(self.repo, "commit", "-qm", "dedup")
    change = prune_guard.change_between(self.repo, "HEAD^1")
    self.assertEqual(change.removed_modules, set())
    self.assertEqual(change.removed_decls, {})

  def test_nested_work_is_checked_on_its_own(self) -> None:
    inner = self.works / "arxiv" / "fine" / "appendix"
    (inner / "Papers").mkdir(parents=True)
    (inner / "formalization.yaml").write_text(_manifest(["PaperLib.Gone.big_result"]))
    (inner / "lakefile.toml").write_text(LAKEFILE)
    (inner / "Papers" / "A.lean").write_text("import PaperLib.Gone\n")
    change = prune_guard.change_between(self.repo, "before")
    scans = {s.work: s for s in prune_guard.scan_tree(self.works, change, manifests_only=False)}
    self.assertIn("arxiv/fine/appendix", scans)
    self.assertEqual(scans["arxiv/fine"].imports, [])
    self.assertEqual(scans["arxiv/fine/appendix"].imports, [("PaperLib.Gone", "Papers/A.lean:1")])

  def test_reports_each_reason(self) -> None:
    rc, report = self._run()
    self.assertEqual(rc, 0)
    breaks = {w["work"]: w for w in report["breaks"]}
    self.assertEqual(sorted(breaks), ["2099/arxiv/broken_import", "2099/arxiv/renamed_import"])
    bi = breaks["2099/arxiv/broken_import"]
    self.assertEqual(bi["pin"], "v4.36.0")
    self.assertEqual(bi["import"], [{"what": "PaperLib.Gone", "where": "Papers/Main.lean:1"}])
    self.assertEqual([a["what"] for a in bi["axiom"]], ["PaperLib.Gone.big_result"])
    self.assertEqual(report["gone_axioms"], ["PaperLib.Gone.big_result"])
    names = {w["work"]: w["name"] for w in report["name_mentions"]}
    self.assertEqual(names, {"2099/arxiv/uses_name": [
        {"what": "PaperLib.Keep.goes_away", "where": "Papers/Main.lean:3"}]})

  def test_commented_import_and_moved_megatheorem_are_fine(self) -> None:
    _, report = self._run()
    flagged = {w["work"] for w in report["breaks"] + report["name_mentions"]}
    self.assertNotIn("2099/arxiv/fine", flagged)

  def test_manifests_only_and_fail_on_break(self) -> None:
    rc, report = self._run("--manifests-only", "--fail-on-break")
    self.assertEqual(rc, 1)
    self.assertEqual([w["work"] for w in report["breaks"]], ["2099/arxiv/broken_import"])
    self.assertEqual(report["name_mentions"], [])

  def test_markdown_summary(self) -> None:
    report = prune_guard.run(self.repo, "before", papers=[self.works / "arxiv" / "fine"])
    md = prune_guard.format_markdown(report)
    self.assertIn("removes 2 `PaperLib` module(s) and 1 public declaration(s)", md)
    self.assertIn("Checked 1 works", md)
    self.assertIn("No released work imports or lists anything", md)

  def test_name_needle(self) -> None:
    self.assertEqual(prune_guard.name_needle("SimpleGraph.IsTrueTwin.symm"), "IsTrueTwin.symm")
    self.assertEqual(prune_guard.name_needle("TauCeti.Divisor.riemannRochSpace_mul_le"), "riemannRochSpace_mul_le")
    self.assertEqual(prune_guard.name_needle("ConvexBody.banachMazurDist"), "banachMazurDist")
    pat = prune_guard._needle_re(["IsTrueTwin.symm"])  # noqa: SLF001
    self.assertIsNone(pat.search("exact h.symm"))
    self.assertIsNotNone(pat.search("exact SimpleGraph.IsTrueTwin.symm h"))

  def test_nothing_removed_reads_nothing(self) -> None:
    report = prune_guard.run(self.repo, "HEAD", papers=[self.works])
    self.assertEqual(report["works_checked"], 0)
    self.assertIn("removes no `PaperLib` module", prune_guard.format_markdown(report))


if __name__ == "__main__":
  unittest.main()
