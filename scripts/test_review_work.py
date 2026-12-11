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

"""Unit tests for `scripts/review_work.py`."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import review_work  # noqa: E402


def _make_pkg(tmp: Path, files: dict[str, str]) -> Path:
  pkg = tmp / "pkg"
  for rel, content in files.items():
    p = pkg / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")
  return pkg


class ReviewWorkTest(unittest.TestCase):

  def test_clean_package_passes(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "README.md": (
              "# Demo\n\n"
              "| Ref | Description | Lean Declaration(s) | Module |\n"
              "| :--- | :--- | :--- | :--- |\n"
              "| Lemma 2.2.1 | Main fact | `main_thm`, `foo_*` | `Main.lean` |\n"
          ),
          ".source/paper.tex": (
              "\\newtheorem{lemma}{Lemma}[subsection]\n"
              "\\newcommand{\\qBinomial}[2]{\\binom{#1}{#2}_q}\n"
          ),
          "Papers/demo/Main.lean": (
              "module\n"
              "/-!\n"
              "# Demo (Lemma 2.2.1)\n"
              "Proves `main_thm` with $\\begin{bmatrix} n \\\\ k \\end{bmatrix}_q$.\n"
              "-/\n"
              "namespace Papers.demo\n"
              "theorem foo_bar (x : Fin 3) : x.val < 3 := by\n"
              "  -- Unfold Fin.val bound\n"
              "  change x.val < 3\n"
              "  have _ : Float := 2.1\n"
              "  simp only [Fin.isLt]\n"
              "theorem main_thm : True := by\n"
              "  · simp\n"
              "  trivial\n"
              "end Papers.demo\n"
          ),
      })
      findings, count = review_work.review_work(pkg)
      self.assertEqual(count, 1)
      self.assertEqual(findings, [])

  def test_non_terminal_simp_detected_and_bullet_terminal_allowed(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": (
              "namespace Papers.demo\n"
              "theorem bad1 (a b : Nat) : a + b = b + a := by\n"
              "  simp; ring\n"
              "theorem bad2 (a : Nat) : a = a := by\n"
              "  simp\n"
              "  rfl\n"
              "theorem bad3 (a : Nat) : a = a := by\n"
              "  · simp [Nat.add_zero]\n"
              "    rfl\n"
              "theorem ok_bullet (h : True ∧ True) : True ∧ True := by\n"
              "  constructor\n"
              "  · simp [h]\n"
              "  have _ : True := trivial\n"
              "  exact trivial\n"
              "theorem ok_only (a : Nat) : a = a := by\n"
              "  simp only [Nat.add_zero]; rfl\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg)
      lines = [f.line for f in findings if f.rule == "NON_TERMINAL_SIMP"]
      self.assertEqual(lines, [3, 5, 8])

  def test_positional_projection_detected_and_literals_ignored(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": (
              "-- Comment mentioning x.1 and y.2\n"
              "namespace Papers.demo\n"
              "theorem bad (p : Nat × Nat) (h : True ∧ True) : Nat := by\n"
              "  have _ := p.1\n"
              "  have _ := h.2\n"
              "  have _ : Float := 2.1\n"
              "  have _ : String := \"a.1 b.2\"\n"
              "  exact p.fst\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg)
      lines = [f.line for f in findings if f.rule == "POSITIONAL_PROJECTION"]
      self.assertEqual(lines, [4, 5])

  def test_undocumented_change_show(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": (
              "namespace Papers.demo\n"
              "theorem t : True := by\n"
              "  change True\n"
              "  -- Documented change\n"
              "  change True\n"
              "  · change True\n"
              "  · -- Documented bullet change\n"
              "    change True\n"
              "  have _ := show True from trivial\n"
              "  show True\n"
              "  trivial\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg)
      lines = [f.line for f in findings if f.rule == "UNDOCUMENTED_CHANGE_SHOW"]
      self.assertEqual(lines, [3, 6, 10])

  def test_monolithic_decl_warn_and_error(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      body_warn = "\n".join(["  trivial"] * 6)
      body_err = "\n".join(["  trivial"] * 12)
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": (
              "namespace Papers.demo\n"
              f"theorem medium : True := by\n{body_warn}\n"
              f"theorem huge : True := by\n{body_err}\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg, warn_decl_lines=5, max_decl_lines=10)
      got = [(f.severity, f.rule, f.line) for f in findings]
      self.assertEqual(got, [("WARN", "MONOLITHIC_DECL", 2), ("ERROR", "MONOLITHIC_DECL", 9)])

  def test_duplicate_private_helpers_and_core_wrappers(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": (
              "namespace Papers.demo\n"
              "private theorem dite_pos : True := trivial\n"
              "private theorem helper_x : True := trivial\n"
              "namespace SubA\n"
              "private theorem liftPath_comp : True := trivial\n"
              "end SubA\n"
              "end Papers.demo\n"
          ),
          "Papers/demo/B.lean": (
              "namespace Papers.demo\n"
              "private theorem helper_x' : True := trivial\n"
              "private theorem eqToIso_hom_comp : True := trivial\n"
              "namespace SubB\n"
              "private theorem liftPath_comp : True := trivial\n"
              "end SubB\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg)
      rules = [(f.path, f.rule) for f in findings]
      self.assertIn(("Papers/demo/A.lean", "CORE_WRAPPER_DUPLICATE"), rules)
      self.assertIn(("Papers/demo/B.lean", "CORE_WRAPPER_DUPLICATE"), rules)
      self.assertIn(("Papers/demo/A.lean", "DUPLICATE_PRIVATE_HELPER"), rules)
      self.assertIn(("Papers/demo/B.lean", "DUPLICATE_PRIVATE_HELPER"), rules)
      # Distinct namespaces (`SubA.liftPath_comp` vs `SubB.liftPath_comp`) must not collide.
      dup_msgs = [f.message for f in findings if f.rule == "DUPLICATE_PRIVATE_HELPER"]
      self.assertTrue(all("liftPath_comp" not in m for m in dup_msgs))

  def test_readme_unknown_decl_and_tex_hygiene(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "README.md": (
              "# Demo\n\n"
              "| Ref | Description | Lean Declaration(s) | Module |\n"
              "| :--- | :--- | :--- | :--- |\n"
              "| Lemma 2.2.1 | Test | `real_thm`, `ghost_decl` | `Main.lean` |\n"
          ),
          ".source/webs.tex": (
              "\\newtheorem{lemma}{Lemma}[subsection]\n"
              "\\newcommand{\\qBinomial}[2]{\\binom{#1}{#2}_q}\n"
          ),
          "Papers/demo/Main.lean": (
              "module\n"
              "/-!\n"
              "Proves Lemma 2.1 with $\\qBinomial{n}{k}$ and `missing_main_decl`.\n"
              "-/\n"
              "namespace Papers.demo\n"
              "theorem real_thm : True := trivial\n"
              "end Papers.demo\n"
          ),
      })
      findings, _ = review_work.review_work(pkg)
      rules = {(f.path, f.rule, f.severity) for f in findings}
      self.assertIn(("README.md", "README_UNKNOWN_DECL", "ERROR"), rules)
      self.assertIn(("Papers/demo/Main.lean", "README_UNKNOWN_DECL", "ERROR"), rules)
      self.assertIn(("Papers/demo/Main.lean", "DOC_CUSTOM_TEX_MACRO", "ERROR"), rules)
      self.assertIn(("Papers/demo/Main.lean", "DOC_COUNTER_DRIFT", "WARN"), rules)

  def test_cli_json_and_bad_path_usage_error(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      pkg = _make_pkg(Path(td), {
          "Papers/demo/A.lean": "theorem ok : True := trivial\n",
      })
      res = subprocess.run(
          [sys.executable, str(SCRIPTS_DIR / "review_work.py"), "--json", str(pkg)],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res.returncode, 0, res.stderr)
      payload = json.loads(res.stdout)
      self.assertTrue(payload["ok"])
      self.assertEqual(payload["files_checked"], 1)

      bad = subprocess.run(
          [sys.executable, str(SCRIPTS_DIR / "review_work.py"), str(Path(td) / "nope")],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(bad.returncode, 2)
      self.assertNotIn("Traceback", bad.stderr)


if __name__ == "__main__":
  unittest.main()
