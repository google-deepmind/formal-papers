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

"""Unit tests for `scripts/pre_commit.py` and `.githooks/pre-commit`."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import check_source_options  # noqa: E402
import new_work  # noqa: E402
import pre_commit  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
  return subprocess.run(
      ["git", "-C", str(repo), *args],
      check=True,
      capture_output=True,
      text=True,
  )


PUBLIC_EXPORT_SCRIPTS = (
    "pre_commit.py", "reverse_cone_ci.py", "fix_lean_lint.py", "check_source_options.py",
    "formalization_yaml.py",
    "check_annotations.py", "search_paper_lib.py", "open_claims.py", "read_lean.py", "lean_source.py",
    "canonical_l2_taxonomy.json", "collision_allowlist.json", "KernelCheck.lean",
)
INTERNAL_FIXTURE_SCRIPTS: tuple[str, ...] = ()
INTERNAL_ONLY_FILES: tuple[str, ...] = ()


def _init_fixture_repo(tmp: Path, *, public_export: bool = False) -> Path:
  repo = tmp / "repo"
  (repo / "scripts").mkdir(parents=True)
  (repo / ".githooks").mkdir(parents=True)
  shutil.copy2(REPO_ROOT / ".githooks/pre-commit", repo / ".githooks/pre-commit")
  (repo / ".githooks/pre-commit").chmod(0o755)
  names = PUBLIC_EXPORT_SCRIPTS if public_export else (*PUBLIC_EXPORT_SCRIPTS, *INTERNAL_FIXTURE_SCRIPTS)
  for name in names:
    if (src := SCRIPTS_DIR / name).is_file():
      shutil.copy2(src, repo / "scripts" / name)
  for subdir in ("schema", "third_party"):
    if (SCRIPTS_DIR / subdir).is_dir():
      shutil.copytree(SCRIPTS_DIR / subdir, repo / "scripts" / subdir)
  shutil.copy2(REPO_ROOT / "formalization.yaml", repo / "formalization.yaml")
  (repo / "PaperLib.lean").write_text("module\n", encoding="utf-8")
  (repo / "README.md").write_text("# fixture\n", encoding="utf-8")

  _git(repo, "init", "-b", "main")
  _git(repo, "config", "user.email", "test@example.com")
  _git(repo, "config", "user.name", "Test User")
  _git(repo, "add", ".")
  _git(repo, "commit", "-m", "initial")
  return repo


def _write_paperlib_module(
    repo: Path,
    rel_stem: str,
    *,
    decl_name: str,
    imports: str = "public import Mathlib.Init",
    body: str | None = None,
) -> tuple[str, str, str]:
  """Writes a 1-to-1 `(PaperLib/*.lean, source/PaperLib/*.tex, annotations/*.jsonl)` triple."""
  lean_rel = f"{rel_stem}.lean"
  tex_rel = f"source/{rel_stem}.tex"
  ann_rel = f"annotations/{rel_stem}.jsonl"
  for rel in (lean_rel, tex_rel, ann_rel):
    (repo / rel).parent.mkdir(parents=True, exist_ok=True)
  thm_body = body or (
      f"/-- Adding zero on the right preserves a natural number. -/\n"
      f"public theorem {decl_name} (n : Nat) : n + 0 = n :=\n"
      f"  Nat.add_zero n\n"
  )
  (repo / lean_rel).write_text(
      f"module\n\n{imports}\n\n"
      "/-!\n# Monoid Unit Helpers\n\n"
      f"Provides `{decl_name}` in `PaperLib`.\n-/\n\n"
      "public section\n\nnamespace PaperLib\n\n"
      f"{thm_body}\n"
      "end PaperLib\n",
      encoding="utf-8",
  )
  label = f"thm:monoid-{decl_name.replace('_', '-')}"
  (repo / tex_rel).write_text(
      "\\subsection{Monoid Unit Helpers}\n\n"
      f"\\begin{{theorem}}\\label{{{label}}}\n"
      f"\\lean{{PaperLib.{decl_name}}}\n"
      "For every natural number $n$, we have $n + 0 = n$.\n"
      "\\end{theorem}\n"
      "\\begin{proof}\n"
      f"\\leanok{{}} \\lean{{PaperLib.{decl_name}}}\n"
      "Immediate from the recursive definition of natural-number addition.\n"
      "\\end{proof}\n",
      encoding="utf-8",
  )
  mod_name = rel_stem.replace("/", ".")
  record = {
      "subject": [{
          "type": "generic",
          "uri": "urn:isbn:3540642439",
          "role": "exposition",
          "citation": {
              "id": "bourbaki_1998_algebra_i",
              "type": "book",
              "title": "Algebra I. Chapters 1-3",
              "author": [{"family": "Bourbaki", "given": "Nicolas"}],
              "issued": {"date-parts": [[1998]]},
              "ISBN": "3-540-64243-9",
          },
          "identifiers": {"zbmath": "0904.00001"},
      }],
      "object": [{
          "type": "lean",
          "uri": "..",
          "location": {
              "module": mod_name,
              "declaration": f"PaperLib.{decl_name}",
          },
      }],
      "relation": "relatedMatch",
  }
  (repo / ann_rel).write_text(json.dumps(record) + "\n", encoding="utf-8")
  return lean_rel, tex_rel, ann_rel


class PreCommitTests(unittest.TestCase):

  def test_install_hook(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--install-hook"]), 0
      )
      hooks_path = (
          _git(repo, "config", "--local", "--get", "core.hooksPath")
          .stdout.strip()
      )
      self.assertEqual(hooks_path, ".githooks")
      self.assertTrue(os.access(repo / ".githooks/pre-commit", os.X_OK))

      # End-to-end `git commit` invokes `.githooks/pre-commit` and rejects forbidden files.
      (repo / "CATALOG.md").write_text("# bad\n", encoding="utf-8")
      _git(repo, "add", "CATALOG.md")
      bad_commit = subprocess.run(
          ["git", "-C", str(repo), "commit", "-m", "add catalog"],
          capture_output=True,
          text=True,
          check=False,
      )
      self.assertNotEqual(bad_commit.returncode, 0)
      self.assertIn("CATALOG.md", bad_commit.stderr)

      # Replacing with a clean doc edit lets `git commit` succeed through the hook.
      _git(repo, "rm", "-f", "CATALOG.md")
      (repo / "README.md").write_text("# updated\n", encoding="utf-8")
      _git(repo, "add", "README.md")
      ok_commit = subprocess.run(
          ["git", "-C", str(repo), "commit", "-m", "update readme"],
          capture_output=True,
          text=True,
          check=False,
      )
      self.assertEqual(ok_commit.returncode, 0, ok_commit.stderr)

  def test_clean_repo_is_noop(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      self.assertEqual(pre_commit.main(["--repo-root", str(repo)]), 0)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged"]), 0
      )

  def test_forbidden_paths_rejected(self) -> None:
    errs = pre_commit.check_forbidden_paths([
        "PaperLib/CATALOG.md",
        "ERRATA.md",
        "source/PaperLib/Algebra/main.tex",
        "PaperLib/Algebra/GroupTheory/Foo.tex",
        ".beam/daemon.sock",
        ".gemini/jetski/brain/s/task-1.log",
        "arxiv/2601.00001/.gemini/jetski/brain/s/task-1.log",
    ])
    self.assertEqual(len(errs), 7)

  def test_case_insensitive_path_collisions_rejected(self) -> None:
    # Exact file, directory-segment, file/dir, Lean stem/dir, and NFC/NFD collisions.
    errs = pre_commit.check_forbidden_paths([
        "PaperLib/Analysis/ODE/RiccatiBlowUp.lean",
        "PaperLib/Analysis/ODE/RiccatiBlowup.lean",
        "PaperLib/Algebra/Hyperstructure/NAry/Tuple.lean",
        "PaperLib/Algebra/Hyperstructure/Nary/Basic.lean",
        "PaperLib/Combinatorics/SimpleGraph/DPColoring.lean",
        "PaperLib/Combinatorics/SimpleGraph/DpColoring/Basic.lean",
        # Exact-case Lean module + submodule directory is valid.
        "PaperLib/Analysis/ODE/Flow.lean",
        "PaperLib/Analysis/ODE/Flow/Basic.lean",
        "docs/guide",
        "docs/Guide/intro.md",
        "Papers/cafe\u0301/Main.lean",
        "Papers/caf\u00e9/Main.lean",
    ])
    self.assertEqual(len(errs), 10, errs)
    self.assertFalse(any("Analysis/ODE/Flow" in e for e in errs), errs)

    # Incremental check flags only the touched path against existing repo paths.
    inc = pre_commit.check_forbidden_paths(
        ["PaperLib/Optimization/OnlineConvex/Ftrl.lean"],
        repo_paths=[
            "PaperLib/Optimization/OnlineConvex/FTRL.lean",
            "PaperLib/Optimization/OnlineConvex/Ftrl.lean",
        ],
    )
    self.assertEqual(len(inc), 1, inc)
    self.assertIn("FTRL.lean", inc[0])

  def test_staged_case_collision_and_case_rename_handling(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      (repo / "README.md").write_text("# Root\n", encoding="utf-8")
      _git(repo, "add", "README.md")
      _git(repo, "commit", "-m", "add README")

      # Adding a case-colliding sibling file is rejected in --staged --fast.
      (repo / "readme.md").write_text("# Duplicate\n", encoding="utf-8")
      _git(repo, "add", "readme.md")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

      # Replacing README.md with a clean rename (removing the old path) passes.
      _git(repo, "rm", "-f", "README.md")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )

  def test_catches_set_option_sorry_bad_yaml_and_layer_violation(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      bad_path = repo / "PaperLib" / "Algebra" / "GroupTheory" / "Bad.lean"
      bad_path.parent.mkdir(parents=True)
      bad_path.write_text(
          "module\n\npublic import Papers.External\n\n"
          "set_option maxHeartbeats 999999\n\npublic section\n\n"
          "namespace PaperLib\n\n"
          "public theorem bad (n : Nat) : n = n := by sorry\n\n"
          "end PaperLib\n",
          encoding="utf-8",
      )
      _git(repo, "add", "PaperLib")
      rc = pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"])
      self.assertEqual(rc, 1)

      # Disallowed `status.axioms` in root `formalization.yaml` is also rejected.
      _git(repo, "rm", "-rf", "PaperLib")
      (repo / "formalization.yaml").write_text(
          (repo / "formalization.yaml").read_text(encoding="utf-8")
          + "\n",
          encoding="utf-8",
      )
      _git(repo, "add", "formalization.yaml")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )
      (repo / "formalization.yaml").write_text(
          (repo / "formalization.yaml")
          .read_text(encoding="utf-8")
          .replace("  sorry_count: 0\n", "  sorry_count: 0\n  axioms:\n    - \"propext\"\n"),
          encoding="utf-8",
      )
      _git(repo, "add", "formalization.yaml")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

  def test_valid_staged_paperlib_module_passes_fast_mode_and_module_target(
      self,
  ) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/MonoidRightZero",
          decl_name="add_zero_right_eq",
      )
      _git(repo, "add", "PaperLib", "source", "annotations")

      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )
      self.assertEqual(
          pre_commit.main([
              "--repo-root",
              str(repo),
              "--fast",
              "PaperLib.Algebra.GroupWithZero.MonoidRightZero",
          ]),
          0,
      )

  def test_open_pr_overlap_note_is_advisory(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      lean_rel, _, _ = _write_paperlib_module(
          repo, "PaperLib/Algebra/GroupWithZero/MonoidRightZero", decl_name="add_zero_right_eq",
      )
      _git(repo, "add", "PaperLib", "source", "annotations")
      snap = {
          "schema": 1, "repo": "o/r", "fetched_at": "2026-12-09T03:00:00Z",
          "items": [{
              "kind": "pr", "number": 43, "title": "Tidy monoid helpers", "author": "bob",
              "url": "https://github.com/o/r/pull/43", "draft": False, "files": [lean_rel],
          }],
      }
      (repo / ".lake").mkdir()
      (repo / ".lake/open_claims.json").write_text(json.dumps(snap), encoding="utf-8")
      for env, expect_note in (({}, True), ({"FORMAL_PAPERS_GITHUB_USER": "bob"}, False)):
        err = io.StringIO()
        with unittest.mock.patch.dict(os.environ, env), contextlib.redirect_stderr(err):
          rc = pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"])
        self.assertEqual(rc, 0, err.getvalue())
        self.assertEqual(f"`{lean_rel}` is also changed by:" in err.getvalue(), expect_note, err.getvalue())
        if expect_note:
          self.assertIn("#43 [PR] Tidy monoid helpers (@bob)", err.getvalue())

  def test_auto_mode_checks_commits_ahead_of_origin_main(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      base_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()
      _git(repo, "update-ref", "refs/remotes/origin/main", base_sha)

      (repo / "PaperLib" / "CATALOG.md").parent.mkdir(parents=True, exist_ok=True)
      (repo / "PaperLib" / "CATALOG.md").write_text("# retired\n", encoding="utf-8")
      _git(repo, "add", "PaperLib/CATALOG.md")
      _git(repo, "commit", "-m", "bad commit")

      # Working tree is clean, but HEAD is 1 commit ahead of origin/main.
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--fast"]), 1
      )

  def test_script_edit_triggers_paired_unit_test(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      (repo / "scripts" / "demo_tool.py").write_text("VALUE = 1\n", encoding="utf-8")
      (repo / "scripts" / "test_demo_tool.py").write_text(
          "import demo_tool\nassert demo_tool.VALUE == 1\n",
          encoding="utf-8",
      )
      _git(repo, "add", "scripts/demo_tool.py", "scripts/test_demo_tool.py")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )

      (repo / "scripts" / "demo_tool.py").write_text(
          "VALUE = 100\n", encoding="utf-8"
      )
      _git(repo, "add", "scripts/demo_tool.py")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

  def test_full_mode_runs_lake_build_linter_module_system_and_axioms_on_cone(
      self,
  ) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_fixture_repo(tmp_path)
      base_lean, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitBase",
          decl_name="unit_base_add_zero",
      )
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitDerived",
          decl_name="unit_derived_add_zero",
          imports="public import PaperLib.Algebra.GroupWithZero.UnitBase",
          body=(
              "/-- Derived right-identity consequence. -/\n"
              "public theorem unit_derived_add_zero (n : Nat) : n + 0 = n :=\n"
              "  unit_base_add_zero n\n"
          ),
      )
      _git(repo, "add", "PaperLib", "source", "annotations")
      _git(repo, "commit", "-m", "add PaperLib modules")

      # Edit only `UnitBase.lean`; reverse cone must include `UnitDerived`.
      (repo / base_lean).write_text(
          (repo / base_lean).read_text(encoding="utf-8") + "\n",
          encoding="utf-8",
      )
      _git(repo, "add", base_lean)

      log_file = tmp_path / "lake_calls.log"
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'printf "%s\\n" "$*" >> "{log_file}"\n'
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)

      orig_path = os.environ.get("PATH", "")
      os.environ["PATH"] = f"{fake_bin}{os.pathsep}{orig_path}"
      try:
        rc = pre_commit.main(["--repo-root", str(repo), "--staged"])
      finally:
        os.environ["PATH"] = orig_path

      self.assertEqual(rc, 0)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(len(calls), 5, calls)
      base_mod = "PaperLib.Algebra.GroupWithZero.UnitBase"
      derived_mod = "PaperLib.Algebra.GroupWithZero.UnitDerived"
      self.assertEqual(calls[0], f"build --no-ansi -q {base_mod} {derived_mod}", calls[0])
      post = calls[1:]
      self.assertTrue(any(c.startswith("exe runLinter --no-build ") for c in post), post)
      self.assertTrue(any(c.startswith("exe module-system ") for c in post), post)
      axiom_call = next(c for c in post if c.startswith("exe axioms --module "))
      self.assertIn(f"--module {base_mod}", axiom_call)
      self.assertIn(f"--module {derived_mod}", axiom_call)
      kernel_call = next(c for c in post if c.startswith("env lean --run "))
      self.assertIn(f"KernelCheck.lean --module {base_mod}", kernel_call)
      self.assertNotIn("--forbid-new-axioms", kernel_call)

      # `--lock-existing` passes `--forbid-new-axioms --baseline <base_mod>` and `--module` for new.
      log_file.write_text("", encoding="utf-8")
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitAdded",
          decl_name="unit_added_add_zero",
      )
      _git(repo, "add", "PaperLib", "source", "annotations")
      os.environ["PATH"] = f"{fake_bin}{os.pathsep}{orig_path}"
      try:
        rc = pre_commit.main(["--repo-root", str(repo), "--staged", "--lock-existing"])
      finally:
        os.environ["PATH"] = orig_path
      self.assertEqual(rc, 0)
      lock_calls = [
          c for c in log_file.read_text(encoding="utf-8").splitlines() if "KernelCheck.lean" in c
      ]
      self.assertEqual(len(lock_calls), 2, lock_calls)
      self.assertTrue(all("--forbid-new-axioms" in c for c in lock_calls), lock_calls)
      self.assertTrue(any(f"--baseline {base_mod} " in c for c in lock_calls), lock_calls)
      self.assertTrue(
          any("--module PaperLib.Algebra.GroupWithZero.UnitAdded" in c for c in lock_calls),
          lock_calls,
      )

      # Deleting an existing Lean module fails closed under `--lock-existing`.
      _git(repo, "rm", "-f", base_lean)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--lock-existing", "--fast"]),
          1,
      )

  def test_public_export_mode_without_internal_scripts(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp), public_export=True)
      for excluded in INTERNAL_ONLY_FILES:
        self.assertFalse(
            (repo / "scripts" / excluded).exists(),
            f"excluded file unexpectedly present: {excluded}",
        )

      # Clean PaperLib module + companion TeX + annotation + script test pass cleanly.
      lean_rel, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/PublicExportUnit",
          decl_name="public_export_add_zero",
      )
      (repo / "scripts" / "pub_tool.py").write_text("X = 7\n", encoding="utf-8")
      (repo / "scripts" / "test_pub_tool.py").write_text(
          "import pub_tool\nassert pub_tool.X == 7\n", encoding="utf-8"
      )
      _git(
          repo,
          "add",
          "PaperLib",
          "source",
          "annotations",
          "scripts/pub_tool.py",
          "scripts/test_pub_tool.py",
      )
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )

      # `sorry` in PaperLib still fails in public-export mode without internal gates.
      (repo / lean_rel).write_text(
          "module\n\npublic section\n\nnamespace PaperLib\n\n"
          "/-- Incomplete theorem. -/\n"
          "public theorem public_export_add_zero (n : Nat) : n + 0 = n := by sorry\n\n"
          "end PaperLib\n",
          encoding="utf-8",
      )
      _git(repo, "add", lean_rel)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

  def test_standalone_paper_package_static_and_lake_cone(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      hub = _init_fixture_repo(tmp_path)
      # Prebuilt linter binary inside the hub checkout is reused via `.lake/packages/PaperLib`.
      hub_bin = hub / ".lake/build/bin"
      hub_bin.mkdir(parents=True)
      hub_linter = hub_bin / "runLinter"
      hub_linter.write_text("#!/usr/bin/env bash\n# --fast-no-workspace\nexit 0\n", encoding="utf-8")
      hub_linter.chmod(0o755)

      pkg = new_work.scaffold_work(
          out_repo=tmp_path / "formal-papers-2025",
          arxiv="2501.04851v1",
          title="Monoid Identity Structure",
          authors=["Ada Lovelace"],
          paperlib_rev="0" * 40,
          fetch_source=False,
      )
      self.assertFalse((pkg / "scripts").exists())
      (pkg / ".lake/packages").mkdir(parents=True)
      (pkg / ".lake/packages/PaperLib").symlink_to(hub)
      # Local `.source/` staged alongside the package is ignored cleanly.
      (pkg / ".source").mkdir()
      (pkg / ".source/main.tex").write_text("\\section{Intro}\n", encoding="utf-8")

      cc_header = (
          "/-\n"
          "Copyright (c) 2025 Ada Lovelace. Lean 4 formalization adapted from\n"
          "https://arxiv.org/abs/2501.04851v1 under CC BY 4.0\n"
          "(https://creativecommons.org/licenses/by/4.0/); provided without warranties;\n"
          "Modifications: formalized in Lean 4; no endorsement by the authors is implied.\n"
          "-/\n"
      )
      (pkg / "README.md").write_text(
          "# Formalization of `arXiv:2501.04851v1`\n\n"
          "## Source & Attribution\n\n"
          "- **Source:** <https://arxiv.org/abs/2501.04851v1>\n"
          "- **Copyright:** Copyright (c) 2025 Ada Lovelace.\n"
          "- **License:** Adapted under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>),"
          " provided without warranties. Modifications: formalized in Lean 4;"
          " no endorsement by the original authors is implied.\n\n"
          "## Main Results\n\n"
          "| Source Result | Lean Declaration |\n| :--- | :--- |\n"
          "| Theorem 1 | `Papers.arxiv_2501_04851.main_theorem` |\n",
          encoding="utf-8",
      )
      mod_dir = pkg / "Papers/arxiv_2501_04851"
      (mod_dir / "Defs.lean").write_text(
          cc_header
          + "module\n\npublic import PaperLib.Algebra.GroupWithZero.Base\n\n"
          "/-!\n# Definitions\n-/\n\npublic section\n\n"
          "namespace Papers.arxiv_2501_04851\n\n"
          "/-- Shifts a natural number by zero. -/\n"
          "public def shiftZero (n : Nat) : Nat := n + 0\n\n"
          "end Papers.arxiv_2501_04851\n",
          encoding="utf-8",
      )
      (mod_dir / "Main.lean").write_text(
          cc_header
          + "module\n\npublic import Papers.arxiv_2501_04851.Defs\n\n"
          "/-!\n# Main Theorem\n-/\n\npublic section\n\n"
          "namespace Papers.arxiv_2501_04851\n\n"
          "/-- `shiftZero` fixes every natural number. -/\n"
          "public theorem main_theorem (n : Nat) : shiftZero n = n :=\n"
          "  Nat.add_zero n\n\n"
          "end Papers.arxiv_2501_04851\n",
          encoding="utf-8",
      )

      # Mirror isolated worker/gate baseline: empty HEAD commit with new package files.
      _git(pkg, "init", "-b", "main")
      _git(pkg, "config", "user.email", "test@example.com")
      _git(pkg, "config", "user.name", "Test User")
      _git(pkg, "commit", "--allow-empty", "-m", "base")

      log_file = tmp_path / "standalone_lake.log"
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'printf "%s\\n" "$*" >> "{log_file}"\n'
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)

      fake_env = {
          "PATH": f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}",
          "HOME": str(tmp_path),
      }
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg)]), 0)

      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(len(calls), 6, calls)
      defs_mod = "Papers.arxiv_2501_04851.Defs"
      main_mod = "Papers.arxiv_2501_04851.Main"
      self.assertEqual(calls[0], f"build --no-ansi -q {defs_mod} {main_mod}")
      post = calls[1:]
      self.assertIn(
          f"env {pkg / '.lake/packages/PaperLib/.lake/build/bin/runLinter'}"
          f" --no-build --fast-no-workspace {defs_mod} {main_mod}",
          post,
      )
      self.assertIn(f"exe PaperLib/module-system {defs_mod} {main_mod}", post)
      self.assertIn(f"exe PaperLib/axioms --module {defs_mod} --module {main_mod}", post)
      kernel_calls = [c for c in post if "KernelCheck.lean" in c]
      self.assertEqual(len(kernel_calls), 2, kernel_calls)
      self.assertTrue(
          any(c.endswith(f"KernelCheck.lean --module {defs_mod}") for c in kernel_calls),
          kernel_calls,
      )
      self.assertTrue(
          any(c.endswith(f"KernelCheck.lean --module {main_mod}") for c in kernel_calls),
          kernel_calls,
      )

      # Explicit `Papers.*` module target also works.
      self.assertEqual(
          pre_commit.main(["--repo-root", str(pkg), "--fast", main_mod]), 0
      )

      # Commit baseline, edit only `Defs.lean`, and verify reverse-cone + `--lock-existing`.
      _git(pkg, "add", ".")
      _git(pkg, "commit", "-m", "land standalone paper")
      log_file.write_text("", encoding="utf-8")
      defs_orig = (mod_dir / "Defs.lean").read_text(encoding="utf-8")
      (mod_dir / "Defs.lean").write_text(defs_orig + "\n", encoding="utf-8")
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(
            pre_commit.main(["--repo-root", str(pkg), "--lock-existing"]), 0
        )
      lock_calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(lock_calls[0], f"build --no-ansi -q {defs_mod} {main_mod}")
      lock_kernel = next(c for c in lock_calls[1:] if "KernelCheck.lean" in c)
      self.assertIn("--forbid-new-axioms", lock_kernel)
      self.assertIn(f"--baseline {defs_mod} ", lock_kernel)

      # Reject `sorry`, forbidden `source/`/`PaperLib/`/`PROGRESS.md`, deletion under lock,
      # and missing `formalization.yaml`.
      (pkg / "scripts").symlink_to(hub / "scripts")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(pkg), "--fast"]), 0
      )
      # `--audit-package --fast` must still run standalone gates (catching unstamped
      # `status.axioms` rather than misclassifying the package as the hub).
      self.assertEqual(
          pre_commit.main(["--repo-root", str(pkg), "--audit-package", "--fast"]), 1
      )
      main_orig = (mod_dir / "Main.lean").read_text(encoding="utf-8")
      (mod_dir / "Main.lean").write_text(
          main_orig.replace("Nat.add_zero n", "by sorry"), encoding="utf-8"
      )
      self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--fast"]), 1)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(pkg), "--audit-package", "--fast"]), 1
      )
      (mod_dir / "Main.lean").write_text(main_orig, encoding="utf-8")
      (pkg / "scripts").unlink()

      (pkg / "PaperLib").mkdir()
      (pkg / "PaperLib/Leak.lean").write_text("module\n", encoding="utf-8")
      self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--fast"]), 1)
      shutil.rmtree(pkg / "PaperLib")
      self.assertEqual(
          len(
              pre_commit.check_forbidden_paths(
                  [
                      "source/main.tex",
                      ".source/main.tex",
                      "PaperLib/Leak.lean",
                      "scripts/hook.py",
                      "PROGRESS.md",
                  ],
                  standalone=True,
              )
          ),
          5,
      )

      (mod_dir / "Main.lean").unlink()
      self.assertEqual(
          pre_commit.main(["--repo-root", str(pkg), "--lock-existing", "--fast"]), 1
      )
      (mod_dir / "Main.lean").write_text(main_orig, encoding="utf-8")

      (pkg / "formalization.yaml").unlink()
      self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--fast"]), 1)

      # Reject intra-paper import cycles and multi-root `Papers/<id>/` trees.
      (mod_dir / "Defs.lean").write_text(
          defs_orig.replace(
              "public import PaperLib.Algebra.GroupWithZero.Base",
              "public import Papers.arxiv_2501_04851.Main",
          ),
          encoding="utf-8",
      )
      self.assertTrue(
          any("cycle" in e for e in pre_commit.reverse_cone_ci.verify_import_dag(pkg))
      )
      (mod_dir / "Defs.lean").write_text(defs_orig, encoding="utf-8")
      other_dir = pkg / "Papers/arxiv_2501_99999"
      other_dir.mkdir(parents=True)
      (other_dir / "Extra.lean").write_text("module\n", encoding="utf-8")
      self.assertTrue(
          any("multiple roots" in e for e in pre_commit.reverse_cone_ci.verify_import_dag(pkg))
      )
      shutil.rmtree(other_dir)
      (pkg / "Stray.lean").write_text("module\n", encoding="utf-8")
      self.assertTrue(
          any("Papers/<work_id>/" in e for e in pre_commit.reverse_cone_ci.verify_import_dag(pkg))
      )

  def test_standalone_package_inside_period_monorepo(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      hub = _init_fixture_repo(tmp_path)
      period = tmp_path / "formal-papers-2025"
      pkg = new_work.scaffold_work(
          out_repo=period,
          arxiv="2501.04852v1",
          title="Subdirectory Gate Check",
          authors=["Emmy Noether"],
          paperlib_rev="0" * 40,
          fetch_source=False,
      )
      (pkg / "formalization.yaml").write_text(
          (pkg / "formalization.yaml")
          .read_text(encoding="utf-8")
          .replace("CC-BY-4.0", "CC0-1.0")
          .replace("licenses/by/4.0/", "publicdomain/zero/1.0/"),
          encoding="utf-8",
      )
      (pkg / ".lake/packages").mkdir(parents=True)
      (pkg / ".lake/packages/PaperLib").symlink_to(hub)
      mod_dir = pkg / "Papers/arxiv_2501_04852"
      (mod_dir / "Main.lean").write_text(
          "module\n\n/-!\n# Main\n-/\n\npublic section\n\n"
          "namespace Papers.arxiv_2501_04852\n\n"
          "/-- Doubles zero to zero. -/\n"
          "public theorem main_theorem (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
          "end Papers.arxiv_2501_04852\n",
          encoding="utf-8",
      )
      sibling = period / "arxiv/2501.99999"
      sibling.mkdir(parents=True)
      (sibling / "ERRATA.md").write_text("sibling dirty file outside pkg\n", encoding="utf-8")

      _git(period, "init", "-b", "main")
      _git(period, "config", "user.email", "test@example.com")
      _git(period, "config", "user.name", "Test User")
      _git(period, "add", "arxiv/2501.04852")
      _git(period, "commit", "-m", "initial package")

      # Clean `pkg` ignores dirty sibling package; editing `Main.lean` resolves `HEAD:./...`.
      self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--fast"]), 0)
      (mod_dir / "Main.lean").write_text(
          (mod_dir / "Main.lean").read_text(encoding="utf-8") + "\n", encoding="utf-8"
      )
      log_file = tmp_path / "period_lake.log"
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          f'#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "{log_file}"\nexit 0\n',
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)
      fake_env = {
          "PATH": f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}",
          "HOME": str(tmp_path),
      }
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(
            pre_commit.main(["--repo-root", str(pkg), "--lock-existing"]), 0
        )
      calls = log_file.read_text(encoding="utf-8").splitlines()
      kernel_call = next(c for c in calls if "KernelCheck.lean" in c)
      self.assertIn("--forbid-new-axioms --baseline Papers.arxiv_2501_04852.Main ", kernel_call)

      # Public-export hub `scripts/pre_commit.py --repo-root <pkg>` rejects `sorry` without internal gates.
      pub_hub = _init_fixture_repo(tmp_path / "pub", public_export=True)
      res = subprocess.run(
          [sys.executable, str(pub_hub / "scripts/pre_commit.py"), "--repo-root", str(pkg), "--fast"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res.returncode, 0, res.stderr)
      (mod_dir / "Main.lean").write_text(
          (mod_dir / "Main.lean").read_text(encoding="utf-8").replace("Nat.zero_add n", "by sorry"),
          encoding="utf-8",
      )
      res_bad = subprocess.run(
          [sys.executable, str(pub_hub / "scripts/pre_commit.py"), "--repo-root", str(pkg), "--fast"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_bad.returncode, 1, res_bad.stdout)

  def test_private_import_cone_scoped_annotations_and_collision_bisect(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_fixture_repo(tmp_path)
      base_lean, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/PrivBase",
          decl_name="priv_base_zero",
      )
      # Large >8 KiB header comment + `private import` exercises prefix-read fallback and regex.
      big_comment = "/- " + ("header padding " * 600) + "-/\n"
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/PrivCaller",
          decl_name="priv_caller_zero",
          imports=f"{big_comment}private import PaperLib.Algebra.GroupWithZero.PrivBase",
          body=(
              "/-- Uses private import inside proof only. -/\n"
              "public theorem priv_caller_zero (n : Nat) : n + 0 = n :=\n"
              "  priv_base_zero n\n"
          ),
      )
      # Untouched malformed sibling annotation must not break file-scoped checks on another module.
      stale_annot = repo / "annotations/PaperLib/Algebra/GroupWithZero/Unrelated.jsonl"
      stale_annot.write_text("{not valid json\n", encoding="utf-8")
      _git(repo, "add", "PaperLib", "source", "annotations")
      _git(repo, "commit", "-m", "baseline with private import and unrelated bad annotation")

      _, _, clean_annot = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/CleanScoped",
          decl_name="clean_scoped_zero",
      )
      _git(repo, "add", "PaperLib/Algebra/GroupWithZero/CleanScoped.lean", "source", clean_annot)
      self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0)
      # Directly staging the broken annotation still fails closed.
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--fast", str(stale_annot)]), 1
      )
      _git(repo, "commit", "-m", "add CleanScoped")

      # Renaming a decl in `CleanScoped.lean` without updating `.tex`/`.jsonl` fails both 1:1 gates.
      clean_rel = "PaperLib/Algebra/GroupWithZero/CleanScoped.lean"
      clean_lean = repo / clean_rel
      orig_clean = clean_lean.read_text(encoding="utf-8")
      clean_lean.write_text(
          orig_clean.replace("clean_scoped_zero", "clean_scoped_renamed"), encoding="utf-8"
      )
      buf = io.StringIO()
      with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
        stale_rc = pre_commit.run_checks(
            repo,
            pre_commit.ChangeSet(
                present=(clean_rel,),
                added=frozenset(),
                deleted=frozenset(),
                diff_base="HEAD",
            ),
            fast=True,
        )
      self.assertEqual(stale_rc, 1)
      self.assertIn("[FAIL] Literature-links annotations check", buf.getvalue())
      clean_lean.unlink()
      del_buf = io.StringIO()
      with contextlib.redirect_stdout(del_buf), contextlib.redirect_stderr(del_buf):
        del_rc = pre_commit.run_checks(
            repo,
            pre_commit.ChangeSet(
                present=(),
                added=frozenset(),
                deleted=frozenset({clean_rel}),
                diff_base="HEAD",
            ),
            fast=True,
        )
      self.assertEqual(del_rc, 1)
      self.assertIn("ANNOTATIONS_ORPHAN_JSONL", del_buf.getvalue())
      clean_lean.write_text(orig_clean, encoding="utf-8")

      # Edit `PrivBase.lean`: cone includes `PrivCaller`, and a pre-existing collision
      # between two untouched transitive dependencies bisects cleanly to passing per-module
      # runs while surfacing the pre-existing collision count on stderr.
      (repo / base_lean).write_text(
          (repo / base_lean).read_text(encoding="utf-8") + "\n", encoding="utf-8"
      )
      _git(repo, "add", base_lean)
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      log_file = tmp_path / "bisect.log"
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'printf "%s\\n" "$*" >> "{log_file}"\n'
          'if [[ "$*" == *"PrivBase"*"PrivCaller"* ]] && '
          '[[ "$1 $2" == "exe axioms" || "$1 $2" == "exe runLinter" ]]; then\n'
          '  echo "import PaperLib.Legacy.DepB failed, '
          "environment already contains 'PaperLib.dup' from PaperLib.Legacy.DepA\" >&2\n"
          "  exit 1\n"
          "fi\n"
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)
      fake_env = {"PATH": f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}"}
      bisect_err = io.StringIO()
      with (
          unittest.mock.patch.dict(os.environ, fake_env),
          contextlib.redirect_stderr(bisect_err),
      ):
        self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged"]), 0)
      self.assertIn(
          "NOTE: bisected 1 pre-existing environment collision(s) (1 outside touched modules):",
          bisect_err.getvalue(),
      )
      self.assertIn("'PaperLib.dup' (PaperLib.Legacy.DepA vs PaperLib.Legacy.DepB)", bisect_err.getvalue())
      calls = log_file.read_text(encoding="utf-8").splitlines()
      base_mod = "PaperLib.Algebra.GroupWithZero.PrivBase"
      caller_mod = "PaperLib.Algebra.GroupWithZero.PrivCaller"
      self.assertEqual(calls[0], f"build --no-ansi -q {base_mod} {caller_mod}")
      self.assertIn(f"exe axioms --module {base_mod}", calls)
      self.assertIn(f"exe axioms --module {caller_mod}", calls)
      self.assertIn(f"exe runLinter --no-build {base_mod}", calls)
      self.assertIn(f"exe runLinter --no-build {caller_mod}", calls)

      # A single-module `environment already contains` error still fails closed.
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'if [[ "$1 $2" == "exe axioms" && "$*" == *"{caller_mod}"* ]]; then\n'
          '  echo "import PaperLib.Legacy.DepB failed, '
          "environment already contains 'PaperLib.real_dup' from PaperLib.Legacy.DepA\" >&2\n"
          "  exit 1\n"
          "fi\n"
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged"]), 1)

  def test_collision_ratchet_allowlist_and_new_collision_failure(self) -> None:
    # Repo baseline allowlist loads cleanly and editing it triggers `test_pre_commit.py`.
    repo_allowlist = pre_commit.load_collision_allowlist(
        SCRIPTS_DIR / pre_commit.COLLISION_ALLOWLIST_FILENAME
    )
    self.assertIsInstance(repo_allowlist, frozenset)
    self.assertIn(
        "scripts/test_pre_commit.py",
        pre_commit._collect_script_tests(
            REPO_ROOT, [f"scripts/{pre_commit.COLLISION_ALLOWLIST_FILENAME}"]
        ),
    )

    # Parser handles primes (`'`), guillemets (`«...»`), trailing punctuation, CRLF,
    # non-collision Lean `warning:` lines, self-collisions, and unattributed lines.
    parsed = pre_commit._parse_env_collisions(
        "warning: this parameter is redundant, environment already contains `Array.size_set` "
        "annotated with `@[grind =]`\r\n"
        "PaperLib/Foo.lean:12:4: warning: environment already contains `Foo.bar`\n"
        "axioms: import Papers.«2501.04851».Main failed, "
        "environment already contains 'PaperLib.foo'' from Papers.«2501.04851».Defs.\r\n"
        "import PaperLib.Self failed, environment already contains 'PaperLib.s' from PaperLib.Self\n"
        "environment already contains 'PaperLib.unattributed'\n"
    )
    self.assertEqual(len(parsed), 3, parsed)
    self.assertEqual(
        parsed[0].pair_key,
        ("PaperLib.foo'", ("Papers.«2501.04851».Defs", "Papers.«2501.04851».Main")),
    )
    self.assertIsNone(parsed[1].pair_key)  # self-collision fails closed
    self.assertIsNone(parsed[2].pair_key)
    self.assertEqual(parsed[2].decl, "PaperLib.unattributed")

    # Module-name normalization equates guillemet-quoted and unquoted Lean segments.
    self.assertEqual(
        pre_commit._module_name_key("PaperLib.Area.«L₁»"),
        pre_commit._module_name_key("PaperLib.Area.L₁"),
    )
    self.assertEqual(
        pre_commit._module_name_key("PaperLib.Area.«ΣAlgebra»"),
        pre_commit._module_name_key("PaperLib.Area.ΣAlgebra"),
    )

    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      allow_file = tmp_path / "collision_allowlist.json"

      # Absent file returns empty allowlist; directory or broken symlink fails closed.
      self.assertEqual(pre_commit.load_collision_allowlist(allow_file), frozenset())
      dir_path = tmp_path / "dir_allowlist"
      dir_path.mkdir()
      with self.assertRaises(ValueError):
        pre_commit.load_collision_allowlist(dir_path)
      broken_link = tmp_path / "broken_allowlist.json"
      broken_link.symlink_to(tmp_path / "nonexistent.json")
      with self.assertRaises(ValueError):
        pre_commit.load_collision_allowlist(broken_link)

      # Malformed allowlist JSON fails closed.
      for bad_json in (
          "{bad",
          "[]",
          '{"version": 2, "collisions": []}',
          '{"version": true, "collisions": []}',
          '{"version": 1.0, "collisions": []}',
          '{"version": 1, "collisions": [], "colisions": []}',
          '{"version": 1, "collisions": [{"decl": "X", "modules": ["A"]}]}',
          '{"version": 1, "collisions": [{"decl": "X", "modules": ["A", "A"]}]}',
          '{"version": 1, "collisions": [{"decl": "X", "modules": ["PaperLib.«L₁»", "PaperLib.L₁"]}]}',
          '{"version": 1, "collisions": [{"decl": "X", "modules": ["A", "B"], "reason": 123}]}',
          '{"version": 1, "collisions": [{"decl": "X", "modules": ["A", "B"], "extra": 1}]}',
      ):
        allow_file.write_text(bad_json, encoding="utf-8")
        with self.assertRaises(ValueError, msg=bad_json):
          pre_commit.load_collision_allowlist(allow_file)

      allow_file.write_text(
          json.dumps({
              "version": 1,
              "collisions": [{
                  "decl": "PaperLib.legacy_dup",
                  "modules": ["PaperLib.Area.OldB", "PaperLib.Area.OldA"],
                  "reason": "pre-existing baseline collision",
              }],
          }),
          encoding="utf-8",
      )
      allowlist = pre_commit.load_collision_allowlist(allow_file)
      self.assertIn(
          ("PaperLib.legacy_dup", ("PaperLib.Area.OldA", "PaperLib.Area.OldB")),
          allowlist,
      )

      def _run_sim(
          waves: list[list[str]],
          collisions_by_pair: dict[tuple[str, str], str],
          *,
          touched: set[str] | None,
          allow: frozenset[pre_commit.CollisionKey] = frozenset(),
      ) -> tuple[bool, str, str, list[list[str]]]:
        seen_waves: list[list[str]] = []

        def fake_captured(cmd, *, cwd, env=None, stdin_text=None):
          del cwd, env, stdin_text
          wave = list(cmd)
          seen_waves.append(wave)
          wset = set(wave)
          for (m1, m2), err_msg in collisions_by_pair.items():
            if m1 in wset and m2 in wset:
              return False, "", err_msg + "\n"
          return True, "\n".join(wave) + "\n", ""

        with unittest.mock.patch.object(pre_commit, "_run_captured", side_effect=fake_captured):
          ok, out, err = pre_commit._run_waves(
              lambda w: w,
              waves,
              cwd=tmp_path,
              env={},
              bisect_collisions=True,
              touched_modules=touched,
              collision_allowlist=allow,
          )
        return ok, out, err, seen_waves

      # (a) Clean module wave passes with 0 bisections and no collision notice.
      ok, out, err, seen = _run_sim(
          [["PaperLib.Area.CleanA", "PaperLib.Area.CleanB"]],
          {},
          touched={"PaperLib.Area.CleanA"},
          allow=allowlist,
      )
      self.assertTrue(ok, err)
      self.assertEqual(err, "")
      self.assertEqual(seen, [["PaperLib.Area.CleanA", "PaperLib.Area.CleanB"]])
      self.assertEqual(out.splitlines(), ["PaperLib.Area.CleanA", "PaperLib.Area.CleanB"])

      # (b1) Pre-existing allowlisted collision does NOT break an edit to OldA.
      ok, _, err, seen = _run_sim(
          [["PaperLib.Area.OldA", "PaperLib.Area.OldB"]],
          {
              ("PaperLib.Area.OldA", "PaperLib.Area.OldB"): (
                  "axioms: import PaperLib.Area.OldB failed, "
                  "environment already contains 'PaperLib.legacy_dup' from PaperLib.Area.OldA"
              )
          },
          touched={"PaperLib.Area.OldA"},
          allow=allowlist,
      )
      self.assertTrue(ok, err)
      self.assertIn("NOTE: bisected 1 pre-existing environment collision(s) (1 allowlisted):", err)
      self.assertIn("[allowlisted] 'PaperLib.legacy_dup' (PaperLib.Area.OldA vs PaperLib.Area.OldB)", err)
      self.assertIn(["PaperLib.Area.OldA"], seen)
      self.assertIn(["PaperLib.Area.OldB"], seen)

      # (b2) Pre-existing untouched-pair collision does NOT break an unrelated CL touching Base.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.Base", "PaperLib.Area.Imp1", "PaperLib.Area.Imp2"]],
          {
              ("PaperLib.Area.Imp1", "PaperLib.Area.Imp2"): (
                  "import PaperLib.Other.Dep2 failed, "
                  "environment already contains 'PaperLib.old_sym' from PaperLib.Other.Dep1"
              )
          },
          touched={"PaperLib.Area.Base"},
          allow=frozenset(),
      )
      self.assertTrue(ok, err)
      self.assertIn(
          "NOTE: bisected 1 pre-existing environment collision(s) (1 outside touched modules):",
          err,
      )
      self.assertIn("[outside touched modules] 'PaperLib.old_sym' (PaperLib.Other.Dep1 vs PaperLib.Other.Dep2)", err)

      # (c1) Newly introduced duplicate public symbol between touched modules HARD-FAILS.
      ok, _, err, seen = _run_sim(
          [["PaperLib.Area.NewA", "PaperLib.Area.NewB"]],
          {
              ("PaperLib.Area.NewA", "PaperLib.Area.NewB"): (
                  "axioms: import PaperLib.Area.NewB failed, "
                  "environment already contains 'PaperLib.new_dup' from PaperLib.Area.NewA"
              )
          },
          touched={"PaperLib.Area.NewA", "PaperLib.Area.NewB"},
          allow=allowlist,
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)
      self.assertIn("'PaperLib.new_dup' (PaperLib.Area.NewA vs PaperLib.Area.NewB)", err)
      self.assertEqual(len(seen), 1, "new collision must not be bisected away")

      # (c2) Allowlist narrowing: a 3rd module declaring the allowlisted symbol STILL hard-fails.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.NewC", "PaperLib.Area.OldA"]],
          {
              ("PaperLib.Area.NewC", "PaperLib.Area.OldA"): (
                  "import PaperLib.Area.OldA failed, "
                  "environment already contains 'PaperLib.legacy_dup' from PaperLib.Area.NewC"
              )
          },
          touched={"PaperLib.Area.NewC"},
          allow=allowlist,
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)

      # (c3) Editing allowlisted OldA to introduce a NEW symbol colliding with OldB hard-fails.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.OldA", "PaperLib.Area.OldB"]],
          {
              ("PaperLib.Area.OldA", "PaperLib.Area.OldB"): (
                  "import PaperLib.Area.OldB failed, "
                  "environment already contains 'PaperLib.brand_new_dup' from PaperLib.Area.OldA"
              )
          },
          touched={"PaperLib.Area.OldA"},
          allow=allowlist,
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)

      # (c4) Unattributed `environment already contains` error fails closed (no silent bisect).
      ok, _, err, seen = _run_sim(
          [["PaperLib.Area.A", "PaperLib.Area.B"]],
          {("PaperLib.Area.A", "PaperLib.Area.B"): "environment already contains 'PaperLib.mystery'"},
          touched={"PaperLib.Area.A"},
          allow=allowlist,
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)
      self.assertEqual(len(seen), 1)

      # (c5) Mixed waves (including `t_bisected`, `len(u) == 1`, all-touched `[T1, T2, T3]`,
      #      signal-kill + blocking collision, guillemet mismatch, empty touched_modules, and
      #      non-collision Lean `warning:` lines) never mask new collisions or false-fail.
      ok, _, err, _ = _run_sim(
          [["PaperLib.TouchedA", "PaperLib.Old1", "PaperLib.TouchedB", "PaperLib.Old2"]],
          {
              ("PaperLib.Old1", "PaperLib.Old2"): (
                  "import PaperLib.Old2 failed, "
                  "environment already contains 'PaperLib.old_dup' from PaperLib.Old1"
              ),
              ("PaperLib.TouchedA", "PaperLib.TouchedB"): (
                  "import PaperLib.TouchedB failed, "
                  "environment already contains 'PaperLib.new_pair_dup' from PaperLib.TouchedA"
              ),
          },
          touched={"PaperLib.TouchedA", "PaperLib.TouchedB"},
      )
      self.assertFalse(ok)
      self.assertIn("'PaperLib.new_pair_dup'", err)

      ok, _, err, _ = _run_sim(
          [["PaperLib.TouchedA", "PaperLib.Old1", "PaperLib.Old2"]],
          {
              ("PaperLib.Old1", "PaperLib.Old2"): (
                  "import PaperLib.Old2 failed, "
                  "environment already contains 'PaperLib.old_dup' from PaperLib.Old1"
              ),
              ("PaperLib.TouchedA", "PaperLib.Old2"): (
                  "import PaperLib.Old2 failed, "
                  "environment already contains 'PaperLib.new_cross_dup' from PaperLib.TouchedA"
              ),
          },
          touched={"PaperLib.TouchedA"},
      )
      self.assertFalse(ok)
      self.assertIn("'PaperLib.new_cross_dup'", err)

      # `t_bisected == True`: T1/T2 hit an untouched transitive collision, AND T1 collides with U2.
      ok, _, err, _ = _run_sim(
          [["PaperLib.T1", "PaperLib.T2", "PaperLib.U1", "PaperLib.U2"]],
          {
              ("PaperLib.T1", "PaperLib.T2"): (
                  "import PaperLib.Legacy.Dep2 failed, "
                  "environment already contains 'PaperLib.old_dep' from PaperLib.Legacy.Dep1"
              ),
              ("PaperLib.T1", "PaperLib.U2"): (
                  "import PaperLib.U2 failed, "
                  "environment already contains 'PaperLib.t1_u2_new' from PaperLib.T1"
              ),
          },
          touched={"PaperLib.T1", "PaperLib.T2"},
      )
      self.assertFalse(ok)
      self.assertIn("'PaperLib.t1_u2_new'", err)

      # `len(u_in_w) == 1`: T2/U1 hit an untouched transitive collision, AND T1 collides with U1.
      ok, _, err, _ = _run_sim(
          [["PaperLib.T1", "PaperLib.T2", "PaperLib.U1"]],
          {
              ("PaperLib.T2", "PaperLib.U1"): (
                  "import PaperLib.Legacy.Dep2 failed, "
                  "environment already contains 'PaperLib.old_dep' from PaperLib.Legacy.Dep1"
              ),
              ("PaperLib.T1", "PaperLib.U1"): (
                  "import PaperLib.U1 failed, "
                  "environment already contains 'PaperLib.t1_u1_new' from PaperLib.T1"
              ),
          },
          touched={"PaperLib.T1", "PaperLib.T2"},
      )
      self.assertFalse(ok)
      self.assertIn("'PaperLib.t1_u1_new'", err)

      # All-touched 3-module wave: T1/T2 hit untouched transitive collision, AND T1 collides with T3.
      ok, _, err, _ = _run_sim(
          [["PaperLib.T1", "PaperLib.T2", "PaperLib.T3"]],
          {
              ("PaperLib.T1", "PaperLib.T2"): (
                  "import PaperLib.Legacy.Dep2 failed, "
                  "environment already contains 'PaperLib.old_dep' from PaperLib.Legacy.Dep1"
              ),
              ("PaperLib.T1", "PaperLib.T3"): (
                  "import PaperLib.T3 failed, "
                  "environment already contains 'PaperLib.t1_t3_new' from PaperLib.T1"
              ),
          },
          touched={"PaperLib.T1", "PaperLib.T2", "PaperLib.T3"},
      )
      self.assertFalse(ok)
      self.assertIn("'PaperLib.t1_t3_new'", err)

      # Blocking collision accompanied by signal kill must still fail closed (not bisect via SIGKILL).
      ok, _, err, seen = _run_sim(
          [["PaperLib.NewA", "PaperLib.NewB"]],
          {
              ("PaperLib.NewA", "PaperLib.NewB"): (
                  "import PaperLib.NewB failed, "
                  "environment already contains 'PaperLib.sig_dup' from PaperLib.NewA\n"
                  "ERROR: `lake` terminated by signal 6."
              )
          },
          touched={"PaperLib.NewA", "PaperLib.NewB"},
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)
      self.assertEqual(len(seen), 1)

      # Guillemet-normalized touched check catches `PaperLib.Area.«L₁»` vs Lean `PaperLib.Area.L₁`.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.«L₁»", "PaperLib.Area.Other"]],
          {
              ("PaperLib.Area.«L₁»", "PaperLib.Area.Other"): (
                  "import PaperLib.Area.Other failed, "
                  "environment already contains 'PaperLib.guil_dup' from PaperLib.Area.L₁"
              )
          },
          touched={"PaperLib.Area.«L₁»"},
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)

      # Empty/None `touched_modules` fails closed on non-allowlisted collisions, but still honors allowlist.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.X", "PaperLib.Area.Y"]],
          {
              ("PaperLib.Area.X", "PaperLib.Area.Y"): (
                  "import PaperLib.Area.Y failed, "
                  "environment already contains 'PaperLib.unknown_scope' from PaperLib.Area.X"
              )
          },
          touched=None,
          allow=allowlist,
      )
      self.assertFalse(ok)
      self.assertIn("refusing to bisect", err)
      ok, _, err, _ = _run_sim(
          [["PaperLib.Area.OldA", "PaperLib.Area.OldB"]],
          {
              ("PaperLib.Area.OldA", "PaperLib.Area.OldB"): (
                  "import PaperLib.Area.OldB failed, "
                  "environment already contains 'PaperLib.legacy_dup' from PaperLib.Area.OldA"
              )
          },
          touched=None,
          allow=allowlist,
      )
      self.assertTrue(ok, err)
      self.assertIn("1 allowlisted", err)

      # Non-collision Lean `warning:` with `environment already contains` does not break bisection
      # or inject bogus collision errors onto an unrelated lint failure.
      ok, _, err, _ = _run_sim(
          [["PaperLib.Base", "PaperLib.Imp1", "PaperLib.Imp2"]],
          {
              ("PaperLib.Imp1", "PaperLib.Imp2"): (
                  "warning: this parameter is redundant, environment already contains "
                  "`Array.size_set` annotated with `@[grind =]`\n"
                  "import PaperLib.Legacy.Dep2 failed, "
                  "environment already contains 'PaperLib.old_ok' from PaperLib.Legacy.Dep1"
              )
          },
          touched={"PaperLib.Base"},
      )
      self.assertTrue(ok, err)
      self.assertIn("1 outside touched modules", err)

      ok, _, err, _ = _run_sim(
          [["PaperLib.CleanA", "PaperLib.CleanB"]],
          {
              ("PaperLib.CleanA", "PaperLib.CleanB"): (
                  "warning: this parameter is redundant, environment already contains "
                  "`Array.size_set` annotated with `@[grind =]`\n"
                  "error: unrelated lint failure"
              )
          },
          touched={"PaperLib.CleanA"},
      )
      self.assertFalse(ok)
      self.assertNotIn("refusing to bisect", err)
      self.assertIn("unrelated lint failure", err)

      # (c6) End-to-end `_run_lean_verification`: standalone Papers.* modules always fail closed
      #      on paper collisions, bisect cleanly on unrelated PaperLib transitive collisions,
      #      surface `axioms-used` fallback errors/notices cleanly, and fail fast on bad allowlist.
      scripts_dir = tmp_path / "scripts"
      scripts_dir.mkdir()
      (scripts_dir / pre_commit.COLLISION_ALLOWLIST_FILENAME).write_text(
          '{"version": 1, "collisions": []}\n', encoding="utf-8"
      )
      (scripts_dir / "Axioms.lean").write_text("-- stub\n", encoding="utf-8")

      def fake_standalone_collision(cmd, *, cwd, env=None, stdin_text=None):
        del cwd, env, stdin_text
        joined = " ".join(cmd)
        if "axioms" in joined and "Papers.demo.A" in joined and "Papers.demo.B" in joined:
          return (
              False,
              "",
              "axioms: import Papers.demo.B failed, "
              "environment already contains 'Papers.demo.dup' from Papers.demo.A\n",
          )
        return True, "", ""

      with (
          unittest.mock.patch.object(pre_commit, "_run_cmd", return_value=True),
          unittest.mock.patch.object(
              pre_commit, "_run_captured", side_effect=fake_standalone_collision
          ),
          unittest.mock.patch.object(pre_commit.shutil, "which", return_value="/usr/bin/lake"),
      ):
        res = pre_commit._run_lean_verification(
            tmp_path,
            scripts_dir,
            ["Papers.demo.A", "Papers.demo.B"],
            touched_content=["Papers/demo/A.lean"],
            standalone=True,
        )
      self.assertFalse(dict(res)["Axiom audit"], res)

      # Standalone paper importing two colliding untouched PaperLib modules bisects cleanly,
      # and `axioms-used` fallback keeps NOTE on stderr without breaking stdout parsing.
      def fake_standalone_paperlib_bisect(cmd, *, cwd, env=None, stdin_text=None):
        del cwd, env, stdin_text
        joined = " ".join(cmd)
        if "Axioms.lean" in joined:
          if "Papers.demo.A" in joined and "Papers.demo.B" in joined:
            return (
                False,
                "",
                "axioms: import PaperLib.Old2 failed, "
                "environment already contains 'PaperLib.old' from PaperLib.Old1\n",
            )
          return True, 'axioms-used: ["propext"]\n', ""
        if "axioms" in joined:
          if "Papers.demo.A" in joined and "Papers.demo.B" in joined:
            return (
                False,
                "",
                "axioms: import PaperLib.Old2 failed, "
                "environment already contains 'PaperLib.old' from PaperLib.Old1\n",
            )
          return True, "axioms: audited 1 declaration(s); all within foundational axioms.\n", ""
        return True, "", ""

      fb_err_buf = io.StringIO()
      with (
          unittest.mock.patch.object(pre_commit, "_run_cmd", return_value=True),
          unittest.mock.patch.object(
              pre_commit, "_run_captured", side_effect=fake_standalone_paperlib_bisect
          ),
          unittest.mock.patch.object(pre_commit.shutil, "which", return_value="/usr/bin/lake"),
          contextlib.redirect_stderr(fb_err_buf),
      ):
        res_pl_bisect = pre_commit._run_lean_verification(
            tmp_path,
            scripts_dir,
            ["Papers.demo.A", "Papers.demo.B"],
            touched_content=["Papers/demo/A.lean", "Papers/demo/B.lean"],
            standalone=True,
            check_axioms_only=True,
        )
      self.assertTrue(all(ok for _, ok in res_pl_bisect), res_pl_bisect)
      self.assertIn("NOTE: bisected 1 pre-existing environment collision(s)", fb_err_buf.getvalue())

      # `axioms-used` fallback hitting a new blocking collision fails closed with banner + stdout/stderr.
      def fake_fallback_fail(cmd, *, cwd, env=None, stdin_text=None):
        del cwd, env, stdin_text
        joined = " ".join(cmd)
        if "Axioms.lean" in joined:
          return (
              False,
              "fallback stdout detail\n",
              "axioms: import Papers.demo.B failed, "
              "environment already contains 'Papers.demo.fb_dup' from Papers.demo.A\n",
          )
        if "axioms" in joined:
          return True, "axioms: audited 2 declaration(s); all within foundational axioms.\n", ""
        return True, "", ""

      fb_out_buf, fb_err_buf = io.StringIO(), io.StringIO()
      with (
          unittest.mock.patch.object(pre_commit, "_run_cmd", return_value=True),
          unittest.mock.patch.object(pre_commit, "_run_captured", side_effect=fake_fallback_fail),
          unittest.mock.patch.object(pre_commit.shutil, "which", return_value="/usr/bin/lake"),
          contextlib.redirect_stdout(fb_out_buf),
          contextlib.redirect_stderr(fb_err_buf),
      ):
        res_fb_fail = pre_commit._run_lean_verification(
            tmp_path,
            scripts_dir,
            ["Papers.demo.A", "Papers.demo.B"],
            touched_content=["Papers/demo/A.lean", "Papers/demo/B.lean"],
            standalone=True,
            check_axioms_only=True,
        )
      self.assertIn(("Axiom audit (axioms-used fallback)", False), res_fb_fail)
      self.assertIn("==> Axiom audit (axioms-used fallback)", fb_out_buf.getvalue())
      self.assertIn("fallback stdout detail", fb_out_buf.getvalue())
      self.assertIn("refusing to bisect", fb_err_buf.getvalue())

      # Corrupt allowlist file fails fast BEFORE invoking `lake build`.
      (scripts_dir / pre_commit.COLLISION_ALLOWLIST_FILENAME).write_text("{bad", encoding="utf-8")
      with (
          unittest.mock.patch.object(
              pre_commit, "_run_cmd", side_effect=AssertionError("build should not run")
          ),
          unittest.mock.patch.object(pre_commit.shutil, "which", return_value="/usr/bin/lake"),
      ):
        res_bad_allow = pre_commit._run_lean_verification(
            tmp_path,
            scripts_dir,
            ["PaperLib.Area.ModA"],
        )
      self.assertEqual(res_bad_allow, [("Environment collision allowlist", False)])

  def test_incremental_hub_dag_skips_full_scan_and_checks_cones_and_cycles(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = Path(tmp)
      _git(repo, "init", "-q")
      _git(repo, "config", "user.email", "t@example.com")
      _git(repo, "config", "user.name", "T")

      def _write(path: Path, body: str) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding="utf-8")

      _write(repo / "PaperLib/A.lean", "module\npublic def a := 1\n")
      _write(repo / "PaperLib/B.lean", "module\npublic import PaperLib.A\npublic def b := a\n")
      _write(repo / "PaperLib/C.lean", "module\nimport PaperLib.B\npublic def c := b\n")
      _write(repo / "PaperLib/Unrelated.lean", "module\n-- PaperLib.A in comment only\n")
      _git(repo, "add", "-A")
      _git(repo, "commit", "-q", "-m", "base")

      # Net-new leaf checks only the added file (no full-repo scan).
      _write(repo / "PaperLib/Leaf.lean", "module\npublic import PaperLib.C\n")
      with unittest.mock.patch.object(
          pre_commit.reverse_cone_ci,
          "_scan_project_imports",
          side_effect=AssertionError("full scan should not run"),
      ):
        errs, targets = pre_commit._compute_dag_and_targets(
            repo,
            pre_commit.ChangeSet(
                present=("PaperLib/Leaf.lean",),
                added=frozenset({"PaperLib/Leaf.lean"}),
                deleted=frozenset(),
                diff_base="HEAD",
            ),
        )
        self.assertEqual((errs, targets), ([], ["PaperLib.Leaf"]))

        # Multi-hop reverse cone (A -> B -> C -> Leaf) ignores comment-only matches.
        errs, targets = pre_commit._compute_dag_and_targets(
            repo,
            pre_commit.ChangeSet(
                present=("PaperLib/A.lean",),
                added=frozenset(),
                deleted=frozenset(),
                diff_base="HEAD",
            ),
        )
        self.assertEqual(
            (errs, targets),
            ([], ["PaperLib.A", "PaperLib.B", "PaperLib.C", "PaperLib.Leaf"]),
        )

        # Modifying A to import C forms a cycle A -> B -> C -> A caught incrementally.
        _write(repo / "PaperLib/A.lean", "module\npublic import PaperLib.C\n")
        errs, _ = pre_commit._compute_dag_and_targets(
            repo,
            pre_commit.ChangeSet(
                present=("PaperLib/A.lean",),
                added=frozenset(),
                deleted=frozenset(),
                diff_base="HEAD",
            ),
        )
        self.assertTrue(any("Import cycle detected" in e for e in errs), errs)

        # Deleting C flags Leaf's broken import incrementally.
        _write(repo / "PaperLib/A.lean", "module\npublic def a := 1\n")
        (repo / "PaperLib/C.lean").unlink()
        errs, _ = pre_commit._compute_dag_and_targets(
            repo,
            pre_commit.ChangeSet(
                present=(),
                added=frozenset(),
                deleted=frozenset({"PaperLib/C.lean"}),
                diff_base="HEAD",
            ),
        )
        self.assertTrue(any("PaperLib/Leaf.lean: missing imported module" in e for e in errs), errs)

  def test_signal_kill_reported_and_bisected(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      cwd = Path(tmp)
      ok, _, err = pre_commit._run_captured(
          [sys.executable, "-c", "import os, signal; os.kill(os.getpid(), signal.SIGKILL)"],
          cwd=cwd,
      )
      self.assertFalse(ok)
      self.assertIn("terminated by signal 9", err)

      # Multi-module wave killed by signal splits down to single-module runs.
      ok, out, err = pre_commit._run_waves(
          lambda w: [
              sys.executable,
              "-c",
              (
                  "import os, signal, sys; "
                  "os.kill(os.getpid(), signal.SIGKILL) if len(sys.argv) > 2 "
                  "else print(sys.argv[1])"
              ),
              *w,
          ],
          [["Mod.A", "Mod.B", "Mod.C"]],
          cwd=cwd,
          env=dict(os.environ),
      )
      self.assertTrue(ok, err)
      self.assertEqual(out.splitlines(), ["Mod.A", "Mod.B", "Mod.C"])

  def test_readme_broken_links_caught_on_pre_commit(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      pub_hub = _init_fixture_repo(tmp_path / "pub", public_export=True)
      pub_script = str(pub_hub / "scripts/pre_commit.py")

      # Standalone work nested inside a period-style git repo.
      period = tmp_path / "formal-papers-2025"
      work = period / "arxiv/2501.04852"
      mod_dir = work / "Papers/arxiv_2501_04852"
      mod_dir.mkdir(parents=True)
      pl_leaf = work / ".lake/packages/PaperLib/PaperLib/Algebra/Real.lean"
      pl_leaf.parent.mkdir(parents=True)
      pl_leaf.write_text("-- ok\n", encoding="utf-8")

      (work / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
      (work / "lakefile.toml").write_text(
          'name = "formal-papers-work"\n'
          '[[lean_lib]]\nname = "Papers_arxiv_2501_04852"\nglobs = ["Papers.arxiv_2501_04852.*"]\n',
          encoding="utf-8",
      )
      for name in ("Defs.lean", "Main.lean"):
        (mod_dir / name).write_text(
            "module\npublic section\nnamespace Papers.arxiv_2501_04852\n"
            f"public theorem t_{name[:-5].lower()} : True := trivial\n"
            "end Papers.arxiv_2501_04852\nend\n",
            encoding="utf-8",
        )
      valid_readme = (
          "# Formalization of `arXiv:2501.04852v1`\n\n"
          "## Source & Attribution\n\n"
          "- Source: <https://arxiv.org/abs/2501.04852v1> (`CC-BY-4.0`).\n\n"
          "## Module Map\n\n"
          "- [`Defs.lean`](Papers/arxiv_2501_04852/Defs.lean#L1)\n"
          "- [`Main.lean`](Papers/arxiv_2501_04852/Main.lean)\n"
          "- [Package](Papers/arxiv_2501_04852/)\n"
          "- [PL](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Real.lean)\n"
          "- Inline code `[skip](Nope.lean)`\n\n"
          "```markdown\n- [skip](AlsoNope.lean)\n```\n"
      )
      (work / "README.md").write_text(valid_readme, encoding="utf-8")
      _git(period, "init", "-q", "-b", "main")
      _git(period, "config", "user.email", "test@example.com")
      _git(period, "config", "user.name", "Test")
      (work / ".gitignore").write_text("/.lake/\n", encoding="utf-8")
      _git(period, "add", "arxiv/2501.04852")
      _git(period, "commit", "-q", "-m", "baseline")

      # 1. Valid README passes (both standalone root and period-repo --staged).
      res_ok = subprocess.run(
          [sys.executable, pub_script, "--repo-root", str(work), "--fast", "README.md"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

      # 2. Broken bare, escaping, file://, and missing PaperLib links fail in standalone mode
      #    and in period-repo `--staged` mode.
      (work / "README.md").write_text(
          "# Broken\n\n"
          "- [`Defs.lean`](Defs.lean)\n"
          "- [Root](../arxiv_2501_04852.lean)\n"
          "- [RelPL](../../PaperLib/Algebra/Real.lean)\n"
          "- [Local](file:///example/Main.lean)\n"
          "- [DeadPL](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Gone.lean)\n",
          encoding="utf-8",
      )
      _git(period, "add", "arxiv/2501.04852/README.md")
      for root_arg in (work, period):
        res_bad = subprocess.run(
            [sys.executable, pub_script, "--repo-root", str(root_arg), "--staged", "--fast"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res_bad.returncode, 1, res_bad.stdout + res_bad.stderr)
        combined = res_bad.stdout + res_bad.stderr
        self.assertIn("[FAIL] README link check", combined)
        self.assertIn("broken link 'Defs.lean'", combined)
        self.assertIn("escapes package root", combined)
        self.assertIn("local file:// link", combined)
        self.assertIn("'PaperLib/Algebra/Gone.lean' not found", combined)

      # 3. Deleting a `.lean` file without updating `README.md` fails `--staged` too.
      (work / "README.md").write_text(valid_readme, encoding="utf-8")
      _git(period, "add", "arxiv/2501.04852/README.md")
      _git(period, "rm", "-q", "arxiv/2501.04852/Papers/arxiv_2501_04852/Defs.lean")
      for root_arg in (work, period):
        res_del = subprocess.run(
            [sys.executable, pub_script, "--repo-root", str(root_arg), "--staged", "--fast"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res_del.returncode, 1, res_del.stdout + res_del.stderr)
        self.assertIn(
            "broken link 'Papers/arxiv_2501_04852/Defs.lean#L1'",
            res_del.stdout + res_del.stderr,
        )

  def test_standalone_lake_bin_cmd_uses_registered_require_name(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      work = Path(tmp) / "work"
      pl = work / ".lake/packages/PaperLib"
      pl.mkdir(parents=True)
      # Hub's own `lakefile.toml` sets `name = "FormalPapers"`, while the
      # standalone paper registers `[[require]] name = "PaperLib"`.
      (pl / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
      (work / "lakefile.toml").write_text(
          'name = "demo"\n\n[[require]]\nname = "PaperLib"\n'
          'git = "https://github.com/google-deepmind/formal-papers"\nrev = "abc"\n',
          encoding="utf-8",
      )
      (work / "lake-manifest.json").write_text(
          '{"version": "1.1.0", "name": "demo", "packages": [{"name": "PaperLib", "rev": "abc"}]}\n',
          encoding="utf-8",
      )
      self.assertEqual(
          pre_commit._lake_bin_cmd(
              work, "runLinter", ["--no-build", "Papers.demo.Main"], standalone=True
          ),
          ["lake", "exe", "PaperLib/runLinter", "--no-build", "Papers.demo.Main"],
      )

  def test_runlinter_exe_link_failure_falls_back_to_lean_run(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      scripts = root / "scripts"
      scripts.mkdir()
      linter = scripts / "runLinter.lean"
      linter.write_text("-- stub\n", encoding="utf-8")
      (root / "lakefile.toml").write_text(
          'name = "demo"\n\n[[require]]\nname = "PaperLib"\n'
          'git = "https://github.com/google-deepmind/formal-papers"\nrev = "abc"\n',
          encoding="utf-8",
      )
      seen: list[list[str]] = []

      def fake_captured(cmd, *, cwd, env=None, stdin_text=None):
        del cwd, env, stdin_text
        seen.append(list(cmd))
        if cmd[:3] == ["lake", "exe", "PaperLib/runLinter"]:
          return (
              False,
              "",
              "ld.lld: error: undefined symbol: initialize_batteries_Batteries_Data_Array_Basic\n"
              "clang: error: linker command failed with exit code 1\n"
              "Some required targets logged failures:\n- runLinter:exe\n",
          )
        return True, "", ""

      with (
          unittest.mock.patch.object(pre_commit, "_run_cmd", return_value=True),
          unittest.mock.patch.object(pre_commit, "_run_captured", side_effect=fake_captured),
          unittest.mock.patch.object(pre_commit.shutil, "which", return_value="/usr/bin/lake"),
      ):
        res = pre_commit._run_lean_verification(
            root,
            scripts,
            ["Papers.demo.A", "Papers.demo.B", "Papers.demo.C"],
            standalone=True,
        )
      self.assertTrue(all(ok for _, ok in res), res)
      interp = [c for c in seen if "runLinter.lean" in " ".join(c)]
      self.assertEqual(
          interp,
          [
              [
                  "lake", "env", "lean", "--run", str(linter),
                  "--no-build", "--fast-no-workspace", "--in-shard",
                  "Papers.demo.A", "Papers.demo.B",
              ],
              [
                  "lake", "env", "lean", "--run", str(linter),
                  "--no-build", "--fast-no-workspace", "--in-shard",
                  "Papers.demo.C",
              ],
          ],
      )

  def test_standalone_status_axioms_stamp_and_audit_package_parity(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      hub = _init_fixture_repo(tmp_path)
      pkg = new_work.scaffold_work(
          out_repo=tmp_path / "formal-papers-2025",
          arxiv="2501.04859v1",
          title="Axiom Stamp Parity",
          authors=["Ada Lovelace"],
          paperlib_rev="0" * 40,
          fetch_source=False,
      )
      (pkg / ".lake/packages").mkdir(parents=True)
      (pkg / ".lake/packages/PaperLib").symlink_to(hub)
      cc = (
          "/-\nCopyright (c) 2025 Ada Lovelace. Lean 4 formalization adapted from\n"
          "https://arxiv.org/abs/2501.04859v1 under CC BY 4.0\n"
          "(https://creativecommons.org/licenses/by/4.0/); provided without warranties;\n"
          "Modifications: formalized in Lean 4; no endorsement by the authors is implied.\n-/\n"
      )
      fy_path = pkg / "formalization.yaml"
      (pkg / "README.md").write_text(
          "# Formalization of `arXiv:2501.04859v1`\n\n## Source & Attribution\n\n"
          "- **Source:** <https://arxiv.org/abs/2501.04859v1>\n"
          "- **Copyright:** Copyright (c) 2025 Ada Lovelace.\n"
          "- **License:** Adapted under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>),"
          " provided without warranties. Modifications: formalized in Lean 4;"
          " no endorsement by the original authors is implied.\n",
          encoding="utf-8",
      )
      mod_dir = pkg / "Papers/arxiv_2501_04859"
      (mod_dir / "Defs.lean").write_text(
          cc + "module\n\n/-!\n# Defs\n-/\n\npublic section\n\nnamespace Papers.arxiv_2501_04859\n\n"
          "/-- Doubles a natural number. -/\npublic def doubleNat (n : Nat) : Nat := n + n\n\n"
          "end Papers.arxiv_2501_04859\n",
          encoding="utf-8",
      )
      (mod_dir / "Main.lean").write_text(
          cc + "module\n\npublic import Papers.arxiv_2501_04859.Defs\n\n"
          "/-!\n# Main\n-/\n\npublic section\n\nnamespace Papers.arxiv_2501_04859\n\n"
          "/-- `doubleNat 0 = 0`. -/\npublic theorem main_zero : doubleNat 0 = 0 := rfl\n\n"
          "end Papers.arxiv_2501_04859\n",
          encoding="utf-8",
      )
      _git(pkg, "init", "-b", "main")
      _git(pkg, "config", "user.email", "test@example.com")
      _git(pkg, "config", "user.name", "Test User")
      _git(pkg, "commit", "--allow-empty", "-m", "base")

      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          'if [[ "$*" == *"PaperLib/axioms"* ]]; then\n'
          '  echo "axioms: audited 2 declaration(s); all within foundational axioms."\n'
          '  echo \'axioms-used: ["propext","Classical.choice","PaperLib.Analysis.Pillar.thm"]\'\n'
          "fi\n"
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)
      fake_env = {
          "PATH": f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}",
          "HOME": str(tmp_path),
      }
      # `--audit-package` rejects missing `status.axioms` without mutating `formalization.yaml`.
      before = fy_path.read_text(encoding="utf-8")
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--audit-package"]), 1)
      self.assertEqual(fy_path.read_text(encoding="utf-8"), before)

      # Regular `pre_commit.py` machine-stamps `status.axioms` from built `.olean`s.
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg)]), 0)
      stamped = fy_path.read_text(encoding="utf-8")
      self.assertIn(
          "\n  axioms:\n    - propext\n    - Classical.choice\n"
          "    - PaperLib.Analysis.Pillar.thm\n",
          stamped,
      )
      # `--audit-package` now passes with exact parity, and rejects hand-edited mismatch.
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--audit-package"]), 0)
      fy_path.write_text(stamped.replace("    - Classical.choice\n", ""), encoding="utf-8")
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg), "--audit-package"]), 1)
        # Re-running `pre_commit.py` overwrites the stale list back to exact parity.
        self.assertEqual(pre_commit.main(["--repo-root", str(pkg)]), 0)
      self.assertEqual(fy_path.read_text(encoding="utf-8"), stamped)

  def test_meta_edits_skip_source_options_and_probe_lean_is_forbidden(self) -> None:
    self.assertTrue(
        any("probe.lean" in e for e in pre_commit.check_forbidden_paths(["probe.lean"]))
    )
    self.assertTrue(
        any(
            "probe.lean" in e
            for e in pre_commit.check_forbidden_paths(["Papers/arxiv_2604_09092/probe.lean"])
        )
    )
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      meta_file = repo / "PaperLib/Meta/Megatheorem.lean"
      meta_file.parent.mkdir(parents=True, exist_ok=True)
      meta_file.write_text(
          "module\n\npublic meta import Lean\n\npublic meta section\n"
          "initialize dummyExt : IO.Ref Nat ← IO.mkRef 0\nend\n",
          encoding="utf-8",
      )
      _git(repo, "add", "PaperLib/Meta/Megatheorem.lean")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]),
          0,
      )

  def test_hub_config_edit_runs_bounded_smoke_and_preserves_lean_cone(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_fixture_repo(tmp_path)
      (repo / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
      base_lean, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/CfgAlpha",
          decl_name="cfg_alpha_zero",
      )
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/CfgBeta",
          decl_name="cfg_beta_zero",
          imports="public import PaperLib.Algebra.GroupWithZero.CfgAlpha",
          body=(
              "/-- Derived config-test theorem. -/\n"
              "public theorem cfg_beta_zero (n : Nat) : n + 0 = n :=\n"
              "  cfg_alpha_zero n\n"
          ),
      )
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/CfgGamma",
          decl_name="cfg_gamma_zero",
      )
      _git(repo, "add", "lakefile.toml", "PaperLib", "source", "annotations")
      _git(repo, "commit", "-m", "baseline with config and PaperLib modules")

      log_file = tmp_path / "cfg_lake.log"
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'printf "%s\\n" "$*" >> "{log_file}"\n'
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)
      fake_env = {"PATH": f"{fake_bin}{os.pathsep}{os.environ.get('PATH', '')}"}

      # 1. Config-only edit runs build on PaperLib + 1 bounded smoke module (CfgAlpha),
      #    and runs runLinter, module-system, axioms, and KernelCheck on that smoke module.
      (repo / "lakefile.toml").write_text('name = "FormalPapers"\n# tweak\n', encoding="utf-8")
      _git(repo, "add", "lakefile.toml")
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged"]), 0)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      alpha_mod = "PaperLib.Algebra.GroupWithZero.CfgAlpha"
      beta_mod = "PaperLib.Algebra.GroupWithZero.CfgBeta"
      gamma_mod = "PaperLib.Algebra.GroupWithZero.CfgGamma"
      self.assertEqual(calls[0], f"build --no-ansi -q PaperLib {alpha_mod}", calls)
      self.assertIn(f"exe runLinter --no-build {alpha_mod}", calls)
      self.assertIn(f"exe module-system {alpha_mod}", calls)
      self.assertIn(f"exe axioms --module {alpha_mod}", calls)
      self.assertTrue(
          any(c.endswith(f"KernelCheck.lean --module {alpha_mod}") for c in calls),
          calls,
      )
      self.assertFalse(any(gamma_mod in c for c in calls), calls)

      # 2. Config + `.lean` edit preserves the touched module's reverse cone.
      log_file.write_text("", encoding="utf-8")
      (repo / base_lean).write_text(
          (repo / base_lean).read_text(encoding="utf-8") + "\n", encoding="utf-8"
      )
      _git(repo, "add", base_lean)
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged"]), 0)
      combo_calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertIn(f"exe runLinter --no-build {alpha_mod} {beta_mod}", combo_calls)
      self.assertIn(f"exe module-system {alpha_mod} {beta_mod}", combo_calls)
      self.assertIn(f"exe axioms --module {alpha_mod} --module {beta_mod}", combo_calls)
      self.assertTrue(
          any(c.endswith(f"KernelCheck.lean --module {alpha_mod}") for c in combo_calls),
          combo_calls,
      )
      self.assertFalse(any(gamma_mod in c for c in combo_calls), combo_calls)

      # 3. Config + imported `PaperLib/Meta/Megatheorem.lean` edit: runLinter/module-system/axioms
      #    cover the reverse cone (`CfgAlpha` + `CfgBeta`), while KernelCheck runs on exactly 1
      #    bounded content module (never 0 and never exploding across the whole Meta cone).
      _git(repo, "reset", "-q")
      _git(repo, "checkout", "-q", "--", "lakefile.toml", base_lean)
      meta_path = repo / "PaperLib/Meta/Megatheorem.lean"
      meta_path.parent.mkdir(parents=True, exist_ok=True)
      meta_path.write_text("module\npublic meta import Lean\n", encoding="utf-8")
      (repo / base_lean).write_text(
          (repo / base_lean)
          .read_text(encoding="utf-8")
          .replace("public import Mathlib.Init", "public import PaperLib.Meta.Megatheorem"),
          encoding="utf-8",
      )
      _git(repo, "add", "PaperLib/Meta/Megatheorem.lean", base_lean)
      _git(repo, "commit", "-q", "-m", "wire CfgAlpha to PaperLib.Meta.Megatheorem")
      (repo / "lakefile.toml").write_text('name = "FormalPapers"\n# meta+cfg\n', encoding="utf-8")
      meta_path.write_text("module\npublic meta import Lean\n-- edit\n", encoding="utf-8")
      _git(repo, "add", "lakefile.toml", "PaperLib/Meta/Megatheorem.lean")
      log_file.write_text("", encoding="utf-8")
      with unittest.mock.patch.dict(os.environ, fake_env):
        self.assertEqual(pre_commit.main(["--repo-root", str(repo), "--staged"]), 0)
      meta_calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertIn(f"exe runLinter --no-build {alpha_mod} {beta_mod}", meta_calls)
      self.assertIn(f"exe module-system {alpha_mod} {beta_mod}", meta_calls)
      self.assertIn(f"exe axioms --module {alpha_mod} --module {beta_mod}", meta_calls)
      meta_kernels = [c for c in meta_calls if "KernelCheck.lean" in c]
      self.assertEqual(len(meta_kernels), 1, meta_kernels)
      self.assertTrue(
          meta_kernels[0].endswith(f"KernelCheck.lean --module {alpha_mod}"),
          meta_kernels,
      )

      # 4. Staged-only delete (`git rm --cached`) of an imported module fails DAG closed.
      _git(repo, "reset", "-q")
      _git(repo, "checkout", "-q", "--", "lakefile.toml", "PaperLib/Meta/Megatheorem.lean")
      _git(repo, "rm", "--cached", "-q", base_lean)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]),
          1,
      )

  def test_missing_repo_root_is_an_error(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      missing = str(Path(tmp) / "missing")
      err = io.StringIO()
      with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
        rc = pre_commit.main(["--repo-root", missing])
      self.assertEqual(rc, 2)
      self.assertIn("ERROR: --repo-root is not a directory", err.getvalue())
      for extra in ([], ["--all"]):
        with self.subTest(extra=extra):
          err = io.StringIO()
          with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as cm:
            check_source_options.main(["--repo-root", missing, *extra])
          self.assertEqual(cm.exception.code, 2)
          self.assertIn("error: --repo-root is not a directory", err.getvalue())

  def test_diff_base_allows_preexisting_private_import_all_only(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = Path(tmp) / "repo"
      repo.mkdir()
      _git(repo, "init", "-b", "main")
      _git(repo, "config", "user.email", "test@example.com")
      _git(repo, "config", "user.name", "Test")

      existing = repo / "PaperLib" / "Demo" / "Legacy.lean"
      existing.parent.mkdir(parents=True)
      existing.write_text(
          "module\nimport all TauCeti.Foo.Bar\n\ntheorem a : True := trivial\n",
          encoding="utf-8",
      )
      _git(repo, "add", ".")
      _git(repo, "commit", "-m", "base")

      # Unrelated edit to file with pre-existing private `import all` passes with --diff-base.
      existing.write_text(
          "module\nimport all TauCeti.Foo.Bar\n\ntheorem b : True := trivial\n",
          encoding="utf-8",
      )
      _git(repo, "add", ".")
      _git(repo, "commit", "-m", "unrelated edit")
      out = io.StringIO()
      with contextlib.redirect_stdout(out):
        rc = check_source_options.main(["--repo-root", str(repo), "--diff-base", "HEAD^1", str(existing)])
      self.assertEqual(rc, 0, out.getvalue())

      # Newly added private `import all` in the same file is rejected.
      existing.write_text(
          "module\nimport all TauCeti.Foo.Bar\nimport all TauCeti.New.Mod\n\ntheorem b : True := trivial\n",
          encoding="utf-8",
      )
      out = io.StringIO()
      with contextlib.redirect_stdout(out):
        rc = check_source_options.main(["--repo-root", str(repo), "--diff-base", "HEAD^1", str(existing)])
      self.assertEqual(rc, 1)
      self.assertIn("import_all", out.getvalue())

      # Upgrading pre-existing private `import all` to `public import all` is rejected.
      existing.write_text(
          "module\npublic import all TauCeti.Foo.Bar\n\ntheorem b : True := trivial\n",
          encoding="utf-8",
      )
      out = io.StringIO()
      with contextlib.redirect_stdout(out):
        rc = check_source_options.main(["--repo-root", str(repo), "--diff-base", "HEAD^1", str(existing)])
      self.assertEqual(rc, 1)
      self.assertIn("import_all", out.getvalue())

      # Brand-new file with private `import all` is rejected.
      new_file = repo / "PaperLib" / "Demo" / "New.lean"
      new_file.write_text(
          "module\nimport all TauCeti.Foo.Bar\n\ntheorem c : True := trivial\n",
          encoding="utf-8",
      )
      out = io.StringIO()
      with contextlib.redirect_stdout(out):
        rc = check_source_options.main(["--repo-root", str(repo), "--diff-base", "HEAD^1", str(new_file)])
      self.assertEqual(rc, 1)
      self.assertIn("import_all", out.getvalue())

  def test_arxiv_version_parity_standalone_period_and_public_export(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      hub = _init_fixture_repo(tmp_path, public_export=True)
      pub_script = str(hub / "scripts/pre_commit.py")

      period = tmp_path / "formal-papers-2025"
      pkg = new_work.scaffold_work(
          out_repo=period,
          arxiv="2501.04855v2",
          title="ArXiv Version Parity",
          authors=["Ada Lovelace"],
          paperlib_rev="0" * 40,
          fetch_source=False,
      )
      mod_dir = pkg / "Papers/arxiv_2501_04855"
      good_readme = (
          "# Formalization of `arXiv:2501.04855v2`\n\n"
          "> This formalization is of v2 of the paper on arXiv — see "
          "[`formalization.yaml`](formalization.yaml) for details.\n\n"
          "## Source & Attribution\n\n"
          "- **Source:** <https://arxiv.org/abs/2501.04855v2>\n"
          "- **Copyright:** Copyright (c) 2025 Ada Lovelace.\n"
          "- **License:** CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>),"
          " provided without warranties. Modifications: formalized in Lean 4;"
          " no endorsement by the original authors is implied.\n"
      )
      good_lean = (
          "module\n\n"
          "/- Source paper attribution (adapted work):\n"
          "   Adapted (AI-generated Lean 4 formalization) from: Ada Lovelace, \"ArXiv Version Parity\",\n"
          "   arXiv:2501.04855 (v2), https://arxiv.org/abs/2501.04855. Original paper copyright (c)\n"
          "   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).\n"
          "-/\n\n"
          "public section\nnamespace Papers.arxiv_2501_04855\n"
          "/-- Trivial witness. -/\npublic theorem ok : True := trivial\n"
          "end Papers.arxiv_2501_04855\nend\n"
      )
      (pkg / "README.md").write_text(good_readme, encoding="utf-8")
      (mod_dir / "Main.lean").write_text(good_lean, encoding="utf-8")
      _git(period, "init", "-q", "-b", "main")
      _git(period, "config", "user.email", "test@example.com")
      _git(period, "config", "user.name", "Test User")
      _git(period, "add", "arxiv/2501.04855")
      _git(period, "commit", "-q", "-m", "baseline")

      # 1. Matching v2 passes in both standalone work root and period-repo modes (public export).
      for root_arg, extra in ((pkg, ["README.md"]), (period, ["arxiv/2501.04855/README.md"])):
        res = subprocess.run(
            [sys.executable, pub_script, "--repo-root", str(root_arg), "--fast", *extra],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

      # 2. Unversioned README and Lean headers remain backward-compatible.
      (pkg / "README.md").write_text(
          good_readme.replace("2501.04855v2", "2501.04855").replace(
              "of v2 of the paper", "of a specific arXiv version of the paper"
          ),
          encoding="utf-8",
      )
      (mod_dir / "Main.lean").write_text(good_lean.replace(" (v2)", ""), encoding="utf-8")
      res_unv = subprocess.run(
          [sys.executable, pub_script, "--repo-root", str(pkg), "--fast", "README.md"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_unv.returncode, 0, res_unv.stdout + res_unv.stderr)

      # 3. Mismatched README (`v1` vs pinned `v2`) fails standalone and period-repo `--staged --fast`
      # without duplicating `ARXIV_VERSION_MISMATCH`.
      (pkg / "README.md").write_text(good_readme.replace("2501.04855v2", "2501.04855v1"), encoding="utf-8")
      (mod_dir / "Main.lean").write_text(good_lean, encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/README.md")
      for root_arg in (pkg, period):
        res_rm = subprocess.run(
            [sys.executable, pub_script, "--repo-root", str(root_arg), "--staged", "--fast"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res_rm.returncode, 1, res_rm.stdout + res_rm.stderr)
        combined = res_rm.stdout + res_rm.stderr
        self.assertIn("[FAIL] arXiv version parity check", combined)
        self.assertEqual(combined.count("ARXIV_VERSION_MISMATCH"), 1, combined)
        if root_arg == pkg:
          self.assertNotIn("[FAIL] formalization.yaml validation", combined)

      # 4. Mismatched `.lean` attribution header (`v1` vs pinned `v2`) fails even when README is clean,
      # reporting `ARXIV_VERSION_MISMATCH` exactly once.
      (pkg / "README.md").write_text(good_readme, encoding="utf-8")
      (mod_dir / "Main.lean").write_text(good_lean.replace("(v2)", "(v1)"), encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/README.md", "arxiv/2501.04855/Papers/arxiv_2501_04855/Main.lean")
      for root_arg in (pkg, period):
        res_ln = subprocess.run(
            [sys.executable, pub_script, "--repo-root", str(root_arg), "--staged", "--fast"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res_ln.returncode, 1, res_ln.stdout + res_ln.stderr)
        combined = res_ln.stdout + res_ln.stderr
        self.assertIn("[FAIL] arXiv version parity check", combined)
        self.assertIn("Main.lean", combined)
        self.assertEqual(combined.count("ARXIV_VERSION_MISMATCH"), 1, combined)
        if root_arg == pkg:
          self.assertNotIn("[FAIL] formalization.yaml validation", combined)

      # 4b. Post-preamble `.lean` attribution blocks (`CC-BY`, `CC0`, `Public Domain Dedication`)
      # also trigger parity failure in period-repo mode.
      for cue_lbl, cue_line in (
          ("cc-by", "/- Licensed under CC-BY 4.0; source: arXiv:2501.04855v1. -/"),
          ("cc0", "/- Released under CC0 1.0; source: arXiv:2501.04855v1. -/"),
          ("pdd", "/- Public Domain Dedication; source: arXiv:2501.04855v1. -/"),
      ):
        with self.subTest(post_preamble_cue=cue_lbl):
          (mod_dir / "Main.lean").write_text(
              "module\n\npublic section\nnamespace Papers.arxiv_2501_04855\n"
              f"{cue_line}\n"
              "/-- Trivial witness. -/\npublic theorem ok : True := trivial\n"
              "end Papers.arxiv_2501_04855\nend\n",
              encoding="utf-8",
          )
          _git(period, "add", "arxiv/2501.04855/Papers/arxiv_2501_04855/Main.lean")
          res_cue = subprocess.run(
              [sys.executable, pub_script, "--repo-root", str(period), "--staged", "--fast"],
              capture_output=True, text=True, check=False,
          )
          self.assertEqual(res_cue.returncode, 1, res_cue.stdout + res_cue.stderr)
          combined = res_cue.stdout + res_cue.stderr
          self.assertIn("[FAIL] arXiv version parity check", combined)
          self.assertIn("ARXIV_VERSION_MISMATCH", combined)
          self.assertIn("Main.lean", combined)
      (mod_dir / "Main.lean").write_text(good_lean, encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/Papers/arxiv_2501_04855/Main.lean")

      # 4c. Invalid `arxiv_version` (`v0`, `v02`, `V2`, int) and malformed/unreadable
      # `formalization.yaml` fail closed in period-repo mode even with unversioned URL/ID.
      orig_fyaml = (pkg / "formalization.yaml").read_text(encoding="utf-8")
      unv_fyaml = orig_fyaml.replace("2501.04855v2", "2501.04855")
      self.assertIn('arxiv_version: "v2"', unv_fyaml)
      for bad_av_yaml in ('"v0"', '"v02"', '"V2"', "2"):
        with self.subTest(period_bad_arxiv_version=bad_av_yaml):
          (pkg / "formalization.yaml").write_text(
              unv_fyaml.replace('arxiv_version: "v2"', f"arxiv_version: {bad_av_yaml}"),
              encoding="utf-8",
          )
          _git(period, "add", "arxiv/2501.04855/formalization.yaml")
          res_av = subprocess.run(
              [sys.executable, pub_script, "--repo-root", str(period), "--staged", "--fast"],
              capture_output=True, text=True, check=False,
          )
          self.assertEqual(res_av.returncode, 1, res_av.stdout + res_av.stderr)
          combined = res_av.stdout + res_av.stderr
          self.assertIn("[FAIL] arXiv version parity check", combined)
          self.assertIn("ARXIV_VERSION_MISMATCH", combined)
          self.assertIn("sources[0].arxiv_version", combined)

      (pkg / "formalization.yaml").write_text("sources: [\n", encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/formalization.yaml")
      res_bad_yaml = subprocess.run(
          [sys.executable, pub_script, "--repo-root", str(period), "--staged", "--fast"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_bad_yaml.returncode, 1, res_bad_yaml.stdout + res_bad_yaml.stderr)
      combined = res_bad_yaml.stdout + res_bad_yaml.stderr
      self.assertIn("[FAIL] arXiv version parity check", combined)
      self.assertIn("ARXIV_VERSION_MISMATCH", combined)
      self.assertIn("could not load manifest", combined)

      (pkg / "formalization.yaml").write_text(orig_fyaml, encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/formalization.yaml")

      # 4d. Standalone intra-YAML conflict reports `ARXIV_VERSION_MISMATCH` once under
      # `formalization.yaml validation` (not duplicated under `arXiv version parity check`),
      # and `sources[0].arxiv` trailing `v0`/`v1` fails closed in period-repo mode.
      (pkg / "formalization.yaml").write_text(
          orig_fyaml.replace("https://arxiv.org/abs/2501.04855v2", "https://arxiv.org/abs/2501.04855v1"),
          encoding="utf-8",
      )
      _git(period, "add", "arxiv/2501.04855/formalization.yaml")
      res_intra = subprocess.run(
          [sys.executable, pub_script, "--repo-root", str(pkg), "--staged", "--fast"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_intra.returncode, 1, res_intra.stdout + res_intra.stderr)
      combined = res_intra.stdout + res_intra.stderr
      self.assertIn("[FAIL] formalization.yaml validation", combined)
      self.assertNotIn("[FAIL] arXiv version parity check", combined)
      self.assertEqual(combined.count("ARXIV_VERSION_MISMATCH"), 1, combined)

      for bad_ax_field in ("2501.04855v0", "2501.04855v1"):
        with self.subTest(period_bad_arxiv_field=bad_ax_field):
          (pkg / "formalization.yaml").write_text(
              orig_fyaml.replace('arxiv: "2501.04855"', f'arxiv: "{bad_ax_field}"'),
              encoding="utf-8",
          )
          _git(period, "add", "arxiv/2501.04855/formalization.yaml")
          res_axf = subprocess.run(
              [sys.executable, pub_script, "--repo-root", str(period), "--staged", "--fast"],
              capture_output=True, text=True, check=False,
          )
          self.assertEqual(res_axf.returncode, 1, res_axf.stdout + res_axf.stderr)
          combined = res_axf.stdout + res_axf.stderr
          self.assertIn("[FAIL] arXiv version parity check", combined)
          self.assertIn("sources[0].arxiv", combined)
          self.assertEqual(combined.count("ARXIV_VERSION_MISMATCH"), 1, combined)

      (pkg / "formalization.yaml").write_text(orig_fyaml, encoding="utf-8")
      _git(period, "add", "arxiv/2501.04855/formalization.yaml")
      if hasattr(os, "geteuid") and os.geteuid() != 0:
        fyaml_file = pkg / "formalization.yaml"
        fyaml_file.chmod(0o000)
        try:
          res_unrd = subprocess.run(
              [
                  sys.executable,
                  pub_script,
                  "--repo-root",
                  str(period),
                  "--fast",
                  "arxiv/2501.04855/README.md",
              ],
              capture_output=True, text=True, check=False,
          )
        finally:
          fyaml_file.chmod(0o644)
        self.assertEqual(res_unrd.returncode, 1, res_unrd.stdout + res_unrd.stderr)
        combined = res_unrd.stdout + res_unrd.stderr
        self.assertIn("[FAIL] arXiv version parity check", combined)
        self.assertIn("ARXIV_VERSION_MISMATCH", combined)
        self.assertIn("could not load manifest", combined)

      # 5. Non-arXiv standalone work passes cleanly.
      non_ax = new_work.scaffold_work(
          out_repo=tmp_path / "formal-papers-1960s",
          slug="gale-shapley-1962",
          year=1962,
          category="journals",
          title="College Admissions",
          authors=["D. Gale"],
          source_url="https://doi.org/10.2307/2312726",
          paperlib_rev="0" * 40,
          fetch_source=False,
      )
      res_na = subprocess.run(
          [sys.executable, pub_script, "--repo-root", str(non_ax), "--fast", "README.md"],
          capture_output=True, text=True, check=False,
      )
      self.assertEqual(res_na.returncode, 0, res_na.stdout + res_na.stderr)


if __name__ == "__main__":
  unittest.main()
