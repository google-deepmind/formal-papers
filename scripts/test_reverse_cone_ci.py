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

"""Unit tests for `scripts/reverse_cone_ci.py`."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import reverse_cone_ci  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
  return subprocess.run(
      ["git", "-C", str(repo), *args],
      check=True,
      capture_output=True,
      text=True,
  )


def _write(path: Path, text: str) -> None:
  path.parent.mkdir(parents=True, exist_ok=True)
  path.write_text(text, encoding="utf-8")


def _make_fake_lake(bin_dir: Path, log_file: Path) -> None:
  bin_dir.mkdir(parents=True, exist_ok=True)
  fake_lake = bin_dir / "lake"
  fake_lake.write_text(
      "#!/usr/bin/env bash\n"
      f'printf "%s\\n" "$*" >> "{log_file}"\n'
      "exit 0\n",
      encoding="utf-8",
  )
  fake_lake.chmod(0o755)


def _init_hub_repo(root: Path) -> Path:
  repo = root / "hub"
  _write(repo / "PaperLib.lean", "module\n")
  _write(repo / "lakefile.toml", 'name = "FormalPapers"\n')
  _write(repo / "scripts/KernelCheck.lean", "-- stub\n")
  _write(repo / "PaperLib/Meta/Linters.lean", "module\n")
  _write(repo / "PaperLib/Algebra/Alpha.lean", "module\n")
  _write(repo / "PaperLib/Algebra/Beta.lean", "module\npublic import PaperLib.Algebra.Alpha\n")
  _write(repo / "PaperLib/Algebra/Gamma.lean", "module\npublic import PaperLib.Algebra.Beta\n")
  _write(repo / "PaperLib/Algebra/Unused.lean", "module\n")
  _git(repo, "init", "-q", "-b", "main")
  _git(repo, "config", "user.email", "test@example.com")
  _git(repo, "config", "user.name", "Test User")
  _git(repo, "add", "-A")
  _git(repo, "commit", "-q", "-m", "base")
  return repo


class ReverseConeCiTests(unittest.TestCase):

  def _run_cli(
      self,
      repo: Path,
      *cli_args: str,
      env_path: Path | None = None,
  ) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    if env_path is not None:
      env["PATH"] = f"{env_path}{os.pathsep}{env.get('PATH', '')}"
    return subprocess.run(
        [sys.executable, str(SCRIPTS_DIR / "reverse_cone_ci.py"), "--repo-root", str(repo), *cli_args],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )

  def test_delete_only_unimported_leaf_skips_full_paperlib_build(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_hub_repo(tmp_path)
      _git(repo, "rm", "-q", "PaperLib/Algebra/Unused.lean")
      _git(repo, "commit", "-q", "-m", "delete unused leaf")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      self.assertIn("Affected modules (0):", res.stdout)
      self.assertFalse(log_file.exists())

  def test_delete_imported_module_fails_dag_and_barrel_file_checked(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      _git(repo, "rm", "-q", "PaperLib/Algebra/Alpha.lean")
      _git(repo, "commit", "-q", "-m", "break Beta import")

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run")
      self.assertNotEqual(res.returncode, 0)
      self.assertIn("PaperLib/Algebra/Beta.lean: missing imported module `PaperLib.Algebra.Alpha`", res.stderr)

    # Also verify `PaperLib.lean` importing a deleted module is caught.
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      _write(repo / "PaperLib.lean", "module\npublic import PaperLib.Algebra.Unused\n")
      _git(repo, "add", "PaperLib.lean")
      _git(repo, "commit", "-q", "-m", "import Unused from PaperLib.lean")
      _git(repo, "rm", "-q", "PaperLib/Algebra/Unused.lean")
      _git(repo, "commit", "-q", "-m", "delete Unused")

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run")
      self.assertNotEqual(res.returncode, 0)
      self.assertIn("PaperLib.lean: missing imported module `PaperLib.Algebra.Unused`", res.stderr)

  def _init_sparse_hub_repo(self, tmp: Path) -> Path:
    """Hub repo whose only importer of `Algebra.Unused` sits outside the sparse cone."""
    repo = _init_hub_repo(tmp)
    (repo / "PaperLib" / "Other").mkdir()
    (repo / "PaperLib" / "Other" / "Delta.lean").write_text(
        "module\npublic import PaperLib.Algebra.Unused\n", encoding="utf-8"
    )
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "add out-of-cone importer")
    _git(repo, "sparse-checkout", "init", "--cone")
    _git(repo, "sparse-checkout", "set", "PaperLib/Algebra", "scripts")
    self.assertFalse((repo / "PaperLib" / "Other" / "Delta.lean").exists())
    return repo

  def test_sparse_delete_of_module_imported_outside_cone_fails_dag(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = self._init_sparse_hub_repo(Path(tmp))
      _git(repo, "rm", "-q", "PaperLib/Algebra/Unused.lean")
      _git(repo, "commit", "-q", "-m", "delete module still imported outside the cone")

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run")
      self.assertNotEqual(res.returncode, 0)
      self.assertIn(
          "PaperLib/Other/Delta.lean: missing imported module `PaperLib.Algebra.Unused`",
          res.stderr,
      )
      self.assertIn("outside the sparse-checkout cone", res.stderr)

      fast = reverse_cone_ci.incremental_hub_dag_and_cone(
          repo, present_lean=[], added_lean=set(), deleted_lean=["PaperLib/Algebra/Unused.lean"]
      )
      self.assertIsNotNone(fast)
      self.assertTrue(any("PaperLib/Other/Delta.lean" in e for e in fast[0]), fast)

  def test_sparse_rename_of_module_imported_outside_cone_fails_dag(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = self._init_sparse_hub_repo(Path(tmp))
      _git(repo, "mv", "PaperLib/Algebra/Unused.lean", "PaperLib/Algebra/Renamed.lean")
      _git(repo, "commit", "-q", "-m", "rename module still imported outside the cone")

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run")
      self.assertNotEqual(res.returncode, 0)
      self.assertIn(
          "PaperLib/Other/Delta.lean: missing imported module `PaperLib.Algebra.Unused`",
          res.stderr,
      )

  def test_sparse_delete_passes_when_out_of_cone_importer_does_not_import_it(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = self._init_sparse_hub_repo(Path(tmp))
      # A comment mention and a longer module name sharing the prefix are not imports.
      _git(repo, "sparse-checkout", "disable")
      (repo / "PaperLib" / "Other" / "Delta.lean").write_text(
          "module\npublic import PaperLib.Algebra.UnusedMore\n-- see PaperLib.Algebra.Unused\n",
          encoding="utf-8",
      )
      (repo / "PaperLib" / "Algebra" / "UnusedMore.lean").write_text("module\n", encoding="utf-8")
      _git(repo, "add", "-A")
      _git(repo, "commit", "-q", "-m", "importer no longer imports Unused")
      _git(repo, "sparse-checkout", "init", "--cone")
      _git(repo, "sparse-checkout", "set", "PaperLib/Algebra", "scripts")
      _git(repo, "rm", "-q", "PaperLib/Algebra/Unused.lean")
      _git(repo, "commit", "-q", "-m", "delete unimported module")

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run")
      self.assertEqual(res.returncode, 0, res.stderr)
      self.assertEqual(
          reverse_cone_ci.sparse_importers_of_deleted(repo, ["PaperLib/Algebra/Unused.lean"]), []
      )

  def test_released_works_report_lists_importer_of_deleted_module(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      _git(repo, "rm", "-q", "PaperLib/Algebra/Unused.lean")
      _git(repo, "commit", "-q", "-m", "delete module no hub file imports")
      work = Path(tmp) / "formal-papers-2099" / "arxiv" / "w"
      _write(work / "formalization.yaml", 'status:\n  axioms:\n    - "propext"\n')
      _write(work / "lakefile.toml", '[[require]]\nname = "PaperLib"\nrev = "v4.36.0"\n')
      _write(work / "Papers" / "Main.lean", "import PaperLib.Algebra.Unused\n")
      summary = Path(tmp) / "summary.md"

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--dry-run",
                          "--released-works", str(work.parent.parent), "--released-works-summary", str(summary))
      self.assertEqual(res.returncode, 0, res.stderr)
      self.assertIn("would break on bump: 1", res.stdout)
      self.assertIn("1 released work(s) would break", res.stderr)
      self.assertIn("| `2099/arxiv/w` | `v4.36.0` | imports `PaperLib.Algebra.Unused`", summary.read_text())

  def test_released_works_needs_diff_base(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      res = self._run_cli(repo, "--dry-run", "--released-works", tmp)
      self.assertEqual(res.returncode, 2)
      self.assertIn("need --diff-base", res.stderr)

  def test_compute_targets_includes_reverse_cone_of_deleted_module_when_in_graph(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      file_set, _, rev, errs = reverse_cone_ci._scan_project_imports(repo)
      self.assertEqual(errs, [])
      targets, seed_mods = reverse_cone_ci.compute_targets(
          repo,
          file_set,
          rev,
          seeds=[],
          config_touched=False,
          deleted_lean=["PaperLib/Algebra/Alpha.lean"],
      )
      self.assertEqual(targets, ["PaperLib.Algebra.Beta", "PaperLib.Algebra.Gamma"])
      self.assertEqual(seed_mods, {"PaperLib.Algebra.Beta"})

      # Incremental hub DAG catches staged-only delete (file still on disk).
      fast = reverse_cone_ci.incremental_hub_dag_and_cone(
          repo,
          present_lean=[],
          added_lean=frozenset(),
          deleted_lean=["PaperLib/Algebra/Alpha.lean"],
      )
      self.assertIsNotNone(fast)
      dag_errs, _ = fast
      self.assertTrue(
          any("PaperLib/Algebra/Beta.lean: missing imported module" in e for e in dag_errs),
          dag_errs,
      )

      # Staged-only delete of an entire connected pair (`A` and `B`, where `B` imports `A`,
      # both still on disk, with `Gamma` still importing `B` -> only `Gamma` errors; deleting
      # all three produces zero errors).
      fast_all = reverse_cone_ci.incremental_hub_dag_and_cone(
          repo,
          present_lean=[],
          added_lean=frozenset(),
          deleted_lean=[
              "PaperLib/Algebra/Alpha.lean",
              "PaperLib/Algebra/Beta.lean",
              "PaperLib/Algebra/Gamma.lean",
          ],
      )
      self.assertEqual(fast_all, ([], []))

      fast_ab = reverse_cone_ci.incremental_hub_dag_and_cone(
          repo,
          present_lean=[],
          added_lean=frozenset(),
          deleted_lean=["PaperLib/Algebra/Alpha.lean", "PaperLib/Algebra/Beta.lean"],
      )
      self.assertIsNotNone(fast_ab)
      ab_errs, _ = fast_ab
      self.assertEqual(len(ab_errs), 1, ab_errs)
      self.assertIn("PaperLib/Algebra/Gamma.lean: missing imported module", ab_errs[0])

  def test_hub_config_only_edit_runs_bounded_smoke_lint_and_kernel_check(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_hub_repo(tmp_path)
      _write(repo / "lakefile.toml", 'name = "FormalPapers"\n# comment\n')
      _git(repo, "add", "lakefile.toml")
      _git(repo, "commit", "-q", "-m", "config tweak")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      # Must build PaperLib + 1 bounded smoke module (Alpha), NOT all 4 content modules.
      self.assertEqual(
          calls[0],
          "build --no-ansi -q PaperLib.Meta.Linters PaperLib PaperLib.Algebra.Alpha",
      )
      self.assertIn("exe runLinter --no-build PaperLib.Algebra.Alpha", calls)
      self.assertTrue(
          any(c.endswith("KernelCheck.lean --module PaperLib.Algebra.Alpha") for c in calls),
          calls,
      )
      self.assertFalse(any("PaperLib.Algebra.Beta" in c for c in calls), calls)

      # When `PaperLib/SmokeTest.lean` exists, config-only edits prefer it.
      _write(repo / "PaperLib/SmokeTest.lean", "module\n")
      file_set, _, rev, _ = reverse_cone_ci._scan_project_imports(repo)
      targets, seed_mods = reverse_cone_ci.compute_targets(
          repo, file_set, rev, [], config_touched=True
      )
      self.assertEqual(targets, ["PaperLib", "PaperLib.SmokeTest"])
      self.assertEqual(seed_mods, {"PaperLib.SmokeTest"})

  def test_hub_config_plus_lean_edit_preserves_reverse_cone_for_lint_and_kernel(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_hub_repo(tmp_path)
      _write(repo / "lakefile.toml", 'name = "FormalPapers"\n# comment\n')
      _write(repo / "PaperLib/Algebra/Beta.lean", "module\npublic import PaperLib.Algebra.Alpha\n\n")
      _git(repo, "add", "lakefile.toml", "PaperLib/Algebra/Beta.lean")
      _git(repo, "commit", "-q", "-m", "config and Beta edit")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertIn(
          "exe runLinter --no-build PaperLib.Algebra.Beta PaperLib.Algebra.Gamma",
          calls,
      )
      self.assertTrue(
          any(c.endswith("KernelCheck.lean --module PaperLib.Algebra.Beta") for c in calls),
          calls,
      )
      # Does not add unrelated Alpha smoke target when content targets are already present.
      self.assertFalse(any("PaperLib.Algebra.Alpha" in c for c in calls), calls)

  def test_hub_config_plus_meta_edit_still_runs_smoke_lint(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      file_set, _, rev, _ = reverse_cone_ci._scan_project_imports(repo)
      targets, seed_mods = reverse_cone_ci.compute_targets(
          repo,
          file_set,
          rev,
          seeds=["PaperLib/Meta/Linters.lean"],
          config_touched=True,
      )
      self.assertEqual(
          targets,
          ["PaperLib", "PaperLib.Meta.Linters", "PaperLib.Algebra.Alpha"],
      )
      self.assertIn("PaperLib.Algebra.Alpha", seed_mods)

  def test_sparse_hub_with_only_meta_files_handles_config_edit_cleanly(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = tmp_path / "sparse_hub"
      _write(repo / "PaperLib.lean", "module\n")
      _write(repo / "PaperLib/Meta/Linters.lean", "module\n")
      _write(repo / "lakefile.toml", 'name = "FormalPapers"\n')
      _git(repo, "init", "-q", "-b", "main")
      _git(repo, "config", "user.email", "test@example.com")
      _git(repo, "config", "user.name", "Test User")
      _git(repo, "add", "-A")
      _git(repo, "commit", "-q", "-m", "base")
      _write(repo / "lakefile.toml", 'name = "FormalPapers"\n# edit\n')
      _git(repo, "add", "lakefile.toml")
      _git(repo, "commit", "-q", "-m", "config edit")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      self.assertIn("no non-Meta content modules in scope to lint", res.stdout)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(calls, ["build --no-ansi -q PaperLib.Meta.Linters PaperLib"])

  def test_hub_config_plus_imported_meta_edit_bounds_kernel_check_to_one_module(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_hub_repo(tmp_path)
      _write(repo / "PaperLib/Meta/Megatheorem.lean", "module\n")
      _write(repo / "PaperLib/Algebra/Alpha.lean", "module\npublic import PaperLib.Meta.Megatheorem\n")
      _write(repo / "PaperLib/Algebra/Beta.lean", "module\npublic import PaperLib.Meta.Megatheorem\n")
      _write(repo / "PaperLib/Algebra/Gamma.lean", "module\npublic import PaperLib.Meta.Megatheorem\n")
      _git(repo, "add", "-A")
      _git(repo, "commit", "-q", "-m", "add Megatheorem importers")

      _write(repo / "lakefile.toml", 'name = "FormalPapers"\n# cfg\n')
      _write(repo / "PaperLib/Meta/Megatheorem.lean", "module\n-- edit\n")
      _git(repo, "add", "lakefile.toml", "PaperLib/Meta/Megatheorem.lean")
      _git(repo, "commit", "-q", "-m", "config plus imported Meta edit")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(repo, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      # runLinter covers the full content reverse cone of Megatheorem.lean.
      self.assertIn(
          "exe runLinter --no-build PaperLib.Algebra.Alpha PaperLib.Algebra.Beta PaperLib.Algebra.Gamma",
          calls,
      )
      # KernelCheck runs on exactly 1 bounded content module (neither 0 nor all 3).
      kernel_calls = [c for c in calls if "KernelCheck.lean" in c]
      self.assertEqual(len(kernel_calls), 1, kernel_calls)
      self.assertTrue(
          kernel_calls[0].endswith("KernelCheck.lean --module PaperLib.Algebra.Alpha"),
          kernel_calls,
      )

  def test_meta_prefix_helper_does_not_exclude_metamathematics(self) -> None:
    self.assertTrue(reverse_cone_ci._is_meta_module("PaperLib.Meta"))
    self.assertTrue(reverse_cone_ci._is_meta_module("PaperLib.Meta.Linters"))
    self.assertFalse(reverse_cone_ci._is_meta_module("PaperLib.Metamathematics.Basic"))
    self.assertTrue(reverse_cone_ci._is_lintable_module("PaperLib.Metamathematics.Basic"))
    self.assertFalse(reverse_cone_ci._is_lintable_module("PaperLib"))
    self.assertFalse(reverse_cone_ci._is_lintable_module("PaperLib.Meta"))

  def test_changed_files_since_handles_rename_copy_and_spaces(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_hub_repo(Path(tmp))
      spaced_old = "PaperLib/Algebra/Space Old.lean"
      spaced_new = "PaperLib/Algebra/Space New.lean"
      copied_new = "PaperLib/Algebra/Copy Target.lean"
      _write(repo / spaced_old, "module\n")
      _git(repo, "add", spaced_old)
      _git(repo, "commit", "-q", "-m", "add spaced file")

      _git(repo, "mv", spaced_old, spaced_new)
      _git(repo, "commit", "-q", "-m", "rename spaced file")
      changed, cfg, deleted = reverse_cone_ci.changed_files_since(repo, "HEAD~1")
      self.assertEqual(changed, [spaced_new])
      self.assertFalse(cfg)
      self.assertEqual(deleted, [spaced_old])

      # Also cover `C100` copy + `R100` rename + config file via NUL-delimited diff output.
      _write(repo / copied_new, "module\n")
      fake_stdout = (
          b"R100\x00" + spaced_old.encode() + b"\x00" + spaced_new.encode() + b"\x00"
          b"C100\x00PaperLib/Algebra/Alpha.lean\x00" + copied_new.encode() + b"\x00"
          b"M\x00lakefile.toml\x00"
      )
      fake_res = subprocess.CompletedProcess(args=[], returncode=0, stdout=fake_stdout, stderr=b"")
      with unittest.mock.patch.object(reverse_cone_ci.subprocess, "run", return_value=fake_res):
        changed2, cfg2, deleted2 = reverse_cone_ci.changed_files_since(repo, "HEAD~1")
      self.assertEqual(changed2, sorted([spaced_new, copied_new]))
      self.assertTrue(cfg2)
      self.assertEqual(deleted2, [spaced_old])

  def test_standalone_paper_config_edit_without_local_meta_dir(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      pkg = tmp_path / "work"
      _write(pkg / "formalization.yaml", "schema_version: '0.4'\n")
      _write(pkg / "lakefile.toml", 'name = "demo"\n')
      _write(pkg / "Papers/demo/Defs.lean", "module\n")
      _write(pkg / "Papers/demo/Main.lean", "module\npublic import Papers.demo.Defs\n")
      _git(pkg, "init", "-q", "-b", "main")
      _git(pkg, "config", "user.email", "test@example.com")
      _git(pkg, "config", "user.name", "Test User")
      _git(pkg, "add", "-A")
      _git(pkg, "commit", "-q", "-m", "base")
      _write(pkg / "lean-toolchain", "leanprover/lean4:v4.36.0\n")
      _git(pkg, "add", "lean-toolchain")
      _git(pkg, "commit", "-q", "-m", "touch toolchain")

      log_file = tmp_path / "lake.log"
      fake_bin = tmp_path / "bin"
      _make_fake_lake(fake_bin, log_file)

      res = self._run_cli(pkg, "--diff-base", "HEAD~1", "--execute", env_path=fake_bin)
      self.assertEqual(res.returncode, 0, res.stderr)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(calls[0], "build --no-ansi -q Papers.demo.Defs Papers.demo.Main")
      self.assertIn("exe runLinter --no-build Papers.demo.Defs Papers.demo.Main", calls)

  def test_standalone_paper_ignores_symlinked_scripts_dir(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      tooling = tmp_path / "tooling"
      _write(tooling / "scripts/pre_commit.py", "# stub\n")
      _write(tooling / "scripts/KernelCheck.lean", "-- stub\n")
      pkg = tmp_path / "work"
      _write(pkg / "formalization.yaml", "schema_version: '0.4'\n")
      _write(pkg / "lakefile.toml", 'name = "demo"\n')
      _write(pkg / "Papers/demo/Defs.lean", "module\n")
      _write(pkg / "Papers/demo/Main.lean", "module\npublic import Papers.demo.Defs\n")
      (pkg / "scripts").symlink_to(tooling / "scripts")

      self.assertTrue(reverse_cone_ci.is_standalone_paper(pkg))
      self.assertEqual(
          reverse_cone_ci.collect_project_lean_files(pkg),
          ["Papers/demo/Defs.lean", "Papers/demo/Main.lean"],
      )
      self.assertFalse(
          reverse_cone_ci.is_project_lean("scripts/KernelCheck.lean", standalone=True)
      )


if __name__ == "__main__":
  unittest.main()
