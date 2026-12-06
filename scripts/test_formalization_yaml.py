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

"""Unit and regression tests for `scripts/formalization_yaml.py` (`v0.4`)."""

from __future__ import annotations

import copy
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import formalization_yaml as fy  # noqa: E402


class FormalizationYamlManifestTest(unittest.TestCase):
  """Tests root/work manifests, schema & license rules, merge, Lean sync, and CLI."""

  def test_root_manifest_passes_and_follows_conventions(self) -> None:
    root_fyaml = REPO_ROOT / "formalization.yaml"
    doc, errs = fy.validate_formalization_yaml_file(root_fyaml)
    self.assertEqual(errs, [])
    assert doc is not None
    self.assertEqual(fy.validate_against_official_v04_schema(doc), [])
    self.assertEqual(doc["automation"]["methods"][0].get("models"), ["Gemini 4"])
    self.assertNotIn("notes", doc["automation"])
    self.assertNotIn("notes", doc["review"])
    self.assertNotIn("axioms", doc["status"])
    self.assertEqual(doc["review"], {"status": "agent-reviewed"})

    # Non-root paper manifests MUST NOT accept `type: literature`.
    bad_paper = fy.build_formalization_record(
        slug="arxiv-2501.00001",
        title="Paper Title",
        authors=["Ada Lovelace"],
        raw_license="CC-BY-4.0",
        arxiv_id="2501.00001",
        submitted_date="2025-01-01",
        source_type="article",
    )
    bad_paper["sources"][0]["type"] = "literature"
    paper_errs = fy.validate_formalization_yaml(bad_paper)
    self.assertTrue(any("sources[0].type" in e for e in paper_errs), paper_errs)

  def test_status_axioms_validation_and_per_result_rejection(self) -> None:
    base = fy.build_formalization_record(
        slug="arxiv-2501.00002",
        title="Paper-Level Status Axioms",
        authors=["Emmy Noether"],
        raw_license="CC0-1.0",
        arxiv_id="2501.00002",
        submitted_date="2025-01-02",
    )
    self.assertNotIn("axioms", base["status"])
    self.assertEqual(fy.validate_formalization_yaml(base), [])

    for valid_axioms in (
        [],
        ["propext", "Quot.sound"],
        [
            "propext",
            "Classical.choice",
            "Quot.sound",
            "PaperLib.Analysis.L₂.thm₁",
            "PaperLib.NumberTheory.Faltings.faltings_mordell",
            "RiemannZeta.re_eq_half_of_eq_zero",
        ],
    ):
      with_status_ax = copy.deepcopy(base)
      with_status_ax["status"]["axioms"] = valid_axioms
      self.assertEqual(fy.validate_against_official_v04_schema(with_status_ax), [])
      self.assertEqual(fy.validate_formalization_yaml(with_status_ax), [])
      round_tripped = fy.load_formalization_yaml(fy.dump_formalization_yaml(with_status_ax))
      self.assertEqual(round_tripped["status"]["axioms"], valid_axioms)

    # Repo-root PaperLib manifest still rejects `status.axioms`.
    root_doc = fy.load_formalization_yaml((REPO_ROOT / "formalization.yaml").read_text("utf-8"))
    root_doc["status"]["axioms"] = ["propext"]
    root_errs = fy.validate_formalization_yaml(root_doc, is_root=True)
    self.assertTrue(any("$.status.axioms" in e for e in root_errs), root_errs)

    for bad_axioms in (
        "propext",
        [""],
        [" propext"],
        ["propext", "propext"],
        ["sorryAx"],
        ["Lean.ofReduceBool"],
        ["Lean.trustCompiler"],
        ["_private.PaperLib.Foo.0.PaperLib.Foo.bar.megatheoremAx"],
        ["PaperLib.Foo.bar.megatheoremAx"],
        ["Papers.arxiv_2501_00002.helper"],
        ["PaperLib.Meta.megatheorem"],
        ["_root_.PaperLib.Foo.bar"],
        ["unqualified_axiom"],
    ):
      bad_doc = copy.deepcopy(base)
      bad_doc["status"]["axioms"] = bad_axioms
      bad_errs = fy.validate_formalization_yaml(bad_doc)
      self.assertTrue(any("$.status.axioms" in e for e in bad_errs), (bad_axioms, bad_errs))

    with_mr_ax = copy.deepcopy(base)
    with_mr_ax["status"]["axioms"] = ["propext"]
    with_mr_ax["status"]["main_results"] = [{
        "declaration": "Papers.arxiv_2501_00002.main_thm",
        "file": "Papers/arxiv_2501_00002/Main.lean",
        "sorry_count": 0,
        "axioms": ["propext"],
    }]
    mr_schema_errs = fy.validate_against_official_v04_schema(with_mr_ax)
    self.assertTrue(any("main_results[0]" in e for e in mr_schema_errs), mr_schema_errs)
    mr_val_errs = fy.validate_formalization_yaml(with_mr_ax)
    self.assertTrue(any("$.status.main_results[0].axioms" in e for e in mr_val_errs), mr_val_errs)

    # `merge_curated_formalization_fields` strips stale `status.axioms` and per-result `axioms`.
    merged = fy.merge_curated_formalization_fields(base, with_mr_ax)
    self.assertNotIn("axioms", merged["status"])
    self.assertNotIn("axioms", merged["status"]["main_results"][0])
    self.assertEqual(fy.validate_formalization_yaml(merged), [])

    # Preserves curated external contributor project.name, project.authors, and automation.
    ext = copy.deepcopy(base)
    ext["project"]["name"] = "arxiv-2501.00102"
    ext["project"]["authors"] = ["External Contributor"]
    ext["automation"] = {"methods": [{"method": "autonomous"}]}
    merged_ext = fy.merge_curated_formalization_fields(base, ext)
    self.assertEqual(merged_ext["project"]["name"], "arxiv-2501.00102")
    self.assertEqual(merged_ext["project"]["authors"], ["External Contributor"])
    self.assertEqual(merged_ext["automation"], {"methods": [{"method": "autonomous"}]})

  def test_standalone_period_repo_work_manifest_not_classified_as_root(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      work_dir = Path(td) / "formal-papers-2025" / "arxiv" / "2501.00102"
      (work_dir / "Papers" / "arxiv_2501_00102").mkdir(parents=True)
      (work_dir / "lakefile.toml").write_text('name = "arxiv-2501-00102"\n', encoding="utf-8")
      rec = fy.build_formalization_record(
          slug="arxiv-2501.00102",
          project_name="arxiv-2501.00102",
          title="Standalone Period Package",
          authors=["Ada Lovelace"],
          raw_license="CC-BY-4.0",
          arxiv_id="2501.00102",
          submitted_date="2025-01-09",
      )
      fyaml = work_dir / "formalization.yaml"
      fyaml.write_text(fy.dump_formalization_yaml(rec), encoding="utf-8")
      self.assertEqual(fy.validate_formalization_yaml_file(fyaml)[1], [])

      bad_lit = copy.deepcopy(rec)
      bad_lit["sources"][0]["type"] = "literature"
      fyaml.write_text(fy.dump_formalization_yaml(bad_lit, validate=False), encoding="utf-8")
      _, lit_errs = fy.validate_formalization_yaml_file(fyaml)
      self.assertTrue(any("$.sources[0].type" in e for e in lit_errs), lit_errs)

      spoof = copy.deepcopy(bad_lit)
      spoof["project"]["name"] = "PaperLib"
      fyaml.write_text(fy.dump_formalization_yaml(spoof, validate=False), encoding="utf-8")
      _, spoof_errs = fy.validate_formalization_yaml_file(fyaml)
      self.assertTrue(any("$.sources[0].type" in e for e in spoof_errs), spoof_errs)

      lib_root = Path(td) / "paperlib-root"
      lib_root.mkdir()
      (lib_root / "PaperLib.lean").write_text("module\n", encoding="utf-8")
      (lib_root / "formalization.yaml").write_bytes((REPO_ROOT / "formalization.yaml").read_bytes())
      self.assertEqual(fy.validate_formalization_yaml_file(lib_root / "formalization.yaml")[1], [])

  def test_lean_sorry_sync_intake_license_and_validate_cli(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      slug = "arxiv-2502.00001"
      pdir = repo / "Papers" / slug
      pdir.mkdir(parents=True)
      (pdir / "Main.lean").write_text("module\npublic theorem ok : True := trivial\n", encoding="utf-8")
      rec = fy.build_formalization_record(
          slug=slug,
          title="Verified Paper",
          authors=["Carl Gauss"],
          raw_license="CC-BY-4.0",
          arxiv_id="2502.00001",
          submitted_date="2025-02-01",
      )
      fyaml = pdir / "formalization.yaml"
      fyaml.write_text(fy.dump_formalization_yaml(rec), encoding="utf-8")

      with mock.patch("sys.stdout", io.StringIO()), mock.patch("sys.stderr", io.StringIO()):
        self.assertEqual(fy._cli_main(["validate", str(fyaml)]), 0)
        self.assertEqual(fy._cli_main(["validate", "--repo-root", str(repo), str(fyaml)]), 0)

      # `sorry` in Lean source fails both `check_paper_manifest_lean_sync` and `validate --repo-root`.
      (pdir / "Main.lean").write_text(
          "module\npublic theorem broken : True := by sorry\n", encoding="utf-8"
      )
      sync_errs = fy.check_paper_manifest_lean_sync(repo, slug)
      self.assertTrue(any("SORRY_COUNT_MISMATCH" in e for e in sync_errs), sync_errs)
      with mock.patch("sys.stdout", io.StringIO()), mock.patch("sys.stderr", io.StringIO()):
        self.assertEqual(fy._cli_main(["validate", "--repo-root", str(repo), str(fyaml)]), 1)

      # Disallowed NonCommercial license rejected when `require_intake_license=True`.
      nc = copy.deepcopy(rec)
      nc["sources"][0]["license"] = "CC-BY-NC-4.0"
      nc["sources"][0]["license_url"] = "https://creativecommons.org/licenses/by-nc/4.0/"
      fyaml.write_text(fy.dump_formalization_yaml(nc), encoding="utf-8")
      _, nc_errs = fy.validate_formalization_yaml_file(fyaml, require_intake_license=True)
      self.assertTrue(any("disallowed" in e for e in nc_errs), nc_errs)


  def test_doi_fallback_url_keeps_full_doi(self) -> None:
    rec = fy.build_formalization_record(
        slug="dusart-2018",
        title="Explicit estimates of some functions over primes",
        authors=["Pierre Dusart"],
        raw_license="CC-BY-4.0",
        source_category="journals",
        year=2018,
        doi="https://doi.org/10.1007/s11139-016-9839-4",
    )
    self.assertEqual(rec["sources"][0]["url"], "https://doi.org/10.1007/s11139-016-9839-4")

  def test_historical_bce_and_pre1500_years(self) -> None:
    rec = fy.build_formalization_record(
        slug="euclid-elements-ix-20",
        title="Elements, Book IX, Proposition 20",
        authors=["Euclid"],
        raw_license="LicenseRef-PublicDomain",
        source_type="book",
        source_category="books",
        year=-300,
    )
    self.assertEqual(rec["sources"][0]["year"], -300)
    self.assertEqual(fy.validate_formalization_yaml(rec), [])

    # Year 0 is rejected (no historical year 0).
    rec_zero = copy.deepcopy(rec)
    rec_zero["sources"][0]["year"] = 0
    zero_errs = fy.validate_formalization_yaml(rec_zero)
    self.assertTrue(any("out of valid range" in e for e in zero_errs), zero_errs)

    # Below MIN_SOURCE_YEAR is rejected.
    rec_old = copy.deepcopy(rec)
    rec_old["sources"][0]["year"] = fy.MIN_SOURCE_YEAR - 1
    old_errs = fy.validate_formalization_yaml(rec_old)
    self.assertTrue(any("out of valid range" in e for e in old_errs), old_errs)

    # Modern ISO date fields remain bounded by MIN_ISO_DATE_YEAR (1500).
    self.assertFalse(fy._is_valid_iso_date("0001-01-01"))
    self.assertFalse(fy._is_valid_iso_date("1499-12-31"))
    self.assertTrue(fy._is_valid_iso_date("1500-01-01"))

  def test_rejects_prompt_leak_and_errata_md_in_yaml_strings(self) -> None:
    base = fy.build_formalization_record(
        slug="arxiv-2501.00099",
        title="Hygiene Test",
        authors=["Ada Lovelace"],
        raw_license="CC-BY-4.0",
        arxiv_id="2501.00099",
        arxiv_version="v1",
        submitted_date="2025-01-10",
    )
    for bad_txt in ("See ERRATA.md for details.", "Case-1 discrepancy repaired locally."):
      doc = copy.deepcopy(base)
      doc["project"]["description"] = bad_txt
      errs = fy.validate_formalization_yaml(doc)
      self.assertTrue(any("LEGACY_OR_INTERNAL_PROSE" in e for e in errs), (bad_txt, errs))

if __name__ == "__main__":
  unittest.main()
