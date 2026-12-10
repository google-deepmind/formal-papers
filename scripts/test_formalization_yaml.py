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
import os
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
        arxiv_version="v1",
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
        arxiv_version="v1",
        submitted_date="2025-01-02",
    )
    self.assertNotIn("axioms", base["status"])
    self.assertEqual(fy.validate_formalization_yaml(base), [])

    # arXiv sources MUST carry `arxiv_version: "v<N>"` (and agree with any versioned URL/ID).
    no_ver = copy.deepcopy(base)
    del no_ver["sources"][0]["arxiv_version"]
    no_ver_errs = fy.validate_formalization_yaml(no_ver)
    self.assertTrue(any("sources[0].arxiv_version: required" in e for e in no_ver_errs), no_ver_errs)

    cat_only_no_ver = copy.deepcopy(no_ver)
    cat_only_no_ver["sources"][0].pop("arxiv", None)
    cat_only_no_ver["sources"][0]["id"] = "paper-2501-00002"
    cat_only_no_ver["sources"][0]["url"] = "https://example.org/paper"
    cat_only_no_ver["sources"][0]["source_category"] = "arxiv"
    cat_errs = fy.validate_formalization_yaml(cat_only_no_ver)
    self.assertTrue(any("sources[0].arxiv_version: required" in e for e in cat_errs), cat_errs)

    url_skew = copy.deepcopy(base)
    url_skew["sources"][0]["url"] = "https://arxiv.org/abs/2501.00002v3"
    skew_errs = fy.validate_formalization_yaml(url_skew)
    self.assertTrue(any("sources[0].url" in e and "conflicts" in e for e in skew_errs), skew_errs)

    with self.assertRaises(fy.FormalizationYamlError):
      fy.build_formalization_record(
          slug="arxiv-2501.00002",
          title="Unversioned Attempt",
          authors=["Emmy Noether"],
          raw_license="CC0-1.0",
          arxiv_id="2501.00002",
          submitted_date="2025-01-02",
      )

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
          arxiv_version="v1",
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
          arxiv_version="v1",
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
      self.assertTrue(
          any(f"Papers/{slug}/Main.lean:2" in e for e in sync_errs), sync_errs
      )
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

  def test_stamp_and_parse_status_axioms_matches_copybara(self) -> None:
    rec = fy.build_formalization_record(
        slug="arxiv-2501.00099",
        title="Axiom Stamp Test",
        authors=["Ada Lovelace"],
        raw_license="CC-BY-4.0",
        arxiv_id="2501.00099",
        arxiv_version="v1",
        submitted_date="2025-01-10",
    )
    sample = fy.dump_formalization_yaml(rec)
    # Empty axiom list -> `  axioms: []`.
    empty_txt = fy.stamp_status_axioms_text(sample, [])
    self.assertIn("\n  axioms: []\n  sorry_count: 0\n", empty_txt)
    self.assertRegex(empty_txt, fy.COPYBARA_STATUS_AXIOMS_RE)
    empty_doc = fy.load_formalization_yaml(empty_txt)
    self.assertEqual(empty_doc["status"]["axioms"], [])
    self.assertEqual(fy.validate_formalization_yaml(empty_doc), [])

    # Multi-wave `axioms-used:` union orders foundational axioms first and strips `.megatheoremAx`.
    used = fy.parse_axioms_used_output(
        'axioms-used: ["Quot.sound","PaperLib.Analysis.Foo.mega_thm.megatheoremAx"]\n'
        'axioms-used: ["propext","Classical.choice","Quot.sound"]\n'
    )
    self.assertEqual(
        used,
        ["propext", "Classical.choice", "Quot.sound", "PaperLib.Analysis.Foo.mega_thm"],
    )
    full_txt = fy.stamp_status_axioms_text(empty_txt, used or [])
    self.assertIn(
        "\n  axioms:\n    - propext\n    - Classical.choice\n"
        "    - Quot.sound\n    - PaperLib.Analysis.Foo.mega_thm\n  sorry_count: 0\n",
        full_txt,
    )
    self.assertRegex(full_txt, fy.COPYBARA_STATUS_AXIOMS_RE)
    full_doc = fy.load_formalization_yaml(full_txt)
    self.assertEqual(full_doc["status"]["axioms"], used)
    self.assertEqual(fy.validate_formalization_yaml(full_doc), [])

    # Rejects disallowed axioms.
    for bad in (["sorryAx"], ["_private.Foo.0.bar"], ["Papers.demo.ax"]):
      with self.assertRaises(ValueError):
        fy.canonicalize_status_axioms(bad)

  def test_arxiv_category_validation(self) -> None:
    base = fy.build_formalization_record(
        slug="arxiv-2106.01319",
        title="Category Validation Test",
        authors=["Example Author"],
        raw_license="CC-BY-4.0",
        arxiv_id="2106.01319",
        arxiv_version="v1",
        submitted_date="2021-05-29",
        arxiv_categories=["math.GM", "quant-ph", "alg-geom"],
    )
    self.assertEqual(fy.validate_formalization_yaml(base), [])

    for bad_cat in ("arxiv", "hep-th.XX"):
      bad_cls = copy.deepcopy(base)
      bad_cls["classification"] = {"arxiv": [bad_cat]}
      cls_errs = fy.validate_formalization_yaml(bad_cls)
      self.assertTrue(any("$.classification.arxiv[0]" in e for e in cls_errs), (bad_cat, cls_errs))

  def test_arxiv_version_parity_across_yaml_readme_and_lean(self) -> None:
    base = fy.build_formalization_record(
        slug="arxiv-2501.00102",
        project_name="arxiv-2501.00102",
        title="Revision Parity Theorem",
        authors=["Ada Lovelace"],
        raw_license="CC-BY-4.0",
        arxiv_id="2501.00102",
        arxiv_version="v2",
        url="https://arxiv.org/abs/2501.00102v2",
        submitted_date="2025-01-08",
    )
    self.assertEqual(fy.validate_formalization_yaml(base), [])

    # Intra-YAML parity: URL-shaped `id`, `url`, `v0`, dotted legacy archives, and background sources.
    for mut_field, mut_val in (
        ("url", "https://arxiv.org/abs/2501.00102v1"),
        ("id", "https://arxiv.org/abs/2501.00102v1"),
        ("id", "arxiv:2501.00102v1"),
        ("url", "https://www.arxiv.org/abs/2501.00102v3"),
        ("url", "https://arxiv.org/abs/2501.00102v0"),
    ):
      with self.subTest(mut_field=mut_field, mut_val=mut_val):
        bad = copy.deepcopy(base)
        bad["sources"][0][mut_field] = mut_val
        errs = fy.validate_formalization_yaml(bad)
        self.assertTrue(any("ARXIV_VERSION_MISMATCH" in e for e in errs), errs)

    # Invalid `sources[*].arxiv_version` must fail closed in standalone consistency checks
    # even when `id`/`url` are unversioned, without duplicating line-1805 schema errors.
    for bad_av in ("v0", "v02", "V2", 2, None, ""):
      with self.subTest(bad_arxiv_version=bad_av):
        bad = copy.deepcopy(base)
        bad["sources"][0]["arxiv_version"] = bad_av
        bad["sources"][0]["url"] = "https://arxiv.org/abs/2501.00102"
        bad["sources"][0]["id"] = "arxiv:2501.00102"
        c_errs = fy.check_formalization_yaml_arxiv_version_consistency(bad)
        self.assertTrue(
            any("sources[0].arxiv_version" in e and "ARXIV_VERSION_MISMATCH" in e for e in c_errs),
            c_errs,
        )
        v_errs = fy.validate_formalization_yaml(bad)
        av_errs = [e for e in v_errs if "sources[0].arxiv_version" in e]
        self.assertEqual(len(av_errs), 1, v_errs)

    # `sources[*].arxiv` trailing `v<N>`: conflicts with `arxiv_version` or `url`,
    # and invalid suffixes (`v0`, `v02`) fail closed without duplicating line-1805 schema errors.
    ax_vs_av = copy.deepcopy(base)
    ax_vs_av["sources"][0]["arxiv"] = "2501.00102v1"
    for checker in (
        fy.check_formalization_yaml_arxiv_version_consistency,
        fy.validate_formalization_yaml,
    ):
      c_errs = checker(ax_vs_av)
      self.assertTrue(
          any("sources[0].arxiv" in e and "ARXIV_VERSION_MISMATCH" in e for e in c_errs),
          c_errs,
      )

    ax_vs_url = copy.deepcopy(base)
    ax_vs_url["sources"][0]["relationship"] = "background"
    ax_vs_url["sources"][0].pop("arxiv_version", None)
    ax_vs_url["sources"][0]["id"] = "arxiv:2501.00102"
    ax_vs_url["sources"][0]["url"] = "https://arxiv.org/abs/2501.00102v2"
    ax_vs_url["sources"][0]["arxiv"] = "2501.00102v1"
    for checker in (
        fy.check_formalization_yaml_arxiv_version_consistency,
        fy.validate_formalization_yaml,
    ):
      c_errs = checker(ax_vs_url)
      self.assertTrue(
          any("sources[0].arxiv" in e and "ARXIV_VERSION_MISMATCH" in e for e in c_errs),
          c_errs,
      )

    for bad_ax in ("2501.00102v0", "2501.00102v02"):
      with self.subTest(bad_arxiv_suffix=bad_ax):
        bad = copy.deepcopy(base)
        bad["sources"][0]["arxiv"] = bad_ax
        c_errs = fy.check_formalization_yaml_arxiv_version_consistency(bad)
        self.assertTrue(
            any("sources[0].arxiv" in e and "ARXIV_VERSION_MISMATCH" in e for e in c_errs),
            c_errs,
        )
        v_errs = fy.validate_formalization_yaml(bad)
        ax_errs = [e for e in v_errs if "sources[0].arxiv:" in e]
        self.assertEqual(len(ax_errs), 1, v_errs)

    # Legacy dotted archive with `www.arxiv.org` also enforces `vN` parity.
    legacy = fy.build_formalization_record(
        slug="arxiv-math.AG-0601001",
        title="Legacy Archive Paper",
        authors=["Alexander Grothendieck"],
        raw_license="CC-BY-4.0",
        arxiv_id="math.AG/0601001",
        arxiv_version="v2",
        url="https://www.arxiv.org/abs/math.AG/0601001v2",
        submitted_date="2006-01-02",
    )
    self.assertEqual(fy.validate_formalization_yaml(legacy), [])
    legacy_bad = copy.deepcopy(legacy)
    legacy_bad["sources"][0]["url"] = "https://www.arxiv.org/abs/math.AG/0601001v1"
    self.assertTrue(
        any("ARXIV_VERSION_MISMATCH" in e for e in fy.validate_formalization_yaml(legacy_bad))
    )

    # Background arXiv source without `arxiv_version` passes unless `id` and `url` disagree.
    bg_src = copy.deepcopy(base["sources"][0])
    bg_src["relationship"] = "background"
    bg_src.pop("arxiv_version", None)
    bg_src["id"] = "arxiv:2501.00102"
    bg_src["url"] = "https://arxiv.org/abs/2501.00102"
    with_bg = copy.deepcopy(base)
    with_bg["sources"].append(bg_src)
    self.assertEqual(fy.validate_formalization_yaml(with_bg), [])

    with_bg_skew = copy.deepcopy(with_bg)
    with_bg_skew["sources"][1]["id"] = "arxiv:2501.00102v1"
    with_bg_skew["sources"][1]["url"] = "https://arxiv.org/abs/2501.00102v2"
    bg_errs = fy.validate_formalization_yaml(with_bg_skew)
    self.assertTrue(
        any("sources[1].url" in e and "ARXIV_VERSION_MISMATCH" in e for e in bg_errs),
        bg_errs,
    )

    # README parity: matching v2, unversioned refs, and notes discussing v1 all pass.
    matching_readme = (
        "# Formalization of `arXiv:2501.00102v2`\n\n"
        "> This formalization is of v2 of the paper on arXiv — see "
        "[`formalization.yaml`](formalization.yaml) for details.\n\n"
        "## Source & Attribution\n\n"
        "- **Source**: https://arxiv.org/abs/2501.00102 (`arXiv:2501.00102v2`)\n\n"
        "## Formalization Notes\n\n"
        "Unlike `arXiv:2501.00102v1`, Theorem 2 in `v2` adds a positivity hypothesis.\n"
    )
    self.assertEqual(fy.check_readme_arxiv_version_parity(matching_readme, base), [])

    unversioned_readme = (
        "# Formalization of `arXiv:2501.00102`\n\n"
        "## Source & Attribution\n\n"
        "- **Source**: https://arxiv.org/abs/2501.00102 (`arXiv:2501.00102`)\n"
    )
    self.assertEqual(fy.check_readme_arxiv_version_parity(unversioned_readme, base), [])

    # Mismatched v1 in opening header, version notice, or `## Source & Attribution` fails.
    for label, bad_readme in (
        ("opening_h1", "# Formalization of `arXiv:2501.00102v1`\n\n## Overview\n"),
        (
            "opening_notice",
            "# Formalization\n\n"
            "> This formalization is of v1 of the paper on arXiv — see "
            "[`formalization.yaml`](formalization.yaml) for details.\n",
        ),
        (
            "source_attr_url",
            "# Formalization\n\n## Source & Attribution\n\n"
            "- **Source**: https://arxiv.org/abs/2501.00102v1\n",
        ),
        (
            "source_attr_tag",
            "# Formalization\n\n## Source & Attribution\n\n"
            "- **Source**: https://arxiv.org/abs/2501.00102 (`arXiv:2501.00102v1`)\n",
        ),
        (
            "inline_triple_backtick_col0_opening",
            "# Formalization\n\n```arXiv:2501.00102v1```\n\n## Overview\n",
        ),
        (
            "inline_triple_backtick_col0_attr",
            "# Formalization\n\n## Source & Attribution\n\n"
            "```arXiv:2501.00102v1```\n",
        ),
        (
            "after_closed_fence_in_attr",
            "# Formalization\n\n## Source & Attribution\n\n"
            "```text\nignore arXiv:2501.00102v1 inside fence\n```   \n"
            "- **Source**: `arXiv:2501.00102v1`\n",
        ),
    ):
      with self.subTest(readme_case=label):
        r_errs = fy.check_readme_arxiv_version_parity(bad_readme, base)
        self.assertTrue(any("ARXIV_VERSION_MISMATCH" in e and "'v1'" in e for e in r_errs), r_errs)

    # CommonMark fenced code blocks ignore inner `v1` references, including lines with
    # non-empty info text after backticks (which must NOT close an open fence).
    fenced_ok_readme = (
        "# Formalization of `arXiv:2501.00102v2`\n\n"
        "```markdown\n"
        "```python\n"
        "arXiv:2501.00102v1\n"
        "```not-a-closing-fence\n"
        "https://arxiv.org/abs/2501.00102v1\n"
        "```\n\n"
        "## Source & Attribution\n\n"
        "~~~\n"
        "~~~ still open\n"
        "arXiv:2501.00102v1\n"
        "~~~\n"
        "- **Source**: https://arxiv.org/abs/2501.00102v2\n"
    )
    self.assertEqual(fy.check_readme_arxiv_version_parity(fenced_ok_readme, base), [])

    # Version pinned only in `sources[0].url` (when `arxiv_version` is absent) still checks parity.
    url_only_pinned = copy.deepcopy(base)
    del url_only_pinned["sources"][0]["arxiv_version"]
    self.assertTrue(
        any(
            "ARXIV_VERSION_MISMATCH" in e
            for e in fy.check_readme_arxiv_version_parity(
                "# Formalization of `arXiv:2501.00102v1`\n", url_only_pinned
            )
        )
    )

    # Lean attribution header parity: matching (including line-wrapped `(v2)`), unversioned,
    # non-attribution body comments pass; mismatched v1 in pre/post-module headers fails.
    wrapped_ok_lean = (
        "module\n\n"
        "/- Source paper attribution (adapted work):\n"
        "   Adapted (AI-generated Lean 4 formalization) from: Ada Lovelace, \"Title\", arXiv:2501.00102\n"
        "   (v2), https://arxiv.org/abs/2501.00102. Licensed under CC BY 4.0.\n"
        "-/\n\n"
        "/-!\n# Main\nNote: `arXiv:2501.00102v1` omitted a hypothesis fixed in v2.\n-/\n"
        "public theorem ok : True := trivial\n"
    )
    self.assertEqual(fy.check_lean_arxiv_version_parity(wrapped_ok_lean, base), [])

    unversioned_lean = (
        "module\n\n"
        "/- Source paper attribution (adapted work):\n"
        "   Adapted from: Ada Lovelace, arXiv:2501.00102, https://arxiv.org/abs/2501.00102.\n"
        "-/\n"
    )
    self.assertEqual(fy.check_lean_arxiv_version_parity(unversioned_lean, base), [])

    for label, bad_lean in (
        (
            "wrapped_paren_v1",
            "module\n\n"
            "/- Source paper attribution (adapted work):\n"
            "   Adapted from: Ada Lovelace, arXiv:2501.00102\n"
            "   (v1), https://arxiv.org/abs/2501.00102.\n"
            "-/\n",
        ),
        (
            "pre_module_url_v1",
            "/-\nCopyright (c) 2025 Ada Lovelace. Adapted from\n"
            "https://arxiv.org/abs/2501.00102v1 under CC BY 4.0.\n-/\nmodule\n",
        ),
        (
            "mod_doc_cc_by_v1",
            "module\n\n/-!\nSource paper attribution: adapted from `arXiv:2501.00102v1` "
            "(https://creativecommons.org/licenses/by/4.0/).\n-/\n",
        ),
        (
            "post_preamble_cc_by_hyphen_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "/- Licensed under CC-BY 4.0; source: arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
        (
            "post_preamble_cc_by_space_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "/- Licensed under CC BY 4.0; source: arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
        (
            "post_preamble_cc0_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "/- Released under CC0 1.0; source: arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
        (
            "post_preamble_public_domain_dedication_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "/- Public Domain Dedication; source: arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
        (
            "post_preamble_multispace_adapted_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "/- Adapted\t  from arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
        (
            "post_imports_plain_copyright_header_v1",
            "module\n"
            "public import Mathlib.Data.Nat.Basic\n"
            "import PaperLib.Demo\n\n"
            "/- Copyright (c) 2025 Ada Lovelace. arXiv:2501.00102v1. -/\n\n"
            "public theorem ok : True := trivial\n",
        ),
        (
            "prelude_post_imports_plain_copyright_header_v1",
            "prelude\n"
            "import Init.Prelude\n\n"
            "/- Copyright (c) 2025 Ada Lovelace. arXiv:2501.00102v1. -/\n\n"
            "def ok : Unit := ()\n",
        ),
        (
            "post_preamble_after_escaped_quote_char_literal_v1",
            "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
            "def q1 : Char := '\\\"'\n"
            "def q2 : Char := '\"'\n"
            "/- Licensed under CC-BY 4.0; source: arXiv:2501.00102v1. -/\n"
            "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n",
        ),
    ):
      with self.subTest(lean_case=label):
        l_errs = fy.check_lean_arxiv_version_parity(
            bad_lean, base, lean_label="Papers/arxiv_2501_00102/Main.lean"
        )
        self.assertTrue(
            any("ARXIV_VERSION_MISMATCH" in e and "'v1'" in e for e in l_errs), l_errs
        )

    # Real string literals containing attribution text remain ignored in Phase 2.
    string_literal_ok_lean = (
        "module\n\npublic section\nnamespace Papers.arxiv_2501_00102\n"
        'def msg : String := "/- Licensed under CC-BY 4.0; source: arXiv:2501.00102v1. -/"\n'
        "public theorem ok : True := trivial\nend Papers.arxiv_2501_00102\n"
    )
    self.assertEqual(
        fy.check_lean_arxiv_version_parity(
            string_literal_ok_lean, base, lean_label="Papers/arxiv_2501_00102/Main.lean"
        ),
        [],
    )

    # Multi-source manifests: (a) two primary arXiv sources; (b) primary + background with
    # distinct versions.
    second_primary = fy.build_formalization_record(
        slug="arxiv-2405.12345",
        title="Companion Result",
        authors=["Emmy Noether"],
        raw_license="CC-BY-4.0",
        arxiv_id="2405.12345",
        arxiv_version="v3",
        url="https://arxiv.org/abs/2405.12345v3",
        submitted_date="2024-05-15",
    )["sources"][0]

    two_primary = copy.deepcopy(base)
    two_primary["sources"].append(copy.deepcopy(second_primary))
    self.assertEqual(fy.validate_formalization_yaml(two_primary), [])
    two_primary_readme = (
        "# Formalization of `arXiv:2501.00102v2` and `arXiv:2405.12345v3`\n\n"
        "> This formalization is of v1 of the paper on arXiv — see "
        "[`formalization.yaml`](formalization.yaml) for details.\n\n"
        "## Source & Attribution\n\n"
        "- https://arxiv.org/abs/2501.00102v2\n"
        "- https://arxiv.org/abs/2405.12345v3\n"
    )
    self.assertEqual(fy.check_readme_arxiv_version_parity(two_primary_readme, two_primary), [])
    two_primary_bad_rm = fy.check_readme_arxiv_version_parity(
        two_primary_readme.replace("2405.12345v3", "2405.12345v1"), two_primary
    )
    self.assertEqual(len(two_primary_bad_rm), 1, two_primary_bad_rm)
    self.assertIn("2405.12345v3", two_primary_bad_rm[0])
    self.assertIn("'v1'", two_primary_bad_rm[0])
    two_primary_lean = (
        "module\n/- Adapted from arXiv:2501.00102v2 and arXiv:2405.12345v3. -/\n"
    )
    self.assertEqual(fy.check_lean_arxiv_version_parity(two_primary_lean, two_primary), [])
    two_primary_bad_lean = fy.check_lean_arxiv_version_parity(
        two_primary_lean.replace("2501.00102v2", "2501.00102v1"), two_primary
    )
    self.assertEqual(len(two_primary_bad_lean), 1, two_primary_bad_lean)
    self.assertIn("2501.00102v2", two_primary_bad_lean[0])

    prim_plus_bg = copy.deepcopy(base)
    bg_distinct = copy.deepcopy(second_primary)
    bg_distinct["relationship"] = "background"
    bg_distinct["arxiv_version"] = "v1"
    bg_distinct["url"] = "https://arxiv.org/abs/2405.12345v1"
    prim_plus_bg["sources"].append(bg_distinct)
    self.assertEqual(fy.validate_formalization_yaml(prim_plus_bg), [])
    prim_bg_readme = (
        "# Formalization of `arXiv:2501.00102v2`\n\n"
        "> This formalization is of v2 of the paper on arXiv — see "
        "[`formalization.yaml`](formalization.yaml) for details.\n\n"
        "## Source & Attribution\n\n"
        "- Primary: `arXiv:2501.00102v2`\n"
        "- Background: `arXiv:2405.12345v1`\n"
    )
    self.assertEqual(fy.check_readme_arxiv_version_parity(prim_bg_readme, prim_plus_bg), [])
    bg_skew_rm = fy.check_readme_arxiv_version_parity(
        prim_bg_readme.replace("2405.12345v1", "2405.12345v3"), prim_plus_bg
    )
    self.assertEqual(len(bg_skew_rm), 1, bg_skew_rm)
    self.assertIn("2405.12345v1", bg_skew_rm[0])
    self.assertIn("'v3'", bg_skew_rm[0])
    notice_skew_rm = fy.check_readme_arxiv_version_parity(
        prim_bg_readme.replace("is of v2 of the paper", "is of v1 of the paper"), prim_plus_bg
    )
    self.assertEqual(len(notice_skew_rm), 1, notice_skew_rm)
    self.assertIn("2501.00102v2", notice_skew_rm[0])
    self.assertIn("'v1'", notice_skew_rm[0])
    bg_skew_lean = fy.check_lean_arxiv_version_parity(
        "module\n/- Adapted from arXiv:2501.00102v2; background arXiv:2405.12345v3. -/\n",
        prim_plus_bg,
    )
    self.assertEqual(len(bg_skew_lean), 1, bg_skew_lean)
    self.assertIn("2405.12345v1", bg_skew_lean[0])

    # End-to-end package validation (`validate_formalization_yaml_file` + CLI) and non-arXiv work.
    with tempfile.TemporaryDirectory() as td:
      pkg = Path(td) / "work"
      mod_dir = pkg / "Papers" / "arxiv_2501_00102"
      mod_dir.mkdir(parents=True)
      fyaml = pkg / "formalization.yaml"
      fyaml.write_text(fy.dump_formalization_yaml(base), encoding="utf-8")
      (pkg / "README.md").write_text(matching_readme, encoding="utf-8")
      (mod_dir / "Main.lean").write_text(wrapped_ok_lean, encoding="utf-8")
      self.assertEqual(fy.validate_formalization_yaml_file(fyaml)[1], [])

      # Skew Lean header to v1 -> caught by `validate_formalization_yaml_file` & CLI.
      (mod_dir / "Main.lean").write_text(
          wrapped_ok_lean.replace("(v2)", "(v1)"), encoding="utf-8"
      )
      _, pkg_errs = fy.validate_formalization_yaml_file(fyaml)
      self.assertTrue(
          any("Papers/arxiv_2501_00102/Main.lean" in e and "ARXIV_VERSION_MISMATCH" in e for e in pkg_errs),
          pkg_errs,
      )
      with mock.patch("sys.stdout", io.StringIO()), mock.patch("sys.stderr", io.StringIO()):
        self.assertEqual(fy._cli_main(["validate", str(fyaml)]), 1)
        self.assertEqual(fy._cli_main(["validate", "--no-version-parity", str(fyaml)]), 0)

      # Relative `package_dir` + resolved `lean_dir` (and external `lean_dir`) must not raise.
      rel_pkg = Path(os.path.relpath(pkg, Path.cwd()))
      rel_errs = fy.check_package_arxiv_version_parity(rel_pkg, lean_dir=mod_dir.resolve())
      self.assertTrue(
          any("Papers/arxiv_2501_00102/Main.lean" in e and "ARXIV_VERSION_MISMATCH" in e for e in rel_errs),
          rel_errs,
      )
      ext_lean_dir = Path(td) / "external_lean"
      ext_lean_dir.mkdir()
      (ext_lean_dir / "Extra.lean").write_text(
          wrapped_ok_lean.replace("(v2)", "(v1)"), encoding="utf-8"
      )
      ext_errs = fy.check_package_arxiv_version_parity(rel_pkg, lean_dir=ext_lean_dir.resolve())
      self.assertTrue(
          any("Extra.lean" in e and "ARXIV_VERSION_MISMATCH" in e for e in ext_errs),
          ext_errs,
      )

      # Malformed or unreadable `formalization.yaml` fails closed in package parity checks.
      bad_pkg = Path(td) / "corrupt_work"
      bad_pkg.mkdir()
      bad_fyaml = bad_pkg / "formalization.yaml"
      bad_fyaml.write_text("sources: [\n", encoding="utf-8")
      malformed_errs = fy.check_package_arxiv_version_parity(
          bad_pkg, yaml_label="arxiv/2501.00102/formalization.yaml"
      )
      self.assertEqual(len(malformed_errs), 1, malformed_errs)
      self.assertIn("arxiv/2501.00102/formalization.yaml: ARXIV_VERSION_MISMATCH:", malformed_errs[0])
      self.assertIn("could not load manifest", malformed_errs[0])

      with mock.patch.object(
          fy, "load_formalization_yaml_file", side_effect=PermissionError("permission denied")
      ):
        unreadable_errs = fy.check_package_arxiv_version_parity(
            bad_pkg, yaml_label="arxiv/2501.00102/formalization.yaml"
        )
      self.assertEqual(len(unreadable_errs), 1, unreadable_errs)
      self.assertIn(
          "arxiv/2501.00102/formalization.yaml: ARXIV_VERSION_MISMATCH:", unreadable_errs[0]
      )
      self.assertIn("could not load manifest", unreadable_errs[0])

      # Non-arXiv package passes cleanly with no arXiv parity errors.
      non_ax = Path(td) / "journal"
      (non_ax / "Papers" / "serre_1955").mkdir(parents=True)
      jrec = fy.build_formalization_record(
          slug="serre-1955",
          title="Faisceaux algebriques coherents",
          authors=["Jean-Pierre Serre"],
          raw_license="CC-BY-4.0",
          source_category="journals",
          year=1955,
          doi="10.2307/1969915",
      )
      jfyaml = non_ax / "formalization.yaml"
      jfyaml.write_text(fy.dump_formalization_yaml(jrec), encoding="utf-8")
      (non_ax / "README.md").write_text(
          "# Serre 1955\n\n## Source & Attribution\n\nSee also `arXiv:2501.00102v1`.\n",
          encoding="utf-8",
      )
      (non_ax / "Papers" / "serre_1955" / "Main.lean").write_text(
          "module\n/- Adapted from https://doi.org/10.2307/1969915 -/\n", encoding="utf-8"
      )
      self.assertEqual(fy.validate_formalization_yaml_file(jfyaml)[1], [])


if __name__ == "__main__":
  unittest.main()
