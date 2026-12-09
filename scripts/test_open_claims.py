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

"""Unit tests for `scripts/open_claims.py` and `search_paper_lib.py --claims`."""

from __future__ import annotations

import contextlib
import datetime as dt
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
  sys.path.insert(0, str(_HERE))

import open_claims as oc  # noqa: E402
import search_paper_lib as sh  # noqa: E402

_NOW = dt.datetime(2026, 12, 9, 3, 0, tzinfo=dt.timezone.utc)
_MOD = "PaperLib/Combinatorics/Infinite/AharoniKonig.lean"
_OTHER = "PaperLib/Analysis/PDE/BogovskiiStokes.lean"


def _issue(number: int, title: str, *, pr: bool, body: str = "", user: str = "alice", draft: bool = False) -> dict[str, object]:
  raw: dict[str, object] = {
      "number": number, "title": title, "body": body, "user": {"login": user},
      "html_url": f"https://github.com/o/r/{'pull' if pr else 'issues'}/{number}",
      "updated_at": "2026-12-09T01:00:00Z", "labels": [{"name": "paperlib"}], "draft": draft,
  }
  if pr:
    raw["pull_request"] = {"url": "x"}
  return raw


class _FakeGitHub:
  """Serves paged `issues` and `pulls/{n}/files` responses and records requested paths."""

  def __init__(self, issues: list[dict[str, object]], files: dict[int, list[dict[str, str]]]) -> None:
    self.issues, self.files, self.calls = issues, files, []

  def __call__(self, path: str) -> object:
    self.calls.append(path)
    base, _, query = path.partition("?")
    page = int(dict(kv.split("=", 1) for kv in query.split("&"))["page"])
    rows: list[dict[str, object]]
    if base.endswith("/issues"):
      rows = self.issues  # type: ignore[assignment]
    else:
      rows = self.files[int(base.split("/")[-2])]  # type: ignore[assignment]
    return rows[(page - 1) * 100: page * 100]


def _snapshot() -> dict[str, object]:
  gh = _FakeGitHub(
      [
          _issue(51, "Prove Aharoni's infinite Konig theorem", pr=True, user="bob"),
          _issue(50, "Tracking: PaperLib.Combinatorics.Infinite.AharoniKonig megatheorem", pr=False,
                 body="Who is working on `PaperLib.aharoni_konig`?"),
          _issue(49, "Unrelated docs", pr=True, body="mentions PaperLib.aharoni_konig_extra only"),
      ],
      {
          51: [{"filename": _MOD}, {"filename": "annotations/PaperLib/Combinatorics/Infinite/AharoniKonig.jsonl"}],
          49: [{"filename": "README.md", "previous_filename": "OLD.md"}],
      },
  )
  return oc.fetch_open_claims("o/r", gh, now=_NOW)


def _run(fn: object, args: list[str]) -> tuple[int, str, str]:
  out, err = io.StringIO(), io.StringIO()
  with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
    rc = fn(args)  # type: ignore[operator]
  return rc, out.getvalue(), err.getvalue()


class OpenClaimsTest(unittest.TestCase):

  def test_fetch_pages_issues_and_pr_files(self) -> None:
    many = [_issue(1000 - i, f"issue {i}", pr=False) for i in range(130)]
    pr = _issue(7, "big PR", pr=True)
    gh = _FakeGitHub([pr, *many], {7: [{"filename": f"PaperLib/F{i}.lean"} for i in range(150)]})
    data = oc.fetch_open_claims("o/r", gh, max_items=500, now=_NOW)
    self.assertEqual(data["schema"], oc.SCHEMA_VERSION)
    self.assertEqual(data["fetched_at"], "2026-12-09T03:00:00Z")
    items = data["items"]
    self.assertEqual(len(items), 131)  # type: ignore[arg-type]
    big = items[0]  # type: ignore[index]
    self.assertEqual((big["kind"], big["author"], len(big["files"])), ("pr", "alice", 150))
    self.assertTrue(all(it["files"] == [] for it in items[1:]))  # type: ignore[index]
    self.assertIn("repos/o/r/pulls/7/files?per_page=100&page=2", gh.calls)
    self.assertNotIn("repos/o/r/pulls/7/files?per_page=100&page=3", gh.calls)
    capped = oc.fetch_open_claims("o/r", gh, max_items=5, now=_NOW)
    self.assertEqual(len(capped["items"]), 5)  # type: ignore[arg-type]

  def test_renamed_files_and_body_truncation(self) -> None:
    gh = _FakeGitHub([_issue(3, "t", pr=True, body="x" * (oc.BODY_MAX_CHARS + 50))],
                     {3: [{"filename": "B.lean", "previous_filename": "A.lean"}]})
    item = oc.fetch_open_claims("o/r", gh, now=_NOW)["items"][0]  # type: ignore[index]
    self.assertEqual(item["files"], ["A.lean", "B.lean"])
    self.assertEqual(len(item["body"]), oc.BODY_MAX_CHARS)

  def test_cache_roundtrip_schema_guard_and_staleness(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      path = Path(td) / ".lake/open_claims.json"
      self.assertIsNone(oc.load_cache(path))
      oc.save_cache(path, _snapshot())
      data = oc.load_cache(path)
      self.assertIsNotNone(data)
      self.assertEqual([p.name for p in path.parent.iterdir()], ["open_claims.json"])
      fresh = oc.describe_snapshot(data, _NOW + dt.timedelta(hours=2))  # type: ignore[arg-type]
      self.assertIn("2h old: 2 open PR(s), 1 open issue(s)", fresh)
      self.assertNotIn("STALE", fresh)
      self.assertIn("STALE", oc.describe_snapshot(data, _NOW + dt.timedelta(days=8)))  # type: ignore[arg-type]
      path.write_text(json.dumps({"schema": 999, "items": []}), encoding="utf-8")
      self.assertIsNone(oc.load_cache(path))
      path.write_text("{not json", encoding="utf-8")
      self.assertIsNone(oc.load_cache(path))

  def test_target_keys_for_path_module_and_decl(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      (repo / _MOD).parent.mkdir(parents=True)
      (repo / _MOD).write_text("module\n", encoding="utf-8")
      self.assertEqual(oc.target_keys(repo, f"./{_MOD}"), ({_MOD}, {"PaperLib.Combinatorics.Infinite.AharoniKonig"}))
      self.assertEqual(oc.target_keys(repo, str(repo / _MOD))[0], {_MOD})
      mod = "PaperLib.Combinatorics.Infinite.AharoniKonig"
      self.assertEqual(oc.target_keys(repo, mod), ({_MOD}, {mod, "Combinatorics.Infinite.AharoniKonig"}))
      self.assertEqual(oc.target_keys(repo, "PaperLib.aharoni_konig"), (set(), {"PaperLib.aharoni_konig"}))

  def test_find_claims_matches_files_and_whole_names_only(self) -> None:
    data = _snapshot()
    hits = oc.find_claims(data, paths={_MOD}, names={"PaperLib.Combinatorics.Infinite.AharoniKonig"})
    self.assertEqual([h["number"] for h in hits], [51, 50])  # PRs first, then issues.
    self.assertEqual(hits[0]["why"], [f"changes `{_MOD}`"])
    self.assertNotIn("body", hits[0])
    decl_hits = oc.find_claims(data, names={"PaperLib.aharoni_konig"})
    self.assertEqual([h["number"] for h in decl_hits], [50])  # `aharoni_konig_extra` in #49 is not a match.
    self.assertEqual(oc.find_claims(data, paths={_OTHER}, names={"PaperLib.Nope"}), [])

  def test_overlap_for_paths_skips_issues_and_ignored_authors(self) -> None:
    data = _snapshot()
    got = oc.overlap_for_paths(data, [_MOD, _OTHER], ignore=set())
    self.assertEqual(list(got), [_MOD])
    self.assertEqual([it["number"] for it in got[_MOD]], [51])
    self.assertEqual(oc.overlap_for_paths(data, [_MOD], ignore={"BOB"}), {})
    with mock.patch.dict(os.environ, {oc.IGNORE_AUTHORS_ENV: "carol, bob"}):
      self.assertEqual(oc.overlap_for_paths(data, [_MOD]), {})

  def test_cli_check_exit_codes_and_json(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      rc, _, err = _run(oc.main, ["--repo-root", str(repo), "check", _MOD])
      self.assertEqual(rc, 2)
      self.assertIn("open_claims.py fetch", err)
      oc.save_cache(repo / oc.DEFAULT_CACHE_REL, _snapshot())
      rc, out, _ = _run(oc.main, ["--repo-root", str(repo), "check", _MOD, _OTHER])
      self.assertEqual(rc, 1)
      self.assertIn(f"CLAIMED (2x): `{_MOD}`", out)
      self.assertIn("#51 [PR] Prove Aharoni's infinite Konig theorem (@bob)", out)
      self.assertIn(f"OK (unclaimed): no open PR or issue touches `{_OTHER}`.", out)
      rc, out, _ = _run(oc.main, ["--repo-root", str(repo), "check", _OTHER, "--json"])
      self.assertEqual(rc, 0)
      self.assertEqual(json.loads(out)["results"], {_OTHER: []})
      with mock.patch.dict(os.environ, {"FORMAL_PAPERS_OPEN_CLAIMS": str(repo / "elsewhere.json")}):
        self.assertEqual(_run(oc.main, ["--repo-root", str(repo), "check", _MOD])[0], 2)

  def test_cli_fetch_writes_snapshot_and_reports_errors(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      gh = _FakeGitHub([_issue(5, "t", pr=False)], {})
      with mock.patch.object(oc, "default_getter", return_value=(gh, "fake")):
        rc, out, _ = _run(oc.main, ["--repo-root", str(repo), "fetch", "--repo", "o/r"])
      self.assertEqual(rc, 0, out)
      self.assertIn("0 open PR(s), 1 open issue(s)", out)
      self.assertEqual(oc.load_cache(repo / oc.DEFAULT_CACHE_REL)["repo"], "o/r")  # type: ignore[index]

      def _boom(_path: str) -> object:
        raise RuntimeError("rate limited")

      with mock.patch.object(oc, "default_getter", return_value=(_boom, "fake")):
        rc, _, err = _run(oc.main, ["--repo-root", str(repo), "fetch"])
      self.assertEqual(rc, 1)
      self.assertIn("rate limited", err)

  def test_default_getter_prefers_token_then_gh(self) -> None:
    with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "t0k", "GH_TOKEN": ""}):
      self.assertEqual(oc.default_getter()[1], "https (token)")
    with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "", "GH_TOKEN": ""}):
      with mock.patch.object(oc.shutil, "which", return_value="/usr/bin/gh"):
        self.assertEqual(oc.default_getter()[1], "gh api")
      with mock.patch.object(oc.shutil, "which", return_value=None):
        self.assertEqual(oc.default_getter()[1], "https (anonymous)")


class SearchPaperLibClaimsTest(unittest.TestCase):

  def setUp(self) -> None:
    sh._INMEM_DELTA_CACHE.clear()
    sh._LAST_DELTA_MOD_STATE.clear()

  def test_claims_resolves_declaration_to_defining_module(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      (repo / _MOD).parent.mkdir(parents=True)
      (repo / _MOD).write_text(
          "module\n\npublic section\n\nnamespace PaperLib\n\n"
          "theorem aharoniInfiniteKonig (n : Nat) : n = n := rfl\n\nend PaperLib\n\nend\n",
          encoding="utf-8",
      )
      oc.save_cache(repo / oc.DEFAULT_CACHE_REL, _snapshot())
      env = {"FORMAL_PAPERS_DECL_INDEX": str(repo / "missing-index.tsv")}
      with mock.patch.dict(os.environ, env):
        rc, out, _ = _run(sh.main, ["--repo-root", str(repo), "--claims", "PaperLib.aharoniInfiniteKonig", "--json"])
        self.assertEqual(rc, 1, out)
        hits = json.loads(out)["results"]["PaperLib.aharoniInfiniteKonig"]
        self.assertEqual([h["number"] for h in hits], [51])
        self.assertEqual(hits[0]["why"], [f"changes `{_MOD}`"])
        rc, out, _ = _run(sh.main, ["--repo-root", str(repo), "--claims", _OTHER])
        self.assertEqual(rc, 0)
        self.assertIn("OK (unclaimed)", out)
      (repo / oc.DEFAULT_CACHE_REL).unlink()
      with mock.patch.dict(os.environ, env):
        self.assertEqual(_run(sh.main, ["--repo-root", str(repo), "--claims", _MOD])[0], 2)


if __name__ == "__main__":
  unittest.main()
