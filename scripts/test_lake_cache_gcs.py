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

"""Unit tests for unified Lake cache fetcher (`scripts/lake_cache.py`)."""

from __future__ import annotations

import gzip
import hashlib
import http.server
import io
import json
import os
from pathlib import Path
import socketserver
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import lake_cache as lc  # noqa: E402
import lake_cache_common as common  # noqa: E402


def _make_executable(path: Path, body: str) -> None:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def _isolated_env(bin_dir: Path, home: Path, extra: dict[str, str] | None = None) -> dict[str, str]:
    """Build a hermetic subprocess/patch env free of host elan, GITHUB_ENV, and cache overrides."""
    drop = {
        "GITHUB_ENV",
        "LAKE_CACHE_DIR",
        "FORMAL_PAPERS_CACHE_BUCKET",
        "FORMAL_PAPERS_CACHE_REPOSITORY",
        "FORMAL_PAPERS_SKIP_TAUCETI_R2",
        "FORMAL_PAPERS_SKIP_CSLIB",
        "FORMAL_PAPERS_SKIP_CSLIB_FRONTIER",
        "FORMAL_PAPERS_SKIP_CACHE",
    }
    env = {k: v for k, v in os.environ.items() if k not in drop}
    env["HOME"] = str(home)
    env["PATH"] = f"{bin_dir}{os.pathsep}{env.get('PATH', '')}"
    if extra:
        env.update(extra)
    return env


class _ThreadingHttpServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True


class _FakeBucketHandler(http.server.BaseHTTPRequestHandler):
    """Serve staged cache objects from ``server.files`` with per-prefix HTTP 403/404 status."""

    def do_GET(self) -> None:  # noqa: N802
        rel = self.path.split("?", 1)[0].lstrip("/")
        if rel.startswith("formal-papers-cache/"):
            rel = rel[len("formal-papers-cache/"):]
        files: dict[str, bytes] = self.server.files  # type: ignore[attr-defined]
        missing_codes: dict[str, int] = self.server.missing_codes  # type: ignore[attr-defined]
        self.server.requests.append(rel)  # type: ignore[attr-defined]
        if rel in files:
            body = files[rel]
            self.send_response(200)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        code = 403
        for prefix, custom_code in missing_codes.items():
            if rel.startswith(prefix):
                code = custom_code
                break
        self.send_response(code)
        self.end_headers()

    def log_message(self, format: str, *args: object) -> None:
        return


class LakeCacheUnitTests(unittest.TestCase):
    def test_parse_module_manifest_validation(self) -> None:
        rev = "a" * 40
        in_hash = "0123456789abcdef"
        art = "fedcba9876543210.ltar"
        digest = hashlib.sha256(b"payload").hexdigest()
        rev_lines = [(in_hash, json.dumps([in_hash, art]))]

        good = gzip.compress((
            json.dumps({"schema": common.MODULE_MANIFEST_SCHEMA, "outputsVersion": "2026-03-17", "count": 1}) + "\n"
            + json.dumps(["PaperLib/Foo", in_hash, art, digest]) + "\n"
        ).encode("utf-8"))
        records, shas = lc.parse_module_manifest(good, rev, "2026-03-17", rev_lines)
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0].mod_rel, "PaperLib/Foo")
        self.assertEqual(shas[art], digest)

        bad_mod = gzip.compress((
            json.dumps({"schema": common.MODULE_MANIFEST_SCHEMA, "outputsVersion": "2026-03-17", "count": 1}) + "\n"
            + json.dumps(["../escape", in_hash, art, digest]) + "\n"
        ).encode("utf-8"))
        with self.assertRaises(common.CacheError):
            lc.parse_module_manifest(bad_mod, rev, "2026-03-17", rev_lines)

    def test_bulk_unpack_rejects_symlinked_build_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "pkg"
            outside = Path(tmp) / "outside"
            outside.mkdir()
            (root / ".lake").mkdir(parents=True)
            (root / ".lake" / "build").symlink_to(outside)
            rec = lc.ModuleRecord("PaperLib/Foo", "0123456789abcdef", "fedcba9876543210.ltar", "0" * 64)
            with self.assertRaises(common.CacheError):
                lc.bulk_unpack_modules(
                    target_dir=root, cache_dir=Path(tmp) / "cache",
                    records=[rec], jobs=1, leantar_bin="/bin/true", force=False,
                )

    def test_bulk_unpack_archive_only_discovery_skip_and_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "TauCeti"
            cache_dir = Path(tmp) / "cache"
            (target / ".lake").mkdir(parents=True)
            (cache_dir / "artifacts").mkdir(parents=True)
            art1, art2, art3 = "0123456789abcdef.ltar", "1111111111111111.ltar", "2222222222222222.ltar"
            for a in (art1, art2, art3):
                (cache_dir / "artifacts" / a).write_bytes(b"fake")

            fake_leantar = Path(tmp) / "fake_leantar.py"
            _make_executable(
                fake_leantar,
                f"#!{sys.executable}\n"
                "import json, pathlib, sys\n"
                "for item in json.loads(sys.stdin.read()):\n"
                "    lib = pathlib.Path(item['base'][0])\n"
                "    ir = pathlib.Path(item['base'][1])\n"
                "    lib.mkdir(parents=True, exist_ok=True)\n"
                "    ir.mkdir(parents=True, exist_ok=True)\n"
                "    mod = '../bad' if item['file'].endswith('2222222222222222.ltar') else 'TauCeti.Algebra.«Foo»'\n"
                "    (lib / 'Foo.ilean').write_text(json.dumps({'version': 5, 'module': mod}))\n"
                "    (lib / 'Foo.olean').write_bytes(b'olean')\n"
                "    (lib / 'Foo.trace').write_text(json.dumps({'depHash': item['hash']}))\n"
                "    (ir / 'Foo.c').write_text('/* c */')\n",
            )
            h1, h2, h3 = "aaaaaaaaaaaaaaaa", "bbbbbbbbbbbbbbbb", "cccccccccccccccc"
            lines = [
                (h1, json.dumps([h1, art1])),
                (h2, json.dumps([h2, art2])),  # duplicate module -> deduplicated
                (h3, json.dumps([h3, art3])),  # path traversal -> skipped
            ]
            skipped, unpacked = lc.bulk_unpack_archive_only(
                target_dir=target, cache_dir=cache_dir, rev_raw_lines=lines, jobs=2, leantar_bin=str(fake_leantar)
            )
            self.assertEqual((skipped, unpacked), (0, 1))
            self.assertTrue((target / ".lake/build/lib/lean/TauCeti/Algebra/Foo.olean").is_file())
            self.assertTrue((target / ".lake/build/ir/TauCeti/Algebra/Foo.c").is_file())

            # Re-run without --force skips the already-unpacked hash h1.
            skipped2, unpacked2 = lc.bulk_unpack_archive_only(
                target_dir=target, cache_dir=cache_dir, rev_raw_lines=[(h1, json.dumps([h1, art1]))],
                jobs=2, leantar_bin="/bin/false", force=False,
            )
            self.assertEqual((skipped2, unpacked2), (1, 0))

    def test_cli_modes_and_env_export(self) -> None:
        # --lazy and --strict are mutually exclusive.
        with self.assertRaises(SystemExit) as cm:
            lc.parse_args(["--lazy", "--strict"])
        self.assertEqual(cm.exception.code, 2)
        self.assertEqual(lc.parse_args([]).mode, "lazy")
        self.assertEqual(lc.parse_args(["--strict"]).mode, "strict")

        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workspace"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / ".lake" / "packages" / "PaperLib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            env_file = Path(tmp) / "env.sh"
            gh_env = Path(tmp) / "gh_env"

            seen: list[tuple[str, bool]] = []

            def fake_fetch_layer(*, layer: lc.LayerSpec, unpack: bool, **_: object) -> dict[str, object]:
                seen.append((layer.repo, unpack))
                return {"repo": layer.repo, "rev": "a" * 40, "bulk_unpack_used": unpack}

            with mock.patch.object(lc, "fetch_layer", side_effect=fake_fetch_layer), \
                 mock.patch.dict(os.environ, {"GITHUB_ENV": str(gh_env)}):
                # Default (--lazy): unpack=False, emits LAKE_ARTIFACT_CACHE=true.
                gh_env.write_text("", encoding="utf-8")
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--env-file", str(env_file)])
                self.assertEqual(rc, 0)
                self.assertEqual(len(seen), 3)
                self.assertTrue(all(not u for _, u in seen))
                self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))
                self.assertIn("LAKE_ARTIFACT_CACHE=true", env_file.read_text(encoding="utf-8"))

                # --strict: unpack=True for all layers, omits LAKE_ARTIFACT_CACHE=true.
                seen.clear()
                gh_env.write_text("", encoding="utf-8")
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--strict", "--env-file", str(env_file)])
                self.assertEqual(rc, 0)
                self.assertEqual(len(seen), 3)
                self.assertTrue(all(u for _, u in seen))
                self.assertNotIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

    def test_mixed_lazy_layer_still_enables_artifact_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workspace"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            gh_env = Path(tmp) / "gh_env"
            results = iter([
                {"repo": lc.TAUCETI_REPO, "rev": "a" * 40, "bulk_unpack_used": True},
                {"repo": lc.DEFAULT_REPO, "rev": "b" * 40, "bulk_unpack_used": False},
            ])
            with mock.patch.object(lc, "fetch_layer", side_effect=lambda **_: next(results)), \
                 mock.patch.dict(os.environ, {"GITHUB_ENV": str(gh_env)}):
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--strict"])
                self.assertEqual(rc, 0)
                self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

    def test_fetch_shim_and_mathlib_force_flag(self) -> None:
        fetch_sh = REPO_ROOT / "scripts" / "fetch_lake_cache.sh"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "workspace"
            (root / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (root / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            lake_log = Path(tmp) / "lake.log"
            _make_executable(bin_dir / "lake", f'#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> {str(lake_log)!r}\nexit 0\n')
            env = {"PATH": f"{bin_dir}:/usr/bin:/bin", "HOME": str(tmp)}
            for extra in ([], ["--force"]):
                proc = subprocess.run(
                    ["bash", str(fetch_sh), "--root", str(root), "--skip-tauceti", "--skip-formal-papers", *extra],
                    env=env, text=True, capture_output=True, check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            self.assertEqual(lake_log.read_text(encoding="utf-8").splitlines(), ["exe mathlib/cache get", "exe mathlib/cache get!"])

    def test_download_artifacts_url_sha256_and_force(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            arts = Path(tmp) / "artifacts"
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            urls_log = Path(tmp) / "urls.log"
            payload = b"artifact-bytes"
            digest = hashlib.sha256(payload).hexdigest()
            _make_executable(
                bin_dir / "curl",
                f"#!{sys.executable}\n"
                "import pathlib, shlex, sys\n"
                "args = sys.argv[1:]\n"
                "assert '--disable' in args and '--remove-on-error' in args\n"
                "cfg = pathlib.Path(args[args.index('--config') + 1]).read_text().splitlines()\n"
                "for i in range(0, len(cfg), 2):\n"
                "    url = shlex.split(cfg[i].split('=', 1)[1])[0]\n"
                "    out = pathlib.Path(shlex.split(cfg[i + 1].split('=', 1)[1])[0])\n"
                f"    with open({str(urls_log)!r}, 'a') as f: f.write(url + '\\n')\n"
                f"    out.write_bytes({payload!r})\n",
            )
            h = "0123456789abcdef"
            with mock.patch.dict(os.environ, {"PATH": f"{bin_dir}:{os.environ.get('PATH', '')}"}):
                cached, dl = lc.download_artifacts(
                    base_url="https://example.test", repo="TauCetiProject/TauCeti",
                    artifacts_dir=arts, local_rels_by_hash={h: {f"{h}.ltar", h}},
                    expected_sha256={f"{h}.ltar": digest}, parallel=4, force=False,
                )
                self.assertEqual((cached, dl), (0, 1))
                self.assertEqual(
                    urls_log.read_text().splitlines(),
                    [f"https://example.test/artifacts/TauCetiProject/TauCeti/{h}.art"],
                )
                self.assertTrue((arts / h).is_file())
                self.assertTrue((arts / f"{h}.ltar").is_file())

                # --force with no expected_sha256 (archive-only) must re-download.
                urls_log.unlink()
                cached2, dl2 = lc.download_artifacts(
                    base_url="https://example.test", repo="TauCetiProject/TauCeti",
                    artifacts_dir=arts, local_rels_by_hash={h: {f"{h}.ltar"}},
                    expected_sha256={}, parallel=4, force=True,
                )
                self.assertEqual((cached2, dl2), (0, 1))

    def test_discover_layers_downstream_uses_default_repo_for_paperlib_dep(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "paper"
            (work / ".lake" / "packages" / "PaperLib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "MyPaper"\n', encoding="utf-8")
            layers = lc.discover_layers(
                work, gcs_base="https://storage.googleapis.com/formal-papers-cache",
                root_repo="someone/my-paper", explicit_repo=True, skip_tauceti=True, skip_formal_papers=False,
            )
            self.assertEqual([(l.target_dir.name, l.repo) for l in layers], [("PaperLib", lc.DEFAULT_REPO), ("paper", "someone/my-paper")])

    def test_discover_layers_cslib_and_public_cslib_frontier_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "hub"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / ".lake" / "packages" / "cslib").mkdir(parents=True)
            (work / ".lake" / "packages" / "cslib-frontier").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            (work / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {"name": "TauCeti", "type": "git", "url": "https://github.com/TauCetiProject/TauCeti"},
                    {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib"},
                    {"name": "«cslib-frontier»", "type": "git", "url": "https://github.com/cslib-community/cslib-frontier.git"},
                ],
            }), encoding="utf-8")
            gcs_base = "https://storage.googleapis.com/formal-papers-cache"
            layers = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=False, skip_formal_papers=False,
            )
            self.assertEqual(
                [(l.target_dir.name, l.repo, l.base_url) for l in layers],
                [
                    ("TauCeti", lc.TAUCETI_REPO, lc.TAUCETI_BASE),
                    ("cslib", lc.CSLIB_REPO, gcs_base),
                    ("cslib-frontier", lc.CSLIB_FRONTIER_REPO, gcs_base),
                    ("hub", lc.DEFAULT_REPO, gcs_base),
                ],
            )

            # Skip flags disable individual upstream CS layers.
            skipped = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=True, skip_cslib=True, skip_cslib_frontier=True, skip_formal_papers=True,
            )
            self.assertEqual(skipped, [])

            # Non-public cslib-frontier remote must not fetch from public GCS cache.
            (work / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib"},
                    {"name": "«cslib-frontier»", "type": "git", "url": "https://example.internal/private/cslib-frontier.git"},
                ],
            }), encoding="utf-8")
            filtered = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=True, skip_formal_papers=True,
            )
            self.assertEqual([(l.target_dir.name, l.repo) for l in filtered], [("cslib", lc.CSLIB_REPO)])

    def test_normalize_github_repo(self) -> None:
        self.assertEqual(lc._normalize_github_repo("https://github.com/cslib-community/cslib-frontier.git"), "cslib-community/cslib-frontier")
        self.assertEqual(lc._normalize_github_repo("https://github.com/leanprover/cslib/"), "leanprover/cslib")
        self.assertEqual(lc._normalize_github_repo("git@github.com:leanprover/cslib.git"), "leanprover/cslib")
        self.assertIsNone(lc._normalize_github_repo("https://example.org/cslib-community/cslib-frontier.git"))

    def test_corrupt_manifests_raise_cache_error(self) -> None:
        with self.assertRaises(common.CacheError):
            lc.parse_revision_manifest(b"{bad json", "a" * 40)
        with self.assertRaises(common.CacheError):
            lc.parse_module_manifest(b"not-gzip", "a" * 40, "2026-03-17", [])

    def test_register_outputs_uses_manifest_dep_name_and_root_cwd(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "paper"
            paperlib = root / ".lake" / "packages" / "PaperLib"
            cslib_f = root / ".lake" / "packages" / "cslib-frontier"
            paperlib.mkdir(parents=True)
            cslib_f.mkdir(parents=True)
            (paperlib / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            (root / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {"name": "PaperLib", "type": "git"},
                    {"name": "«cslib-frontier»", "type": "git"},
                ],
            }), encoding="utf-8")
            self.assertEqual(lc._resolve_manifest_dep_name(root, paperlib), "PaperLib")
            self.assertEqual(lc._resolve_manifest_dep_name(root, cslib_f), "cslib-frontier")
            self.assertIsNone(lc._resolve_manifest_dep_name(root, root))

            cache_dir = Path(tmp) / "cache"
            calls_log = Path(tmp) / "lake_calls.jsonl"
            fake_lake = Path(tmp) / "fake_lake.py"
            _make_executable(
                fake_lake,
                f"#!{sys.executable}\n"
                "import json, os, sys\n"
                f"with open({str(calls_log)!r}, 'a') as f:\n"
                "    f.write(json.dumps({'cwd': os.getcwd(), 'argv': sys.argv[1:]}) + '\\n')\n",
            )
            h = "0123456789abcdef"
            lines = [(h, json.dumps([h, "fedcba9876543210.ltar"]))]
            already, added = lc.register_outputs(
                target_dir=paperlib, root_dir=root, cache_dir=cache_dir,
                repo=lc.DEFAULT_REPO, base_url="https://example.test",
                outputs_version="2026-03-17", rev_raw_lines=lines,
                shards=2, lake_bin=str(fake_lake), force=False,
            )
            self.assertEqual((already, added), (0, 1))
            call = json.loads(calls_log.read_text(encoding="utf-8").splitlines()[0])
            self.assertEqual(Path(call["cwd"]).resolve(), root.resolve())
            self.assertIn("--package", call["argv"])
            self.assertEqual(call["argv"][call["argv"].index("--package") + 1], "PaperLib")
            self.assertTrue((cache_dir / "outputs" / "PaperLib").is_dir())
            self.assertFalse((cache_dir / "outputs" / "FormalPapers").exists())

    def test_windows_preexec_helpers_return_none_on_nt(self) -> None:
        with mock.patch.object(lc.os, "name", "nt"):
            self.assertIsNone(lc._preexec_fd())
            self.assertIsNone(lc._preexec_both())

    def test_discover_layers_standalone_work_with_cslib_and_cslib_frontier(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "arxiv-2501-00102"
            for dep in ("PaperLib", "TauCeti", "cslib", "cslib-frontier"):
                (work / ".lake" / "packages" / dep).mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "arxiv-2501-00102"\n', encoding="utf-8")
            rev_pl, rev_tc, rev_cs, rev_cf = "1" * 40, "2" * 40, "3" * 40, "4" * 40
            (work / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {"name": "PaperLib", "type": "git", "url": "https://github.com/google-deepmind/formal-papers", "rev": rev_pl},
                    {"name": "TauCeti", "type": "git", "url": "https://github.com/TauCetiProject/TauCeti", "rev": rev_tc, "inherited": True},
                    {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib", "rev": rev_cs, "inherited": True},
                    {"name": "«cslib-frontier»", "type": "git", "url": "https://github.com/cslib-community/cslib-frontier.git", "rev": rev_cf, "inherited": True},
                ],
            }), encoding="utf-8")
            gcs_base = "https://storage.googleapis.com/formal-papers-cache"
            layers = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=False, skip_formal_papers=False,
            )
            self.assertEqual(
                [(l.target_dir.name, l.repo, l.base_url, l.rev) for l in layers],
                [
                    ("TauCeti", lc.TAUCETI_REPO, lc.TAUCETI_BASE, rev_tc),
                    ("cslib", lc.CSLIB_REPO, gcs_base, rev_cs),
                    ("cslib-frontier", lc.CSLIB_FRONTIER_REPO, gcs_base, rev_cf),
                    ("PaperLib", lc.DEFAULT_REPO, gcs_base, rev_pl),
                ],
            )

    def test_manifest_package_dir_resolution_custom_dirs_and_resolve_deps(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "work"
            custom_pkgs = work / "vendor_pkgs"
            cslib_dir = custom_pkgs / "cslib"
            cf_repo = Path(tmp) / "local-cf"
            cf_dir = cf_repo / "sub"
            pl_dir = custom_pkgs / "PaperLib"
            cslib_dir.mkdir(parents=True)
            cf_dir.mkdir(parents=True)
            pl_dir.mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "MyPaper"\n', encoding="utf-8")

            # Initialize work as a git repo so non-git dep dirs must NOT inherit work's HEAD SHA.
            subprocess.run(["git", "-C", str(work), "init", "-q"], check=True)
            subprocess.run(["git", "-C", str(work), "config", "user.name", "Test"], check=True)
            subprocess.run(["git", "-C", str(work), "config", "user.email", "test@example.com"], check=True)
            subprocess.run(["git", "-C", str(work), "add", "lakefile.toml"], check=True)
            subprocess.run(["git", "-C", str(work), "commit", "-q", "-m", "init"], check=True)
            work_head = subprocess.check_output(["git", "-C", str(work), "rev-parse", "HEAD"], text=True).strip()

            # Real Lake `type: "path"` dep omits url/rev; public git remote in parent repo is verified.
            subprocess.run(["git", "-C", str(cf_repo), "init", "-q"], check=True)
            subprocess.run(["git", "-C", str(cf_repo), "config", "user.name", "Test"], check=True)
            subprocess.run(["git", "-C", str(cf_repo), "config", "user.email", "test@example.com"], check=True)
            subprocess.run(
                ["git", "-C", str(cf_repo), "remote", "add", "origin", "https://github.com/cslib-community/cslib-frontier.git"],
                check=True,
            )
            (cf_dir / "lakefile.toml").write_text('name = "cslib-frontier"\nplatformIndependent = true\n', encoding="utf-8")
            subprocess.run(["git", "-C", str(cf_repo), "add", "."], check=True)
            subprocess.run(["git", "-C", str(cf_repo), "commit", "-q", "-m", "cf"], check=True)
            cf_head = subprocess.check_output(["git", "-C", str(cf_repo), "rev-parse", "HEAD"], text=True).strip()

            rev_cs, rev_pl = "a" * 40, "c" * 40
            self.assertNotEqual(work_head, rev_cs)
            (work / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": "vendor_pkgs",
                "packages": [
                    {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib", "rev": rev_cs},
                    {"name": "«cslib-frontier»", "type": "path", "dir": "../local-cf", "subDir": "sub"},
                    {"name": "PaperLib", "type": "git", "url": "https://github.com/google-deepmind/formal-papers", "rev": rev_pl},
                ],
            }), encoding="utf-8")

            gcs_base = "https://storage.googleapis.com/formal-papers-cache"
            layers = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=True, skip_formal_papers=False,
            )
            self.assertEqual(
                [(l.target_dir.resolve(), l.repo, l.rev) for l in layers],
                [
                    (cslib_dir.resolve(), lc.CSLIB_REPO, rev_cs),
                    (cf_dir.resolve(), lc.CSLIB_FRONTIER_REPO, cf_head),
                    (pl_dir.resolve(), lc.DEFAULT_REPO, rev_pl),
                ],
            )
            self.assertEqual(lc._resolve_manifest_dep_name(work, cslib_dir), "cslib")
            self.assertEqual(lc._resolve_manifest_dep_name(work, cf_dir), "cslib-frontier")
            self.assertEqual(lc._resolve_manifest_dep_name(work, pl_dir), "PaperLib")

            # A `type: "path"` dep pointing to an internal or non-git checkout must fail closed.
            subprocess.run(
                ["git", "-C", str(cf_repo), "remote", "set-url", "origin", "https://example.internal/private/cslib-frontier"],
                check=True,
            )
            layers_priv = lc.discover_layers(
                work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                skip_tauceti=True, skip_cslib=True, skip_formal_papers=True,
            )
            self.assertEqual(layers_priv, [])

            # Missing explicit manifest path must NOT silently fall back to `packagesDir/name`.
            (custom_pkgs / "cslib-frontier").mkdir(parents=True)
            local_nongit = Path(tmp) / "nongit-cf"
            local_nongit.mkdir()
            (work / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": "vendor_pkgs",
                "packages": [
                    {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib", "rev": rev_cs},
                    {"name": "«cslib-frontier»", "type": "path", "dir": "../nongit-cf"},
                    {"name": "PaperLib", "type": "git", "url": "https://github.com/google-deepmind/formal-papers", "rev": rev_pl},
                ],
            }), encoding="utf-8")
            self.assertEqual(
                lc.discover_layers(
                    work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                    skip_tauceti=True, skip_cslib=True, skip_formal_papers=True,
                ),
                [],
            )
            local_nongit.rmdir()
            self.assertEqual(
                lc.discover_layers(
                    work, gcs_base=gcs_base, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                    skip_tauceti=True, skip_cslib=True, skip_formal_papers=True,
                ),
                [],
            )

            # Missing cslib in custom packagesDir triggers `lake resolve-deps`, even with ~/.elan/bin present.
            cslib_dir.rmdir()
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            fake_home = Path(tmp) / "home"
            (fake_home / ".elan" / "bin").mkdir(parents=True)
            _make_executable(fake_home / ".elan" / "bin" / "lake", "#!/usr/bin/env bash\nexit 99\n")
            lake_log = Path(tmp) / "lake.log"
            _make_executable(
                bin_dir / "lake",
                f'#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> {str(lake_log)!r}\nexit 0\n',
            )
            with mock.patch.dict(os.environ, _isolated_env(bin_dir, fake_home), clear=True), \
                 mock.patch.object(lc, "fetch_layer", return_value={"bulk_unpack_used": False}):
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--skip-tauceti"])
            self.assertEqual(rc, 0)
            self.assertIn("resolve-deps", lake_log.read_text(encoding="utf-8").splitlines())

    def test_http_cslib_cslib_frontier_fetch_and_graceful_403_404_fallback(self) -> None:
        tc = "leanprover/lean4:v4.36.0"
        tc_esc = common.escape_toolchain_dir(tc)
        platform = "x86_64-unknown-linux-gnu"
        rev_cs, rev_cf, rev_pl = "1" * 40, "2" * 40, "3" * 40
        h_cs, art_cs, bytes_cs = "aaaa000000000001", "bbbb000000000001.ltar", b"cslib-art"
        h_cf, art_cf, bytes_cf = "aaaa000000000002", "bbbb000000000002.ltar", b"cf-art"
        h_pl, art_pl, bytes_pl = "aaaa000000000003", "bbbb000000000003.ltar", b"pl-art"

        def make_rev(h: str, art: str) -> bytes:
            return f'"2026-03-17"\n{json.dumps([h, art])}\n'.encode("utf-8")

        def make_mods(mod_rel: str, h: str, art: str, data: bytes) -> bytes:
            header = json.dumps({"schema": common.MODULE_MANIFEST_SCHEMA, "outputsVersion": "2026-03-17", "count": 1})
            row = json.dumps([mod_rel, h, art, hashlib.sha256(data).hexdigest()])
            return gzip.compress(f"{header}\n{row}\n".encode("utf-8"))

        cs_rev_path = f"revisions/{lc.CSLIB_REPO}/pt/{platform}/tc/{tc_esc}/{rev_cs}.jsonl"
        cs_mod_path = f"modules/{lc.CSLIB_REPO}/pt/{platform}/tc/{tc_esc}/{rev_cs}.jsonl.gz"
        cs_art_path = f"artifacts/{lc.CSLIB_REPO}/{art_cs.removesuffix('.ltar')}.art"
        cf_rev_path = f"revisions/{lc.CSLIB_FRONTIER_REPO}/tc/{tc_esc}/{rev_cf}.jsonl"
        cf_mod_path = f"modules/{lc.CSLIB_FRONTIER_REPO}/tc/{tc_esc}/{rev_cf}.jsonl.gz"
        cf_art_path = f"artifacts/{lc.CSLIB_FRONTIER_REPO}/{art_cf.removesuffix('.ltar')}.art"
        pl_rev_path = f"revisions/{lc.DEFAULT_REPO}/tc/{tc_esc}/{rev_pl}.jsonl"
        pl_art_path = f"artifacts/{lc.DEFAULT_REPO}/{art_pl.removesuffix('.ltar')}.art"

        server = _ThreadingHttpServer(("127.0.0.1", 0), _FakeBucketHandler)
        server.files = {  # type: ignore[attr-defined]
            cs_rev_path: make_rev(h_cs, art_cs),
            cs_mod_path: make_mods("Cslib/Core", h_cs, art_cs, bytes_cs),
            cs_art_path: bytes_cs,
            cf_rev_path: make_rev(h_cf, art_cf),
            cf_mod_path: make_mods("CslibFrontier/Core", h_cf, art_cf, bytes_cf),
            cf_art_path: bytes_cf,
            pl_rev_path: make_rev(h_pl, art_pl),
            pl_art_path: bytes_pl,
        }
        server.missing_codes = {}  # type: ignore[attr-defined]
        server.requests = []  # type: ignore[attr-defined]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        base_url = f"http://127.0.0.1:{server.server_address[1]}"

        try:
            with tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp) / "standalone-paper"
                pkgs = work / ".lake" / "packages"
                for name, lf in (
                    ("cslib", 'name = "cslib"\n'),
                    ("cslib-frontier", 'name = "cslib-frontier"\nplatformIndependent = true\n'),
                    ("PaperLib", 'name = "FormalPapers"\nplatformIndependent = true\n'),
                ):
                    d = pkgs / name
                    d.mkdir(parents=True)
                    (d / "lakefile.toml").write_text(lf, encoding="utf-8")
                    (d / "lean-toolchain").write_text(tc + "\n", encoding="utf-8")
                (work / "lakefile.toml").write_text('name = "arxiv-2501-00102"\n', encoding="utf-8")
                (work / "lean-toolchain").write_text(tc + "\n", encoding="utf-8")
                (work / "lake-manifest.json").write_text(json.dumps({
                    "version": "1.3.0",
                    "packagesDir": ".lake/packages",
                    "packages": [
                        {"name": "cslib", "type": "git", "url": "https://github.com/leanprover/cslib", "rev": rev_cs, "inherited": True},
                        {"name": "«cslib-frontier»", "type": "git", "url": "https://github.com/cslib-community/cslib-frontier.git", "rev": rev_cf, "inherited": True},
                        {"name": "PaperLib", "type": "git", "url": "https://github.com/google-deepmind/formal-papers", "rev": rev_pl},
                    ],
                }), encoding="utf-8")

                bin_dir = Path(tmp) / "bin"
                bin_dir.mkdir()
                lake_log = Path(tmp) / "lake_calls.jsonl"
                _make_executable(
                    bin_dir / "lake",
                    f"#!{sys.executable}\n"
                    "import json, os, sys\n"
                    f"with open({str(lake_log)!r}, 'a', encoding='utf-8') as f:\n"
                    "    f.write(json.dumps({'cwd': os.getcwd(), 'argv': sys.argv[1:]}) + '\\n')\n",
                )
                _make_executable(
                    bin_dir / "curl",
                    f"#!{sys.executable}\n"
                    "import pathlib, shlex, sys, urllib.request\n"
                    "args = sys.argv[1:]\n"
                    "cfg = pathlib.Path(args[args.index('--config') + 1]).read_text(encoding='utf-8').splitlines()\n"
                    "for i in range(0, len(cfg), 2):\n"
                    "    url = shlex.split(cfg[i].split('=', 1)[1])[0]\n"
                    "    out = pathlib.Path(shlex.split(cfg[i + 1].split('=', 1)[1])[0])\n"
                    "    with urllib.request.urlopen(url, timeout=10) as resp:\n"
                    "        out.write_bytes(resp.read())\n",
                )

                cache_dir = Path(tmp) / "cache_ok"
                env_file = Path(tmp) / "env.sh"
                fake_home = Path(tmp) / "home"
                (fake_home / ".elan" / "bin").mkdir(parents=True)
                _make_executable(fake_home / ".elan" / "bin" / "lake", "#!/usr/bin/env bash\nexit 99\n")
                test_env = _isolated_env(bin_dir, fake_home)
                layers = lc.discover_layers(
                    work, gcs_base=base_url, root_repo=lc.DEFAULT_REPO, explicit_repo=False,
                    skip_tauceti=True, skip_formal_papers=False,
                )
                with mock.patch.dict(os.environ, test_env, clear=True), \
                     mock.patch.object(common, "detect_lean_platform", return_value=platform), \
                     mock.patch.object(lc, "discover_layers", return_value=layers):
                    rc = lc.main(["--root", str(work), "--cache-dir", str(cache_dir), "--skip-mathlib", "--env-file", str(env_file)])
                self.assertEqual(rc, 0)
                self.assertEqual((cache_dir / "artifacts" / art_cs).read_bytes(), bytes_cs)
                self.assertEqual((cache_dir / "artifacts" / art_cf).read_bytes(), bytes_cf)
                self.assertEqual((cache_dir / "artifacts" / art_pl).read_bytes(), bytes_pl)
                calls = [json.loads(ln) for ln in lake_log.read_text(encoding="utf-8").splitlines()]
                pkgs_added = [c["argv"][c["argv"].index("--package") + 1] for c in calls if "--package" in c["argv"]]
                self.assertEqual(pkgs_added, ["cslib", "cslib-frontier", "PaperLib"])
                self.assertIn("LAKE_ARTIFACT_CACHE=true", env_file.read_text(encoding="utf-8"))

                # Missing cslib (HTTP 403) & cslib-frontier (HTTP 404) must warn cleanly and still fetch PaperLib.
                server.files = {pl_rev_path: make_rev(h_pl, art_pl), pl_art_path: bytes_pl}  # type: ignore[attr-defined]
                server.missing_codes = {  # type: ignore[attr-defined]
                    f"revisions/{lc.CSLIB_REPO}/": 403,
                    f"revisions/{lc.CSLIB_FRONTIER_REPO}/": 404,
                }
                cache_fb = Path(tmp) / "cache_fb"
                env_fb = Path(tmp) / "env_fb.sh"
                stderr_buf = io.StringIO()
                with mock.patch.dict(os.environ, test_env, clear=True), \
                     mock.patch.object(common, "detect_lean_platform", return_value=platform), \
                     mock.patch.object(lc, "discover_layers", return_value=layers), \
                     mock.patch.object(sys, "stderr", stderr_buf):
                    rc_fb = lc.main(["--root", str(work), "--cache-dir", str(cache_fb), "--skip-mathlib", "--env-file", str(env_fb)])
                self.assertEqual(rc_fb, 0)
                err_txt = stderr_buf.getvalue()
                self.assertIn("warning: leanprover/cslib cache miss", err_txt)
                self.assertIn("HTTP 403", err_txt)
                self.assertIn("warning: cslib-community/cslib-frontier cache miss", err_txt)
                self.assertIn("HTTP 404", err_txt)
                self.assertEqual((cache_fb / "artifacts" / art_pl).read_bytes(), bytes_pl)
                self.assertTrue(env_fb.is_file())

                # Total miss across all layers still exits 0 without failing the build setup.
                server.files = {}  # type: ignore[attr-defined]
                cache_miss = Path(tmp) / "cache_miss"
                env_miss = Path(tmp) / "env_miss.sh"
                stderr_miss = io.StringIO()
                with mock.patch.dict(os.environ, test_env, clear=True), \
                     mock.patch.object(common, "detect_lean_platform", return_value=platform), \
                     mock.patch.object(lc, "discover_layers", return_value=layers), \
                     mock.patch.object(sys, "stderr", stderr_miss):
                    rc_miss = lc.main(["--root", str(work), "--cache-dir", str(cache_miss), "--skip-mathlib", "--env-file", str(env_miss)])
                self.assertEqual(rc_miss, 0)
                self.assertFalse(env_miss.exists())
                self.assertIn("warning: google-deepmind/formal-papers cache miss", stderr_miss.getvalue())
        finally:
            server.shutdown()
            server.server_close()

    def test_skip_env_vars(self) -> None:
        with mock.patch.dict(
            os.environ,
            {
                "FORMAL_PAPERS_CACHE_BUCKET": "   ",
                "FORMAL_PAPERS_SKIP_TAUCETI_R2": "1",
                "FORMAL_PAPERS_SKIP_CSLIB": "1",
                "FORMAL_PAPERS_SKIP_CSLIB_FRONTIER": "1",
                "FORMAL_PAPERS_SKIP_CACHE": "1",
            },
            clear=False,
        ):
            args = lc.parse_args([])
            self.assertEqual(args.bucket, lc.DEFAULT_BUCKET)
            self.assertTrue(args.skip_tauceti)
            self.assertTrue(args.skip_cslib)
            self.assertTrue(args.skip_cslib_frontier)
            self.assertTrue(args.skip_formal_papers)

        with mock.patch.dict(
            os.environ,
            {
                "FORMAL_PAPERS_CACHE_BUCKET": "",
                "FORMAL_PAPERS_SKIP_TAUCETI_R2": "0",
                "FORMAL_PAPERS_SKIP_CSLIB": "0",
                "FORMAL_PAPERS_SKIP_CSLIB_FRONTIER": "0",
                "FORMAL_PAPERS_SKIP_CACHE": "0",
            },
            clear=False,
        ):
            args_off = lc.parse_args([])
            self.assertEqual(args_off.bucket, lc.DEFAULT_BUCKET)
            self.assertFalse(args_off.skip_tauceti)
            self.assertFalse(args_off.skip_cslib)
            self.assertFalse(args_off.skip_cslib_frontier)
            self.assertFalse(args_off.skip_formal_papers)




if __name__ == "__main__":
    unittest.main()
