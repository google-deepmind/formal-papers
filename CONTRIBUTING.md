# Contributing to Formal Papers & PaperLib

We'd love to accept your patches and contributions to this project. There are just a few small guidelines you need to follow.

## Contributor License Agreement

Contributions to this project must be accompanied by a Contributor License Agreement (CLA). You (or your employer) retain the copyright to your contribution; this simply gives us permission to use and redistribute your contributions as part of the project. Head over to <https://cla.developers.google.com/> to see your current agreements on file or to sign a new one.

You generally only need to submit a CLA once, so if you've already submitted one (even if it was for a different project), you probably don't need to do it again.

## Code Reviews

All submissions, including submissions by project members, require review. We use GitHub pull requests for this purpose. Consult [GitHub Help](https://help.github.com/articles/about-pull-requests/) for more information on using pull requests.

- **Formalizing or updating a paper/work** (including any new prerequisites needed for that paper) → fork and open a PR against **`formal-papers-<period>`** (never against `formal-papers`).
- **Improving `PaperLib/`** (proving an open `megatheorem`, fixing faithfulness/correctness issues, fixing attributions/annotations, or improving performance/code quality) → fork and open a PR against **`formal-papers`** (see [Section 2](#2-improve-paperlib-formal-papers) for scope).
- **Review focus (`formal-papers-<period>` vs. `PaperLib/`):** Period-repo paper packages (`Papers/<mod_id>/`) are leaf packages. Reviews check statement faithfulness against the compiled source, canonical carriers, non-vacuity and totalization guards, axiom and conjecture hygiene, upstream reuse, namespace and global hygiene, licensing/attribution, and zero committed raw manuscripts. Inside `namespace Papers.<mod_id>`, `@[expose] public section` is allowed and recommended, and paper PRs are **not** reviewed for import pruning (splitting `import Mathlib`, removing unused imports, or demoting `public import` to private `import`) or Lean proof-writing style nits (non-terminal bare `simp`, undocumented `change`/`show`, positional `.1`/`.2` projections, or `>50`-line proofs); forbidden security/isolation imports (`import Lean`, `import Lake`, `import Mathlib.Lean`, and cross-paper `import Papers.<other>`) remain strictly banned. Stricter shared-library rules (plain `public section`, minimal/pruned imports, and proof-quality standards) apply only to `PaperLib/` PRs in `formal-papers`.
- **Re-review trigger (`/review`):** If a PR receives requested changes and is labeled `awaiting-author`, push your fixes to the PR branch and wait for CI to pass. When you've pushed your fixes and are ready for another review, comment `/review` on the PR.

## Community Guidelines

This project follows [Google's Open Source Community Guidelines](https://opensource.google/conduct/).

## Generative AI Contributions

All submissions to Google Open Source projects need to follow Google's Contributor License Agreement (CLA), which covers any original work of authorship included in the submission. This doesn't prohibit the use of coding assistance tools, including tool-, AI-, or machine-generated code, as long as these submissions abide by the CLA's requirements.

AI-integrated tools must not be listed as commit authors or co-authors (for example, in `Co-Authored-By:` trailers), and the origins of submitted material must not be misrepresented.

## Licensing & Raw Sources

- All code and documentation in Git are licensed under the [Apache License, Version 2.0](LICENSE). Retain existing copyright and license notices, and include the Apache-2.0 header on new `.lean` files (`Released under Apache 2.0 license as described in the file LICENSE.`).
- Third-party sources must carry a permissive license (`CC BY 4.0/3.0/2.5/2.0/1.0`, `CC0 1.0`, `CC-PDM-1.0`, `CC-PDDC`, `Apache-2.0`, `MIT`, `BSD-2-Clause`, `BSD-3-Clause`, or public domain) with required attribution in `README.md` and `.lean` headers, or be your own `arXiv-1.0` paper contributed as an author or copyright holder under the Google CLA. Excluded: third-party `arXiv-1.0`, `CC BY-NC*`, `CC BY-ND*`, `CC BY-SA*`, copyleft licenses (`GPL`, `LGPL`, `AGPL`, `MPL`), all-rights-reserved manuscripts, empirical/survey texts with no mathematical theorems, and pure-formalization or proof-assistant papers (in Lean, Rocq/Coq, Isabelle, Agda, HOL, etc.) that only formalize existing results or report proof-assistant tooling/benchmarks without proving new standalone mathematical theorems (works proving new mathematical theorems with a companion formalization are in scope—credit the companion artifact in `formalization.yaml` under `related_formalizations` and in `README.md`, and write clean-room Lean 4 from the mathematical prose rather than copying incompatible or unattributed proof-assistant code).
- **Never commit or stage raw manuscript source files.** Stage arXiv / LaTeX / PDF sources locally in gitignored `.source/` only, verify `.source/`, `source/`, and any upstream `.tex` or `.pdf` manuscript files are absent from `git status` and the PR diff, and link the canonical URL in `formalization.yaml`.

## Prerequisites

`git` (`>= 2.25`), `curl`, `python3` (`>= 3.10`), and [`elan`](https://github.com/leanprover/elan) (`curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`).

## 1. Formalize a paper (`formal-papers-<period>`)

### Quick commands

Replace `formal-papers-2024` and `arxiv/2407.14091` with your target period repository and work path (`{arxiv,journals,books,other}/<id-or-slug>/`, or `<year>/{arxiv,journals,books,other}/<id-or-slug>/` for pre-2000 repos):

```bash
git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2024
cd formal-papers-2024 && git sparse-checkout set arxiv/2407.14091
# Create lakefile.toml, lean-toolchain, lake-manifest.json, LICENSE,
# formalization.yaml (v0.4), README.md, and Papers/arxiv_2407_14091/*.lean
cd arxiv/2407.14091 && lake exe cache get && lake build
```

Before pushing, verify diff hygiene and use [`.github/pull_request_template.md`](.github/pull_request_template.md) for the PR body:

```bash
# `period_ci.py` ships in PaperLib v4.37.0+; on an existing v4.36.0-pinned work,
# run `formalization_yaml.py validate` and `check_source_options.py` instead.
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
git -C formal-papers-2024 status --short   # confirm zero .source/, source/, .tex, or .pdf files
git push --force-with-lease -u origin formalize/arxiv-2407.14091
```

<details>
<summary>Detailed step-by-step workflow (fork, sparse checkout, scaffold, audit, and PR gates)</summary>

**Directory layout:** For 2000 onward (`formal-papers-2000`..`2027`), works live at `{arxiv,journals,books,other}/<id-or-slug>/` (with Lean modules in `Papers/<mod_id>/*.lean`, e.g. `Papers/arxiv_2407_14091/Main.lean`). For decade, century, and `pre1500` repos, works live at `<year>/{arxiv,journals,books,other}/<id-or-slug>/` (e.g. `1998/arxiv/math/9801001/` in `formal-papers-1990s`).

#### Step 1: Check duplicates, open PRs, and source license

Before starting, confirm that the work is not already in `TARGET_REPO` (or in an open PR on `TARGET_REPO`), and verify on its arXiv abstract page that the target version carries an eligible permissive license (see [Licensing & Raw Sources](#licensing--raw-sources); `arXiv-1.0` requires that you hold copyright and sign the Google CLA).

#### Step 2: Fork and blobless sparse-clone `formal-papers-<period>`

```bash
set -euo pipefail
PAPER_ID="2407.14091"                  # replace with target arXiv ID
TARGET_REPO_NAME="formal-papers-2024"  # matching publication year / decade / century
TARGET_REPO="google-deepmind/$TARGET_REPO_NAME"
SUBDIR="arxiv/$PAPER_ID"
MOD_ID="arxiv_2407_14091"
BRANCH="formalize/arxiv-$PAPER_ID"
GH_USER="$(gh api user --jq .login)"

gh repo fork "$TARGET_REPO" --clone=false
git clone --filter=blob:none --no-checkout "https://github.com/$GH_USER/$TARGET_REPO_NAME.git" "./$TARGET_REPO_NAME"
cd "./$TARGET_REPO_NAME"
git remote add upstream "https://github.com/$TARGET_REPO.git"
git fetch upstream main
git sparse-checkout init --cone
git sparse-checkout set "$SUBDIR"
git checkout -b "$BRANCH" upstream/main
```

#### Step 3: Scaffold the work package and fetch prebuilt caches

Never compile `Mathlib`, `TauCeti`, or `PaperLib` from scratch:

```bash
REPO_DIR="$(pwd)"

mkdir -p "$REPO_DIR/$SUBDIR"
# Create lakefile.toml (pinning the latest released PaperLib tag), lean-toolchain,
# lake-manifest.json, LICENSE (Apache-2.0), formalization.yaml (v0.4), README.md,
# and Papers/$MOD_ID/Main.lean (mirroring any existing package in $TARGET_REPO_NAME).
cd "$REPO_DIR/$SUBDIR"

lake exe cache get
FP_DIR="$(for d in .lake/packages/PaperLib .lake/packages/FormalPapers .lake/packages/formal-papers; do [ -d "$d" ] && printf '%s\n' "$d" && break; done)"
```

*(If Lake's `--filter=tree:0` clone stalls on `PaperLib`, pre-clone `.lake/packages/PaperLib` with `git clone --depth=1 --branch v4.37.0 https://github.com/google-deepmind/formal-papers.git .lake/packages/PaperLib` and re-run `lake exe cache get`.)*

#### Step 4: Stage the paper source locally (gitignored `.source/`)

Download the upstream LaTeX/PDF source into `.source/` (gitignored by the period repo's `.gitignore`) and confirm `git status --ignored` lists `.source/` as ignored. Never stage or commit `.source/`, `source/`, or upstream `.tex`/`.pdf` files.

#### Step 5: Formalize and self-review

1. Map all compiled definitions, theorems, and figures up to `\end{document}`, and check existing declarations in `Mathlib`, `TauCeti`, `cslib`, `cslib-frontier`, and `PaperLib` before defining new types or lemmas.
2. Implement under `Papers/$MOD_ID/*.lean` (`module` header, 100% inside `namespace Papers.$MOD_ID`, `@[expose] public section` allowed and recommended, no `Papers/$MOD_ID.lean` umbrella file, no `import Lean`/`Lake`/`Mathlib.Lean` or cross-paper `import Papers.<other>`, `0` `sorry`, standard Lean axioms + documented `PaperLib` `megatheorem`s, non-vacuity witnesses, totalization guards, and attribution header if required; paper PRs are not reviewed for import pruning or Lean proof-writing style nits).
3. Author standalone `README.md` (top source-version notice linking `formalization.yaml`, verified `arXiv:<id>vN`, `## Source & Attribution` when required, section-to-Lean map, and collegial `## Formalization Notes` for any clarified hypotheses or source discrepancies; leave optional `fidelity.divergences` unset in `formalization.yaml` and do not embed raw `\label{...}` tags).
4. Audit every elaborated declaration (`#check @decl`), unfolded definition body, `#print axioms` footprint, non-vacuity and totalization guards, and `README.md` against the compiled source in `.source/`.

#### Step 6: Run pre-PR verification gates

Inside `"$REPO_DIR/$SUBDIR"`:

```bash
lake build --no-ansi -q
lake exe runLinter --no-build "Papers.$MOD_ID"
lake exe module-system "Papers.$MOD_ID"
lake exe axioms --root Papers
python3 "$FP_DIR/scripts/check_source_options.py" "Papers/$MOD_ID"
python3 "$FP_DIR/scripts/formalization_yaml.py" validate formalization.yaml
if [ -f "$FP_DIR/scripts/period_ci.py" ]; then
  python3 "$FP_DIR/scripts/period_ci.py" check-static --paper-dir .
fi
```

#### Step 7: Commit, push to fork, and open the PR

```bash
cd "$REPO_DIR"
git add "$SUBDIR"
git diff --cached --name-only   # confirm only $SUBDIR files and zero .source/ or raw manuscripts
git commit -m "Formalize arXiv:$PAPER_ID"
git push --force-with-lease -u origin "$BRANCH"
```

Fill out `"$REPO_DIR/$SUBDIR/.lake/pr_body.md"` from `"$REPO_DIR/$SUBDIR/$FP_DIR/.github/pull_request_template.md"` (`gh pr create --body-file` does not auto-apply GitHub templates), then open the PR:

```bash
gh pr create \
  --repo "$TARGET_REPO" \
  --base main \
  --head "$GH_USER:$BRANCH" \
  --title "Formalize arXiv:$PAPER_ID: <Short Paper Title>" \
  --body-file "$REPO_DIR/$SUBDIR/.lake/pr_body.md"
```

If reviewers request changes and label the PR `awaiting-author`, push your fixes to your branch and wait for CI to pass. When you've pushed your fixes and are ready for another review, comment `/review` on the PR.

</details>

### Updating an arXiv formalization to a newer version

- **Single canonical path (no side-by-side directories):** Keep one canonical `[<year>/]arxiv/<id>/` package on `main` per arXiv paper — never create side-by-side versioned directories such as `arxiv/<id>v2/`. Existing `vN` formalizations remain valid as-is until revisited.
- **License check before upgrading `vN` → `vM`:** Before updating a formalization from `vN` to a newer revision `vM`, verify that `vM` still carries a permissive, Apache-2.0-compatible license (see [Licensing & Raw Sources](#licensing--raw-sources); or is contributed by an author or copyright holder under the Google CLA). If `vM` switched to a non-permissive license, keep the formalization pinned to the permissively licensed `vN` revision without incorporating material from `vM`.
- **In-place upgrade parity:** When upgrading in place from `vN` to `vM`, update `formalization.yaml` (`sources[0].arxiv_version` and any versioned `url` / `id`), the top-of-`README.md` source-version notice and `## Source & Attribution`, `.lean` attribution headers, and compiled TeX citations together so `scripts/formalization_yaml.py validate` passes with full `vM` parity.

## 2. Improve `PaperLib` (`formal-papers`)

### Scope of `PaperLib` contributions

- **In scope:**
  - Proving (discharging) existing `megatheorem`s, including supporting definitions and lemmas directly needed for the proof.
  - Fixing faithfulness, mathematical correctness, or misformulation issues in existing `PaperLib` declarations.
  - Fixing attributions, scholarly citations, or `annotations/PaperLib/` metadata.
  - Improving performance, proof quality, code quality, upstream reuse, documentation, or tooling.
- **Out of scope:**
  - Extending `PaperLib/` with new mathematical material that does not discharge an existing `megatheorem` — including standalone library additions or preparatory PRs adding prerequisites ahead of a future paper formalization.
    - **What to do instead:** Include all prerequisites needed for a paper formalization inside the paper package (`Papers/<mod_id>/` in `formal-papers-<period>`) alongside the paper formalization itself. Maintainers periodically run passes across formalized papers to extract suitable shared prerequisites into `PaperLib/`.
  - **Retrofitting conjectures with external proof links:** Do not open docstring-only PRs to add links to later papers or external Lean repositories claiming to resolve an already-formalized conjecture. Docstrings document the declaration as stated in its source paper; we do not maintain a live index of subsequent external resolutions (and cannot verify or vouch for unmerged external repositories). To contribute a resolution, formalize the proving paper in `formal-papers-<period>` (or discharge an open `PaperLib` `megatheorem` directly in this repository).

```bash
git clone --filter=blob:none https://github.com/google-deepmind/formal-papers
cd formal-papers && lake exe cache get
# Edit PaperLib/<Area>/<Subarea>/<Mod>.lean (+ companion annotations/PaperLib/ JSONL)
python3 scripts/check_source_options.py --all
python3 scripts/check_annotations.py
python3 scripts/reverse_cone_ci.py --diff-base origin/main --execute
```

Companion annotations under `annotations/PaperLib/` follow the [`literature-links`](https://github.com/mathlib-initiative/literature-links) JSONL schema. Open a PR from your fork against `formal-papers` `main` using [`.github/pull_request_template.md`](.github/pull_request_template.md).
