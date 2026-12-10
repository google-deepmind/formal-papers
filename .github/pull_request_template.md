<!--
Note for AI coding agents: `gh pr create --body-file` does not auto-apply GitHub PR templates.
Copy this template, fill every applicable section honestly, and pass it via `--body-file`.
-->

## Summary

- **Contribution type:** [ ] Paper formalization (`formal-papers-<period>`) · [ ] `PaperLib` improvement / megatheorem discharge (`formal-papers`) · [ ] Tooling / docs
- **Source work (if applicable):** e.g. `arXiv:YYYY.NNNNNvN` / DOI / canonical URL
- **Target package path:** e.g. `arxiv/2407.14091/` or `PaperLib/<Area>/<Subarea>/<Mod>.lean`
- **Main theorems / declarations formalized:**
  - `...`

## Licensing & Attribution

- [ ] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed (or will sign) the [Google CLA](https://cla.developers.google.com/).
- [ ] Any AI tools used are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of submitted material are accurately represented.
- [ ] Source license verified permissive (`CC-BY-4.0 / 3.0 / 2.5 / 2.0 / 1.0`, `CC0-1.0`, `CC-PDM-1.0`, `CC-PDDC`, `Apache-2.0`, `MIT`, `BSD-2-Clause`, `BSD-3-Clause`, or public domain — no `NC`/`ND`/`SA`) OR I am an author/copyright holder of the source work (`arXiv-1.0`).
- [ ] For `CC-BY` / `CC0` works: `README.md ## Source & Attribution` and `/- Source paper attribution (adapted work): ... -/` headers after `module` are included.
- [ ] **No raw manuscript / paper source files committed** (`.source/` and `source/` are absent from `git status` and this PR diff).

## Verification Checklist

- [ ] `lake build` compiles cleanly with zero `sorry`, zero `admit`, and zero warnings.
- [ ] `lake exe runLinter` and `lake exe module-system` pass on all touched modules.
- [ ] `lake exe axioms` audited — standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, plus any cited `PaperLib` `megatheorem`s disclosed below:
  - Axioms / megatheorems used: *(paste `lake exe axioms` summary)*
- [ ] For work PRs (`formal-papers-<period>`): static & metadata gates pass (`scripts/fix_lean_lint.py --check`, `scripts/check_source_options.py`, `scripts/formalization_yaml.py validate`, and `scripts/doctor.py check-pr`).
- [ ] For `PaperLib/` PRs (`formal-papers`): `scripts/pre_commit.py`, `scripts/check_annotations.py`, and `scripts/reverse_cone_ci.py` pass.
- [ ] Statement fidelity audited against compiled source (non-vacuity witnesses included; totalization guards checked; no `ERRATA*.md` or `PROGRESS.md`; `status.axioms` omitted from hand-authored `formalization.yaml`).

## Formalization Notes / Caveats

*(Optional — summarize any minor repairable discrepancies documented in `README.md ## Formalization Notes`, or write "None".)*
