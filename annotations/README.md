# Literature Annotations (`literature-links`)

This directory stores bibliographic citations and provenance for **PaperLib** in the [`mathlib-initiative/literature-links`](https://github.com/mathlib-initiative/literature-links) (`v1.0.2`, Apache-2.0) companion format.

## Layout

- `annotations/_defaults.json`: Root defaults inherited by every annotation file below.
- `annotations/PaperLib/<Area>/<Subarea>/<Module>.jsonl`: 1-to-1 newline-delimited JSON sidecars mirroring `PaperLib/<Area>/<Subarea>/<Module>.lean` without invalidating `.olean` caches.
  - External citations (`role`: `"states"`, `"defines"`, `"proves"`, `"exposition"`, `"conjectures"`) record verified CSL-JSON `citation` metadata, persistent `identifiers` (`openalex`, `doi`, `arxiv`, `zbmath`, `mr`, `isbn`, or `mathlib_bib`), and SKOS `relation` (`exactMatch`, `narrowMatch`, `closeMatch`, `broadMatch`, `relatedMatch`).

## Validation

```bash
# Requires `literature-links` (https://github.com/mathlib-initiative/literature-links, v1.0.2)
literature-links scan annotations --root annotations
python3 scripts/check_annotations.py --annotations-dir annotations
```
