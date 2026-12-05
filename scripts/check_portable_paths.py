"""Reject case/normalization collisions between paths tracked in the Git index."""

from __future__ import annotations

import subprocess
import sys
from collections.abc import Iterable
import unicodedata


def collisions(paths: Iterable[str]) -> list[tuple[str, str]]:
  """Check directory entries as well as files, even if their children differ."""
  first: dict[str, str] = {}
  conflicts: set[tuple[str, str]] = set()
  for path in paths:
    while path:
      # A conservative portability policy, not an emulation of any filesystem:
      # compare Unicode canonical equivalents and ignore case, but avoid NFKC.
      key = unicodedata.normalize("NFC", unicodedata.normalize("NFD", path).casefold())
      previous = first.setdefault(key, path)
      if previous != path:
        conflicts.add(tuple(sorted((previous, path))))
      path = path.rpartition("/")[0]
  return sorted(conflicts)


def main() -> int:
  # Read the entire proposed tree, not just changed files or what the host
  # filesystem managed to check out. NUL framing preserves tabs and newlines.
  raw = subprocess.check_output(["git", "ls-files", "--cached", "--full-name", "-z", "--", ":/"])
  errors = collisions(p.decode("utf-8", "surrogateescape") for p in raw.split(b"\0") if p)
  for left, right in errors:
    print(f"Conflicting Git paths: {ascii(left)} and {ascii(right)}", file=sys.stderr)
  return int(bool(errors))


if __name__ == "__main__":
  sys.exit(main())
