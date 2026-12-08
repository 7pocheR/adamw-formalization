#!/usr/bin/env python3
"""Check the published source identities and self-contained reader assets."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
from collections import Counter


ROOT = Path(__file__).resolve().parents[1]


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    failures: list[str] = []
    manifest = json.loads((ROOT / "verification/source-manifest.json").read_text())
    entries = manifest["sources"]
    modules = {entry["module"] for entry in entries}
    categories = Counter(entry["category"] for entry in entries)
    expected = {"project": 365, "dependency": 868, "audit": 1, "annotation-supplement": 2}
    if dict(categories) != expected:
        failures.append(f"Unexpected source counts: {dict(categories)}")
    for entry in entries:
        path = ROOT / entry["path"]
        if not path.is_file() or digest(path.read_bytes()) != entry["sha256"]:
            failures.append(f"Source identity mismatch: {entry['path']}")
            continue
        # Imports from Lean and the pinned Lake dependencies are resolved by Lake.
        for imported in re.findall(r"(?m)^\s*(?:(?:public|meta|private)\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.]*)", path.read_text()):
            if imported.startswith(("AdamW.", "Modern", "NN.", "FloatLib.")) and imported not in modules:
                failures.append(f"Missing project/dependency import: {entry['module']} -> {imported}")

    html_path = ROOT / "docs/index.html"
    html = html_path.read_text()
    match = re.search(r'<script type="application/json" id="data">(.*?)</script>', html, re.S)
    if not match:
        failures.append("Reader data block is missing")
    else:
        data = json.loads(match.group(1))
        integrity = json.loads((ROOT / "verification/reader-integrity.json").read_text())
        if digest(html_path.read_bytes()) != integrity["public_html_sha256"]:
            failures.append("Reader HTML identity mismatch")
        if len(data["annotations"]) != 214 or len(data["sources"]) != 51:
            failures.append("Reader annotation/source count mismatch")
        for label, value in [("annotations", data["annotations"]), ("embedded_sources", data["sources"])]:
            actual = digest(json.dumps(value, sort_keys=True).encode())
            if actual != integrity[f"original_{label}_sha256"]:
                failures.append(f"Reader scientific content changed: {label}")
        for source in data["sources"].values():
            if digest(source["text"].encode()) != source["sha256"]:
                failures.append(f"Embedded source identity mismatch: {source['path']}")
        assets: set[str] = set()

        def inspect(value: object) -> None:
            if isinstance(value, dict):
                for item in value.values():
                    inspect(item)
            elif isinstance(value, list):
                for item in value:
                    inspect(item)
            elif isinstance(value, str) and value.startswith("adamw-formalization-assets/"):
                if re.fullmatch(r"[A-Za-z0-9_./-]+", value):
                    assets.add(value)

        inspect(data)
        for relative in assets:
            if not (ROOT / "docs" / relative).is_file():
                failures.append(f"Missing reader asset: {relative}")
        pdf = ROOT / "docs/adamw-formalization-annotated.pdf"
        if digest(pdf.read_bytes()) != integrity["annotated_pdf_sha256"]:
            failures.append("Annotated PDF identity mismatch")

    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"Verified {len(entries)} source files, their local import coverage, 214 annotations, 51 embedded sources and reader assets.")
    print("This integrity check does not rerun the Lean compiler.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
