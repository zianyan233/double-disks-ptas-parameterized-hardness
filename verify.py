#!/usr/bin/env python3
"""Cold replay both parts. Requires Lean 4.33.1 and the pinned Mathlib environment."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python >=3.10 without -O")

root=Path(__file__).resolve().parent
env=os.environ.copy()
paths=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
if not paths:
    raise SystemExit("Use a Mathlib environment; see README")
env["LEAN_PATH"]=os.pathsep.join(paths)
found=0
for name,reports,suites in [("q1",102,5),("q2",79,3)]:
    folder=root/name
    tracked=(folder/"verification/clean.log").read_bytes()
    meta=json.loads((folder/"RESULT.json").read_text())["verification"]
    digest=hashlib.sha256(tracked).hexdigest()
    if digest!=meta["log_sha256"] or meta["lean_reports"]!=reports or len(meta["exact_tests"])!=suites:
        raise SystemExit("Inconsistent reference metadata for "+name)
    proc=subprocess.run([sys.executable,"-B","verify.py"],cwd=folder,env=env,capture_output=True)
    if proc.returncode or proc.stderr or proc.stdout!=tracked:
        sys.stderr.buffer.write(proc.stdout+proc.stderr)
        raise SystemExit("Cold replay failed or output differs for "+name)
    if proc.stdout.count(b"depends on axioms:")+proc.stdout.count(b"does not depend on any axioms")!=reports:
        raise SystemExit("Incorrect axiom report count for "+name)
    if proc.stdout.count(b".py OK:")!=suites:
        raise SystemExit("Incorrect finite-suite count for "+name)
    found+=reports
    print(name, "PASS:", reports,"Lean declarations;",suites,"exact suites; log SHA256",digest,flush=True)
print("Combined PASS:",found,"axiom reports and 8 exact suites, both outputs byte-identical")
