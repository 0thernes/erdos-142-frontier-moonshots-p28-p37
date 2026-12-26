#!/usr/bin/env python3
import pathlib, re, sys

BAD = re.compile(r'\b(sorry|admit|axiom|native_decide)\b|@\[extern\]')
root = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(root.rglob("*.lean"))
bad = 0
for lf in lean_files:
    if ".lake" in lf.parts:
        continue
    txt = lf.read_text(encoding="utf-8", errors="replace")
    txt = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    txt = re.sub(r'--.*', '', txt)
    for m in BAD.finditer(txt):
        ls = txt.rfind("\n", 0, m.start()) + 1
        le = txt.find("\n", m.end())
        line = txt[ls:le if le != -1 else len(txt)]
        if "#print axioms" in line:
            continue
        print(f"BAD TOKEN in {lf.relative_to(root)}: {line.strip()}")
        bad += 1
ax_files = [p for p in sorted(root.rglob("AXIOMS.txt")) if ".lake" not in p.parts]
thms = 0
for af in ax_files:
    for line in af.read_text(encoding="utf-8").splitlines():
        if "depends on" in line:
            thms += 1
            if any(x in line for x in ("sorryAx", "ofReduceBool", "trustCompiler")):
                print(f"BAD AXIOM in {af.relative_to(root)}: {line}")
                bad += 1
print(f"Audited {len(lean_files)} Lean files, {len(ax_files)} AXIOMS.txt files ({thms} theorems), {bad} violations.")
sys.exit(1 if bad else 0)
