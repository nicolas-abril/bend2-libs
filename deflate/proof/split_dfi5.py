# Splits the generated proof/dfi5.bend into dfi5.bend (the light helpers),
# dfi6.bend (DFPI) and one file per heavy lemma (q5split.FILES: dfi5r NR,
# dfi5w NW, dfi5s HS1, dfi5c HC1, dfi5p PBM + PBQ; the whole file overflowed
# the checker's machine stack although each def passes alone):
# `python3 proof/split_dfi5.py proof/dfi5.bend proof/dfi6.bend`
# Reproduces dfi5.bend and dfi6.bend byte for byte. dfi5r/w/s/c/p.bend were
# hand-edited after the split (NR into dfi5r1..r6 by a script that is lost;
# HSN/RMX, R1.HSK/HCK in dfi5w/s/c/p): for them this split is historical.
import sys, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from q5split import FILES, requal
s=open(sys.argv[1]).read()
i=s.index('def CZ('); m=s.index('# Exported: DFP for')
hdr=s[:i].replace("import ../../proof-kit/nat.bend as Nt\n", ""); helpers=s[i:m]; dfpi=s[m:]
names=re.findall(r"^def ([\w.]+)\(", helpers, re.M)
for n in sorted(names, key=len, reverse=True):
    dfpi=re.sub(r"(?<![\w.])"+re.escape(n)+r"\(", "Q5."+n+"(", dfpi)
dfpi=dfpi.replace("Q5.Q5.","Q5.")
hdr6=hdr.replace("part 5: DFPI", "part 6: DFPI").replace("import ./dfi3.bend as Qd\n","import ./dfi3.bend as Qd\nimport ./dfi5.bend as Q5\n")
hdr5=hdr.replace("part 5: DFPI, DFP for a whole run", "part 5: the next-state and PB facts DFPI (dfi6.bend) uses, for a whole run")
# each def as a chunk (a comment line just before a def goes with it)
chunks=[]
for c in re.split(r"\n(?=#|def )", helpers.rstrip("\n")):
    if chunks and chunks[-1].startswith("#") and "\ndef " not in chunks[-1]: chunks[-1]+="\n"+c
    else: chunks.append(c)
keep=[]; moved={k: [] for k in FILES}
WHERE={n: k for k, (_, ns) in FILES.items() for n in ns}
for c in chunks:
    n=re.search(r"^def ([\w.]+)\(", c, re.M).group(1)
    (moved[WHERE[n]] if n in WHERE else keep).append(c)
open(sys.argv[1],'w').write(hdr5+"\n".join(keep)+"\n")
DESC={"r": "the room after an emitted block (NR)", "w": "the writer invariant after an emitted block (NW)",
      "s": "the hs bound of the next block (HS1)", "c": "the hs bound for HST (HC1)", "p": "PB from its components (PBM, PBQ)"}
for k,(f,ns) in FILES.items():
    body="\n".join(moved[k])+"\n"
    for n in names:
        if n in ns: continue
        alias="Q5"+WHERE[n] if n in WHERE else "Q5"
        body=re.sub(r"(?<![\w.])"+re.escape(n)+r"\(", alias+"."+n+"(", body)
    h=hdr5.replace("part 5: the next-state and PB facts", f"part 5{k}: {DESC[k]}, split from dfi5;\n# the next-state and PB facts")
    h=requal(h.replace("import ./dfi3.bend as Qd\n","import ./dfi3.bend as Qd\nimport ./dfi5.bend as Q5\n")+body)
    if not re.search(r"(?<![\w.])Q5\.", body): h=h.replace("import ./dfi5.bend as Q5\n","")
    open(os.path.join(os.path.dirname(sys.argv[1]), f+'.bend'),'w').write(h)
open(sys.argv[2],'w').write(requal(hdr6+dfpi))
