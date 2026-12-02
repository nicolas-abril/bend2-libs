# Splits the generated proof/dfi5.bend into dfi5.bend (the helpers, PBM, PBQ) and dfi6.bend (DFPI): `python3 proof/split_dfi5.py proof/dfi5.bend proof/dfi6.bend`
import sys, re
s=open(sys.argv[1]).read()
i=s.index('def CZ('); m=s.index('# Exported: DFP for')
hdr=s[:i]; helpers=s[i:m]; dfpi=s[m:]
names=re.findall(r"^def ([\w.]+)\(", helpers, re.M)
for n in sorted(names, key=len, reverse=True):
    dfpi=re.sub(r"(?<![\w.])"+re.escape(n)+r"\(", "Q5."+n+"(", dfpi)
dfpi=dfpi.replace("Q5.Q5.","Q5.")
hdr6=hdr.replace("part 5: DFPI", "part 6: DFPI").replace("import ./dfi3.bend as Qd\n","import ./dfi3.bend as Qd\nimport ./dfi5.bend as Q5\n")
open(sys.argv[1],'w').write(hdr.replace("part 5: DFPI, DFP for a whole run", "part 5: the next-state and PB facts DFPI (dfi6.bend) uses, for a whole run")+helpers)
open(sys.argv[2],'w').write(hdr6+dfpi)
