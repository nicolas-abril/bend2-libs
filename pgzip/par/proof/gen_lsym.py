# writes lsym.bend: deflate/proof/fsym.bend's entry lemmas (gen_fsym2.py) for
# lane.bend's loop; run as: python3 -I gen_lsym.py OUT, from this directory
import sys, re
D = "../../../deflate/proof/"
sys.path.insert(0, D)
from gen_lib import *
N = "Nat"; U = "U32"; BO = "Bool"
o = []
w = o.append
w('''# One symbol of the lanes loop (lane.bend): deflate/proof/fsym.bend's LIT,
# EOBT, LENT and DIST for its own functions. Written by gen_lsym.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/fsym.bend as Fs
import ../../../proof-kit/array.bend as Arr
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln
''')
hR = lambda R: lt(f"U32.to_nat({R})", "S.p2(26n)")
hl4 = lt("U32.to_nat(lU)", "S.p2(4n)")
E = lambda R: f"EN({R}, lU)"
EH = f"+R: U32, +lU: U32, +hR: {hR('R')}, +hl: {hl4}"
# fsym.bend's entry lemmas as lane.bend's loop has them (see lsym_fsym2.py)
src = open("lsym_fsym2.py").read()
a, b = 'f"Bool.and(U32.is_ge({d}, 20), U32.is_le(({d} + 3 : U32), pos))"', 'f"U32.is_ge({d}, 10)"'
assert a in src
src = src.replace(a, b).replace("F.put(", "Ln.put(").replace("F.copy(", "Ln.copy(")
src = re.sub(r"\bF\.fz_(?!copied)", "Ln.fz_", src)
exec(src)
t = re.sub(r"(?<![\w.])(ULT|UGE|EHIT|EN|E12|E13|E20|ANDS)\(", r"Fs.\1(", "".join(o))
open(sys.argv[1], "w").write(t)
