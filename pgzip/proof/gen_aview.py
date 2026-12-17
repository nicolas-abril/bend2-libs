# Run from the bend2-libs root: python3 pgzip/proof/gen_aview.py
import re
def split(t):
    out,d,c=[],0,""
    for ch in t:
        if ch in "<({[": d+=1
        elif ch in ">)}]": d-=1
        if ch=="," and d==0: out.append(c.strip()); c=""
        else: c+=ch
    if c.strip(): out.append(c.strip())
    return out
def names(t): return [x.split(":",1)[0].strip().lstrip("+-") for x in split(t)]

class pr:
    split=staticmethod(split)
src=open('pgzip/proof/seg.bend').read()
m=re.search(r"\ndef SEG\((?:\+mfl: U32, )?fuel: Nat, (.*?), \+os: List<&2, U32>, \+pos: U32, \+s: Ws.Sp",src)
ps=pr.split(m.group(1)); names=[p.split(':',1)[0].strip().lstrip('+') for p in ps]; ty={n:p.split(':',1)[1].strip() for n,p in zip(names,ps)}
P=", ".join(f"+{n}: "+re.sub(r'\bxb\b','16n',ty[n]) for n in names if n not in('xb','hxb'))
A=", ".join({'xb':'16n','hxb':'{==}'}.get(n,n) for n in names)
W2="Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))"
def LHS(x): return f"SG.seg(Wd.wfuel(n, lim), {x}, lim, eof, stop)"
RS=f"SG.reseat(Ws.wz(d0, Wp.win(z, I0, N0), n0, e, os, pos, s, Ws.KI{{}}), {W2}, sw, n)"
ST="Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Wf.ssh(s, sw, Sx), Ws.KL{})"
hdr=[l for l in open('pgzip/proof/aseg.bend').read().split('\n') if l.startswith('import ')]
cases="""    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}
"""
out=f"""# Lemma A' (PAR-PLAN.md 3): a segment paused at its view's end goes on,
# on any larger view of the same input, as lemma A's segment does. Written
# by gen_aview.py from proof/seg.bend's SEG parameters.
{chr(10).join(hdr)}

# the paused snapshot set on the new view is the live one, moved by sw
def RSE(+d0: Nat, +R0: List<&2, U32>, +n0: U32, +d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +sw: U32, +Sx: Nat)
    -> {{SG.reseat(Ws.wz(d0, R0, n0, e, os, pos, s, Ws.KI{{}}), Arr.AR.toArr(Pk.packr(d, R)), sw, n) == Ws.wz(d, R, n, e, os, pos, Wf.ssh(s, sw, Sx), Ws.KL{{}}) : W.Wz}}:
  match s:
{cases}
# Exported: lemma A'. A pause (KI) of a segment over the view z[I0, I0 + N0)
# (n0 bytes, not the input's end), with the invariant lemma A gives it; a
# view z[I, I + N) whose byte 0 is the old one's byte sw (hs, eV) and that
# still holds the reader (hP). The segment set on the new view (reseat) and
# run keeps the invariant for the same blocks (T, F, G as before: so the
# output and where it ends are those of a decode with the larger view from
# the start), and stops as lemma A's does, at the same kinds of place.
def AVIEW({P}, +hn64x: {{==}}X
"""
out=out.replace(", +hn64x: {==}X\n",f""",
    +d0: Nat, +I0: Nat, +N0: Nat, +n0: U32, +sw: U32, +Sx: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(16n, z, I0, N0, False{{}}, T, Q, F, G, os, pos, s), +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}},
    +hs: {{U32.to_nat((Hb.rpos(Ws.srd(s)) - sw : U32)) == Nat.sub(Hb.rP(Ws.srd(s)), Sx) : Nat}}, +hP: {{Nat.is_lt(N, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == False{{}} : Bool}}, +eV: {{Nat.add(I, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == Nat.add(I0, Hb.rP(Ws.srd(s))) : Nat}})
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(16n, {LHS(RS)}, z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  +inv = Wf.INV.F(z, I0, N0, I, N, eof, T, Q, F, G, os, pos, sw, Sx, s, hI, hs, hP, eV)
  +s1 = Wf.ssh(s, sw, Sx)
  +hf = Wv.VB(16n, {{==}}, z, I, N, eof, n, hn, lim, Ws.srd(s1), Ws.INV.R(16n, z, I, N, eof, T, Q, F, os, G, pos, s1, inv))
  Sg.RQT(16n, {LHS(RS)}, {LHS(ST)},
    Equal.cong(W.Wz, W.Wz, w => {LHS('w')}, {RS}, {ST}, RSE(d0, Wp.win(z, I0, N0), n0, d, Wp.win(z, I, N), n, e, os, pos, s, sw, Sx)),
    z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, os, ([], {{==}}), Sg.SEG(Wd.wfuel(n, lim), {A}, os, pos, s1, inv, hO, hf))
""")
# mbparam.py: the run's floor mfl through every lemma
import sys; sys.path.insert(0,'deflate/proof'); import mbparam
open('pgzip/proof/aview.bend','w').write(mbparam.generic(mbparam.prog(out,'pgzip/proof/aview.bend'),'pgzip/proof/aview.bend'))
