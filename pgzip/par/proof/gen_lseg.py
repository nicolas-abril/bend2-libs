# Writes lseg.bend: seg.bend's segment loop against the model, the proof of
# pgzip/proof/seg.bend (gen_seg.py) on lanes: its text with a state on a
# lane array's tree, and with lstep.bend's STEP.
# Run from its directory: python3 gen_lseg.py OUT
import sys

GS = open("../../proof/gen_seg.py").read()


def sub(a, b, n=1):
    global GS
    assert GS.count(a) == n, (a, GS.count(a))
    GS = GS.replace(a, b)


LB = "Nat.double(Arr.AR.P2(e))"
OK = lambda t, os: "{Bool.and(Arr.AR.perf(e, %s), R.rep(Tw, e, %s, %s)) == True{} : Bool}" % (t, t, os)
GP = "+Ga: Arr.D.BT, +hGa: " + OK("Ga", "os") + ", +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, "
GP2 = GP.replace("{", "{{").replace("}", "}}")

sub("CPW = m.group(1)", 'CPW = m.group(1).replace("Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e))", "Nat.add(U32.to_nat(lim), 15n), %s)").replace("+dF1: Nat", "+Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat")' % LB)
sub('TY = "xb, z, I, N, n, d, eof, e, Q,', 'TY = "xb, z, I, N, n, d, eof, e, Tw, Q,')
sub('return f"Arr.AR.toArr(Pk.packr(e, {os_}))"', 'return "Arr.AR.toArr(Ga)"')
sub('f"W.slice(False{{}}, Ws.sph({s})', 'f"Lt.lslice(Ws.sph({s})')
sub('x => Ws.SR(', 'x => Lt.LSR(')
sub('def WZ(os_, pos, s, k):\n    return f"Ws.wz(d, {WIN}, n, e, {os_}, {pos}, {s}, {k})"', 'def WZ(os_, pos, s, k, t="Ga"):\n    return f"lwz(d, {WIN}, n, {t}, {pos}, {s}, {k})"')
sub("SG.seg(", "P.seg(", GS.count("SG.seg("))
# the outcome's state
sub("{{lhs == {WZ('os2', 'pos2', 's2', 'k')} : W.Wz}}, _ =>", "Lt.LQ(lhs, d, {WIN}, n, e, Tw, os2, pos2, s2, k), _ =>")
sub("+e: Nat, +Q: Nat", "+e: Nat, +Tw: Arr.D.BT, +Q: Nat", 3)
sub("eof, e, Q, T", "eof, e, Tw, Q, T", 5)
for a in ["s, Ws.KF{{}}", "s, Ws.KI{{}}", "Ws.SE{{r, o, ps}}, Ws.KL{{}}"]:
    sub("Ws.wz(d, rs, n, e, os, pos, " + a, "lwz(d, rs, n, t, pos, " + a, 2)
sub("+n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32", "+n: U32, +t: Arr.D.BT, +pos: U32", 3)
for a in ["SSF({fuel}, d, {WIN}, n, e, os1", "SSI({fuel}, d, {WIN}, n, e, os1", "SSE({fuel}, d, {WIN}, n, e, os1"]:
    sub(a, a.replace("e, os1", "g1"))
sub("SSF(fp, d, {WIN}, n, e, os, pos", "SSF(fp, d, {WIN}, n, Ga, pos")
sub("(Equal.trans(W.Wz, A, B, {WZ('os2', 'pos2', 's2', 'k')}, eAB, eB), (inv", "(Lh.LZ.tr(A, d, {WIN}, n, e, Tw, Ws.srd(s2), os2, pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2), B, eAB, eB), (inv")
# at a boundary
sub("(Ws.Rr{{os, pos, {SH1}, Ws.KF{{}}}}, (Equal.trans(", "(Ws.Rr{{os, pos, {SH1}, Ws.KF{{}}}}, ((Ga, (Equal.trans(")
sub("SSF(fp, d, {WIN}, n, Ga, pos, {SH1}, lim, eof, stop)),", "SSF(fp, d, {WIN}, n, Ga, pos, {SH1}, lim, eof, stop)), hGa)),")
sub("{CP}, +os: List<&2, U32>, +pos: U32, ", "{CP}, +os: List<&2, U32>, +pos: U32, " + GP2, 3)
sub('W1 = WZ("os1", "pos1", S1, k + "{}")', 'W1 = WZ("os1", "pos1", S1, k + "{}", "g1")')
sub("{W1}, eq1)", "{W1}, qe)")
# a slice's outcome opened: its tree g1
sub('t += f"{i4}match hx:\\n{i4}  case (+eq1, +q):\\n{i4}    match q:\\n', 't += f"{i4}match hx:\\n{i4}  case (+eq1, +q):\\n{i4}    match eq1:\\n{i4}      case (+g1, +eh):\\n"\n            i4 += " " * 8\n            t += f"{i4}match eh:\\n{i4}  case (+qe, +hG1):\\n{i4}    match q:\\n')
sub("{W1}, {cong}, {stop}), (inv1", "{W1}, {cong}, {stop}), hG1)), (inv1")
sub("(Ws.Rr{{os1, pos1, {S1}, {k}{{}}}}, (Equal.trans(", "(Ws.Rr{{os1, pos1, {S1}, {k}{{}}}}, ((g1, (Equal.trans(")
sub("os1, pos1, {S1}, inv1, ob1, Nt", "os1, pos1, g1, hG1, hB1, {S1}, inv1, ob1, Nt")
sub("Ws.STEP(False{{}}, {CA}, os1, pos1, ", "Lt.STEP({CA}, os1, pos1, g1, hG1, hB1, ")
sub("{CAS}, os1, pos1, r, o", "{CAS}, os1, pos1, g1, hG1, hB1, r, o")
sub('f"{ind}match ow1:\\n{ind}  case (+ob1, +kb1):\\n"\n            f"{ind}    RQT', 'f"{ind}match ow1:\\n{ind}  case (+ob1, +kb1):\\n"\n            f"{ind}    +hB1 = sfx.hB(os1, os, Q, ex1, hB)\\n"\n            f"{ind}    RQT')
for s in ['{SH1}', '{SVAL["SU"]}', '{SVAL["SS"]}']:
    sub("Ws.STEP(False{{}}, {CA}, os, pos, " + s, "Lt.STEP({CA}, os, pos, Ga, hGa, hB, " + s)
    sub("R(fp, {CAS}, os, pos, " + s, "R(fp, {CAS}, os, pos, Ga, hGa, hB, " + s)
sub("{CAS}, os, pos, r, o", "{CAS}, os, pos, Ga, hGa, hB, r, o")
sub("(Ws.Rr{{os, pos, Ws.SE{{r, o, ps}}, Ws.KL{{}}}}, ({{==}}, (hI", "(Ws.Rr{{os, pos, Ws.SE{{r, o, ps}}, Ws.KL{{}}}}, ((Ga, ({{==}}, hGa)), (hI")
# the lanes' seg starts each slice at floor 0 (SG.seg_pre(..., 0)): every
# lemma at floor 0
sub('sys.stdout.write(mbparam.generic(mbparam.prog("".join(out), _P), _P))', 'sys.stdout.write(mbparam.consumer(mbparam.prog("".join(out), _P, "0"), _P, "0"))')
# the head
i, j = GS.index('w(f"""# Lemma A'), GS.index("# The stop\n# --------")
H = '''w(f"""# A segment on lanes (seg.bend's seg) against the model: pgzip/proof/seg.bend's
# SEG with a lane array standing for the window's bytes (lhuf.bend's LZ).
# From a snapshot with the invariant it stops with the invariant: at the
# stream's end, at a boundary at or past the stop bit, the lanes' room
# used, or the view's end. Written by gen_lseg.py.
import Base
''' + "".join("import ../../../%s\n" % l for l in """deflate/proof/spec.bend as S
deflate/proof/stream.bend as St
deflate/proof/reader.bend as Rd
deflate/proof/hblock.bend as Hb
deflate/proof/wmodel.bend as Wm
deflate/proof/wput.bend as Wp
deflate/proof/wrun.bend as Wr
deflate/proof/whuf.bend as Wh
deflate/proof/weof.bend as We
deflate/proof/wstep.bend as Ws
deflate/deflate.bend as D
deflate/window.bend as W
pgzip/seg.bend as SG
pgzip/proof/seg.bend as Sg
proof-kit/lists.bend as Lk
proof-kit/packed.bend as Pk
proof-kit/array.bend as Arr
proof-kit/nat.bend as Nt""".split("\n")) + '''import ../seg.bend as P
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lhuf.bend as Lh
import ./lstep.bend as Lt

# the decoder's state snapshot s stands for, left by k, its lanes t
def lwz(+d: Nat, +rs: List<&2, U32>, +n: U32, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk) -> W.Wz:
  W.Wz{{Hb.BR(d, rs, n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s)}}

# a longer window still holds Q bytes
def app.hB(Y: List<&2, U32>, +os: List<&2, U32>, +Q: Nat, +h: {{Nat.is_lt(Pk.lenn(os), Q) == False{{}} : Bool}}) -> {{Nat.is_lt(Pk.lenn(Lk.lapp(Y, os)), Q) == False{{}} : Bool}}:
  match Y:
    case Nil{{}}:
      h
    case Con{{+y, +t}}:
      +x = Pk.lenn(Lk.lapp(t, os))
      Nt.le.nlt(Q, 1n+x, Nt.le.trans(Q, x, 1n+x, Nt.nlt.le(Q, x, app.hB(t, os, Q, h)), Nt.lt.le1(x, 1n+x, Nt.lt.self(x))))

def sfx.hB(+os1: List<&2, U32>, +os: List<&2, U32>, +Q: Nat, ex: Ws.SFX(os1, os), +h: {{Nat.is_lt(Pk.lenn(os), Q) == False{{}} : Bool}}) -> {{Nat.is_lt(Pk.lenn(os1), Q) == False{{}} : Bool}}:
  match ex:
    case (+Y, +q):
      %Equal.sym(List<&2, U32>, os1, Lk.lapp(Y, os), q) : {{Nat.is_lt(Pk.lenn(_), Q) == False{{}} : Bool}}
      app.hB(Y, os, Q, h)

'''
GS = GS[:i] + H + GS[j:]
# the stop test and how it stopped are pgzip/proof/seg.bend's
i, j = GS.index("# The stop\n# --------"), GS.index("# Exported: a segment's outcome")
GS = GS[:i] + GS[j:]
i, j = GS.index("def OR1("), GS.index("# a stopped state stays")
GS = GS[:i] + GS[j:]
for n in ["stp", "fin", "OR1", "OR2"]:
    import re
    GS = re.sub(r"(?<![\w.])%s\(" % n, "Sg.%s(" % n, GS)
GS = GS.replace("os.path.join(HERE, \"..\", \"..\", \"deflate\"", "os.path.join(\"../../../deflate\"").replace("os.path.abspath(__file__)", "'.'")
sys.argv[0] = "gen"
real = sys.stdout
sys.stdout = open(sys.argv[1], "w")
exec(GS, {"__name__": "gen"})
