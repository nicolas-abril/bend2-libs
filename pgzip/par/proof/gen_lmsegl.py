#!/usr/bin/env python3
# Writes lmsegl.bend: lmseg.bend (the reader never moves back, the
# segment) on lanes: gen_lmseg.py's text with a state on a lane array's
# tree (lseg.bend's lwz, RQS, SSF, lstep.bend's lslice and STEP), as
# gen_lseg.py makes lseg.bend from proof/gen_seg.py, and a lane twin of
# lmono's SAME (a stopped lane slice keeps its reader).
# Run from its directory: python3 gen_lmsegl.py OUT
import sys

GS = open("gen_lmseg.py").read()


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
sub('def WZ(os_, pos, s, k):\n    return f"Ws.wz(d, {WIN}, n, e, {os_}, {pos}, {s}, {k})"', 'def WZ(os_, pos, s, k, t="Ga"):\n    return f"Lsg.lwz(d, {WIN}, n, {t}, {pos}, {s}, {k})"')
sub("SG.seg(", "P.seg(", GS.count("SG.seg("))
sub("SG.seg_pre(", "SG.seg_pre(", GS.count("SG.seg_pre("))
# the outcome: lseg's RQS, with Tw
sub("Sigma<&2, &2, Sg.RQS(xb, lhs, z, I, N, n, d, eof, e, Q,", "Sigma<&2, &2, Lsg.RQS(xb, lhs, z, I, N, n, d, eof, e, Tw, Q,")
sub("+e: Nat, +Q: Nat", "+e: Nat, +Tw: Arr.D.BT, +Q: Nat", 2)
sub("eof, e, Q, T", "eof, e, Tw, Q, T", 2)
sub("((Equal.trans(W.Wz, A, B, {WZ('os2', 'pos2', 's2', 'k')}, eAB, eB), (inv", "((Lh.LZ.tr(A, d, {WIN}, n, e, Tw, Ws.srd(s2), os2, pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2), B, eAB, eB), (inv")
# stopped states stay (lseg's)
for a in ["Sg.SSF({fuel}, d, {WIN}, n, e, os1", "Sg.SSI({fuel}, d, {WIN}, n, e, os1", "Sg.SSE({fuel}, d, {WIN}, n, e, os1"]:
    sub(a, a.replace("Sg.", "Lsg.").replace("e, os1", "g1"))
sub("Sg.SSF(fp, d, {WIN}, n, e, os, pos", "Lsg.SSF(fp, d, {WIN}, n, Ga, pos")
# at a boundary
sub("(Ws.Rr{{os, pos, {SH1}, Ws.KF{{}}}}, ((Equal.trans(", "(Ws.Rr{{os, pos, {SH1}, Ws.KF{{}}}}, (((Ga, (Equal.trans(")
sub("Lsg.SSF(fp, d, {WIN}, n, Ga, pos, {SH1}, lim, eof, stop)),", "Lsg.SSF(fp, d, {WIN}, n, Ga, pos, {SH1}, lim, eof, stop)), hGa)),")
sub("{CP}, +os: List<&2, U32>, +pos: U32, ", "{CP}, +os: List<&2, U32>, +pos: U32, " + GP2, 3)
sub('W1 = WZ("os1", "pos1", S1, k + "{}")', 'W1 = WZ("os1", "pos1", S1, k + "{}", "g1")')
sub("{W1}, eq1)", "{W1}, qe)", 3)
# a slice's outcome opened: its tree g1
sub('t += f"{i4}match hx:\\n{i4}  case (+eq1, +q):\\n{i4}    match q:\\n', 't += f"{i4}match hx:\\n{i4}  case (+eq1, +q):\\n{i4}    match eq1:\\n{i4}      case (+g1, +eh):\\n"\n            i4 += " " * 8\n            t += f"{i4}match eh:\\n{i4}  case (+qe, +hG1):\\n{i4}    match q:\\n')
sub("{W1}, {cong}, {stop}), (inv1", "{W1}, {cong}, {stop}), hG1)), (inv1")
sub("(Ws.Rr{{os1, pos1, {S1}, {k}{{}}}}, ((Equal.trans(", "(Ws.Rr{{os1, pos1, {S1}, {k}{{}}}}, (((g1, (Equal.trans(")
sub("os1, pos1, {S1}, inv1, ob1, Nt", "os1, pos1, g1, hG1, hB1, {S1}, inv1, ob1, Nt")
sub("Ws.STEP(False{{}}, {CA}, os1, pos1, ", "Lt.STEP({CA}, os1, pos1, g1, hG1, hB1, ")
sub("{CAS}, os1, pos1, r, o", "{CAS}, os1, pos1, g1, hG1, hB1, r, o")
sub('f"{ind}match ow1:\\n{ind}  case (+ob1, +kb1):\\n"\n            f"{ind}    MQT', 'f"{ind}match ow1:\\n{ind}  case (+ob1, +kb1):\\n"\n            f"{ind}    +hB1 = Lsg.sfx.hB(os1, os, Q, ex1, hB)\\n"\n            f"{ind}    MQT')
for s in ['{SH1}', '{SVAL["SU"]}', '{SVAL["SS"]}']:
    sub("Ws.STEP(False{{}}, {CA}, os, pos, " + s, "Lt.STEP({CA}, os, pos, Ga, hGa, hB, " + s)
    sub("R(fp, {CAS}, os, pos, " + s, "R(fp, {CAS}, os, pos, Ga, hGa, hB, " + s)
sub("{CAS}, os, pos, r, o", "{CAS}, os, pos, Ga, hGa, hB, r, o")
sub("(Ws.Rr{{os, pos, Ws.SE{{r, o, ps}}, Ws.KL{{}}}}, (({{==}}, (hI", "(Ws.Rr{{os, pos, Ws.SE{{r, o, ps}}, Ws.KL{{}}}}, (((Ga, ({{==}}, hGa)), (hI")
# a stopped lane slice keeps its reader: the lane SAME
sub("Lm.SAME(False{{}}, s, d, {WIN}, n, {OUT('os')}, pos, lim, eof, {hst})", "SAME(s, d, {WIN}, n, {OUT('os')}, pos, lim, eof, {hst})")
# every lemma at floor 0 (the lanes' seg)
sub('sys.stdout.write(mbparam.generic(mbparam.prog("".join(out), _P), _P))', 'sys.stdout.write(mbparam.consumer(mbparam.prog("".join(out), _P, "0"), _P, "0"))')
sub('_P = os.path.join(HERE, "lmseg.bend")', '_P = os.path.join(HERE, "lmsegl.bend")')
sub('HERE = os.path.dirname(os.path.abspath(__file__))', "HERE = '.'")
# the head
sub("""# The reader never moves back (PAR-PLAN.md 5, step 10's gap), the
# segment: proof/seg.bend's SEG with one more fact, the reader's view of
# the input at the end is no longer than at the start (Hb.rview: its bits
# left; so 8 bp - bc, its bit position in the view, did not fall). A
# slice that goes on reads bits (wstep's prog, MEAS); one that stops keeps
# its reader (lmono's SAME, EQV).
# Generated by gen_lmseg.py (from proof/gen_seg.py).
""", """# The reader never moves back on lanes (hxk, PAR-PLAN.md 10): lseg.bend's
# SEG (seg.bend's seg on lanes) with lmseg.bend's one more fact, the
# reader's view of the input at the end is no longer than at the start. A
# slice that goes on reads bits (wstep's prog, MEAS); one that stops keeps
# its reader (SAME below, lmono's EQV). Written by gen_lmsegl.py.
""")
sub("import ../../seg.bend as SG\n", "import ../../seg.bend as SG\nimport ../seg.bend as P\nimport ../lane.bend as Ln\n")
sub("import ./lmono.bend as Lm\n", """import ./lmono.bend as Lm
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lhuf.bend as Lh
import ./lstep.bend as Lt
import ./lseg.bend as Lsg

# A stopped lane slice keeps its reader
# -------------------------------------

def WCR(full: Bool, short: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +h: {{Lm.stay(P.wc_run(full, short, k, br, out, pos, hs, last)) == True{{}} : Bool}}) -> {{Lm.zr(P.wc_run(full, short, k, br, out, pos, hs, last)) == Lm.zrb(br) : Hb.RS}}:
  match full, short:
    case True{{}}, x:
      {{==}}
    case False{{}}, True{{}}:
      {{==}}
    case False{{}}, False{{}}:
      Lm.FT({{Lm.zr(P.wc_run(False{{}}, False{{}}, k, br, out, pos, hs, last)) == Lm.zrb(br) : Hb.RS}}, Lm.stay(W.wc_of(Ln.codes(k, br, out, pos, hs, last))), Lm.WCO(Ln.codes(k, br, out, pos, hs, last)), h)

def SHF(r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +lim: U32, +h: {{Lm.stay(P.sl_huf(r, out, pos, hs, last, lim)) == True{{}} : Bool}}) -> {{Lm.zr(P.sl_huf(r, out, pos, hs, last, lim)) == Lm.bro(r) : Hb.RS}}:
  match r:
    case (br, +b):
      +kr = (W.room(pos, lim) / 258 : U32)
      +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
      WCR(U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), W.min(kr, ki), br, out, pos, hs, last, h)

def WSR(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, +last: Bool, +h: {{Lm.stay(P.ws_run(full, short, m, left, br, out, pos, last)) == True{{}} : Bool}}) -> {{Lm.zr(P.ws_run(full, short, m, left, br, out, pos, last)) == Lm.zrb(br) : Hb.RS}}:
  match full, short:
    case True{{}}, x:
      {{==}}
    case False{{}}, True{{}}:
      {{==}}
    case False{{}}, False{{}}:
      Lm.FT({{Lm.zr(P.ws_run(False{{}}, False{{}}, m, left, br, out, pos, last)) == Lm.zrb(br) : Hb.RS}}, Lm.stay(W.ws_of(P.st_copy(U32.to_nat((m .&. 3 : U32)), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{{br, out, 0, pos, last}})), (left - m : U32))), Lm.WSO(P.st_copy(U32.to_nat((m .&. 3 : U32)), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{{br, out, 0, pos, last}})), (left - m : U32)), h)

def SST(r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, +last: Bool, +lim: U32, +eof: Bool, +h: {{Lm.stay(P.sl_sto(r, out, pos, left, last, lim, eof)) == True{{}} : Bool}}) -> {{Lm.zr(P.sl_sto(r, out, pos, left, last, lim, eof)) == Lm.bro(r) : Hb.RS}}:
  match r:
    case (br, +bb):
      +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
      +rr = W.room(pos, lim)
      +m = W.min(W.min(left, rr), a)
      WSR(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last, h)

# Exported: a lane slice from a snapshot that leaves the decoder stopped
# keeps its reader (lmono's SAME on lanes)
def SAME(s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, out: Array<U32>, +pos: U32, +lim: U32, +eof: Bool, +h: {{Lm.stay(Lt.lslice(Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof)) == True{{}} : Bool}}) -> {{Lm.zr(Lt.lslice(Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof)) == Lm.zrb(Hb.BR(d, rs, n, Ws.srd(s))) : Hb.RS}}:
  match s:
    case Ws.SE{{+r, +o, +ps}}:
      {{==}}
    case Ws.SH{{+r, +o, +fs, +ps, last}}:
      match last:
        case True{{}}:
          {{==}}
        case False{{}}:
          Lm.SHL(W.avail(Hb.BR(d, rs, n, r), eof), out, pos, eof, h)
    case Ws.SU{{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}}:
      SHF(W.avail(Hb.BR(d, rs, n, r), eof), out, pos, D.Hs{{Hb.RHF(Lt1, l1, nU1, False{{}}), Hb.RHF(Lt2, l2, nU2, True{{}})}}, fin, lim, h)
    case Ws.SS{{+p, +P, +bs, +fin, +o, +fs, +ps, +left}}:
      SST(W.avail(Hb.BR(d, rs, n, Hb.RS{{p, 0, 0, P, 0n}}), eof), out, pos, left, fin, lim, eof, h)
""")
sys.argv[0] = "gen"
sys.stdout = open(sys.argv[1], "w")
exec(GS, {"__name__": "gen"})
