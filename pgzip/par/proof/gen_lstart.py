# Writes lstart.bend: pgzip/proof/rest.bend's SEGS (a segment from a restart
# key) for seg.bend's loop on lanes. python3 gen_lstart.py OUT
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '../../proof/rest.bend')).read()
i = src.index('def SEGS('); sig, body = src[i:src.index('\n\n', i)].split('\n  +s0 : Ws.Sp', 1)
# the lanes' seg is at floor 0 (lseg.bend): rest.bend's mfl is 0, its seg's
# floor dropped (the lanes' seg has none)
import re
sig = sig.replace('(+mfl: U32, ', '(').replace('Sg.RQS(mfl, ', 'Sg.RQS(').replace(', lim, eof, stop, mfl)', ', lim, eof, stop)')
sig = re.sub(r'\bmfl\b', '0', sig)
sig = sig.replace('-> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(', '-> Sigma<&2, &2, Ws.Rr, y => Lg.RQS(')
sig = sig.replace('SG.seg(', 'P.seg(').replace('Arr.AR.toArr(Pk.packr(e, os)), pos)', 'Arr.AR.toArr(Ga), pos)')
sig = sig.replace(' z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:', ' z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>:')
sig = sig.replace('Lk.Bd(e)) == True{} : Bool}, +hQ', 'Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ')
sig = sig.replace('+stop: U32, +T:', '+stop: U32, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +T:')
sig = sig.replace('+pos: U32, +o: Nat', '+pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +o: Nat')
A = 'SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos)'
L = 'Lg.lwz(d, Wp.win(z, I, N), n, Ga, pos, s0, Ws.KL{})'
wins = 'Wp.win(z, I, N)'
bod = f'''
  +s0 : Ws.Sp = Ws.SH{{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp({wins}, U32.to_nat(b))), o, fs, ps, False{{}}}}
  +hNd = Rs.ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
  +hf = Wv.VB(xb, hxb, z, I, N, eof, n, hn, lim, Ws.srd(s0), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s0, inv))
  +rn = Lg.SEG(Wd.wfuel(n, lim), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, s0, inv, hO, hf)
  +sta = STAL(z, I, N, n, d, hd, hNd, Ga, pos, b, hbn, j, o, fs, ps)
  Lg.RQT(xb, P.seg(Wd.wfuel(n, lim), {A}, lim, eof, stop), P.seg(Wd.wfuel(n, lim), {L}, lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => P.seg(Wd.wfuel(n, lim), w, lim, eof, stop), {A}, {L}, sta),
    z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os, ([], {{==}}), rn)
'''
sta = '''# start_at's state is the restart snapshot's
def STAL(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +Ga: Arr.D.BT, +pos: U32, +b: U32, +hBN: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +j: U32, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) ->
    {SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos) == Lg.lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}, Ws.KL{}) : W.Wz}:
'''
a = open(os.path.join(here, '../../proof/aseg.bend')).read()
k = a.index('def STA('); t = a[a.index('\n  +wn = ', k):a.index('\n\n', k)]
t = t.replace('LTT(', 'As.LTT(').replace('Bn', 'U32.to_nat(b)').replace('b, U32.to_nat(b), hb,', 'b, U32.to_nat(b), {==},').replace('Pk.packr(e, os)', 'Ga')
assert 'Pk.packr(e' not in sig + t
hdr = '''# A segment on lanes from a restart key (seg.bend's start_at, then the lanes'
# seg): pgzip/proof/rest.bend's SEGS with a lane array Ga standing for the
# window's bytes through a table Tw (lrep.bend). A region's first chunk is
# this with the marker lanes for the 32 KiB before its key, whatever they
# are. Written by gen_lstart.py.
import Base
'''
imp = [l for l in src.splitlines() if l.startswith('import ') and l != 'import Base']
imp = [l.replace('../../', '../../../').replace('import ../seg.bend', 'import ../../seg.bend').replace('import ../chk.bend', 'import ../../chk.bend').replace('import ./', 'import ../../proof/') for l in imp]
imp = [l for l in imp if l.endswith((' S',' St',' Hb',' Wp',' Wr',' Ws',' Wv',' Wd',' Wt',' D',' W',' Words',' SG',' As',' Lk',' Pk',' Arr',' Nt'))]
imp += ['import ../../proof/rest.bend as Rs', 'import ../seg.bend as P', 'import ./lrep.bend as R', 'import ./lloop.bend as Ll', 'import ./lseg.bend as Lg']
text = hdr + '\n'.join(imp) + '\n\n' + sta + t.lstrip('\n') + '\n\n# Exported\n' + sig + bod
sys.path.insert(0, os.path.join(here, '../../../deflate/proof'))
import mbparam
open(sys.argv[1], 'w').write(mbparam.consumer(text, sys.argv[1], '0'))
