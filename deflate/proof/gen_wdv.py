# Generates wdv.bend, the drive's induction (step 5 of PROOF-PLAN.md's
# "Streaming"): the parameter lists are long and shared, so they are
# macros here.
#   python3 gen_wdv.py > wdv.bend
# (xparam.py's consumer pass gives wstep's lemmas their view bytes xb = 16)
import xparam

UP = 'Arr.C4.Nat.up(32n, 1n)'

# the drive's constants
CPD = ', '.join([
    '+z: List<&2, U32>', '+out: List<&2, U32>', '+F: List<&2, U32>', '+W: Nat', '+hW: {U64.up(64n, 1n) == W : Nat}',
    '+hF: {St.onto(out, []) == F : List<&2, U32>}', '+hob: {Sp.is_bytes(out) == True{} : Bool}',
    '+hFU: {Nat.is_lt(Pk.lenn(F), W) == True{} : Bool}', '+hLo: {List.length(&2, U32, out) == Pk.lenn(F) : Nat}',
    '+d: Nat', '+e: Nat', '+lim: U32', '+cin: U32', '+w: Bool', '+Q: Nat', '+Q4: Nat', '+T: List<&2, Bool>',
    '+dF1: Nat', '+FL: Arr.D.BT', '+lf: List<&2, Nat>', '+ef: {St.fixlit() == lf : List<&2, Nat>}',
    '+dF2: Nat', '+FD: Arr.D.BT', '+ld: List<&2, Nat>', '+ed: {St.fixdst() == ld : List<&2, Nat>}',
    '+hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}',
    '+hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}', '+hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}',
    '+hd: {Nat.is_lt(d, 32n) == True{} : Bool}', '+h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}',
    '+he: {Nat.is_lt(e, 32n) == True{} : Bool}', '+h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}',
    '+hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}',
    '+hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}',
    '+hlimQ: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool}',
    '+hQ: {S.p2(15n) == Q : Nat}', '+hQ4: {Ob.dd(Q4) == Q : Nat}', '+hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}',
    '+hB64: {Nat.is_lt(Nat.add(Lk.Bd(d), 64n), %s) == True{} : Bool}' % UP,
    '+zn: U64.U64', '+hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}', '+hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}',
    '+B: Nat', '+hBW: {Nat.is_lt(B, W) == True{} : Bool}', '+K: Nat', '+pd: Nat', '+hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}',
    '+hEB: {Nat.add(B, K) == Nat.add(Pk.lenn(z), 16n) : Nat}', '+hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}',
    '+Eu: Nat', '+hEu: {Eu == B : Nat}'])
CPA = ('z, out, F, W, hW, hF, hob, hFU, hLo, d, e, lim, cin, w, Q, Q4, T, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hd, h2, he, h2e, '
       'hlim, hlim3, hlimQ, hQ, hQ4, hT, hB64, zn, hzn, hz, B, hBW, K, pd, hpd, hEB, hTl, Eu, hEu')

# the invariant's constants
SCD = '+z: List<&2, U32>, +out: List<&2, U32>, +F: List<&2, U32>, +d: Nat, +e: Nat, +lim: U32, +cin: U32, +w: Bool, +Q: Nat, +T: List<&2, Bool>, +Eu: Nat'
SCA = 'z, out, F, d, e, lim, cin, w, Q, T, Eu'

def XM(I, N):
    return 'Nat.sub(Pk.lenn(z), Nat.add(%s, %s))' % (I, N)

# the facts of a drive state (DF's, in order)
FACTS = [
    ('ez', '{zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}) : W.Wz}'),
    ('hn', '{U32.to_nat(n) == N : Nat}'),
    ('hi', '{U64.to_nat(inb) == I : Nat}'),
    ('hzI', '{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}'),
    ('hE', '{Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}'),
    ('hEd', '{Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool}'),
    ('mf', 'MF(w, eof, N, cin, d)'),
    ('hI', 'Ws.INV(z, I, N, eof, T, Q, F, G, os, pos, s)'),
    ('hO', '{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}'),
    ('hb', '{U64.to_nat(base) == Pk.lenn(G) : Nat}'),
    ('hY', '{Nat.add(Pk.lenn(G), Y) == Pk.lenn(F) : Nat}'),
    ('hacc', '{Wc.aok(acc, out) == True{} : Bool}'),
    ('hss', '{Wd.all_ge(ss, 32768) == True{} : Bool}'),
    ('hf', '{Nat.is_lt(Nat.add(Wc.qm(Q, %s), Y), Wc.qm(Q, f)) == True{} : Bool}' % XM('I', 'N')),
]
EXS = [('I', 'Nat'), ('N', 'Nat'), ('n', 'U32'), ('os', 'List<&2, U32>'), ('pos', 'U32'), ('s', 'Ws.Sp'), ('G', 'List<&2, U32>'), ('Y', 'Nat')]

# the state after a run, its facts but ez, hI, hO and with hf at 1n+p
STD = ', '.join(['+I: Nat', '+N: Nat', '+n: U32', '+inb: U64.U64', '+eof: Bool', '+ss: List<&2, U32>', '+base: U64.U64', '+acc: List<&2, Wd.Wv>', '+G: List<&2, U32>', '+Y: Nat']
                + ['+%s: %s' % (k, t.replace('Wc.qm(Q, f)', 'Wc.qm(Q, 1n+p)')) for (k, t) in FACTS if k not in ('ez', 'hI', 'hO')])
STA = 'I, N, n, inb, eof, ss, base, acc, G, Y, ' + ', '.join(k for (k, t) in FACTS if k not in ('ez', 'hI', 'hO'))

WIN = 'Wp.win(z, I, N)'
def WZ(os, pos, s, k):
    return 'Ws.wz(d, %s, n, e, %s, %s, %s, Ws.%s{})' % (WIN, os, pos, s, k)
def AFTER(y, eof='eof'):
    return 'Wd.dw_after(%s, inb, %s, z, zn, cin, ss, base, acc)' % (y, eof)
RUNX = 'W.run(Wd.wfuel(n, lim), %s, lim, eof)' % WZ('os', 'pos', 's', 'KL')
INVA = 'z, I, N, eof, T, Q, F, G'

out = []
w = out.append
CNT = [0]

def destr(var, names, ind):
    # match a right-nested Sigma var into names; returns the new indent
    cur = var
    for i, nm in enumerate(names[:-1]):
        CNT[0] += 1
        nxt = 'q%d' % CNT[0]
        w(' ' * ind + 'match %s:' % cur)
        w(' ' * (ind + 2) + 'case (+%s, +%s):' % (nm, nxt))
        ind += 4
        cur = nxt
    return ind, cur

w('''# Step 5 of PROOF-PLAN.md's "Streaming", the drive's induction: DI(ds, f)
# is the invariant of a drive state with fuel f (at the end: the drive is
# ok; between runs: the state is a live snapshot of the model on z's
# window from I, of N bytes, with INV, the windows shown aok, base the
# history's length, the drop requests at least 32768 and the fuel measure
# qm(Q, |z| - (I + N)) + (|F| - |G|) under qm(Q, f)). DSTEP: one run keeps
# it, with one less fuel (DKL: the stream's end, DKF: the output window
# full, DKI: the input short, in window mode MF); DRV: so the drive ends
# ok. Generated by gen_wdv.py.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../SPEC.bend as Sp
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./weof.bend as We
import ./outbuf.bend as Ob
import ./wmodel.bend as Wm
import ./wout.bend as Wo
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wget.bend as Wg
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./wfill.bend as Wf
import ./wu64.bend as Wu
import ../../u64/u64.bend as U64
import ./wdi.bend as Wi
import ./wend.bend as Wn
import ./wacc.bend as Wc
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Small facts
# -----------

def LL(x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, v => 1n+v, Pk.lenn(Lk.lapp(t, y)), Nat.add(Pk.lenn(t), Pk.lenn(y)), LL(t, y))

def LENS(+F: List<&2, U32>, +os: List<&2, U32>, +G: List<&2, U32>, +Y0: List<&2, U32>, +eY: {F == Lk.lapp(Y0, Lk.lapp(os, G)) : List<&2, U32>}) -> {Pk.lenn(F) == Nat.add(Pk.lenn(Y0), Nat.add(Pk.lenn(os), Pk.lenn(G))) : Nat}:
  Equal.trans(Nat, Pk.lenn(F), Pk.lenn(Lk.lapp(Y0, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y0), Nat.add(Pk.lenn(os), Pk.lenn(G))), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), F, Lk.lapp(Y0, Lk.lapp(os, G)), eY),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(Y0, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y0), Pk.lenn(Lk.lapp(os, G))), Nat.add(Pk.lenn(Y0), Nat.add(Pk.lenn(os), Pk.lenn(G))), LL(Y0, Lk.lapp(os, G)),
      Equal.cong(Nat, Nat, x => Nat.add(Pk.lenn(Y0), x), Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), LL(os, G))))

def KFY(+F: List<&2, U32>, +os: List<&2, U32>, +G: List<&2, U32>, +Y: Nat, +hY: {Nat.add(Pk.lenn(G), Y) == Pk.lenn(F) : Nat}, sf: Ws.SFX(F, Lk.lapp(os, G))) -> {Nat.is_lt(Pk.lenn(os), 1n+Y) == True{} : Bool}:
  match sf:
    case (+Y0, +eY):
      Wc.OSY(Pk.lenn(G), Y, Pk.lenn(Y0), Pk.lenn(os), Equal.trans(Nat, Nat.add(Pk.lenn(G), Y), Pk.lenn(F), Nat.add(Pk.lenn(Y0), Nat.add(Pk.lenn(os), Pk.lenn(G))), hY, LENS(F, os, G, Y0, eY)))

def KFW(+out: List<&2, U32>, +F: List<&2, U32>, +hF: {St.onto(out, []) == F : List<&2, U32>}, +hob: {Sp.is_bytes(out) == True{} : Bool}, +os: List<&2, U32>, +G: List<&2, U32>, sf: Ws.SFX(F, Lk.lapp(os, G)), +base: U64.U64, +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hos: {Nat.is_lt(Pk.lenn(os), %s) == True{} : Bool})
    -> {Wd.win_ok(out, Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}) == True{} : Bool}:
  match sf:
    case (+Y0, +eY):
      Wi.WOK(out, F, hF, hob, os, G, Y0, eY, base, hb, hos)

def EWN(eof: Bool, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, 16n)
    case False{}:
      Nt.le.refl(N)

def N64(+N: Nat, +eof: Bool, +d: Nat, +hEd: {Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool}, +hB64: {Nat.is_lt(Nat.add(Lk.Bd(d), 64n), %s) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 64n), %s) == True{} : Bool}:
  Nt.lelt(Nat.add(N, 64n), Nat.add(Lk.Bd(d), 64n), %s, Nt.add.le.l(N, Lk.Bd(d), 64n, Nt.le.trans(N, Wr.ew(eof, N), Lk.Bd(d), EWN(eof, N), Nt.lt.succ(Wr.ew(eof, N), Lk.Bd(d), hEd))), hB64)

def C258(+A: Nat, +P2: Nat, +h: {Nat.is_lt(Nat.add(A, 258n), Nat.add(P2, 258n)) == True{} : Bool}) -> {Nat.is_lt(A, P2) == True{} : Bool}:
  +h1 = Wf.RWL(Nat.add(258n, A), Nat.add(A, 258n), Nat.add(P2, 258n), True{}, Arr.C4.Nat.add_comm(258n, A), h)
  +h2 = Wf.RWR(Nat.add(258n, A), Nat.add(258n, P2), Nat.add(P2, 258n), True{}, Arr.C4.Nat.add_comm(258n, P2), h1)
  Equal.trans(Bool, Nat.is_lt(A, P2), Nat.is_lt(Nat.add(258n, A), Nat.add(258n, P2)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(258n, A), Nat.add(258n, P2)), Nat.is_lt(A, P2), Wc.ADDLT(258n, A, P2)), h2)

def SUBLT1(V: Nat, K: Nat, +h0: {Nat.is_lt(0n, K) == True{} : Bool}, +hk: {Nat.is_lt(V, K) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(V, K), V) == True{} : Bool}:
  match V:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, K), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, K), True{}, Equal.sym(Bool, Nat.is_lt(0n, K), False{}, hk), h0))
    case 1n+(+v):
      match K:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+v, 0n), 1n+v) == True{} : Bool}, h0)
        case 1n+(+k):
          Hb1.sub.le(v, k)

# Exported: S < S + K <= Z: Z - (S + K) < Z - S
def SUBLT2(+Z: Nat, +S: Nat, +K: Nat, +h0: {Nat.is_lt(0n, K) == True{} : Bool}, +hz: {Nat.is_lt(Z, Nat.add(S, K)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(Z, Nat.add(S, K)), Nat.sub(Z, S)) == True{} : Bool}:
  Wf.RWL(Nat.sub(Z, Nat.add(S, K)), Nat.sub(Nat.sub(Z, S), K), Nat.sub(Z, S), True{}, Equal.sym(Nat, Nat.sub(Nat.sub(Z, S), K), Nat.sub(Z, Nat.add(S, K)), Wf.SSUB(Z, S, K)), SUBLT1(Nat.sub(Z, S), K, h0, Wf.SUBLE(Z, S, K, hz)))
''' % (UP, UP, UP, UP))

# INV's projections
INVD = '+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +h: Ws.INV(z, I, N, eof, T, Q, F, G, os, pos, s)'
PROJ = [
    ('GIR', 0, '{Hb.rinv(Ws.srd(s)) == True{} : Bool}'),
    ('GIP', 1, '{Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(Ws.srd(s)))) == False{} : Bool}'),
    ('GIV', 2, '{Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s))) == S.app(Wm.menc(Ws.smod(s)), T) : List<&2, Bool>}'),
    ('GIA', 3, '{U32.to_nat(pos) == Pk.lenn(os) : Nat}'),
    ('GIS', 6, '{Wm.msem(Ws.smod(s), Lk.lapp(os, G)) == F : List<&2, U32>}'),
]
w('# INV\'s parts')
for (nm, k, ty) in PROJ:
    w('def %s(%s) -> %s:' % (nm, INVD, ty))
    w('  match h:')
    w('    case (+g, +q):')
    ind = 6
    cur = 'g'
    for i in range(k):
        w(' ' * ind + 'match %s:' % cur)
        w(' ' * (ind + 2) + 'case (+a%d, +g%d):' % (i, i))
        ind += 4
        cur = 'g%d' % i
    if k < 6:
        w(' ' * ind + 'match %s:' % cur)
        w(' ' * (ind + 2) + 'case (+x, +y):')
        w(' ' * (ind + 4) + 'x')
    else:
        w(' ' * ind + cur)
    w('')

w('''# The invariant
# -------------

# the window mode: the input comes in windows of cin = Cn bytes (2^d words
# hold them), with 17 to spare; or all of it is in the first window
def MF(w: Bool, +eof: Bool, +N: Nat, +cin: U32, +d: Nat) -> Data:
  match w:
    case True{}:
      Sigma<&2, &2, Nat, Cn => Sigma<&2, &2, {U32.to_nat(cin) == Cn : Nat}, _ => Sigma<&2, &2, {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool}, _ => {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}>>>>
    case False{}:
      {eof == True{} : Bool}
''')

w('def DF(-zz: W.Wz, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +f: Nat, ' + ', '.join('+%s: %s' % x for x in EXS) + ', ' + SCD + ') -> Data:')
for (k, t) in FACTS[:-1]:
    w('  Sigma<&2, &2, %s, _ =>' % t)
w('  ' + FACTS[-1][1] + '>' * (len(FACTS) - 1))
w('')
w('# Exported: the drive\'s invariant')
w('def DI(ds: Wd.Ds, +f: Nat, ' + SCD + ') -> Data:')
w('  match ds:')
w('    case Wd.DEnd{+acc, +done, +at}:')
w('      {Wd.ok(out, Eu, Wd.Dv{List.reverse(&2, Wd.Wv, acc), done, at}) == True{} : Bool}')
w('    case Wd.DQ{zz, +inb, +eof, +ss, +base, +acc}:')
w('      ' + ''.join('Sigma<&2, &2, %s, %s => ' % (t, v) for (v, t) in EXS) + 'DF(zz, inb, eof, ss, base, acc, f, ' + ', '.join(v for (v, t) in EXS) + ', ' + SCA + ')' + '>' * len(EXS))
w('')
w('# moved along an equation of drive states')
w('def DIT(-a: Wd.Ds, -b: Wd.Ds, +eab: {a == b : Wd.Ds}, +f: Nat, ' + SCD + ', h: DI(a, f, ' + SCA + ')) -> DI(b, f, ' + SCA + '):')
w('  %eab : DI(_, f, ' + SCA + ')')
w('  h')
w('')

def pack(exs, facts):
    s = ''
    for x in exs + facts:
        s += '(' + x + ', '
    s = s[:-2]
    return s[:s.rindex('(')] + s[s.rindex('(') + 1:] + ')' * (len(exs) + len(facts) - 2)

def packs(items):
    # right-nested pairs of items
    if len(items) == 1:
        return items[0]
    return '(' + items[0] + ', ' + packs(items[1:]) + ')'

# DKL: the stream's end
DKP = '+p: Nat, ' + CPD + ', ' + STD + ', +os2: List<&2, U32>, +pos2: U32'
DKA = 'p, ' + CPA + ', ' + STA + ', os2, pos2'
w('# The run stopped at the stream\'s end')
w('def DKL(' + DKP + ', +s2: Ws.Sp, +inv2: Ws.INV(' + INVA + ', os2, pos2, s2), +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +hdn: {Ws.sdone(s2) == True{} : Bool})')
w('    -> DI(' + AFTER(WZ('os2', 'pos2', 's2', 'KL')) + ', p, ' + SCA + '):')
w('  match s2:')
for (c, fs) in [('SH', 'r, o, fs, ps, last'), ('SU', 'r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2'), ('SS', 'p0, P0, bs, fin, o, fs, ps, left')]:
    pf = ', '.join('+' + x.strip() for x in fs.split(','))
    w('    case Ws.%s{%s}:' % (c, pf))
    w('      Arr.C1.Bool.clash.ft(DI(%s, p, %s), hdn)' % (AFTER(WZ('os2', 'pos2', 'Ws.%s{%s}' % (c, fs), 'KL')), SCA))
SE = 'Ws.SE{r, o, ps}'
END = 'Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))'
BSX = 'Lk.rev_onto(Wg.MM(os2), [])'
w('    case Ws.SE{+r, +o, +ps}:')
L = lambda s: w('      ' + s)
L('+hr = GIR(%s, os2, pos2, %s, inv2)' % (INVA, SE))
L('+hV = GIV(%s, os2, pos2, %s, inv2)' % (INVA, SE))
L('+hat = GIA(%s, os2, pos2, %s, inv2)' % (INVA, SE))
L('+hs = GIS(%s, os2, pos2, %s, inv2)' % (INVA, SE))
L('+hl = Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), Lk.Bd(e), hO2, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim))')
L('+eLF = Equal.trans(Nat, Pk.lenn(F), Pk.lenn(Lk.lapp(os2, G)), Nat.add(Pk.lenn(os2), Pk.lenn(G)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), F, Lk.lapp(os2, G), Equal.sym(List<&2, U32>, Lk.lapp(os2, G), F, hs)), LL(os2, G))')
L('+hos = Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), %s, hO2, Nt.u.val(lim))' % UP)
L('+eGO = Equal.trans(Nat, Nat.add(Pk.lenn(G), Pk.lenn(os2)), Nat.add(Pk.lenn(os2), Pk.lenn(G)), Pk.lenn(F), Arr.C4.Nat.add_comm(Pk.lenn(G), Pk.lenn(os2)), Equal.sym(Nat, Pk.lenn(F), Nat.add(Pk.lenn(os2), Pk.lenn(G)), eLF))')
LB = 'U32.to_nat(BL.len(%s))' % BSX
L('+hsum = Equal.trans(Nat, Nat.add(U64.to_nat(base), %s), Nat.add(Pk.lenn(G), %s), Nat.add(Pk.lenn(G), Pk.lenn(os2)), Equal.cong(Nat, Nat, x => Nat.add(x, %s), U64.to_nat(base), Pk.lenn(G), hb), Equal.cong(Nat, Nat, y => Nat.add(Pk.lenn(G), y), %s, Pk.lenn(os2), Wc.WLEN(os2, hos)))' % (LB, LB, LB, LB))
L('+hend = Wc.NEQ(Nat.add(U64.to_nat(base), %s), List.length(&2, U32, out), Pk.lenn(F), Equal.trans(Nat, Nat.add(U64.to_nat(base), %s), Nat.add(Pk.lenn(G), Pk.lenn(os2)), Pk.lenn(F), hsum, eGO), hLo)' % (LB, LB))
L('+hwok = Wi.WOK(out, F, hF, hob, os2, G, [], Equal.sym(List<&2, U32>, Lk.lapp(os2, G), F, hs), base, hb, hos)')
L('+hwins = Wc.WINS(acc, out, base, %s, hwok, hend, hacc)' % BSX)
L('+hEq = Wc.NEQ(U64.to_nat(%s), Eu, B, Wn.ENDW(z, I, inb, hi, W, hW, r, hr, T, hV, B, K, pd, hpd, hEB, hTl, hT, hBW), hEu)' % END)
# done: the stream ends within z (wend's ENDZ: B <= |z|, as K >= 16)
L('+hle = Equal.trans(Bool, U64.le(%s, zn), Nat.is_le(B, Pk.lenn(z)), True{}, Wu.LE(%s, zn, B, Pk.lenn(z), Wn.ENDW(z, I, inb, hi, W, hW, r, hr, T, hV, B, K, pd, hpd, hEB, hTl, hT, hBW), hzn), Wn.ENDZ(B, K, Pk.lenn(z), pd, hpd, T, hEB, hTl, hT))' % (END, END))
# (Wd.ok's && is left-nested: (done && at == e) && wins_ok)
L('+hok = Wc.ANDT(Bool.and(U64.le(%s, zn), Nat.is_eq(U64.to_nat(%s), Eu)), Wd.wins_ok(List.reverse(&2, Wd.Wv, Con{Wd.Wv{base, %s}, acc}), out), Wc.ANDT(U64.le(%s, zn), Nat.is_eq(U64.to_nat(%s), Eu), hle, hEq), hwins)' % (END, END, BSX, END, END))
DEND = 'Wd.DEnd{Con{Wd.Wv{base, %s}, acc}, U64.le(%s, zn), %s}' % (BSX, END, END)
A = AFTER(WZ('os2', 'pos2', SE, 'KL'))
L('DIT(%s, %s, Equal.sym(Wd.Ds, %s, %s, Wdr.DSE(d, %s, n, e, he, h2e, os2, pos2, r, o, ps, inb, eof, z, zn, cin, ss, base, acc, hat, hl)), p, %s, hok)' % (DEND, A, A, DEND, WIN, SCA))
w('')

# DKF: the output window full
ASKT = 'Sigma<&2, &2, U32, wa => Sigma<&2, &2, List<&2, U32>, sb => Sigma<&2, &2, {Wd.ask(ss) == (wa, sb) : U32 & List<&2, U32>}, _ => Sigma<&2, &2, {U32.is_le(32768, wa) == True{} : Bool}, _ => {Wd.all_ge(sb, 32768) == True{} : Bool}>>>>'
DBD = '+p: U32, +Pn: Nat, +hp: {U32.to_nat(p) == Pn : Nat}, +want: U32, +hw: {U32.is_le(32768, want) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat}, +hbig: {Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Pn) == True{} : Bool}'
DBT1 = '{Nat.is_lt(U32.to_nat(Wd.drop_for(p, want)), Q) == False{} : Bool}'
DBT2 = '{Nat.is_lt(Nat.add(U32.to_nat(Wd.drop_for(p, want)), Q), 1n+Pn) == True{} : Bool}'
w('def DBlo(%s, db: Sigma<&2, &2, %s, _ => %s>) -> %s:' % (DBD, DBT1, DBT2, DBT1))
w('  match db:\n    case (+a, +b):\n      a\n')
w('def DBhi(%s, db: Sigma<&2, &2, %s, _ => %s>) -> %s:' % (DBD, DBT1, DBT2, DBT2))
w('  match db:\n    case (+a, +b):\n      b\n')

w('# The run stopped with the output window full')
w('def DKF(' + DKP + ', +s2: Ws.Sp, +inv2: Ws.INV(' + INVA + ', os2, pos2, s2), +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +hkf: {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)) == True{} : Bool}, ak: ' + ASKT + ')')
w('    -> DI(' + AFTER(WZ('os2', 'pos2', 's2', 'KF')) + ', p, ' + SCA + '):')
w('  match ak:')
w('    case (+want, +a1):')
w('      match a1:')
w('        case (+ss2, +a2):')
w('          match a2:')
w('            case (+ea, +a3):')
w('              match a3:')
w('                case (+hw, +hss2):')
L = lambda s: w('                  ' + s)
O2 = 'Pk.lenn(os2)'
L('+hat = GIA(%s, os2, pos2, s2, inv2)' % INVA)
L('+hs = GIS(%s, os2, pos2, s2, inv2)' % INVA)
L('+hl3 = Nt.lelt(Nat.add(%s, 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e), Nt.add.le.l(%s, U32.to_nat(lim), 3n, hO2), Nt.lt.add3(U32.to_nat(lim), Lk.Bd(e), hlim3))' % (O2, O2))
AQ = 'Nat.add(Q, Nat.add(Q, 3n))'
L('+hb1 = C258(%s, U32.to_nat(pos2), Nt.lelt(Nat.add(%s, 258n), U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n), Nt.lt.succ(Nat.add(%s, 258n), U32.to_nat(lim), hlimQ), hkf))' % (AQ, AQ, AQ))
L('+hbig = Wf.RWR(%s, %s, U32.to_nat(pos2), True{}, Equal.sym(Nat, U32.to_nat(pos2), %s, hat), hb1)' % (AQ, O2, O2))
DW = 'Wd.drop_for(pos2, want)'
DN = 'U32.to_nat(%s)' % DW
DBARGS = 'pos2, %s, hat, want, hw, Q, hQ, Q4, hQ4, hbig' % O2
L('+lo = DBlo(%s, Wc.DB(%s))' % (DBARGS, DBARGS))
L('+hi2 = DBhi(%s, Wc.DB(%s))' % (DBARGS, DBARGS))
KK = 'Nat.sub(%s, %s)' % (O2, DN)
TK = 'Wo.tk(%s, os2)' % KK
DP = 'Wo.dp(%s, os2)' % KK
L('+hDle = Nt.le.trans(%s, Nat.add(%s, Q), %s, Nt.le.addr(%s, Q), hi2)' % (DN, DN, O2, DN))
L('+hDP = Nt.le.nlt(%s, %s, hDle)' % (DN, O2))
L('+hkl = Wo.tk.len(%s, os2, Nt.le.nlt(%s, %s, Hb1.sub.le(%s, %s)))' % (KK, KK, O2, O2, DN))
L('+hp2 = Equal.trans(Nat, U32.to_nat((pos2 - %s : U32)), %s, Pk.lenn(%s), Wf.USUB(pos2, %s, %s, %s, hat, {==}, hDP), Equal.sym(Nat, Pk.lenn(%s), %s, hkl))' % (DW, KK, TK, DW, O2, DN, TK, KK))
L('+hkQ = Wf.SUBLE(%s, %s, Q, Nt.le.nlt(Nat.add(%s, Q), %s, hi2))' % (O2, DN, DN, O2))
L('+hk = Wf.RWL(Pk.lenn(%s), %s, Q, False{}, hkl, hkQ)' % (TK, KK))
L('+inv3 = Wi.OSL(%s, os2, pos2, s2, inv2, %s, (pos2 - %s : U32), hp2, hk)' % (INVA.replace(', G', ''), KK, DW) if False else '+inv3 = Wi.OSL0(z, I, N, eof, T, Q, hQ, F, G, os2, pos2, s2, inv2, %s, (pos2 - %s : U32), hp2, hk)' % (KK, DW))
L('+hO3 = Nt.le.rw(Pk.lenn(%s), %s, U32.to_nat(lim), hkl, Nt.le.trans(%s, %s, U32.to_nat(lim), Hb1.sub.le(%s, %s), hO2))' % (TK, KK, KK, O2, O2, DN))
SF = 'Wi.FSFX(F, Ws.smod(s2), Lk.lapp(os2, G), hs)'
L('+hOY = KFY(F, os2, G, Y, hY, %s)' % SF)
L('+hYF = Nt.le.rwb(Y, Nat.add(Pk.lenn(G), Y), Pk.lenn(F), hY, Nt.le.addl(Pk.lenn(G), Y))')
L('+hos = Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), %s, hO2, Nt.u.val(lim))' % UP)
L('+hDYl = Nt.le.trans(%s, %s, Y, hDle, hOY)' % (DN, O2))
L('+hDY = Nt.le.nlt(%s, Y, hDYl)' % DN)
L('+eKD = Equal.trans(Nat, Nat.add(%s, %s), Nat.add(%s, %s), %s, Arr.C4.Nat.add_comm(%s, %s), DM.add_sub(%s, %s, hDP))' % (KK, DN, DN, KK, O2, KK, DN, DN, O2))
L('+eKP = Equal.trans(Nat, Nat.add(%s, Pk.lenn(%s)), Nat.add(Pk.lenn(%s), Pk.lenn(%s)), %s, Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(%s)), %s, Pk.lenn(%s), Equal.sym(Nat, Pk.lenn(%s), %s, hkl)), Equal.trans(Nat, Nat.add(Pk.lenn(%s), Pk.lenn(%s)), Pk.lenn(Lk.lapp(%s, %s)), %s, Equal.sym(Nat, Pk.lenn(Lk.lapp(%s, %s)), Nat.add(Pk.lenn(%s), Pk.lenn(%s)), LL(%s, %s)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(%s, %s), os2, Wo.tk.dp(%s, os2))))'
  % (KK, DP, TK, DP, O2, DP, KK, TK, TK, KK, TK, DP, TK, DP, O2, TK, DP, TK, DP, TK, DP, TK, DP, KK))
L('+ldp = Wn.CANL(%s, Pk.lenn(%s), %s, Equal.trans(Nat, Nat.add(%s, Pk.lenn(%s)), %s, Nat.add(%s, %s), eKP, Equal.sym(Nat, Nat.add(%s, %s), %s, eKD)))' % (KK, DP, DN, KK, DP, O2, KK, DN, KK, DN, O2))
G3 = 'Lk.lapp(%s, G)' % DP
L('+eG3 = Equal.trans(Nat, Pk.lenn(%s), Nat.add(Pk.lenn(%s), Pk.lenn(G)), Nat.add(%s, Pk.lenn(G)), LL(%s, G), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(G)), Pk.lenn(%s), %s, ldp))' % (G3, DP, DN, DP, DP, DN))
L('+hGD = Nt.lelt(Nat.add(Pk.lenn(G), %s), Pk.lenn(F), W, Nt.le.rwb(Nat.add(Pk.lenn(G), %s), Nat.add(Pk.lenn(G), Y), Pk.lenn(F), hY, Nt.add.le.r(Pk.lenn(G), %s, Y, hDYl)), hFU)' % (DN, DN, DN))
L('+hb3 = Equal.trans(Nat, U64.to_nat(U64.add_u32(base, %s)), Nat.add(Pk.lenn(G), %s), Pk.lenn(%s), Wu.ADD32(base, %s, Pk.lenn(G), hb, W, hW, hGD), Equal.trans(Nat, Nat.add(Pk.lenn(G), %s), Nat.add(%s, Pk.lenn(G)), Pk.lenn(%s), Arr.C4.Nat.add_comm(Pk.lenn(G), %s), Equal.sym(Nat, Pk.lenn(%s), Nat.add(%s, Pk.lenn(G)), eG3)))'
  % (DW, DN, G3, DW, DN, DN, G3, DN, G3, DN))
Y3 = 'Nat.sub(Y, %s)' % DN
L('+hY3 = Equal.trans(Nat, Nat.add(Pk.lenn(%s), %s), Nat.add(Nat.add(%s, Pk.lenn(G)), %s), Pk.lenn(F), Equal.cong(Nat, Nat, x => Nat.add(x, %s), Pk.lenn(%s), Nat.add(%s, Pk.lenn(G)), eG3), '
  'Equal.trans(Nat, Nat.add(Nat.add(%s, Pk.lenn(G)), %s), Nat.add(Nat.add(Pk.lenn(G), %s), %s), Pk.lenn(F), Equal.cong(Nat, Nat, x => Nat.add(x, %s), Nat.add(%s, Pk.lenn(G)), Nat.add(Pk.lenn(G), %s), Arr.C4.Nat.add_comm(%s, Pk.lenn(G))), '
  'Equal.trans(Nat, Nat.add(Nat.add(Pk.lenn(G), %s), %s), Nat.add(Pk.lenn(G), Nat.add(%s, %s)), Pk.lenn(F), Arr.C4.Nat.add_assoc(Pk.lenn(G), %s, %s), '
  'Equal.trans(Nat, Nat.add(Pk.lenn(G), Nat.add(%s, %s)), Nat.add(Pk.lenn(G), Y), Pk.lenn(F), Equal.cong(Nat, Nat, x => Nat.add(Pk.lenn(G), x), Nat.add(%s, %s), Y, DM.add_sub(%s, Y, hDY)), hY))))'
  % (G3, Y3, DN, Y3, Y3, G3, DN,
     DN, Y3, DN, Y3, Y3, DN, DN, DN,
     DN, Y3, DN, Y3, DN, Y3,
     DN, Y3, DN, Y3, DN))
L('+hacc3 = Wc.ANDT(Wd.win_ok(out, Wd.Wv{base, %s}), Wc.aok(acc, out), KFW(out, F, hF, hob, os2, G, %s, base, hb, hos), hacc)' % (BSX, SF))
L('+hf3 = Wc.FUELB(Q, Wc.qm(Q, %s), Y, %s, Wc.qm(Q, p), Wc.SUBQ(Y, %s, Q, hDY, lo), hf)' % (XM('I', 'N'), Y3, DN))
PK = packs(['I', 'N', 'n', TK, '(pos2 - %s : U32)' % DW, 's2', G3, Y3, '{==}', 'hn', 'hi', 'hzI', 'hE', 'hEd', 'mf', 'inv3', 'hO3', 'hb3', 'hY3', 'hacc3', 'hss2', 'hf3'])
DQF = 'Wd.DQ{Ws.wz(d, %s, n, e, %s, (pos2 - %s : U32), s2, Ws.KL{}), inb, eof, ss2, U64.add_u32(base, %s), Con{Wd.Wv{base, %s}, acc}}' % (WIN, TK, DW, DW, BSX)
A = AFTER(WZ('os2', 'pos2', 's2', 'KF'))
L('DIT(%s, %s, Equal.sym(Wd.Ds, %s, %s, Wdr.DSF(d, %s, n, e, he, h2e, os2, pos2, s2, inb, eof, z, zn, cin, ss, want, ss2, ea, base, acc, hat, hl3)), p, %s, %s)' % (DQF, A, A, DQF, WIN, SCA, PK))
w('')

# DKI: the input short
w('# The run stopped with the input short')
w('def DKI(' + DKP + ', +s2: Ws.Sp, +inv2: Ws.INV(' + INVA + ', os2, pos2, s2), +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +hkf: {We.kin(eof, N, Hb.rP(Ws.srd(s2))) == True{} : Bool})')
w('    -> DI(' + AFTER(WZ('os2', 'pos2', 's2', 'KI')) + ', p, ' + SCA + '):')
GOALI = lambda ef: 'DI(' + AFTER(WZ('os2', 'pos2', 's2', 'KI'), ef) + ', p, ' + SCA + ')'
w('  match w:')
w('    case False{}:')
w('      match eof:')
w('        case True{}:')
w('          Arr.C1.Bool.clash.ft(%s, hkf)' % GOALI('True{}'))
w('        case False{}:')
w('          Arr.C1.Bool.clash.ft(%s, mf)' % GOALI('False{}'))
w('    case True{}:')
w('      match eof:')
w('        case True{}:')
w('          Arr.C1.Bool.clash.ft(%s, hkf)' % GOALI('True{}'))
w('        case False{}:')
w('          match mf:')
w('            case (+Cn, +m1):')
w('              match m1:')
w('                case (+hc, +m2):')
w('                  match m2:')
w('                    case (+hCk, +m3):')
w('                      match m3:')
w('                        case (+hCB, +hC):')
L = lambda s: w('                          ' + s)
INVF = 'z, I, N, False{}, T, Q, F, G'
L('+b = Hb.rpos(Ws.srd(s2))')
L('+P = Hb.rP(Ws.srd(s2))')
L('+hbP = Hb.ri.P(Ws.srd(s2), GIR(%s, os2, pos2, s2, inv2))' % INVF)
L('+hP = GIP(%s, os2, pos2, s2, inv2)' % INVF)
FH = 'z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hkf'
I2 = 'Nat.add(I, Wf.bS(b))'
KB = 'Wf.bK(zn, inb, n, b, cin)'
N2 = 'Nat.add(Nat.sub(N, Wf.bS(b)), %s)' % KB
N2v = '(Wf.fn1(n, b) + Wf.fk(zn, inb, n, b, cin) : U32)'
IB2 = 'Wf.gi1(inb, b)'
EOF2 = 'U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn)'
S3 = 'Wf.ssh(s2, Wf.fsw(b), Wf.bS(b))'
L('+hE2 = Equal.sym(Bool, %s, Nat.is_eq(Nat.add(%s, %s), Pk.lenn(z)), Wf.F.eof(%s))' % (EOF2, I2, N2, FH))
L('+inv3 = Wf.INV.F(z, I, N, %s, %s, %s, T, Q, F, G, os2, pos2, Wf.fsw(b), Wf.bS(b), s2, inv2, Wf.F.rp(b, P, hbP), Wf.F.P2(%s), Wf.F.eV(I, b, P, hbP))' % (I2, N2, EOF2, FH))
SNK = 'Nat.add(Nat.add(I, N), %s)' % KB
L('+hz2 = Wf.RWR(Pk.lenn(z), %s, Nat.add(%s, %s), False{}, Equal.sym(Nat, Nat.add(%s, %s), %s, Wf.F.sum(%s)), Wf.F.zI2(%s))' % (SNK, I2, N2, I2, N2, SNK, FH, FH))
L('+hlt = Wf.RWL(%s, Nat.sub(Pk.lenn(z), %s), %s, True{}, Equal.cong(Nat, Nat, v => Nat.sub(Pk.lenn(z), v), Nat.add(%s, %s), %s, Wf.F.sum(%s)), SUBLT2(Pk.lenn(z), Nat.add(I, N), %s, Wf.F.K1(%s), hz2))'
  % (XM(I2, N2), SNK, XM('I', 'N'), I2, N2, SNK, FH, KB, FH))
L('+hf3 = Wc.FUELA(Q, Wc.qm(Q, %s), Wc.qm(Q, %s), Y, Wc.qm(Q, p), Wc.QML(Q, %s, %s, hlt), hf)' % (XM('I', 'N'), XM(I2, N2), XM(I2, N2), XM('I', 'N')))
MF2 = packs(['Cn', 'hc', 'hCk', 'hCB', 'Wf.F.C2(%s)' % FH])
PK = packs([I2, N2, N2v, 'os2', 'pos2', S3, 'G', 'Y', '{==}', 'Wf.F.n2(%s)' % FH, 'Wf.F.gi1(%s)' % FH, 'Wf.F.zI2(%s)' % FH, 'hE2', 'Wf.F.Ed(%s, %s, d, hCB)' % (EOF2, FH), MF2, 'inv3', 'hO2', 'hb', 'hY', 'hacc', 'hss', 'hf3'])
DQI = 'Wd.DQ{Ws.wz(d, Wp.win(z, %s, %s), %s, e, os2, pos2, %s, Ws.KL{}), %s, %s, ss, base, acc}' % (I2, N2, N2v, S3, IB2, EOF2)
A = AFTER(WZ('os2', 'pos2', 's2', 'KI'), 'False{}')
L('DIT(%s, %s, Equal.sym(Wd.Ds, %s, %s, Wf.DSI(%s, d, hd, h2, hCB, e, os2, pos2, s2, {==}, ss, base, acc)), p, %s, %s)' % (DQI, A, A, DQI, FH, SCA, PK))
w('')

# DSK: after a run
RQT = 'Sigma<&2, &2, Ws.Rr, y => Ws.RQ(%s, z, I, N, n, d, eof, e, Q, T, F, G, lim, os, y)>' % RUNX
w('# a run stopped: at the end, full or short')
w('def DSK(+p: Nat, ' + CPD + ', ' + STD + ', +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, st: ' + RQT + ')')
w('    -> DI(' + AFTER(RUNX) + ', p, ' + SCA + '):')
w('  match st:')
w('    case (+y, +rq):')
w('      match y:')
w('        case Ws.Rr{+os2, +pos2, +s2, +k}:')
w('          match k:')
for (kc, dk, extra) in [('KL', 'DKL', 'hdn'), ('KF', 'DKF', 'hkf, Wc.ASK(ss, hss)'), ('KI', 'DKI', 'hkf')]:
    w('            case Ws.%s{}:' % kc)
    ind = 14
    w(' ' * ind + 'match rq:')
    w(' ' * ind + '  case (+eB, +r1):')
    w(' ' * ind + '    match r1:')
    w(' ' * ind + '      case (+inv2, +r2):')
    w(' ' * ind + '        match r2:')
    w(' ' * ind + '          case (+hdn, +r3):')
    w(' ' * ind + '            match r3:')
    w(' ' * ind + '              case (+ow, +ex):')
    w(' ' * ind + '                match ow:')
    w(' ' * ind + '                  case (+hO2, +hkf):')
    Ak = AFTER(WZ('os2', 'pos2', 's2', kc))
    Ar = AFTER(RUNX)
    cong = 'Equal.cong(W.Wz, Wd.Ds, x => %s, %s, %s, eB)' % (AFTER('x'), RUNX, WZ('os2', 'pos2', 's2', kc))
    w(' ' * ind + '                    DIT(%s, %s, Equal.sym(Wd.Ds, %s, %s, %s), p, %s, %s(%s, s2, inv2, hO2, %s))' % (Ak, Ar, Ar, Ak, cong, SCA, dk, DKA, extra))
w('')

# DSTEP, DNZ, DRV
w('# Exported: a run keeps the invariant, with one less fuel')
NAMES = [v for (v, t) in EXS] + ['hdf']
FN = [k for (k, t) in FACTS]
w('def DSTEP(+p: Nat, -zz: W.Wz, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, ' + CPD + ', h: DI(Wd.DQ{zz, inb, eof, ss, base, acc}, 1n+p, ' + SCA + '))')
w('    -> DI(Wd.dstep(lim, zz, inb, eof, z, zn, cin, ss, base, acc), p, ' + SCA + '):')
ind, cur = destr('h', NAMES, 2)
ind, cur = destr(cur, FN, ind)
# cur now holds the last fact (hf)
w(' ' * ind + '+hf = ' + cur) if False else None
WZ0 = WZ('os', 'pos', 's', 'KL')
STA0 = STA.replace(', hf', ', ' + cur)
RUNW = 'Ws.RUNW(z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, Wr.WK(z, I, N, eof, hE), hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, N64(N, eof, d, hEd, hB64), os, pos, s, hI, hO)'
EQ = ('Equal.trans(Wd.Ds, %s, Wd.dstep(lim, %s, inb, eof, z, zn, cin, ss, base, acc), Wd.dstep(lim, zz, inb, eof, z, zn, cin, ss, base, acc), Equal.sym(Wd.Ds, Wd.dstep(lim, %s, inb, eof, z, zn, cin, ss, base, acc), %s, Wdr.DS0(lim, d, %s, n, e, os, pos, s, inb, eof, z, zn, cin, ss, base, acc)), '
      'Equal.cong(W.Wz, Wd.Ds, x => Wd.dstep(lim, x, inb, eof, z, zn, cin, ss, base, acc), %s, zz, Equal.sym(W.Wz, zz, %s, ez)))' % (AFTER(RUNX), WZ0, WZ0, AFTER(RUNX), WIN, WZ0, WZ0))
w(' ' * ind + 'DIT(%s, Wd.dstep(lim, zz, inb, eof, z, zn, cin, ss, base, acc), %s, p, %s, DSK(p, %s, %s, os, pos, s, %s))' % (AFTER(RUNX), EQ, SCA, CPA, STA0, RUNW))
w('')

w('def DNZ(-zz: W.Wz, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, ' + SCD + ', +zn: U64.U64, h: DI(Wd.DQ{zz, inb, eof, ss, base, acc}, 0n, ' + SCA + '))')
w('    -> {Wd.ok(out, Eu, Wd.drive(0n, Wd.DQ{zz, inb, eof, ss, base, acc}, z, zn, cin, lim)) == True{} : Bool}:')
ind, cur = destr('h', NAMES, 2)
ind, cur = destr(cur, FN, ind)
w(' ' * ind + 'Nt.lt0.no({Wd.ok(out, Eu, Wd.drive(0n, Wd.DQ{zz, inb, eof, ss, base, acc}, z, zn, cin, lim)) == True{} : Bool}, Nat.add(Wc.qm(Q, %s), Y), %s)' % (XM('I', 'N'), cur))
w('')

w('# Exported: a drive from a state with the invariant ends ok')
w('def DRV(f: Nat, ds: Wd.Ds, ' + CPD + ', h: DI(ds, f, ' + SCA + ')) -> {Wd.ok(out, Eu, Wd.drive(f, ds, z, zn, cin, lim)) == True{} : Bool}:')
w('''  match f:
    case 0n:
      match ds:
        case Wd.DEnd{+acc, +done, +at}:
          h
        case Wd.DQ{zz, +inb, +eof, +ss, +base, +acc}:
          DNZ(zz, inb, eof, ss, base, acc, %s, zn, h)
    case 1n+(+p):
      match ds:
        case Wd.DEnd{+acc, +done, +at}:
          h
        case Wd.DQ{zz, +inb, +eof, +ss, +base, +acc}:
          DRV(p, Wd.dstep(lim, zz, inb, eof, z, zn, cin, ss, base, acc), %s, DSTEP(p, zz, inb, eof, ss, base, acc, %s, h))''' % (SCA, CPA, CPA))
import os
import mbparam
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wdv.bend")
# (mbparam.py: the drive's runs have the floor 0, the stream its own member)
print(mbparam.consumer(mbparam.prog(xparam.consumer('\n'.join(out)), P, "0"), P, "0"))
