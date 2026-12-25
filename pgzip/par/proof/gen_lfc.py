# Writes lfc.bend: python3 gen_lfc.py lfc.bend (in pgzip/par/proof). It
# copies lfst's FROUNDS (RN / RG cases, over lfst's FOJD) and lvq2's FB1, with FD as
# the only answer (reads lfst.bend and lvq2.bend).
import re, sys
def inline_lets(txt, names):
    out=[]; env={}
    for line in txt.split('\n'):
        if line.startswith('def ') or line.startswith('type '): env={}
        m=re.match(r'^(\s*)\+([A-Za-z0-9_]+) = (.*)$', line)
        for k,v in env.items():
            line=re.sub(r'(?<![A-Za-z0-9_.])'+k+r'(?![A-Za-z0-9_])', lambda _: v, line)
        if m and m.group(2) in names:
            env[m.group(2)]=re.sub(r'^\+[A-Za-z0-9_]+ = ','',line.strip())
            continue
        out.append(line)
    return '\n'.join(out)

lf=open('lfst.bend').read().split('\n')
def L(n): return lf[n-1]
def q(s):
    for nm in ['sch','RN10','FVP','FVC','FRG','FV']:
        s=re.sub(r'(?<![A-Za-z0-9_.])'+nm+r'\(', 'Lfs.'+nm+'(', s)
    s=re.sub(r'(?<![A-Za-z0-9_.])FO<', 'Lfs.FJ<', s)
    s=s.replace(' FOJ(',' Lfs.FOJD(')
    return s
FR = [i for i,x in enumerate(lf) if x.startswith('def FROUNDS(')][0]
fr_sig = lf[FR]
RN = [i for i in range(FR, len(lf)) if lf[i].startswith('        case Lcr2.RN{')][0]
RG = [i for i in range(FR, len(lf)) if lf[i].startswith('        case Lcr2.RG{')][0]
assert fr_sig.startswith('def FROUNDS(+k: Nat,')
rn = lf[RN:RN+3]   # RN case: case line, cast, call
rg = lf[RG:RG+4]
assert 'Lcr2.RN{' in rn[0] and 'Lcr2.RG{' in rg[0], (rn[0][:40], rg[0][:40])
# FDDP unused
FDDP = "-k: Nat, -vds: List<&2, Lrg.Vd>, -K: R4.Km, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -out: List<&2, U32>, -Wb: List<&2, U32>, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Lcr2.Vq, -fuel: Nat, -base: U32"
frd = q(fr_sig.replace('def FROUNDS(+k: Nat,','def FRD(+p: Nat,'))
frd = frd.replace('-> Lfs.FJ<k, vds,', ', +v0: Lrg.Vd, +vt0: List<&2, Lrg.Vd>, +hv0: {vds == Con{v0, vt0} : List<&2, Lrg.Vd>}, +hn0: {U32.is_eq(vdn(v0), 0) == False{} : Bool}) -> Lfs.FJ<1n+p, vds,')
frd = frd.replace(', +hwb0: Lr.OUP(0n, [], out, [], Wb)), +v0', ', +hwb0: Lr.OUP(0n, [], out, [], Wb), +v0')
assert '+v0' in frd and 'Lfs.FJ<1n+p, vds,' in frd
TY = "Lfs.FJ<1n+p, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>"
out = f'''# The first batch's chain (PAR-PLAN.md 12, xpb 58's task 2): QC -> QD at
# the first batch's last read. lfst's FROUNDS when the first view is not
# empty is FD (FRD: its RE and RZ cases cannot be), then as lbe's batch end
# (BEW). No law.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lrd.bend as Lrd
import ./lhv.bend as Lhv
import ./lhf.bend as Lhf
import ./lfst.bend as Lfs
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lvq.bend as Lvq
import ./lvq2.bend as Lvq2
import ./lvn.bend as Lvn
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lbnd.bend as Lbnd
import ./lrz.bend as Lrz
import ./lbe.bend as Lbe

def vdn(+v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      n

def lnil(+l: List<&2, Lrg.Vd>) -> Bool:
  match l:
    case Nil{{}}:
      True{{}}
    case Con{{+h, +t}}:
      False{{}}

def lhd(+l: List<&2, Lrg.Vd>, +v: Lrg.Vd) -> Lrg.Vd:
  match l:
    case Nil{{}}:
      v
    case Con{{+h, +t}}:
      h

# Exported: lfst's FROUNDS with rounds left, the first view not empty: FD
{frd}
  match vr:
    case Lcr2.RE{{+ev, +et}}:
      Nt.clash.ft({TY}, Equal.sym(Bool, True{{}}, False{{}}, Equal.cong(List<&2, Lrg.Vd>, Bool, l => lnil(l), [], Con{{v0, vt0}}, Equal.trans(List<&2, Lrg.Vd>, [], vds, Con{{v0, vt0}}, Equal.sym(List<&2, Lrg.Vd>, vds, [], ev), hv0))))
    case Lcr2.RZ{{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}}:
      +V2 = Lrg.Vd{{zI, zN, zn, zd, False{{}}, zk, zinb, zeof, zvs, zstop}}
      +e1 = Equal.trans(List<&2, Lrg.Vd>, Con{{vd2, vt}}, vds, Con{{v0, vt0}}, Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev), hv0)
      +e2 = Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => lhd(l, vd2), Con{{vd2, vt}}, Con{{v0, vt0}}, e1)
      +e3 = Equal.trans(U32, zn, vdn(vd2), vdn(v0), Equal.cong(Lrg.Vd, U32, x => vdn(x), V2, vd2, Equal.sym(Lrg.Vd, vd2, V2, hvd)), Equal.cong(Lrg.Vd, U32, x => vdn(x), vd2, v0, e2))
      +e4 = Equal.trans(Bool, U32.is_eq(vdn(v0), 0), U32.is_eq(zn, 0), True{{}}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), vdn(v0), zn, Equal.sym(U32, zn, vdn(v0), e3)), (%hvd : Lcr2.ZE(Lrg.vsx(z, _, ml, e0)); hz))
      Nt.clash.ft({TY}, Equal.trans(Bool, False{{}}, U32.is_eq(vdn(v0), 0), True{{}}, Equal.sym(Bool, U32.is_eq(vdn(v0), 0), False{{}}, hn0), e4))
{chr(10).join(q(x)[4:] for x in rn)}
{chr(10).join(q(x)[4:] for x in rg)}

def main() -> Unit:
  Unit{{}}
'''
open(sys.argv[1],'w').write(out)

# ---- part 2: FB1D, FED0C
lv=open('lvq2.bend').read().split('\n')
i0=[i for i,x in enumerate(lv) if x.startswith('def FB1(')][0]
j=i0
while not lv[j].rstrip().endswith(':'): j+=1
sig='\n'.join(lv[i0:j+1])
body=[]
k=j+1
while k < len(lv) and lv[k].startswith('  '): body.append(lv[k]); k+=1
body='\n'.join(body)
sig=sig.replace('def FB1(+ks: List<&2, U32>, +k: Nat,','def FB1D(+k0: U32, +t0: List<&2, U32>, +k: Nat, +hkp: {Nat.is_lt(0n, k) == True{} : Bool},')
sig=re.sub(r'\bks\b','Con{k0, t0}',sig).replace('-> Lfs.FO<k,','-> Lfs.FJ<k,')
body=re.sub(r'\bks\b','Con{k0, t0}',body).strip()
assert body.startswith('Lfs.FROUNDS(k,'), body[:40]
body=body.replace('Lfs.FROUNDS(k,','FRD(p,',1)
VN='Rn.vw_n(size, look, cs, 0)'
V0=f"Lrg.Vd{{U32.to_nat(0), U32.to_nat({VN}), {VN}, d, U32.is_lt((k0 >> 3n : U32), {VN}), k0, 0, U32.is_eq({VN}, Lw0.vlf(size, 0)), Lw1.vvs(size, cs, 0), D.pick(U32.is_eq(Lw1.vvs(size, cs, 0), 4294967295), Lw1.vvs(size, cs, 0), (Lw1.vss(spec, size, cs, 0) << 3n : U32))}}"
assert body.endswith(')')
body=body[:-1]+f",\n    {V0}, Lw2.bvs(t0, spec, size, look, cs, (0 + cs : U32), d), Lw2.BV1(k0, t0, spec, size, look, cs, 0, d), Lvq.NZV(size, look, cs, 0, hcl, hc0, hp0))"
body='\n'.join('      '+x.strip() if n==0 else '        '+x.strip() for n,x in enumerate(body.split('\n')))
fb1d = sig + "\n  match k:\n    case 0n:\n      Nt.clash.ft(" + sig.split('-> ')[-1].rstrip(':').replace('Lfs.FJ<k,','Lfs.FJ<0n,') + ", hkp)\n    case 1n+(+p):\n" + body + "\n"

SZ="Rn.cf_size(cf)"; LK="Rn.cf_look(cf)"; KK="Rn.cf_k(cf)"
GL = "+Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat"
GLa= "Wt, z, K, out, e, lim, e32"
HY = ("+hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},\n"
      "    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),\n"
      "    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool}")
HYa= "hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, hlk, Pc, vv, cfx, hv, hzv, hLL"
BTm = "-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt"
BTa= "c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3"
GOAL = f"Lrz.NXI(Rn.run_b(Rn.Bt{{bspec, bp, bp2, xs, fd, bspec2, bp3, t}}, c, st, tot0, cf, t16, spec3, p4, t3), {GLa})"
NXREST = "cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3"
NR = f"Rn.nreg({SZ}, csx, {KK})"
TB = f"+tb: Lrz.TBF<t, z, bspec2, {SZ}, {LK}, {KK}, bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, {SZ}, {LK}, {KK}, bp3, p4>"
BV = f"Lw2.bvs(Con{{k0, t0}}, bspec, {SZ}, {LK}, csx, 0, 17n)"
T1 = f"Lvq.lvh(Con{{k0, t0}}, {SZ}, {LK}, csx, 0)"
R = "U32.to_nat(256)"
F = "Rn.fuel_of(cf)"
CZ3 = "Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}"
CZ3a = "w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3"
QCF = "+ec: {c == C.start(Rn.depth()) : C.Cb}, +h0: {bp == 0 : U32}, +ew: {Wt == [] : List<&2, U32>}, +ch: R4.CH(K, True{}, z, out)"
part2 = f'''
# Exported: lvq2's FB1 for a batch of at least one region, rounds left: FD
{fb1d}
# FD's rounds and the rest of the batch's end (lbe's BEW)
def FED0C3({BTm}, {GL}, +hlim: {{lim == Rn.lim() : U32}}, +he: {{e == Rn.depth() : Nat}},
    +csx: U32, +k0: U32, +t0: List<&2, U32>, +B2: Nat, +hB2: {{Nat.is_lt(0n, B2) == True{{}} : Bool}}, +ec: {{c == C.start(Rn.depth()) : C.Cb}}, +hxs: {{xs == Lrg.vsxs(z, {BV}, 16384n, C.E0()) : List<&1, C.Sx>}},
    +gf: Lrz.GF(cf, z), {TB}, +nv: Lvn.NV<{T1}, {SZ}, {LK}, bp2>,
    +dd: Lfs.FJ<{R}, {BV}, K, z, e, lim, S.p2(15n), out, Wt, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B2, {T1}, {F}, 0>)
    -> {GOAL}:
  match dd:
    case Lfs.FJD{{+vt1, +p, +J, +cz2, +h2, +eq, +ro, +le0, +st0}}:
      match ro:
        case Lrd.RD{{+J2, +cz3, +h3, +eq3, +cri3, +le3, +st3}}:
          match cz3:
            case Lcr2.Cz{{+w3, +j3, +d3, +I3, +N3, +n3, +eof3, +P3, +v3, +base3, +stop3, +G3, +m3, +son3, +vds3}}:
              +Fu = {F}
              +RS = Lrg.vsxs(z, {BV}, 16384n, 17n)
              +X3 = Lcr2.crz({CZ3}, z, e, 16384n, 17n, h3)
              +Y1 = C.ch_rounds({R}, C.Cr{{Lfs.sch(e), 0, RS, False{{}}}}, Fu, lim, e)
              +Y2 = C.ch_rounds(p, Lcr2.crz(cz2, z, e, 16384n, 17n, h2), Fu, lim, e)
              +E2 = Equal.cong(Nat, C.Cr, q => C.ch_rounds({R}, C.Cr{{Lfs.sch(q), 0, RS, False{{}}}}, Fu, lim, e), Rn.depth(), e, Equal.sym(Nat, e, Rn.depth(), he))
              +Et = Equal.trans(C.Cr, Rn.run(xs, c, Fu), C.chain({R}, Fu, RS, C.start(Rn.depth()), lim, e), X3, Lrz.EQRUN(Fu, xs, c, RS, C.start(Rn.depth()), lim, e, hxs, ec, hlim, he),
                Equal.trans(C.Cr, C.chain({R}, Fu, RS, C.start(Rn.depth()), lim, e), Y1, X3, E2, Equal.trans(C.Cr, Y1, Y2, X3, eq, eq3)))
              (%Equal.sym(C.Cr, Rn.run(xs, c, Fu), X3, Et) : Lrz.NXI(Rn.nx_both((_, C.specs(t, 16384n, C.E0())), {NXREST}), {GLa});
                Lbe.BEW({CZ3a}, Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []), {NXREST}, Wt, Lk.lapp(J, J2), B2, {T1}, z, K, out, e, lim, e32, gf,
                  Lrz.EMPW({CZ3a}, Wt, Lk.lapp(J, J2), z, K, out, e, lim, e32, B2, {T1}, Lrz.NRM({CZ3}, J, J2, Wt, z, K, out, e, lim, e32, B2, {T1}, cri3)),
                  hB2, nv, Lrz.DECB(t, z, bspec2, {SZ}, {LK}, {KK}, bp2, bp3, tb), tb3))

# the batch's first key and the rest: FB1D, LVT's NV
def FED0C2({BTm}, {GL}, {HY}, {QCF},
    +gf: Lrz.GF(cf, z), {TB}, +hl: {{Rn.cf_look(cf) == 130048 : U32}}, +hsz: {{U32.to_nat(Rn.cf_size(cf)) == Pk.lenn(z) : Nat}}, +h0s: {{U32.is_lt(0, Rn.cf_size(cf)) == True{{}} : Bool}},
    +csx: U32, +crx: Lw4.CR<csx>, +l: List<&2, U32>, +hx0: {{xs == Lrg.vsxs(z, Lw2.bvs(l, bspec, {SZ}, {LK}, csx, 0, 17n), 16384n, C.E0()) : List<&1, C.Sx>}}, +he20: {{bp2 == Lrq.bnd({NR}, csx, 0) : U32}},
    +ky: Sigma<&2, &2, U32, k0 => Sigma<&2, &2, List<&2, U32>, t0 => Sigma<&2, &2, {{l == Con{{k0, t0}} : List<&2, U32>}}, _ => {{1n+List.length(&2, U32, t0) == {NR} : Nat}}>>>)
    -> {GOAL}:
  match ky:
    case (+k0, +ky1):
      match ky1:
        case (+t0, +ky2):
          match ky2:
            case (+ekys, +hlen):
              +NR = {NR}
              +L1 = 1n+List.length(&2, U32, t0)
              +X = Nat.add(U32.to_nat((csx + {LK} : U32)), Nat.add(4n, Lcr2.obn(out, Wt, S.p2(15n))))
              +hxs = Equal.trans(List<&1, C.Sx>, xs, Lrg.vsxs(z, Lw2.bvs(l, bspec, {SZ}, {LK}, csx, 0, 17n), 16384n, C.E0()), Lrg.vsxs(z, {BV}, 16384n, C.E0()), hx0,
                Equal.cong(List<&2, U32>, List<&1, C.Sx>, q => Lrg.vsxs(z, Lw2.bvs(q, bspec, {SZ}, {LK}, csx, 0, 17n), 16384n, C.E0()), l, Con{{k0, t0}}, ekys))
              +hpk = Equal.trans(U32, Lvn.pk(t0, csx, 0), Lrq.bnd(L1, csx, 0), bp2, Lbnd.PKB(t0, csx, 0),
                Equal.trans(U32, Lrq.bnd(L1, csx, 0), Lrq.bnd(NR, csx, 0), bp2, Equal.cong(Nat, U32, q => Lrq.bnd(q, csx, 0), L1, NR, hlen), Equal.sym(U32, bp2, Lrq.bnd(NR, csx, 0), he20)))
              +hwN = Lbe.HW(z, {SZ}, 0, csx, {KK}, e32, h32e, hsz, hz, Nt.u.lt(0, {SZ}, h0s), crx, Lbe.PRE(U32.to_nat(csx), Lw4.HC0(csx, crx)))
              FED0C3({BTa}, {GLa}, hlim, he, csx, k0, t0, 1n+X, {{==}}, ec, hxs, gf, tb, tb3,
                (%hpk : Lvn.NV<{T1}, {SZ}, {LK}, _>; Lvn.NVQ(Lvq.lvt(t0, {SZ}, {LK}, csx, 0), {SZ}, {LK}, csx, Lvn.pk(t0, csx, 0), crx, Lvn.LVT(t0, {SZ}, {LK}, csx, 0, e32, h32e, h0s,
                  (%Equal.sym(Nat, L1, NR, hlen) : {{Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(_, U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}}; hwN)))),
                FB1D(k0, t0, {R}, {{==}}, K, z, bspec, {SZ}, {LK}, csx, 17n, e, lim, Pc, vv, e32, h32e, out, Wt, 1n+X, {F}, hsz, hz, Lw4.HZC(z, csx, e32, h32e, hz, crx), Lw4.HC0(csx, crx), Lvn.HCLL(csx, {LK}, hl, crx), hlk,
                  {{==}}, {{==}}, {{==}}, {{==}}, Lvn.HC1L(csx, {LK}, hl, crx), Lvn.HC3L(csx, {LK}, hl, e32, h32e, crx), Nt.lt.self(X), cfx, hv, hzv, hLL, h0s,
                  (%Equal.sym(Nat, L1, NR, hlen) : {{Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(_, U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}}; hwN),
                  hk, {{==}}, e15, h15, hQ, pq, hp, hp32, ch, (%Equal.sym(List<&2, U32>, Wt, [], ew) : Lr.OUP(0n, [], out, [], _); Lfs.SWO(out))))

# Exported: the first batch's last read (QC, the chain fresh): the chain
# runs through the first batch (lvq2's FB1, FD), QD one batch on (ch: the
# member's law at the input's start)
def FED0C({BTm}, {GL}, {HY}, {QCF},
    +gf: Lrz.GF(cf, z), +xb: Lrz.XBF<xs, z, bspec, {SZ}, {LK}, {KK}, bp, bp2>, {TB})
    -> {GOAL}:
  match gf:
    case (+hl, +g1):
      match g1:
        case (+hsz, +h0s):
          match xb:
            case Lrz.XF{{+csx, +crx, +hx, +he2}}:
              +NR = {NR}
              +l = Lw2.kys(NR, z, bspec, {SZ}, {LK}, csx, 0, 17n)
              +hx0 = Equal.trans(List<&1, C.Sx>, xs, Lrg.vsxs(z, Lw2.bvs(Lw2.kys(NR, z, bspec, {SZ}, {LK}, csx, bp, 17n), bspec, {SZ}, {LK}, csx, bp, 17n), 16384n, C.E0()), Lrg.vsxs(z, Lw2.bvs(l, bspec, {SZ}, {LK}, csx, 0, 17n), 16384n, C.E0()), hx,
                Equal.cong(U32, List<&1, C.Sx>, q => Lrg.vsxs(z, Lw2.bvs(Lw2.kys(NR, z, bspec, {SZ}, {LK}, csx, q, 17n), bspec, {SZ}, {LK}, csx, q, 17n), 16384n, C.E0()), bp, 0, h0))
              +he20 = Equal.trans(U32, bp2, Lrq.bnd(NR, csx, bp), Lrq.bnd(NR, csx, 0), he2, Equal.cong(U32, U32, q => Lrq.bnd(NR, csx, q), bp, 0, h0))
              FED0C2({BTa}, {GLa}, {HYa}, ec, h0, ew, ch, (hl, (hsz, h0s)), tb, tb3, hl, hsz, h0s, csx, crx, l, hx0, he20,
                Lbe.KYH(l, NR, Lw2.KYL(NR, z, bspec, {SZ}, {LK}, csx, 0, 17n), Lb.NR.lo({SZ}, csx, {KK})))
'''
part3 = f'''
# Exported: a batch's last read in any phase: run_b's answer is NXI (tb3:
# the batch just read; hP: the batch starts below the input's end, for QD;
# ch: the member's law, for QC)
def FED0I({BTm}, {GL}, {HY},
    +hP: {{Nat.is_lt(U32.to_nat(bp), U32.to_nat(Rn.cf_size(cf))) == True{{}} : Bool}}, +ch: R4.CH(K, True{{}}, z, out), +tb3: Lrz.TBF<t3, z, spec3, {SZ}, {LK}, {KK}, bp3, p4>,
    +hq: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, {GLa}>>)
    -> {GOAL}:
  match hq:
    case (+gf, +rq):
      match rq:
        case Lrz.QA{{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}}:
          Lbe.FED0A({BTa}, {GLa}, ec, ex, et, h1, h2, ew, gf, tb3)
        case Lrz.QB{{+ec, +er, +ex, +h0, +h1, +tb, +ew}}:
          Lbe.FED0B({BTa}, {GLa}, ec, ex, h1, ew, gf, tb, tb3)
        case Lrz.QC{{+ec, +er, +h0, +xb, +tb, +ew}}:
          FED0C({BTa}, {GLa}, {HYa}, ec, h0, ew, ch, gf, xb, tb, tb3)
        case Lrz.QD{{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}}:
          Lbe.FED0D({BTa}, {GLa}, {HYa}, hP, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, cri, nv, gf, xb, tb, tb3)
'''

part2 += part3
txt=open(sys.argv[1]).read()
txt=txt.replace("\ndef main() -> Unit:", part2+"\ndef main() -> Unit:")
txt=txt.replace("import ./lvw2.bend as Lw2","import ./lvw0.bend as Lw0\nimport ./lvw1.bend as Lw1\nimport ./lvw2.bend as Lw2").replace("import Base\n","import Base\nimport ../../../deflate/deflate.bend as D\n",1)
txt=txt.replace('Wb)) , +v0','Wb), +v0').replace('        FVB(','        Lvq2.FVB(')
open(sys.argv[1],'w').write(inline_lets(txt, ['RS','X3','Y1','Y2','L1','V2']))
