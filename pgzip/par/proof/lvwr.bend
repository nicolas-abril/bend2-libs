# The views run.bend gives the chain (PAR-PLAN.md 10, step 3, part 1b): a
# region of run.bend's tiling read with z's bytes decodes as lvw1's view:
# spec is spec_go from find's key on the region's own array (lvk's F_find.v
# gives the array back). Kept apart from lvw1 so that lvw2 and lvw5 do not
# check it (SPQ0 was the second place that unfolds spec, ~45 s; it is
# lvk's SPU now).
import Base
import ../../../deflate/deflate.bend as D
import ../../../proof-kit/array.bend as Arr
import ../find.bend as F
import ../chain.bend as C
import ../run.bend as Rn
import ./lbad.bend as Lb
import ./lvk.bend as Lvk
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1

# spec_at at a found key is spec_go there, on find's array
def SPF(-A: Array<U32>, f: F.Fd, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, +h: {Lvk.kA(f) == A : Array<U32>})
    -> {C.spec_at(f, n, inb, eof, vs, stop, l, e) == C.spec_go(U32.is_lt((Lw1.fk(f) >> 3n : U32), n), A, Lw1.fk(f), n, inb, eof, vs, stop, l, e) : C.Sx}:
  match f:
    case F.Fd{a, +key}:
      Equal.cong(Array<U32>, C.Sx, b => C.spec_go(U32.is_lt((key >> 3n : U32), n), b, key, n, inb, eof, vs, stop, l, e), a, A, h)

def spf(-A: Array<U32>, -x: F.Fd, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, r: Lb.VP(F.Fd, v => {Lvk.kA(v) == A : Array<U32>}, x))
    -> {C.spec_at(x, n, inb, eof, vs, stop, l, e) == C.spec_go(U32.is_lt((Lw1.fk(x) >> 3n : U32), n), A, Lw1.fk(x), n, inb, eof, vs, stop, l, e) : C.Sx}:
  match r:
    case (v, k):
      match k:
        case (+ev, hA):
          %ev : {C.spec_at(_, n, inb, eof, vs, stop, l, e) == C.spec_go(U32.is_lt((Lw1.fk(_) >> 3n : U32), n), A, Lw1.fk(_), n, inb, eof, vs, stop, l, e) : C.Sx}
          SPF(A, v, n, inb, eof, vs, stop, l, e, hA)

# spec unfolds to spec_at at the key find gives (lvk's SPU)
def SPQ0(-a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +from: U32, +stop: U32, +l: Nat, +e: Nat)
    -> {C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e) == C.spec_at(F.find(a, from, stop, n), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e) : C.Sx}:
  Lvk.SPU(a, n, inb, eof, vs, from, stop, l, e)

def SPQ1(a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +from: U32, +stop: U32, +st2: U32, +l: Nat, +e: Nat)
    -> {C.spec_at(F.find(a, from, stop, n), n, inb, eof, vs, st2, l, e) == C.spec_go(U32.is_lt((Lw1.fk(F.find(a, from, stop, n)) >> 3n : U32), n), a, Lw1.fk(F.find(a, from, stop, n)), n, inb, eof, vs, st2, l, e) : C.Sx}:
  spf(a, F.find(a, from, stop, n), n, inb, eof, vs, st2, l, e, Lvk.F_find.v(a, a, from, stop, n, {==}))

# Exported: a region's work is spec_go from the key find gives, on the
# region's own array
def SPQ(a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +from: U32, +stop: U32, +l: Nat, +e: Nat)
    -> {C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e) == C.spec_go(U32.is_lt((Lw1.fk(F.find(a, from, stop, n)) >> 3n : U32), n), a, Lw1.fk(F.find(a, from, stop, n)), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e) : C.Sx}:
  Equal.trans(C.Sx, C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e), C.spec_at(F.find(a, from, stop, n), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e), C.spec_go(U32.is_lt((Lw1.fk(F.find(a, from, stop, n)) >> 3n : U32), n), a, Lw1.fk(F.find(a, from, stop, n)), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e), SPQ0(a, n, inb, eof, vs, from, stop, l, e), SPQ1(a, n, inb, eof, vs, from, stop, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e))

# Exported: run.bend's region at p, read with z's bytes, is its view's
# (the key find's spelled out: naming it costs a full unfolding of find)
def VWR(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +l: Nat, +e: Nat)
    -> {C.spec(Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), l, e) == Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), l, e) : C.Sx}:
  Equal.trans(C.Sx, C.spec(Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), l, e), C.spec(C.Rg{C.Vw{Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p)}, 0, (Lw1.vss(spec, size, cs, p) << 3n : U32)}, l, e), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), l, e), Equal.cong(C.Rg, C.Sx, r => C.spec(r, l, e), Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), C.Rg{C.Vw{Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p)}, 0, (Lw1.vss(spec, size, cs, p) << 3n : U32)}, Lw1.RGE(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))), Equal.trans(C.Sx, C.spec(C.Rg{C.Vw{Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p)}, 0, (Lw1.vss(spec, size, cs, p) << 3n : U32)}, l, e), C.spec_go(U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) >> 3n : U32), Rn.vw_n(size, look, cs, p)), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32)), l, e), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), l, e), SPQ(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), l, e), Equal.trans(C.Sx, C.spec_go(U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) >> 3n : U32), Rn.vw_n(size, look, cs, p)), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), Rn.vw_n(size, look, cs, p), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32)), l, e), Lrg.vsx(z, Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) >> 3n : U32), Rn.vw_n(size, look, cs, p)), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32))}, l, e), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), l, e), Lw1.WAE(z, p, Rn.vw_n(size, look, cs, p), d, U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) >> 3n : U32), Rn.vw_n(size, look, cs, p)), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32)), l, e), Equal.cong(Lrg.Vd, C.Sx, v => Lrg.vsx(z, v, l, e), Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) >> 3n : U32), Rn.vw_n(size, look, cs, p)), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32))}, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), Lw1.VDK(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))))))))
