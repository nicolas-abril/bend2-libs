# The views run.bend gives the chain (PAR-PLAN.md 10, step 3, part 3): a
# batch's regions, decoded in parallel through rt_tree, specs and st_list,
# and passed through found, are the chain's list vsxs of the views, in
# order (lja's TREE for run.bend's tree of regions: none is lost up to
# 2^n leaves; found drops no region: spec never gives SOn).
# Check cost: two copies of a region's decode (or of a key find gives)
# compared by unfolding evaluate find's table on both sides (~45 s each).
# So the model's leaves carry their keys as data (KT says each is find's),
# a leaf's decode is lvw1's VWR by instance, and every unfolding lemma
# here is stated over variables.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/wput.bend as Wp
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../find.bend as F
import ../chain.bend as C
import ../run.bend as Rn
import ./lbad.bend as Lb
import ./lvk.bend as Lvk
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvwr.bend as Lwr
import ./lvw2.bend as Lw2

# The batch's regions
# -------------------
# a tree of regions on the model: leaves are positions with their keys, or
# rt_none's
type Mt is Data:
  TZ{}
  TO{p: U32, k: U32}
  TN{l: Mt, r: Mt}

type Lf is Data:
  LZ{}
  LP{p: U32, k: U32}

def rt(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +t: Mt) -> C.Rt:
  match t:
    case TZ{}:
      Rn.rt_none()
    case TO{+p, +k}:
      C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}
    case TN{+l, +r}:
      C.RNode{rt(z, spec, size, look, cs, d, l), rt(z, spec, size, look, cs, d, r)}

def rts(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +ts: List<&2, Mt>) -> List<&1, C.Rt>:
  match ts:
    case Nil{}:
      []
    case Con{+t, +r}:
      Con{rt(z, spec, size, look, cs, d, t), rts(z, spec, size, look, cs, d, r)}

def lvs(+t: Mt, +acc: List<&2, Lf>) -> List<&2, Lf>:
  match t:
    case TZ{}:
      Con{LZ{}, acc}
    case TO{+p, +k}:
      Con{LP{p, k}, acc}
    case TN{+l, +r}:
      lvs(l, lvs(r, acc))

def lvl(+ts: List<&2, Mt>) -> List<&2, Lf>:
  match ts:
    case Nil{}:
      []
    case Con{+t, +r}:
      lvs(t, lvl(r))

# a leaf's region decoded
def sxl(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +f: Lf) -> C.Sx:
  match f:
    case LZ{}:
      C.spec(C.Rg{C.Vw{Array.new(U32, 0n, 0), 0, 0, False{}, 0}, 0, 0}, l, e)
    case LP{+p, +k}:
      Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e)

def sxs(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +fs: List<&2, Lf>) -> List<&1, C.Sx>:
  match fs:
    case Nil{}:
      []
    case Con{+f, +r}:
      Con{sxl(z, spec, size, look, cs, d, l, e, f), sxs(z, spec, size, look, cs, d, l, e, r)}

# Exported: a tree's keys are find's (and it has no rt_none leaf)
def KT(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +t: Mt) -> Data:
  match t:
    case TZ{}:
      {True{} == False{} : Bool}
    case TO{+p, +k}:
      {Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) == k : U32}
    case TN{+a, +b}:
      Sigma<&2, &2, KT(z, spec, size, look, cs, d, a), _ => KT(z, spec, size, look, cs, d, b)>

def KTL(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +ts: List<&2, Mt>) -> Data:
  match ts:
    case Nil{}:
      {True{} == True{} : Bool}
    case Con{+t, +r}:
      Sigma<&2, &2, KT(z, spec, size, look, cs, d, t), _ => KTL(z, spec, size, look, cs, d, r)>

# a leaf's tree (over variables)
def UTO(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +p: U32, +k: U32) -> {rt(z, spec, size, look, cs, d, TO{p, k}) == C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))} : C.Rt}:
  {==}

# a leaf's region decoded, through run.bend's specs and st_list (over
# variables)
def LEAF(-r: C.Rg, -X: C.Sx, -Y: List<&1, C.Sx>, +l: Nat, +e: Nat, +h: {C.spec(r, l, e) == X : C.Sx}) -> {C.st_list(C.specs(C.RLeaf{r}, l, e), Y) == Con{X, Y} : List<&1, C.Sx>}:
  Equal.cong(C.Sx, List<&1, C.Sx>, x => Con{x, Y}, C.spec(r, l, e), X, h)

# a leaf's region decoded is its view's, for its key k (lvw1's VWR)
def VWK(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32, +k: U32, +hk: {Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))) == k : U32}) -> {C.spec(Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), l, e) == Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e) : C.Sx}:
  Equal.trans(C.Sx, C.spec(Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), l, e), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p)))), l, e), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e), Lwr.VWR(z, spec, size, look, cs, p, d, l, e),
    Equal.cong(U32, C.Sx, x => Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, x), l, e), Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), k, hk))

def SXP(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32, +k: U32, +acc: List<&2, Lf>) -> {Con{Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)} == sxs(z, spec, size, look, cs, d, l, e, lvs(TO{p, k}, acc)) : List<&1, C.Sx>}:
  {==}

# a tree's regions decoded are its leaves'
def STE(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, t: Mt, +acc: List<&2, Lf>, hk: KT(z, spec, size, look, cs, d, t))
    -> {C.st_list(C.specs(rt(z, spec, size, look, cs, d, t), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)) == sxs(z, spec, size, look, cs, d, l, e, lvs(t, acc)) : List<&1, C.Sx>}:
  match t:
    case TZ{}:
      Arr.C1.Bool.clash.tf({C.st_list(C.specs(rt(z, spec, size, look, cs, d, TZ{}), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)) == sxs(z, spec, size, look, cs, d, l, e, lvs(TZ{}, acc)) : List<&1, C.Sx>}, hk)
    case TO{+p, +k}:
      Equal.trans(List<&1, C.Sx>, C.st_list(C.specs(rt(z, spec, size, look, cs, d, TO{p, k}), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)), C.st_list(C.specs(C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, l, e), sxs(z, spec, size, look, cs, d, l, e, acc)), sxs(z, spec, size, look, cs, d, l, e, lvs(TO{p, k}, acc)),
        Equal.cong(C.Rt, List<&1, C.Sx>, q => C.st_list(C.specs(q, l, e), sxs(z, spec, size, look, cs, d, l, e, acc)), rt(z, spec, size, look, cs, d, TO{p, k}), C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, UTO(z, spec, size, look, cs, d, p, k)),
        Equal.trans(List<&1, C.Sx>, C.st_list(C.specs(C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, l, e), sxs(z, spec, size, look, cs, d, l, e, acc)), Con{Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)}, sxs(z, spec, size, look, cs, d, l, e, lvs(TO{p, k}, acc)),
          LEAF(Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d)), Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e), sxs(z, spec, size, look, cs, d, l, e, acc), l, e, VWK(z, spec, size, look, cs, d, l, e, p, k, hk)),
          SXP(z, spec, size, look, cs, d, l, e, p, k, acc)))
    case TN{+a, +b}:
      match hk:
        case (+ha, +hb):
          Equal.trans(List<&1, C.Sx>, C.st_list(C.specs(rt(z, spec, size, look, cs, d, a), l, e), C.st_list(C.specs(rt(z, spec, size, look, cs, d, b), l, e), sxs(z, spec, size, look, cs, d, l, e, acc))), C.st_list(C.specs(rt(z, spec, size, look, cs, d, a), l, e), sxs(z, spec, size, look, cs, d, l, e, lvs(b, acc))), sxs(z, spec, size, look, cs, d, l, e, lvs(a, lvs(b, acc))),
            Equal.cong(List<&1, C.Sx>, List<&1, C.Sx>, y => C.st_list(C.specs(rt(z, spec, size, look, cs, d, a), l, e), y), C.st_list(C.specs(rt(z, spec, size, look, cs, d, b), l, e), sxs(z, spec, size, look, cs, d, l, e, acc)), sxs(z, spec, size, look, cs, d, l, e, lvs(b, acc)), STE(z, spec, size, look, cs, d, l, e, b, acc, hb)),
            STE(z, spec, size, look, cs, d, l, e, a, lvs(b, acc), ha))

# one level, on the model
def prs(+ts: List<&2, Mt>) -> List<&2, Mt>:
  match ts:
    case Nil{}:
      []
    case Con{+a, +q}:
      match q:
        case Nil{}:
          [a]
        case Con{+b, +t}:
          Con{TN{a, b}, prs(t)}

def PRE(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, ts: List<&2, Mt>) -> {Rn.rt_pairs(rts(z, spec, size, look, cs, d, ts)) == rts(z, spec, size, look, cs, d, prs(ts)) : List<&1, C.Rt>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      match q:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Equal.cong(List<&1, C.Rt>, List<&1, C.Rt>, y => Con{C.RNode{rt(z, spec, size, look, cs, d, a), rt(z, spec, size, look, cs, d, b)}, y}, Rn.rt_pairs(rts(z, spec, size, look, cs, d, t)), rts(z, spec, size, look, cs, d, prs(t)), PRE(z, spec, size, look, cs, d, t))

def PRL(ts: List<&2, Mt>) -> {lvl(prs(ts)) == lvl(ts) : List<&2, Lf>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      match q:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          Equal.cong(List<&2, Lf>, List<&2, Lf>, y => lvs(a, lvs(b, y)), lvl(prs(t)), lvl(t), PRL(t))

def lnm(+ts: List<&2, Mt>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+a, +r}:
      1n+lnm(r)

def PRN(ts: List<&2, Mt>, +P: Nat, +h: {Nat.is_lt(lnm(ts), 1n+Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(lnm(prs(ts)), 1n+P) == True{} : Bool}:
  match ts P:
    case Nil{} P:
      {==}
    case Con{+a, Nil{}} 0n:
      h
    case Con{+a, Con{+b, +t}} 0n:
      Nt.lt0.no({Nat.is_lt(1n+lnm(prs(t)), 1n) == True{} : Bool}, 1n+lnm(t), h)
    case Con{+a, Nil{}} 1n+(+p):
      {==}
    case Con{+a, Con{+b, +t}} 1n+(+p):
      PRN(t, p, h)

def mtr(n: Nat, +ts: List<&2, Mt>) -> Mt:
  match n ts:
    case n Nil{}:
      TZ{}
    case 0n Con{+a, +t}:
      a
    case 1n+p Con{+a, +t}:
      mtr(p, prs(Con{a, t}))

def MTE(n: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +ts: List<&2, Mt>) -> {Rn.rt_tree(n, rts(z, spec, size, look, cs, d, ts)) == rt(z, spec, size, look, cs, d, mtr(n, ts)) : C.Rt}:
  match n ts:
    case 0n Nil{}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 0n Con{+a, +t}:
      {==}
    case 1n+(+p) Con{+a, +t}:
      Equal.trans(C.Rt, Rn.rt_tree(p, Rn.rt_pairs(rts(z, spec, size, look, cs, d, Con{a, t}))), Rn.rt_tree(p, rts(z, spec, size, look, cs, d, prs(Con{a, t}))), rt(z, spec, size, look, cs, d, mtr(p, prs(Con{a, t}))),
        Equal.cong(List<&1, C.Rt>, C.Rt, y => Rn.rt_tree(p, y), Rn.rt_pairs(rts(z, spec, size, look, cs, d, Con{a, t})), rts(z, spec, size, look, cs, d, prs(Con{a, t})), PRE(z, spec, size, look, cs, d, Con{a, t})), MTE(p, z, spec, size, look, cs, d, prs(Con{a, t})))

# a level keeps a tree
def PRP(ts: List<&2, Mt>, +h: {Nat.is_lt(0n, lnm(ts)) == True{} : Bool}) -> {Nat.is_lt(0n, lnm(prs(ts))) == True{} : Bool}:
  match ts:
    case Nil{}:
      h
    case Con{+a, +q}:
      match q:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          {==}

def MTL(n: Nat, +ts: List<&2, Mt>, +h: {Nat.is_lt(lnm(ts), 1n+Arr.AR.P2(n)) == True{} : Bool}, +h1: {Nat.is_lt(0n, lnm(ts)) == True{} : Bool}) -> {lvs(mtr(n, ts), []) == lvl(ts) : List<&2, Lf>}:
  match n ts:
    case 0n Nil{}:
      Nt.lt0.no({lvs(TZ{}, []) == [] : List<&2, Lf>}, 0n, h1)
    case 1n+p Nil{}:
      Nt.lt0.no({lvs(TZ{}, []) == [] : List<&2, Lf>}, 0n, h1)
    case 0n Con{+a, Nil{}}:
      {==}
    case 0n Con{+a, Con{+b, +t}}:
      Nt.lt0.no({lvs(a, []) == lvs(a, lvs(b, lvl(t))) : List<&2, Lf>}, lnm(t), h)
    case 1n+(+p) Con{+a, +t}:
      Equal.trans(List<&2, Lf>, lvs(mtr(p, prs(Con{a, t})), []), lvl(prs(Con{a, t})), lvl(Con{a, t}), MTL(p, prs(Con{a, t}), PRN(Con{a, t}, Arr.AR.P2(p), h), PRP(Con{a, t}, h1)), PRL(Con{a, t}))

# a level keeps the keys find's
def KTP(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, ts: List<&2, Mt>, hk: KTL(z, spec, size, look, cs, d, ts)) -> KTL(z, spec, size, look, cs, d, prs(ts)):
  match ts:
    case Nil{}:
      hk
    case Con{+a, +q}:
      match q:
        case Nil{}:
          hk
        case Con{+b, +t}:
          match hk:
            case (+ha, h2):
              match h2:
                case (+hb, ht):
                  ((ha, hb), KTP(z, spec, size, look, cs, d, t, ht))

# so does the tree
def KTM(n: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +ts: List<&2, Mt>, hk: KTL(z, spec, size, look, cs, d, ts), +h1: {Nat.is_lt(0n, lnm(ts)) == True{} : Bool}) -> KT(z, spec, size, look, cs, d, mtr(n, ts)):
  match n ts:
    case 0n Nil{}:
      Nt.lt0.no(KT(z, spec, size, look, cs, d, TZ{}), 0n, h1)
    case 1n+p Nil{}:
      Nt.lt0.no(KT(z, spec, size, look, cs, d, TZ{}), 0n, h1)
    case 0n Con{+a, +t}:
      match hk:
        case (+ha, hr):
          ha
    case 1n+(+p) Con{+a, +t}:
      KTM(p, z, spec, size, look, cs, d, prs(Con{a, t}), KTP(z, spec, size, look, cs, d, Con{a, t}, hk), PRP(Con{a, t}, h1))

# The batch
# ---------
# the batch's leaves: its positions with their keys
def ones2(+ps: List<&2, U32>, +ks: List<&2, U32>) -> List<&2, Mt>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +r}:
      match ks:
        case Nil{}:
          Con{TO{p, 0}, ones2(r, [])}
        case Con{+k, +t}:
          Con{TO{p, k}, ones2(r, t)}

def lps2(+ps: List<&2, U32>, +ks: List<&2, U32>) -> List<&2, Lf>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +r}:
      match ks:
        case Nil{}:
          Con{LP{p, 0}, lps2(r, [])}
        case Con{+k, +t}:
          Con{LP{p, k}, lps2(r, t)}

def ONL2(ps: List<&2, U32>, +ks: List<&2, U32>) -> {lvl(ones2(ps, ks)) == lps2(ps, ks) : List<&2, Lf>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      match ks:
        case Nil{}:
          Equal.cong(List<&2, Lf>, List<&2, Lf>, y => Con{LP{p, 0}, y}, lvl(ones2(r, [])), lps2(r, []), ONL2(r, []))
        case Con{+k, +t}:
          Equal.cong(List<&2, Lf>, List<&2, Lf>, y => Con{LP{p, k}, y}, lvl(ones2(r, t)), lps2(r, t), ONL2(r, t))

def ONN2(ps: List<&2, U32>, +ks: List<&2, U32>) -> {lnm(ones2(ps, ks)) == List.length(&2, U32, ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      match ks:
        case Nil{}:
          Equal.cong(Nat, Nat, y => 1n+y, lnm(ones2(r, [])), List.length(&2, U32, r), ONN2(r, []))
        case Con{+k, +t}:
          Equal.cong(Nat, Nat, y => 1n+y, lnm(ones2(r, t)), List.length(&2, U32, r), ONN2(r, t))

# Exported: a batch's positions, k of them from p
def bps(k: Nat, +cs: U32, +p: U32) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+j:
      Con{p, bps(j, cs, (p + cs : U32))}

def BPN(k: Nat, +cs: U32, +p: U32) -> {List.length(&2, U32, bps(k, cs, p)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(Nat, Nat, y => 1n+y, List.length(&2, U32, bps(j, cs, (p + cs : U32))), j, BPN(j, cs, (p + cs : U32)))

# run.bend's keys in the batch's leaves are find's
def KTO(k: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +p: U32) -> KTL(z, spec, size, look, cs, d, ones2(bps(k, cs, p), Lw2.kys(k, z, spec, size, look, cs, p, d))):
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      ({==}, KTO(j, z, spec, size, look, cs, d, (p + cs : U32)))

def KYN(k: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +p: U32) -> {List.length(&2, U32, Lw2.kys(k, z, spec, size, look, cs, p, d)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, y => 1n+y, List.length(&2, U32, Lw2.kys(j, z, spec, size, look, cs, (p + cs : U32), d)), j, KYN(j, z, spec, size, look, cs, d, (p + cs : U32)))

# the leaves decoded are the views' regions (over the keys)
def BPV2(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32)
    -> {sxs(z, spec, size, look, cs, d, l, e, lps2(bps(List.length(&2, U32, ks), cs, p), ks)) == Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      Equal.cong(List<&1, C.Sx>, List<&1, C.Sx>, y => Con{Lrg.vsx(z, Lw1.vdk(spec, size, look, cs, p, d, k), l, e), y}, sxs(z, spec, size, look, cs, d, l, e, lps2(bps(List.length(&2, U32, t), cs, (p + cs : U32)), t)), Lrg.vsxs(z, Lw2.bvs(t, spec, size, look, cs, (p + cs : U32), d), l, e), BPV2(t, z, spec, size, look, cs, d, l, e, (p + cs : U32)))

# run.bend's leaves at the batch's positions
def rtq(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +ps: List<&2, U32>) -> List<&1, C.Rt>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +r}:
      Con{C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, rtq(z, spec, size, look, cs, d, r)}

def ONR(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, ps: List<&2, U32>, +ks: List<&2, U32>) -> {rts(z, spec, size, look, cs, d, ones2(ps, ks)) == rtq(z, spec, size, look, cs, d, ps) : List<&1, C.Rt>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      match ks:
        case Nil{}:
          Equal.cong(List<&1, C.Rt>, List<&1, C.Rt>, y => Con{C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, y}, rts(z, spec, size, look, cs, d, ones2(r, [])), rtq(z, spec, size, look, cs, d, r), ONR(z, spec, size, look, cs, d, r, []))
        case Con{+k, +t}:
          Equal.cong(List<&1, C.Rt>, List<&1, C.Rt>, y => Con{C.RLeaf{Rn.region(spec, size, cs, p, Rn.vw_n(size, look, cs, p), Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d))}, y}, rts(z, spec, size, look, cs, d, ones2(r, t)), rtq(z, spec, size, look, cs, d, r), ONR(z, spec, size, look, cs, d, r, t))

# Exported: a batch of 1 <= m <= 2^n regions with keys ks, decoded through
# the tree, is the list of its views' regions, in order
def TREEV(n: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32, +m: Nat, +ks: List<&2, U32>, +hm: {List.length(&2, U32, ks) == m : Nat},
    +h: {Nat.is_lt(m, 1n+Arr.AR.P2(n)) == True{} : Bool}, +h1: {Nat.is_lt(0n, m) == True{} : Bool}, hks: KTL(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks)))
    -> {C.st_list(C.specs(Rn.rt_tree(n, rts(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), l, e), []) == Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}:
  +nn = n
  +en = Equal.trans(Nat, lnm(ones2(bps(m, cs, p), ks)), List.length(&2, U32, bps(m, cs, p)), m, ONN2(bps(m, cs, p), ks), BPN(m, cs, p))
  +hn = Nt.le.rw(lnm(ones2(bps(m, cs, p), ks)), m, Arr.AR.P2(nn), en, h)
  +hn1 = Equal.trans(Bool, Nat.is_lt(0n, lnm(ones2(bps(m, cs, p), ks))), Nat.is_lt(0n, m), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(0n, v), lnm(ones2(bps(m, cs, p), ks)), m, en), h1)
  Equal.trans(List<&1, C.Sx>, C.st_list(C.specs(Rn.rt_tree(nn, rts(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), l, e), []), C.st_list(C.specs(rt(z, spec, size, look, cs, d, mtr(nn, ones2(bps(m, cs, p), ks))), l, e), []), Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e), Equal.cong(C.Rt, List<&1, C.Sx>, t => C.st_list(C.specs(t, l, e), []), Rn.rt_tree(nn, rts(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), rt(z, spec, size, look, cs, d, mtr(nn, ones2(bps(m, cs, p), ks))), MTE(nn, z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), Equal.trans(List<&1, C.Sx>, C.st_list(C.specs(rt(z, spec, size, look, cs, d, mtr(nn, ones2(bps(m, cs, p), ks))), l, e), []), sxs(z, spec, size, look, cs, d, l, e, lvs(mtr(nn, ones2(bps(m, cs, p), ks)), [])), Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e), STE(z, spec, size, look, cs, d, l, e, mtr(nn, ones2(bps(m, cs, p), ks)), [], KTM(nn, z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks), hks, hn1)), Equal.trans(List<&1, C.Sx>, sxs(z, spec, size, look, cs, d, l, e, lvs(mtr(nn, ones2(bps(m, cs, p), ks)), [])), sxs(z, spec, size, look, cs, d, l, e, lps2(bps(m, cs, p), ks)), Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e), Equal.cong(List<&2, Lf>, List<&1, C.Sx>, y => sxs(z, spec, size, look, cs, d, l, e, y), lvs(mtr(nn, ones2(bps(m, cs, p), ks)), []), lps2(bps(m, cs, p), ks), Equal.trans(List<&2, Lf>, lvs(mtr(nn, ones2(bps(m, cs, p), ks)), []), lvl(ones2(bps(m, cs, p), ks)), lps2(bps(m, cs, p), ks), MTL(nn, ones2(bps(m, cs, p), ks), hn, hn1), ONL2(bps(m, cs, p), ks))), Equal.trans(List<&1, C.Sx>, sxs(z, spec, size, look, cs, d, l, e, lps2(bps(m, cs, p), ks)), sxs(z, spec, size, look, cs, d, l, e, lps2(bps(List.length(&2, U32, ks), cs, p), ks)), Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e), Equal.cong(Nat, List<&1, C.Sx>, x => sxs(z, spec, size, look, cs, d, l, e, lps2(bps(x, cs, p), ks)), m, List.length(&2, U32, ks), Equal.sym(Nat, List.length(&2, U32, ks), m, hm)), BPV2(ks, z, spec, size, look, cs, d, l, e, p)))))

# found
# -----
def fsl(r: List<&1, C.Sx> & Pl.Found) -> List<&1, C.Sx>:
  (xs, f) = r
  xs

# found passes a region that is not SOn
def FS(v: C.Sx, -A: Array<U32>, -n: U32, -inb: U32, -eof: Bool, -vs: U32, +h: Lvk.SV(A, n, inb, eof, vs, v), -t: List<&1, C.Sx>, +nf: Nat, +ne: Nat, -acc: List<&1, C.Sx>)
    -> Sigma<&2, &2, Nat, nf2 => Sigma<&2, &2, Nat, ne2 => {fsl(Rn.found(Con{v, t}, nf, ne, acc)) == fsl(Rn.found(t, nf2, ne2, Con{v, acc})) : List<&1, C.Sx>}>>:
  match v:
    case C.SNone{w}:
      (nf, (1n+ne, {==}))
    case C.SOn{st}:
      Arr.C1.Bool.clash.tf(Sigma<&2, &2, Nat, nf2 => Sigma<&2, &2, Nat, ne2 => {fsl(Rn.found(Con{C.SOn{st}, t}, nf, ne, acc)) == fsl(Rn.found(t, nf2, ne2, Con{C.SOn{st}, acc})) : List<&1, C.Sx>}>>, h)
    case C.SGot{w, x, key}:
      (1n+nf, (1n+ne, {==}))

def FSV(-x: C.Sx, -A: Array<U32>, -n: U32, -inb: U32, -eof: Bool, -vs: U32, r: Lb.VP(C.Sx, s => Lvk.SV(A, n, inb, eof, vs, s), x), -t: List<&1, C.Sx>, +nf: Nat, +ne: Nat, -acc: List<&1, C.Sx>)
    -> Sigma<&2, &2, Nat, nf2 => Sigma<&2, &2, Nat, ne2 => {fsl(Rn.found(Con{x, t}, nf, ne, acc)) == fsl(Rn.found(t, nf2, ne2, Con{x, acc})) : List<&1, C.Sx>}>>:
  match r:
    case (v, k):
      match k:
        case (+ev, hp):
          %ev : Sigma<&2, &2, Nat, nf2 => Sigma<&2, &2, Nat, ne2 => {fsl(Rn.found(Con{_, t}, nf, ne, acc)) == fsl(Rn.found(t, nf2, ne2, Con{_, acc})) : List<&1, C.Sx>}>>
          FS(v, A, n, inb, eof, vs, hp, t, nf, ne, acc)

def FJ(-x: C.Sx, -t: List<&1, C.Sx>, -acc: List<&1, C.Sx>, -R: List<&1, C.Sx>, +nf: Nat, +ne: Nat,
    s: Sigma<&2, &2, Nat, nf2 => Sigma<&2, &2, Nat, ne2 => {fsl(Rn.found(Con{x, t}, nf, ne, acc)) == fsl(Rn.found(t, nf2, ne2, Con{x, acc})) : List<&1, C.Sx>}>>,
    k: @+nf2: Nat -> @+ne2: Nat -> {fsl(Rn.found(t, nf2, ne2, Con{x, acc})) == R : List<&1, C.Sx>})
    -> {fsl(Rn.found(Con{x, t}, nf, ne, acc)) == R : List<&1, C.Sx>}:
  match s:
    case (+nf2, s2):
      match s2:
        case (+ne2, +q):
          Equal.trans(List<&1, C.Sx>, fsl(Rn.found(Con{x, t}, nf, ne, acc)), fsl(Rn.found(t, nf2, ne2, Con{x, acc})), R, q, k(nf2, ne2))

# Exported: found keeps the views' regions, in order
def FOUND(vds: List<&2, Lrg.Vd>, +z: List<&2, U32>, +l: Nat, +e: Nat, +nf: Nat, +ne: Nat, -acc: List<&1, C.Sx>)
    -> {fsl(Rn.found(Lrg.vsxs(z, vds, l, e), nf, ne, acc)) == List.reverse.go(&1, C.Sx, acc, Lrg.vsxs(z, vds, l, e)) : List<&1, C.Sx>}:
  match vds:
    case Nil{}:
      {==}
    case Con{v, +t}:
      match v:
        case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
          FJ(C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, l, e), Lrg.vsxs(z, t, l, e), acc, List.reverse.go(&1, C.Sx, acc, Con{C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, l, e), Lrg.vsxs(z, t, l, e)}), nf, ne,
            FSV(C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, l, e), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), n, inb, eof, vs, Lvk.SPGV(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, l, e, {==}), Lrg.vsxs(z, t, l, e), nf, ne, acc),
            +nf2 => +ne2 => FOUND(t, z, l, e, nf2, ne2, Con{C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, l, e), acc}))

# Exported: the batch's list as the chain gets it
def BATCH(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32, +m: Nat, +ks: List<&2, U32>, +hm: {List.length(&2, U32, ks) == m : Nat},
    +h: {Nat.is_lt(m, 1n+Arr.AR.P2(32n)) == True{} : Bool}, +h1: {Nat.is_lt(0n, m) == True{} : Bool}, hks: KTL(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks)))
    -> {fsl(Rn.found(C.st_list(C.specs(Rn.rt_tree(32n, rts(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), l, e), []), 0n, 0n, [])) == Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}:
  %Equal.sym(List<&1, C.Sx>, C.st_list(C.specs(Rn.rt_tree(32n, rts(z, spec, size, look, cs, d, ones2(bps(m, cs, p), ks))), l, e), []), Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e), TREEV(32n, z, spec, size, look, cs, d, l, e, p, m, ks, hm, h, h1, hks)) : {fsl(Rn.found(_, 0n, 0n, [])) == Lrg.vsxs(z, Lw2.bvs(ks, spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}
  FOUND(Lw2.bvs(ks, spec, size, look, cs, p, d), z, l, e, 0n, 0n, [])

# Exported: run.bend's batch of 1 <= k <= 2^32 regions from p (its leaves
# rtq) as the chain gets it: the views with find's keys
def BATCHK(k: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +l: Nat, +e: Nat, +p: U32,
    +h: {Nat.is_lt(k, 1n+Arr.AR.P2(32n)) == True{} : Bool}, +h1: {Nat.is_lt(0n, k) == True{} : Bool})
    -> {fsl(Rn.found(C.st_list(C.specs(Rn.rt_tree(32n, rtq(z, spec, size, look, cs, d, bps(k, cs, p))), l, e), []), 0n, 0n, [])) == Lrg.vsxs(z, Lw2.bvs(Lw2.kys(k, z, spec, size, look, cs, p, d), spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}:
  +kk = k
  %ONR(z, spec, size, look, cs, d, bps(kk, cs, p), Lw2.kys(kk, z, spec, size, look, cs, p, d)) : {fsl(Rn.found(C.st_list(C.specs(Rn.rt_tree(32n, _), l, e), []), 0n, 0n, [])) == Lrg.vsxs(z, Lw2.bvs(Lw2.kys(kk, z, spec, size, look, cs, p, d), spec, size, look, cs, p, d), l, e) : List<&1, C.Sx>}
  BATCH(z, spec, size, look, cs, d, l, e, p, kk, Lw2.kys(kk, z, spec, size, look, cs, p, d), KYN(kk, z, spec, size, look, cs, d, p), h, h1, KTO(kk, z, spec, size, look, cs, d, p))
