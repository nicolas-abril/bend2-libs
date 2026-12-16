# The fourth part of gen_fview.py: a word in, and to and from a plain reader.
AT = lambda q: f"Arr.AR.A.at(d, Pk.packr(d, rs), {q})"
def cases(v, n, leaf, ind=2, no=None):  # v < n: one leaf per value
    s = " " * ind; x = v if n[1] == 0 else f"{v}{n[1]}"
    if n[1] == n[0]: return f"{s}{no}\n"
    return f"{s}match {x}:\n{s}  case 0n:\n{s}    {leaf}\n{s}  case 1n+(+{v}{n[1]+1}):\n" + cases(v, (n[0], n[1] + 1), leaf, ind + 4, no)
w('''# A predicate of the Nats below n, checked by evaluation: AK n is K of each
def is.lt.go(c: Bool, +p: Nat, +B: Nat, +h: {Nat.is_lt(B, 1n+p) == True{} : Bool}, +e: {Nat.is_lt(B, p) == c : Bool}, +f: {c == False{} : Bool}) -> {p == B : Nat}:
  Equal.sym(Nat, B, p, Nt.antisym(B, p, Equal.trans(Bool, Nat.is_lt(B, p), c, False{}, e, f), Nt.le.flip(B, p, h)))

''')
def allk(nm, pred, N, doc):
    w(f'''# {doc}
def {nm}.p(+B: Nat) -> Bool:
  {pred}

def {nm}.a(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{{}}
    case 1n+(+p):
      Bool.and({nm}.p(p), {nm}.a(p))

def {nm}.g(+n: Nat, +B: Nat, c: Bool, +e: {eq("Nat.is_lt(B, Nt.prd(n))", "c", "Bool")}, +h: {eq(f"{nm}.a(n)", "True{}", "Bool")}, +hB: {lt("B", "n")}) -> {eq(f"{nm}.p(B)", "True{}", "Bool")}:
  match n:
    case 0n:
      Nt.nolt0({eq(f"{nm}.p(B)", "True{}", "Bool")}, B, hB)
    case 1n+(+p):
      match c:
        case True{{}}:
          {nm}.g(p, B, Nat.is_lt(B, Nt.prd(p)), {{==}}, Arr.BP.and.r({nm}.p(p), {nm}.a(p), h), e)
        case False{{}}:
          +q = is.lt.go(False{{}}, p, B, hB, e, {{==}})
          {tr("Bool", f"{nm}.p(B)", f"{nm}.p(p)", "True{}", f"Equal.cong(Nat, Bool, y => {nm}.p(y), B, p, Equal.sym(Nat, p, B, q))", f"Arr.BP.and.l({nm}.p(p), {nm}.a(p), h)")}

def {nm}(+B: Nat, +hB: {lt("B", f"{N}n")}) -> {eq(f"{nm}.p(B)", "True{}", "Bool")}:
  {nm}.g({N}n, B, Nat.is_lt(B, Nt.prd({N}n)), {{==}}, {{==}}, hB)

''')
KO = lambda c: f"D.pick(U32.is_lt({c}, 32), 0, (({c} - 24) >> 3n : U32))"
w(f'''# the bytes fl_out gives back, and the bits it keeps
def kO(+c: U32) -> U32:
  {KO("c")}

def rO(+c: U32) -> U32:
  (c - (kO(c) << 3n) : U32)

''')
fn = "U32.from_nat(B)"
allk("KO", f"Bool.and(Nat.is_lt(U32.to_nat(rO({fn})), 32n), Bool.and(Nat.is_eq({add(f'U32.to_nat(rO({fn}))', f'Rd.e8(U32.to_nat(kO({fn})))')}, B), Bool.or(Nat.is_eq(U32.to_nat(kO({fn})), 0n), Nat.is_lt(23n, U32.to_nat(rO({fn}))))))", 65, "fewer than 32 bits are kept, the others go back in bytes, and none do\n# unless 24 are kept")
allk("C32", f"Nat.is_eq(U32.to_nat(({fn} + 32 : U32)), {add('B', '32n')})", 33, "32 more bits")
allk("MK", f"RBeq(S.bitsn(32n, Rd.mask(B)), {A('RB.ones(B)', 'S.zeros(Nat.sub(32n, B))')})", 33, "the mask of B bits")
s = o.pop(); i = s.index("# the mask of B bits")
w(s[:i] + '''# equal bit lists
def beq(+a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def RBeq(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{+y, +ys}:
      False{}
    case Con{+x, +xs} Nil{}:
      False{}
    case Con{+x, +xs} Con{+y, +ys}:
      Bool.and(beq(x, y), RBeq(xs, ys))

def beq.ok(+a: Bool, +b: Bool, +h: {beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{} True{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def RBeq.ok(+a: List<&2, Bool>, +b: List<&2, Bool>, +h: {RBeq(a, b) == True{} : Bool}) -> {a == b : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      Nt.clash.ft({[] == Con{y, ys} : List<&2, Bool>}, h)
    case Con{+x, +xs} Nil{}:
      Nt.clash.ft({Con{x, xs} == [] : List<&2, Bool>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      Equal.trans(List<&2, Bool>, Con{x, xs}, Con{y, xs}, Con{y, ys}, Equal.cong(Bool, List<&2, Bool>, q => Con{q, xs}, x, y, beq.ok(x, y, Arr.BP.and.l(beq(x, y), RBeq(xs, ys), h))), Equal.cong(List<&2, Bool>, List<&2, Bool>, q => Con{y, q}, xs, ys, RBeq.ok(xs, ys, Arr.BP.and.r(beq(x, y), RBeq(xs, ys), h))))

''' + s[i:])
for k in range(4):
    allk(f"IB{k}", f"Nat.is_eq(U32.to_nat((({fn} + 32) - {8*k} : U32)), {add('B', f'{32-8*k}n')})", 32, f"a word's bits from byte {k} on more")
exec(open("gen_fview5.py").read()) if __import__("os").path.exists("gen_fview5.py") else None
