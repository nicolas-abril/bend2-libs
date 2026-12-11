# Prints bs5.bend's WA section: Word addition is associative, by the bits,
# the two carries of each side tracked as a pair of equal count (Cp).
B = {False: "False{}", True: "True{}"}
def L(b): return "T" if b else "F"
def fa(a, b, c):
    return a ^ b ^ c, (a and b) or (a and c) or (b and c)
pairs = [(c1, c2, c3, c4) for c1 in (False, True) for c2 in (False, True)
         for c3 in (False, True) for c4 in (False, True) if c1 + c2 == c3 + c4]
def con(p): return "C%s%s%s%s" % tuple(L(x) for x in p)
out = []
out.append("# the carries (left inner, left outer, right inner, right outer): pairs of")
out.append("# equal count")
out.append("type Cp is Data:")
for p in pairs:
    out.append("  %s{}" % con(p))
out.append("")
for i in range(4):
    out.append("def cp%d(c: Cp) -> Bool:" % (i + 1))
    out.append("  match c:")
    for p in pairs:
        out.append("    case %s{}:" % con(p))
        out.append("      %s" % B[p[i]])
    out.append("")
out.append("def WA(n: Nat, a: Word(n), b: Word(n), d: Word(n), c: Cp) -> {Word.adc(n, Word.adc(n, a, b, False{}, cp1(c)), d, False{}, cp2(c)) == Word.adc(n, a, Word.adc(n, b, d, False{}, cp3(c)), False{}, cp4(c)) : Word(n)}:")
out.append("  match n:")
out.append("    case 0n:")
out.append("      match a b d:")
out.append("        case WNil{} WNil{} WNil{}:")
out.append("          {==}")
out.append("    case 1n+p:")
out.append("      match a b d c:")
for (c1, c2, c3, c4) in pairs:
    for a in (False, True):
        for b in (False, True):
            for d in (False, True):
                s1, k1 = fa(a, b, c1)
                o, k2 = fa(s1, d, c2)
                t1, k3 = fa(b, d, c3)
                o2, k4 = fa(a, t1, c4)
                assert o == o2 and k1 + k2 == k3 + k4
                out.append("        case WCon{%s, at} WCon{%s, bt} WCon{%s, dt} %s{}:" % (B[a], B[b], B[d], con((c1, c2, c3, c4))))
                lhs = "Word.adc(p, Word.adc(p, at, bt, False{}, %s), dt, False{}, %s)" % (B[k1], B[k2])
                rhs = "Word.adc(p, at, Word.adc(p, bt, dt, False{}, %s), False{}, %s)" % (B[k3], B[k4])
                out.append("          Equal.cong(Word(p), Word(1n+p), w => WCon{%s, w}, %s, %s, WA(p, at, bt, dt, %s{}))" % (B[o], lhs, rhs, con((k1, k2, k3, k4))))
out.append("")
print("\n".join(out))
