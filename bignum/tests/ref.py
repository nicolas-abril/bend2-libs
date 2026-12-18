"""Prints what tests/check.bend should print, from Python's integers."""
M = (1 << 32) - 1

def nxt(x):
    x ^= (x << 13) & M
    x ^= x >> 17
    x ^= (x << 5) & M
    return x

def limb(v):
    t = v & 7
    return 0 if t == 0 else M if t == 1 else v

def big(s, m):
    t = nxt(s)
    n = t % (m + 1)
    acc = []
    for _ in range(n):
        t = nxt(t)
        acc.insert(0, limb(t))
    return sum(l << (32 * i) for i, l in enumerate(acc)), t

def num(s, m): return big(s, m)[0]
def after(s, m): return big(s, m)[1]
def hx(x): return format(x, "x")

def ops(s, t, m, k):
    x, y = num(s, m), num(t, m)
    v = (x & M) & k
    b = k % 100
    out = []
    L = lambda op, r: out.append(f"{op} {r}")
    L("add", hx(x + y))
    L("diff", hx(abs(x - y)) + (" neg" if x < y else " pos"))
    L("cmp", "lt" if x < y else "gt" if x > y else "eq")
    L("cmpself", "eq")
    L("mul_u32", hx(x * k))
    L("add_u32", hx(x + k))
    L("sub_u32", hx(x - v))
    L("addmul", hx(x + y * k))
    L("submul", hx(x + y * k - y * (k >> 1)))
    L("lincomb", hx(x * (k >> 1) + y * ((~k & M) >> 1)))
    d = k | 1
    L("divmod_u32", f"{hx(x // d)} {x % d}")
    d = (k >> 24) | 1
    L("divmod_u32s", f"{hx(x // d)} {x % d}")
    L("shl", hx(x << b))
    L("shr", hx(x >> b))
    L("mul", hx(x * y))
    L("sqr", hx(x * x))
    return out

def mcases(n, s, m):
    out = []
    for _ in range(n):
        t = after(s, m)
        x, y = num(s, m), num(t, m)
        out += [f"mul {hx(x * y)}", f"sqr {hx(x * x)}"]
        s = after(t, m)
    return out

def cases(n, s, m):
    out = []
    for _ in range(n):
        t = after(s, m)
        k = nxt(after(t, m))
        out += ops(s, t, m, k)
        s = nxt(k)
    return out

def dm(x, y):
    return f"{hx(x // y)} {hx(x % y)}" if y else f"0 {hx(x)}"

def dcases(n, s, m):
    out = []
    for _ in range(n):
        t = after(s, m)
        x, y = num(s, m), num(t, m)
        out += [f"divmod {dm(x, y)}", f"divmod2 {dm(x * y + s, y)}", f"divmod3 {dm(x * x, y)}",
                f"divmod4 {dm(y * (s & 15) + t, y)}", f"divmod5 {dm(y * s + t, y)}"]
        s = after(t, m)
    return out

def L(xs): return sum(l << (32 * i) for i, l in enumerate(xs))

def fixed():
    cs = [([3, 0, 2147483648], [1, 0, 536870912]), ([3, 0, 32768], [1, 0, 8192]),
          ([0, 0, 32768, 32767], [1, 0, 32768]), ([0, 4294836224, 0, 32768], [65535, 0, 32768]),
          ([0, 0, 0, 4294967295, 4294967295], [4294967295, 4294967295])]
    return [f"fixed {dm(L(u), L(v))}" for u, v in cs]

def rd(t):
    return hx(int(t)) if t.isdigit() and t.isascii() else "none"

def scases(n, s, m):
    out = []
    for _ in range(n):
        x = num(s, m)
        out += [f"show {x}", f"read {hx(x)}"]
        s = after(s, m)
    return out

def rfixed():
    return [f"rd {rd(t)}" for t in ["0", "000123", "", "12a4", "4294967296", "-5", "1" + "0" * 309]]

from math import gcd

def tdiv(x, y):
    q = abs(x) // abs(y)
    if (x < 0) != (y < 0): q = -q
    return q, x - y * q

def icases(n, s, m):
    out = []
    for _ in range(n):
        t = after(s, m)
        x = num(s, m) * (-1 if s & 1 else 1)
        y = num(t, m) * (-1 if t & 2 else 1)
        d = y + 1
        q, r = tdiv(x, d)
        z = num(nxt(t), m)
        out += [f"iadd {x + y}", f"isub {x - y}", f"imul {x * y}",
                f"icmp {'lt' if x < y else 'gt' if x > y else 'eq'}",
                f"tdiv {q} {r}", f"fdiv {x // d} {x % d}", f"iread {x}",
                f"iaddmul {x + num(t, m) * (t & 7)}", f"isubmul {x - num(t, m) * (t & 7)}",
                f"itdivn {tdiv(x, num(t, m) + 1)[0]}",
                f"gcd {hx(gcd(num(s, m), num(t, m)))}",
                f"gcd2 {hx(gcd(num(s, m) * z, num(t, m) * z))}"]
        s = after(t, m)
    return out

def numn(n, s):
    acc = []
    for _ in range(n):
        s = nxt(s)
        acc.insert(0, limb(s))
    return sum(l << (32 * i) for i, l in enumerate(acc))

def bcases(ns):
    out = []
    for n in ns:
        for m, s in [(n, n), (n - 1, n + 7), ((2 * n) // 3 + 1, n + 9)]:
            x, y, d = numn(n, s), numn(m, s + 1), numn(m, s + 2)
            out += [f"bmul {hx(x * y)}", f"bdiv {dm(x * y + s, d)}"]
    return out

def wcases(n, s):
    out = []
    for _ in range(n):
        t = nxt(s); u = nxt(t)
        a, b, c = limb(s), limb(t), limb(u)
        d = b | (1 << 31); n1 = a % d
        q, r = divmod((n1 << 32) | c, d)
        out += [f"mulhi {(a * b) >> 32} {(a * b) & M}", f"udiv {q} {r} {q} {r}"]
        s = nxt(u)
    return out

if __name__ == "__main__":
    import sys
    if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
    print("\n".join(bcases([40, 100, 160, 161, 200, 333, 500, 1000, 2000, 4500, 12000]) + wcases(3000, 1) + cases(40, 12345, 6) + cases(40, 777, 40) + mcases(30, 4242, 300) + mcases(6, 99, 1200) + fixed() + dcases(60, 31337, 5) + dcases(60, 5150, 60) + dcases(10, 2024, 400) + rfixed() + scases(30, 11, 30) + scases(10, 12, 400) + scases(3, 13, 3000) + icases(40, 21, 3) + icases(40, 22, 30)))
