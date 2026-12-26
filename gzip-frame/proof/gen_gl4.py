#!/usr/bin/env python3
# Generates gl4.bend / gl5.bend (source_ends, xgs 25) from gl4.src /
# gl5.src (python3 gen_gl4.py gl5.src gl5.bend): @NAME@ macros expanded.
# Run from this directory.
M = {
    "CP": "+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +Q: Nat, +lim: U32, +M: Nat",
    "CI": "-d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -eof: Bool, -Q: Nat, -lim: U32, -M: Nat",
    "CA": "d, z, I, N, n, eof, Q, lim, M",
    "KI": "-d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -eof: Bool, -Q: Nat, -lim: U32",
    "KA": "d, z, I, N, n, eof, Q, lim",
    "KP": "+kx: KX<d, z, I, N, n, eof, Q, lim>",
    "A": "H2.AZ(d, Gj.ZW(z, I, N))",
    "T": "Gx6.tz(d, Gj.ZW(z, I, N))",
    "ZL": "Pk.lenn(z)",
    "UP": "Arr.C4.Nat.up(32n, 1n)",
    "DP": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +z: List<&2, U32>, +zs: U64.U64, +hzs: {U64.to_nat(zs) == Pk.lenn(z) : Nat}, +Wn: Nat, +hW: {U64.up(64n, 1n) == Wn : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), Wn) == True{} : Bool}, +cin: U32, +w: Bool, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat}, +lim: U32, +hl1: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool}, +hlim: {Nat.is_lt(U32.to_nat(lim), Nat.mul(4065n, 258n)) == True{} : Bool}",
    "P0A": "d, hd, h2, h29, z, zs, hzs, Wn, hW, hz, cin, w, Q, hQ, Q4, hQ4, lim, hl1",
    "DA": "d, hd, h2, h29, z, zs, hzs, Wn, hW, hz, cin, w, Q, hQ, Q4, hQ4, lim, hl1, hlim",
    "DI": "-d: Nat, -z: List<&2, U32>, -zs: U64.U64, -cin: U32, -w: Bool, -Q: Nat, -lim: U32",
    "DIA": "d, z, zs, cin, w, Q, lim",
    "KP5": "+kx: L4.KX<d, z, I, N, n, eof, Q, lim>",
    "RS": "Wp.win(z, I, N)",
    "E": "Nat.add(Nat.add(Pk.lenn(Wp.win(z, I, N)), 1024n), 131072n)",
}
import sys
src = open(sys.argv[1] if len(sys.argv) > 1 else "gl4.src").read()
out = sys.argv[2] if len(sys.argv) > 2 else "gl4.bend"
for _ in range(3):
    for k, v in M.items():
        src = src.replace("@" + k + "@", v)
assert "@" not in src.replace("@@", ""), [l for l in src.split("\n") if "@" in l][:3]
open(out, "w").write(src)
