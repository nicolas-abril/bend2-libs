# Writes lvw4.bend: the constant facts of run.bend's regions (cs_of's
# range: 16 to 96 units of 4 KiB; look = 130048) that lvw2's VCB takes,
# and the size bound from 8 |z| < 2^32. Run from its directory:
# python3 gen_lvw4.py (writes lvw4.bend).
import os

here = os.path.dirname(os.path.abspath(__file__))
LO, HI = 16, 96
CS = "(U32.from_nat(u) << 12n : U32)"


def cr(c):
    return f"CR<{c}>"


def enum():
    """CSU: a match on u, one arm a value, every fact by the machine's words"""
    out = []
    w = out.append
    T = cr(CS)

    def arm(k, ind):
        sp = "  " * ind
        if k < LO:
            w(f"{sp}case 0n:\n{sp}  Arr.C1.Bool.clash.tf({cr(f'(U32.from_nat({k}n) << 12n : U32)')}, h1)\n")
        else:
            w(f"{sp}case 0n:\n{sp}  CR{{{{==}}, {{==}}, {{==}}, {{==}}, {{==}}, {{==}}, {{==}}}}\n")
        if k == HI:
            w(f"{sp}case 1n+q:\n{sp}  Arr.C1.Bool.clash.tf({cr(f'(U32.from_nat({HI + 1}n+q) << 12n : U32)')}, h2)\n")
            return
        w(f"{sp}case 1n+u{k + 1}:\n{sp}  match u{k + 1}:\n")
        arm(k + 1, ind + 2)

    w(f"def CSU(u: Nat, +h1: {{Nat.is_lt(u, {LO}n) == False{{}} : Bool}}, +h2: {{Nat.is_lt({HI}n, u) == False{{}} : Bool}}) -> {T}:\n  match u:\n")
    arm(0, 2)
    return "".join(out)


body = open(os.path.join(here, "lvw4.in")).read()
txt = body.replace("@CSU@\n", enum())
open(os.path.join(here, "lvw4.bend"), "w").write(txt)
