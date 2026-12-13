# bs6.bend's HEQ: the bytes of Hd.block's h are SPEC's bsd_block list
P = [
 ("Ustar.field(100, name)", "U.fieldn(100n, BL.str_bytes(name))", "B5.FLDN(100, name)"),
 ("mode", "BL.str_bytes(mode)", "{==}"),
 ("uid", "BL.str_bytes(uid)", "{==}"),
 ("gid", "BL.str_bytes(gid)", "{==}"),
 ("size", "BL.str_bytes(size)", "{==}"),
 ("mtime", "BL.str_bytes(mtime)", "{==}"),
 ('"        "', "List.replicate(U32, 8n, 32)", "{==}"),
 ("SCon{Chr{t}, Ustar.field(100, link)}", "t <> U.fieldn(100n, BL.str_bytes(link))", "Equal.cong(List<&2, U32>, List<&2, U32>, z => t <> z, BL.str_bytes(Ustar.field(100, link)), U.fieldn(100n, BL.str_bytes(link)), B5.FLDN(100, link))"),
 "MV",
 ("Ustar.field(32, uname)", "U.fieldn(32n, BL.str_bytes(uname))", "B5.FLDN(32, uname)"),
 ("Ustar.field(32, gname)", "U.fieldn(32n, BL.str_bytes(gname))", "B5.FLDN(32, gname)"),
 ("maj", "BL.str_bytes(maj)", "{==}"),
 ("min", "BL.str_bytes(min)", "{==}"),
 ("Ustar.field(155, prefix)", "U.fieldn(155n, BL.str_bytes(prefix))", "B5.FLDN(155, prefix)"),
 ('Ustar.field(12, "")', "List.replicate(U32, 12n, 0)", 'B5.FLDN(12, "")'),
]
N = len(P)
def sfx(i):
    if P[i] == "MV":
        return 'String.append("ustar", String.append("\\0", String.append("00", %s)))' % sfx(i + 1)
    if i == N - 1: return P[i][0]
    return "String.append(%s, %s)" % (P[i][0], sfx(i + 1))
def lfx(i):
    if P[i] == "MV":
        return "List.append(&2, U32, U.MAGIC(), List.append(&2, U32, U.VERSION(), %s))" % lfx(i + 1)
    if i == N - 1: return P[i][1]
    return "List.append(&2, U32, %s, %s)" % (P[i][1], lfx(i + 1))
def prf(i):
    if P[i] == "MV":
        return "MV(%s, %s, %s)" % (sfx(i + 1), lfx(i + 1), prf(i + 1))
    if i == N - 1: return P[i][2]
    return "SBAC(%s, %s, %s, %s, %s, %s)" % (P[i][0], sfx(i + 1), P[i][1], lfx(i + 1), P[i][2], prf(i + 1))
args = "+name: String, +mode: String, +uid: String, +gid: String, +size: String, +mtime: String, +t: U32, +link: String, +uname: String, +gname: String, +maj: String, +min: String, +prefix: String"
print("# h's bytes are SPEC's header list (printed by gen_blk.py)")
print("def HEQ(%s) -> {BL.str_bytes(%s) == %s : List<&2, U32>}:" % (args, sfx(0), lfx(0)))
print("  " + prf(0))
print()
print("def BLK(+fits: Bool, +fits2: Bool, %s) -> {BL.str_bytes(Hd.block(Hd.Sp{fits, prefix, name}, mode, uid, gid, size, mtime, t, link, uname, gname, maj, min)) == U.bsd_block(U.Split{fits2, BL.str_bytes(prefix), BL.str_bytes(name)}, BL.str_bytes(mode), BL.str_bytes(uid), BL.str_bytes(gid), BL.str_bytes(size), BL.str_bytes(mtime), t, BL.str_bytes(link), BL.str_bytes(uname), BL.str_bytes(gname), BL.str_bytes(maj), BL.str_bytes(min)) : List<&2, U32>}:" % args)
print("  Equal.trans(List<&2, U32>, BL.str_bytes(String.append(Ustar.stake(148n, %s), String.append(Ustar.octal(6n, Ustar.ssum(%s, 0), \"\\0 \"), Ustar.sdrop(156n, %s)))), U.bsd_block.of(BL.str_bytes(%s)), U.bsd_block.of(%s), BLKG(%s)," % (sfx(0), sfx(0), sfx(0), sfx(0), lfx(0), sfx(0)))
print("    Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_block.of(z), BL.str_bytes(%s), %s, HEQ(name, mode, uid, gid, size, mtime, t, link, uname, gname, maj, min, prefix)))" % (sfx(0), lfx(0)))
