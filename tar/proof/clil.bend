# tar's command-line law (Laws.tar_cli): tar -c[z][v][0-9]f F names, run
# from boot's args, writes F into the world; tar -x[z][v]f F, run from its
# args on that world, writes the files back. The args become the runs
# tar_real covers (cli.bend's CS, XS), with F for the output file.
import Base
import ../../deflate/tar.bend as T
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ../world.bend as Wo
import ./cli.bend as C
import ./gl.bend as GL
import ./law.bend as Law

def PO(+f: String, +h: {String.eq(f, "-") == False{} : Bool}) -> {Tar.path_out(f) == f : String}:
  %Equal.sym(Bool, String.eq(f, "-"), False{}, h) : {Tar.path_pick(f, _, "/dev/stdout") == f : String}
  {==}

def PI(+f: String, +h: {String.eq(f, "-") == False{} : Bool}) -> {Tar.path_in(f) == f : String}:
  %Equal.sym(Bool, String.eq(f, "-"), False{}, h) : {Tar.path_pick(f, _, "/dev/stdin") == f : String}
  {==}

# F is read back as the archive written there
def LK(+f: String, +A: List<&2, U32>, +W: List<&2, Tar.Wf>) -> {Tar.look(Con{Tar.Wf{f, A}, W}, f) == A : List<&2, U32>}:
  %Equal.sym(Bool, String.eq(f, f), True{}, GL.seq(f)) : {Tar.lsel(_, A, Tar.look(W, f)) == A : List<&2, U32>}
  {==}

# the create run from args is tar c's run into F
def CRUN(+z: Bool, +cv: Bool, +k: Nat, +f: String, +W: List<&2, Tar.Wf>, +th: U32, +hd: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, Wo.names(W)), th) == Tar.create_run_v(W, Wo.names(W), z, cv, f, Wo.lvl(k), th) : Tar.Wt}:
  +ns = Wo.names(W)
  Equal.trans(Tar.Wt, Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th), Tar.create_run_v(W, ns, z, cv, Tar.path_out(f), Wo.lvl(k), th), Tar.create_run_v(W, ns, z, cv, f, Wo.lvl(k), th),
    Equal.cong(Tar.Go, Tar.Wt, g => Tar.wc_run(Tar.depth(), Tar.wc_turn(g, [], W, th), W, th), Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.c_args(z, cv, k, f, ns))}), Tar.create_start(ns, z, cv, Tar.path_out(f), Wo.lvl(k)), C.CS(z, cv, k, f, ns)),
    Equal.cong(String, Tar.Wt, o => Tar.create_run_v(W, ns, z, cv, o, Wo.lvl(k), th), Tar.path_out(f), f, PO(f, hd)))

# the world after it: the archive as F, in front
def CW(+z: Bool, +cv: Bool, +k: Nat, +f: String, +W: List<&2, Tar.Wf>, +th: U32, +hd: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.cli_create(W, Wo.c_args(z, cv, k, f, Wo.names(W)), th) == Con{Tar.Wf{f, Tar.run_create_v(W, Wo.names(W), z, cv, f, Wo.lvl(k), th)}, W} : List<&2, Tar.Wf>}:
  +ns = Wo.names(W)
  +O = Tar.wc_out(Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th))
  +eF = Equal.trans(String, Tar.cli_file(Wo.c_args(z, cv, k, f, ns)), Tar.path_out(f), f, C.CFN(z, cv, k, f, ns), PO(f, hd))
  +eO = Equal.cong(Tar.Wt, List<&2, U32>, t => Tar.wc_out(t), Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th), Tar.create_run_v(W, ns, z, cv, f, Wo.lvl(k), th), CRUN(z, cv, k, f, W, th, hd))
  Equal.trans(List<&2, Tar.Wf>, Con{Tar.Wf{Tar.cli_file(Wo.c_args(z, cv, k, f, ns)), O}, W}, Con{Tar.Wf{f, O}, W}, Con{Tar.Wf{f, Tar.run_create_v(W, ns, z, cv, f, Wo.lvl(k), th)}, W},
    Equal.cong(String, List<&2, Tar.Wf>, s => Con{Tar.Wf{s, O}, W}, Tar.cli_file(Wo.c_args(z, cv, k, f, ns)), f, eF),
    Equal.cong(List<&2, U32>, List<&2, Tar.Wf>, b => Con{Tar.Wf{f, b}, W}, O, Tar.run_create_v(W, ns, z, cv, f, Wo.lvl(k), th), eO))

# the extract run from args on a world with A as F is tar x of A
def XW(+z: Bool, +xv: Bool, +f: String, +A: List<&2, U32>, +W: List<&2, Tar.Wf>, +hd: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.cli_extract(Con{Tar.Wf{f, A}, W}, Wo.x_args(z, xv, f)) == Tar.run_extract_v(A, z, xv) : List<&2, Tar.Wf>}:
  +W2 : List<&2, Tar.Wf> = Con{Tar.Wf{f, A}, W}
  Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(Tar.xi_first(Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, xv, f))}), W2)), Tar.xt_out(Tar.xi_first(Tar.Go{Tar.QRead{f}, Tar.SXRead{z, True{}, xv}}, W2)), Tar.run_extract_v(A, z, xv),
    Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(Tar.xi_first(Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, xv, f))}), W2)), Tar.xt_out(Tar.xi_first(Tar.Go{Tar.QRead{Tar.path_in(f)}, Tar.SXRead{z, True{}, xv}}, W2)), Tar.xt_out(Tar.xi_first(Tar.Go{Tar.QRead{f}, Tar.SXRead{z, True{}, xv}}, W2)),
      Equal.cong(Tar.Go, List<&2, Tar.Wf>, g => Tar.xt_out(Tar.xi_first(g, W2)), Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, xv, f))}), Tar.Go{Tar.QRead{Tar.path_in(f)}, Tar.SXRead{z, True{}, xv}}, C.XS(z, xv, f)),
      Equal.cong(String, List<&2, Tar.Wf>, p => Tar.xt_out(Tar.xi_first(Tar.Go{Tar.QRead{p}, Tar.SXRead{z, True{}, xv}}, W2)), Tar.path_in(f), f, PI(f, hd))),
    Equal.cong(List<&2, U32>, List<&2, Tar.Wf>, +b => Tar.xt_out(Tar.xt_run(Tar.depth(), Tar.xt_turn(Tar.step(Tar.SXRead{z, True{}, xv}, Tar.AData{(Tar.wb_go(b, Array.new(U32, Words.depth_for(((Tar.llen(b, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(b, 0))}), []))), Tar.look(W2, f), A, LK(f, A, W)))

# Laws.tar_cli
def CLI(+z: Bool, +cv: Bool, +k: Nat, +xv: Bool, +W: List<&2, Tar.Wf>, +th: U32, +f: String,
    +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hd: {String.eq(f, "-") == False{} : Bool}, +hs: {String.eq(f, "/dev/stdout") == False{} : Bool},
    +al: {Tar.cli_create_died(W, Wo.c_args(z, cv, k, f, Wo.names(W)), th) == False{} : Bool})
    -> {Tar.cli_extract(Tar.cli_create(W, Wo.c_args(z, cv, k, f, Wo.names(W)), th), Wo.x_args(z, xv, f)) == W : List<&2, Tar.Wf>}:
  +ns = Wo.names(W)
  +L = Wo.lvl(k)
  +A = Tar.run_create_v(W, ns, z, cv, f, L, th)
  +nd = Equal.trans(Bool, Tar.create_died_v(W, ns, z, cv, f, L, th), Tar.wc_died(Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th)), False{},
    Equal.sym(Bool, Tar.wc_died(Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th)), Tar.create_died_v(W, ns, z, cv, f, L, th), Equal.cong(Tar.Wt, Bool, t => Tar.wc_died(t), Tar.cli_create_run(W, Wo.c_args(z, cv, k, f, ns), th), Tar.create_run_v(W, ns, z, cv, f, L, th), CRUN(z, cv, k, f, W, th, hd))), al)
  Equal.trans(List<&2, Tar.Wf>, Tar.cli_extract(Tar.cli_create(W, Wo.c_args(z, cv, k, f, ns), th), Wo.x_args(z, xv, f)), Tar.cli_extract(Con{Tar.Wf{f, A}, W}, Wo.x_args(z, xv, f)), W,
    Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, w => Tar.cli_extract(w, Wo.x_args(z, xv, f)), Tar.cli_create(W, Wo.c_args(z, cv, k, f, ns), th), Con{Tar.Wf{f, A}, W}, CW(z, cv, k, f, W, th, hd)),
    Equal.trans(List<&2, Tar.Wf>, Tar.cli_extract(Con{Tar.Wf{f, A}, W}, Wo.x_args(z, xv, f)), Tar.run_extract_v(A, z, xv), W, XW(z, xv, f, A, W, hd), Law.SOUND(xv, cv, f, hs, z, W, L, th, mo, nd)))
