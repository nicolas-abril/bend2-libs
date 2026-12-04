# tar create's spine, part 0: probes of the step machine's unfolding.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/roundtrip.bend as R
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar

# a create's settings, verbose off, written to "out"
def cfg(+gz: Bool, +level: U32, +dep: U32, +pay: U32) -> Tar.Cfg:
  Tar.Cfg{gz, False{}, "out", level, dep, Tar.batch_cap(dep), pay}

# one name of the manifest: its size request, answered
def MAN1(+h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, p: Nat)
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_next(Con{h, t}, acc, cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, Tar.llen(Tar.look(W, h), 0)}, acc}, cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  {==}
