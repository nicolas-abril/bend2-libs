# The end of gen_floop.py in CYC mode (python3 gen_floop.py c > floopc.bend):
# floopc.bend, the fast loop's steps with its word reads on fviewc's cyclic
# list cy(d, rs, E) (the masked reads past the array) and E below any
# Bd(dE). gen_floop*.py ran with CYC set: the reader views (LA's rview,
# LB's WF, RES, the exits) are on the cyclic list, the refill / entry /
# exit by fviewc's RFc / INc / OUTc and amod's GET, and each slow step
# (LT.D, EF.D, CT.D, CT.G) takes its view to the input list by fnear (a
# near view: the bits up to B0 <= Bd(d) are the input's) and back. Here the
# defs whose text came out as floop.bend's (and use none of the changed
# ones) are dropped and called from floop.bend (Fl.), the rest kept.
import cycgen
_cyc = cycgen.views("".join(o), LCY)
# the floor parameter, as floop.bend has it
_cyc = mbparam.generic(mbparam.prog(_cyc, "floop.bend"), "floop.bend")
# keep what differs from floop.bend, and what uses it
_body, _ = cycgen.reuse(_cyc, open("floop.bend").read(), "Fl", {"LA": "LS", "LB": "LS"})
_hdr = '''# The fast loop's steps (floop.bend's) with its word reads on fviewc's
# cyclic list: past the array the loop reads the array's words again
# (Array.get masks its index, amod's GET), so a state's view is on cy(d, rs,
# E) for an E below any Bd(dE), not only below the array's end. The steps
# take the same tokens as floop's; a slow step (the checked decoder's
# code_stepc / dist_symc on a plain reader, which reads zeros past the
# input) runs on the input list's view, moved there and back by fnear: the
# view after each token is near, its bits up to byte B0 <= Bd(d) the
# input's (Fn.NR). Generated with floop.bend (python3 gen_floop.py c >
# floopc.bend); what is the same as there is floop.bend's (Fl.).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hcnt.bend as K
import ./htab.bend as T
import ./hrich.bend as Hr
import ./tables.bend as Tb
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outcopy.bend as Oc
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./fnear.bend as Fn
import ./fout.bend as Fo
import ./fsym.bend as Fs
import ./wfl.bend as Mf
import ./floop.bend as Fl
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/amod.bend as Am
import ../fast.bend as F
import ../deflate.bend as D

'''
print((_hdr + _body).rstrip("\n"))
