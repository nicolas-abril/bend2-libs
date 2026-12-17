#!/usr/bin/env python3
# Appends gd8.bend's absurd cases (the reader done away from a boundary):
# run after gen_gd8.py. python3 gen_gd8b.py gd8.bend (from gzip-frame/proof)
import sys
s8=open("gen_gd8.py").read()
exec(s8[:s8.index("\nout=f'''")])
FT="{False{} == True{} : Bool}"
ab=f'''
# a member's data with no bytes left: its trailer is missing
def MDN(+KM: R4.Km, -R: {L}, -o: {L}, -tl: {L}, -Q: Nat, +hR: {{R == [] : {L}}}, md: R4.MD<KM, R, o, tl, Q>) -> {FT}:
  match md:
    case R4.MD{{+n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl}}:
      Equal.cong({L}, Bool, l => isnl(l), BL.app({T8o}, tl), [], Equal.trans({L}, BL.app({T8o}, tl), List.drop(&2, U32, R, n0), [], Equal.sym({L}, List.drop(&2, U32, R, n0), BL.app({T8o}, tl), htl),
        Equal.trans({L}, List.drop(&2, U32, R, n0), List.drop(&2, U32, [], n0), [], Equal.cong({L}, {L}, l => List.drop(&2, U32, l, n0), R, [], hR), DN(n0))))

# a decoder stop is not done
def KDN(+k: Ws.Sk, +hks: {{R4.ks(k) == Rr.RDone{{}} : Rr.Rs}}) -> {FT}:
  match k:
    case Ws.KL{{}}:
      Equal.cong(Rr.Rs, Bool, x => isdn(x), Rr.RGo{{}}, Rr.RDone{{}}, hks)
    case Ws.KF{{}}:
      Equal.cong(Rr.Rs, Bool, x => isdn(x), Rr.RFull{{}}, Rr.RDone{{}}, hks)
    case Ws.KI{{}}:
      Equal.cong(Rr.Rs, Bool, x => isdn(x), Rr.RIn{{}}, Rr.RDone{{}}, hks)

# Exported: go is not done at a member's trailer
def DRT0({GLsn}, {DQs}, {CM}, +h: R4.RT(R4.KOk{{}}, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m), {HS})
    -> {GQr("Rr.ATrl{}")}:
'''
ab+=destr("h", pl(RTv)+["+"+x for x in RTn], "  ", lambda i: f"{i}Arr.C1.Bool.clash.ft({GQr('Rr.ATrl{}')}, Equal.cong({L}, Bool, l => isnl(l), BL.app({T8k("R4.KOk{}")}, tl), [], DY(z, I, P, BL.app({T8k("R4.KOk{}")}, tl), hY, eof, DEOF(z, I, N, n, eof, hE, d, e, lim, p, P, hp, os, pos, zz, hzz, hs))))\n")
ab+=f'''
# Exported: go is not done in a scanned header
def DRS0({GLsn}, {DQs}, +fl: U32, -hq: Rr.Hp, {CM}, +h: R4.RS(R4.KOk{{}}, zz, from, fl, hq, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m), {HS})
    -> {GQr("Rr.AScan{fl, hq}")}:
'''
GS=GQr('Rr.AScan{fl, hq}')
ab+=dRS(lambda i: f"{i}match tf:\n{i}  case R4.TGood{{+hok, +md, +gz}}:\n{i}    Arr.C1.Bool.clash.ft({GS}, MDN(R4.KOk{{}}, R, o, tl, Q, APN(X, R, DY(z, I, P, BL.app(X, R), hY, eof, DEOF(z, I, N, n, eof, hE, d, e, lim, p, P, hp, os, pos, zz, hzz, hs))), md))\n"
  f"{i}  case R4.TBad{{+hk, +hbd}}:\n{i}    Arr.C1.Bool.clash.ft({GS}, hk)\n")
ab+=f'''
# Exported: go is not done in a member's data
def DRM0(+seen: U32, {GLsn}, {DQs}, {CM}, +h: R4.RM(R4.KOk{{}}, zz, crc, cnt, from, eof, Rr.RDone{{}}, seen, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {GQr("Rr.AMem{seen}")}:
'''
ab+=destr("h", ["+"+a for a,t in RMv]+["+k","+hzz","+hks"]+["+"+a for a,t in RMf("eof")]+["+hm"], "  ", lambda i: f"{i}Arr.C1.Bool.clash.ft({GQr('Rr.AMem{seen}')}, KDN(k, hks))\n")
open(sys.argv[1],"a").write(ab)
