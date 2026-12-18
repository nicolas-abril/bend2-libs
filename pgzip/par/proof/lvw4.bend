# The constant facts of run.bend's regions (PAR-PLAN.md 10, step 3, part
# 4; written by gen_lvw4.py from lvw4.in): a region's bytes cs_of(t16, bt)
# are 16 to 96 units of 4 KiB (so cs >= 64 KiB, hP1), and with run.bend's
# look (130048) every view fits 2^17 words; the facts lvw2's VCB takes.
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../run.bend as Rn
import ./lev.bend as Lev
import ../../../deflate/proof/cr5.bend as Cr5

# Exported: what the machine's words say of cs
type CR<-cs: U32> is Data:
  CR{f0: {U32.is_lt(0, cs) == True{} : Bool}, f1: {U32.is_lt(524288, cs) == False{} : Bool}, f2: {U32.is_lt(524288, (cs + 130048 : U32)) == False{} : Bool},
     f3: {U32.is_lt(((cs + 130048 : U32) + 15 : U32), 524288) == True{} : Bool}, f4: {U32.is_lt((cs + (cs + 130048 : U32) : U32), 1048576) == True{} : Bool},
     f5: {U32.is_lt(cs, 1048576) == True{} : Bool}, f6: {U32.is_lt(cs, 65536) == False{} : Bool}}

# every unit count from 16 to 96, one at a time
def CSU(u: Nat, +h1: {Nat.is_lt(u, 16n) == False{} : Bool}, +h2: {Nat.is_lt(96n, u) == False{} : Bool}) -> CR<(U32.from_nat(u) << 12n : U32)>:
  match u:
    case 0n:
      Arr.C1.Bool.clash.tf(CR<(U32.from_nat(0n) << 12n : U32)>, h1)
    case 1n+u1:
      match u1:
        case 0n:
          Arr.C1.Bool.clash.tf(CR<(U32.from_nat(1n) << 12n : U32)>, h1)
        case 1n+u2:
          match u2:
            case 0n:
              Arr.C1.Bool.clash.tf(CR<(U32.from_nat(2n) << 12n : U32)>, h1)
            case 1n+u3:
              match u3:
                case 0n:
                  Arr.C1.Bool.clash.tf(CR<(U32.from_nat(3n) << 12n : U32)>, h1)
                case 1n+u4:
                  match u4:
                    case 0n:
                      Arr.C1.Bool.clash.tf(CR<(U32.from_nat(4n) << 12n : U32)>, h1)
                    case 1n+u5:
                      match u5:
                        case 0n:
                          Arr.C1.Bool.clash.tf(CR<(U32.from_nat(5n) << 12n : U32)>, h1)
                        case 1n+u6:
                          match u6:
                            case 0n:
                              Arr.C1.Bool.clash.tf(CR<(U32.from_nat(6n) << 12n : U32)>, h1)
                            case 1n+u7:
                              match u7:
                                case 0n:
                                  Arr.C1.Bool.clash.tf(CR<(U32.from_nat(7n) << 12n : U32)>, h1)
                                case 1n+u8:
                                  match u8:
                                    case 0n:
                                      Arr.C1.Bool.clash.tf(CR<(U32.from_nat(8n) << 12n : U32)>, h1)
                                    case 1n+u9:
                                      match u9:
                                        case 0n:
                                          Arr.C1.Bool.clash.tf(CR<(U32.from_nat(9n) << 12n : U32)>, h1)
                                        case 1n+u10:
                                          match u10:
                                            case 0n:
                                              Arr.C1.Bool.clash.tf(CR<(U32.from_nat(10n) << 12n : U32)>, h1)
                                            case 1n+u11:
                                              match u11:
                                                case 0n:
                                                  Arr.C1.Bool.clash.tf(CR<(U32.from_nat(11n) << 12n : U32)>, h1)
                                                case 1n+u12:
                                                  match u12:
                                                    case 0n:
                                                      Arr.C1.Bool.clash.tf(CR<(U32.from_nat(12n) << 12n : U32)>, h1)
                                                    case 1n+u13:
                                                      match u13:
                                                        case 0n:
                                                          Arr.C1.Bool.clash.tf(CR<(U32.from_nat(13n) << 12n : U32)>, h1)
                                                        case 1n+u14:
                                                          match u14:
                                                            case 0n:
                                                              Arr.C1.Bool.clash.tf(CR<(U32.from_nat(14n) << 12n : U32)>, h1)
                                                            case 1n+u15:
                                                              match u15:
                                                                case 0n:
                                                                  Arr.C1.Bool.clash.tf(CR<(U32.from_nat(15n) << 12n : U32)>, h1)
                                                                case 1n+u16:
                                                                  match u16:
                                                                    case 0n:
                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                    case 1n+u17:
                                                                      match u17:
                                                                        case 0n:
                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                        case 1n+u18:
                                                                          match u18:
                                                                            case 0n:
                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                            case 1n+u19:
                                                                              match u19:
                                                                                case 0n:
                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                case 1n+u20:
                                                                                  match u20:
                                                                                    case 0n:
                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                    case 1n+u21:
                                                                                      match u21:
                                                                                        case 0n:
                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                        case 1n+u22:
                                                                                          match u22:
                                                                                            case 0n:
                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                            case 1n+u23:
                                                                                              match u23:
                                                                                                case 0n:
                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                case 1n+u24:
                                                                                                  match u24:
                                                                                                    case 0n:
                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                    case 1n+u25:
                                                                                                      match u25:
                                                                                                        case 0n:
                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                        case 1n+u26:
                                                                                                          match u26:
                                                                                                            case 0n:
                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                            case 1n+u27:
                                                                                                              match u27:
                                                                                                                case 0n:
                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                case 1n+u28:
                                                                                                                  match u28:
                                                                                                                    case 0n:
                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                    case 1n+u29:
                                                                                                                      match u29:
                                                                                                                        case 0n:
                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                        case 1n+u30:
                                                                                                                          match u30:
                                                                                                                            case 0n:
                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                            case 1n+u31:
                                                                                                                              match u31:
                                                                                                                                case 0n:
                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                case 1n+u32:
                                                                                                                                  match u32:
                                                                                                                                    case 0n:
                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                    case 1n+u33:
                                                                                                                                      match u33:
                                                                                                                                        case 0n:
                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                        case 1n+u34:
                                                                                                                                          match u34:
                                                                                                                                            case 0n:
                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                            case 1n+u35:
                                                                                                                                              match u35:
                                                                                                                                                case 0n:
                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                case 1n+u36:
                                                                                                                                                  match u36:
                                                                                                                                                    case 0n:
                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                    case 1n+u37:
                                                                                                                                                      match u37:
                                                                                                                                                        case 0n:
                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                        case 1n+u38:
                                                                                                                                                          match u38:
                                                                                                                                                            case 0n:
                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                            case 1n+u39:
                                                                                                                                                              match u39:
                                                                                                                                                                case 0n:
                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                case 1n+u40:
                                                                                                                                                                  match u40:
                                                                                                                                                                    case 0n:
                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                    case 1n+u41:
                                                                                                                                                                      match u41:
                                                                                                                                                                        case 0n:
                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                        case 1n+u42:
                                                                                                                                                                          match u42:
                                                                                                                                                                            case 0n:
                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                            case 1n+u43:
                                                                                                                                                                              match u43:
                                                                                                                                                                                case 0n:
                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                case 1n+u44:
                                                                                                                                                                                  match u44:
                                                                                                                                                                                    case 0n:
                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                    case 1n+u45:
                                                                                                                                                                                      match u45:
                                                                                                                                                                                        case 0n:
                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                        case 1n+u46:
                                                                                                                                                                                          match u46:
                                                                                                                                                                                            case 0n:
                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                            case 1n+u47:
                                                                                                                                                                                              match u47:
                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                case 1n+u48:
                                                                                                                                                                                                  match u48:
                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                    case 1n+u49:
                                                                                                                                                                                                      match u49:
                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                        case 1n+u50:
                                                                                                                                                                                                          match u50:
                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                            case 1n+u51:
                                                                                                                                                                                                              match u51:
                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                case 1n+u52:
                                                                                                                                                                                                                  match u52:
                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                    case 1n+u53:
                                                                                                                                                                                                                      match u53:
                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                        case 1n+u54:
                                                                                                                                                                                                                          match u54:
                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                            case 1n+u55:
                                                                                                                                                                                                                              match u55:
                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                case 1n+u56:
                                                                                                                                                                                                                                  match u56:
                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                    case 1n+u57:
                                                                                                                                                                                                                                      match u57:
                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                        case 1n+u58:
                                                                                                                                                                                                                                          match u58:
                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                            case 1n+u59:
                                                                                                                                                                                                                                              match u59:
                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                case 1n+u60:
                                                                                                                                                                                                                                                  match u60:
                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                    case 1n+u61:
                                                                                                                                                                                                                                                      match u61:
                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                        case 1n+u62:
                                                                                                                                                                                                                                                          match u62:
                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                            case 1n+u63:
                                                                                                                                                                                                                                                              match u63:
                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                case 1n+u64:
                                                                                                                                                                                                                                                                  match u64:
                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                    case 1n+u65:
                                                                                                                                                                                                                                                                      match u65:
                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                        case 1n+u66:
                                                                                                                                                                                                                                                                          match u66:
                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                            case 1n+u67:
                                                                                                                                                                                                                                                                              match u67:
                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                case 1n+u68:
                                                                                                                                                                                                                                                                                  match u68:
                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                    case 1n+u69:
                                                                                                                                                                                                                                                                                      match u69:
                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                        case 1n+u70:
                                                                                                                                                                                                                                                                                          match u70:
                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                            case 1n+u71:
                                                                                                                                                                                                                                                                                              match u71:
                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                case 1n+u72:
                                                                                                                                                                                                                                                                                                  match u72:
                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                    case 1n+u73:
                                                                                                                                                                                                                                                                                                      match u73:
                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                        case 1n+u74:
                                                                                                                                                                                                                                                                                                          match u74:
                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                            case 1n+u75:
                                                                                                                                                                                                                                                                                                              match u75:
                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                case 1n+u76:
                                                                                                                                                                                                                                                                                                                  match u76:
                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                    case 1n+u77:
                                                                                                                                                                                                                                                                                                                      match u77:
                                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                        case 1n+u78:
                                                                                                                                                                                                                                                                                                                          match u78:
                                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                            case 1n+u79:
                                                                                                                                                                                                                                                                                                                              match u79:
                                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                case 1n+u80:
                                                                                                                                                                                                                                                                                                                                  match u80:
                                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                    case 1n+u81:
                                                                                                                                                                                                                                                                                                                                      match u81:
                                                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                        case 1n+u82:
                                                                                                                                                                                                                                                                                                                                          match u82:
                                                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                            case 1n+u83:
                                                                                                                                                                                                                                                                                                                                              match u83:
                                                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                case 1n+u84:
                                                                                                                                                                                                                                                                                                                                                  match u84:
                                                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                    case 1n+u85:
                                                                                                                                                                                                                                                                                                                                                      match u85:
                                                                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                        case 1n+u86:
                                                                                                                                                                                                                                                                                                                                                          match u86:
                                                                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                            case 1n+u87:
                                                                                                                                                                                                                                                                                                                                                              match u87:
                                                                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                case 1n+u88:
                                                                                                                                                                                                                                                                                                                                                                  match u88:
                                                                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                    case 1n+u89:
                                                                                                                                                                                                                                                                                                                                                                      match u89:
                                                                                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                        case 1n+u90:
                                                                                                                                                                                                                                                                                                                                                                          match u90:
                                                                                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                            case 1n+u91:
                                                                                                                                                                                                                                                                                                                                                                              match u91:
                                                                                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                case 1n+u92:
                                                                                                                                                                                                                                                                                                                                                                                  match u92:
                                                                                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                    case 1n+u93:
                                                                                                                                                                                                                                                                                                                                                                                      match u93:
                                                                                                                                                                                                                                                                                                                                                                                        case 0n:
                                                                                                                                                                                                                                                                                                                                                                                          CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                        case 1n+u94:
                                                                                                                                                                                                                                                                                                                                                                                          match u94:
                                                                                                                                                                                                                                                                                                                                                                                            case 0n:
                                                                                                                                                                                                                                                                                                                                                                                              CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                            case 1n+u95:
                                                                                                                                                                                                                                                                                                                                                                                              match u95:
                                                                                                                                                                                                                                                                                                                                                                                                case 0n:
                                                                                                                                                                                                                                                                                                                                                                                                  CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                                case 1n+u96:
                                                                                                                                                                                                                                                                                                                                                                                                  match u96:
                                                                                                                                                                                                                                                                                                                                                                                                    case 0n:
                                                                                                                                                                                                                                                                                                                                                                                                      CR{{==}, {==}, {==}, {==}, {==}, {==}, {==}}
                                                                                                                                                                                                                                                                                                                                                                                                    case 1n+q:
                                                                                                                                                                                                                                                                                                                                                                                                      Arr.C1.Bool.clash.tf(CR<(U32.from_nat(97n+q) << 12n : U32)>, h2)

def CL.lo(c: Bool, +x: Nat, +hc: {Nat.is_lt(x, 16n) == c : Bool}) -> {Nat.is_lt(Pl.clamp.lo(x, 16n, c), 16n) == False{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      hc

def CL.hi(c: Bool, +y: Nat, +hc: {Nat.is_lt(96n, y) == c : Bool}, +hy: {Nat.is_lt(y, 16n) == False{} : Bool}) -> CR<(U32.from_nat(Pl.clamp.hi(y, 96n, c)) << 12n : U32)>:
  match c:
    case True{}:
      CSU(96n, {==}, {==})
    case False{}:
      CSU(y, hy, hc)

# Exported: a batch's region size
def CSB(+t16: Nat, bt: Pl.Batch) -> CR<Rn.cs_of(t16, bt)>:
  match bt:
    case Pl.Batch{+b, +spec, +beg, +units, +r16}:
      +x = Nat.div(Nat.div(t16, r16), 4096n)
      +y = Pl.clamp.lo(x, 16n, Nat.is_lt(x, 16n))
      CL.hi(Nat.is_lt(96n, y), y, {==}, CL.lo(Nat.is_lt(x, 16n), x, {==}))

# Bits
# ----
# Powers of two stay over a variable exponent (e32 with h32e) or in the
# syntactic form a lemma gives, so the checker never builds one.
# 2^e as P2 and as up
def TOUP(+X: Nat, +e: Nat, +h: {Nat.is_lt(X, Arr.AR.P2(e)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(e, 1n)) == True{} : Bool}:
  h

def TOP2(+X: Nat, +e: Nat, +h: {Nat.is_lt(X, Arr.C4.Nat.up(e, 1n)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.AR.P2(e)) == True{} : Bool}:
  h

# a <= b gives 8 a <= 8 b
def E8LE(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(b)) == True{} : Bool}:
  match a b:
    case 0n b0:
      {==}
    case 1n+(+p) 0n:
      Nt.lt0.no({Nat.is_lt(Rd.e8(1n+p), 1n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      E8LE(p, q, h)

def E8D(y: Nat) -> {Rd.e8(Nat.double(y)) == Nat.double(Rd.e8(y)) : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, v => Nat.add(16n, v), Rd.e8(Nat.double(p)), Nat.double(Rd.e8(p)), E8D(p))

# 8 2^k = 2^(k + 3)
def E8P(k: Nat) -> {Rd.e8(Arr.AR.P2(k)) == Arr.AR.P2(Nat.add(k, 3n)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Rd.e8(Nat.double(Arr.AR.P2(q))), Nat.double(Rd.e8(Arr.AR.P2(q))), Nat.double(Arr.AR.P2(Nat.add(q, 3n))), E8D(Arr.AR.P2(q)),
        Equal.cong(Nat, Nat, v => Nat.double(v), Rd.e8(Arr.AR.P2(q)), Arr.AR.P2(Nat.add(q, 3n)), E8P(q)))

# x < 2^k gives 8 x + 64 < 2^(k + 4) (k + 3 > 6)
def E8T.g(+X: Nat, +k: Nat, +hk: {Nat.is_lt(6n, Nat.add(k, 3n)) == True{} : Bool}, +h: {Nat.is_lt(X, Arr.AR.P2(k)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Rd.e8(X), 64n), Arr.AR.P2(1n+Nat.add(k, 3n))) == True{} : Bool}:
  +K3 = Arr.AR.P2(Nat.add(k, 3n))
  +h1 = Nt.le.rwr(K3, Rd.e8(Arr.AR.P2(k)), Rd.e8(1n+X), Equal.sym(Nat, Rd.e8(Arr.AR.P2(k)), K3, E8P(k)), E8LE(1n+X, Arr.AR.P2(k), h))
  +h2 = Nt.lt.k(8n, Rd.e8(X), 1n+K3, h1)
  Nt.addlt(Rd.e8(X), 64n, K3, h2, Nt.lt.rw(64n, Arr.AR.P2(6n), K3, {==}, Arr.AR.p2.lt(6n, Nat.add(k, 3n), hk)))

# x < 2^20 gives 8 x + 64 < 2^32
def E8T(+X: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(X, Arr.AR.P2(20n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Rd.e8(X), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  +hk = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(20n, 3n), e32), Nat.is_lt(1n+Nat.add(20n, 3n), 32n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(1n+Nat.add(20n, 3n), v), e32, 32n, h32e), {==})
  +h4 = Nt.lt.le(Arr.AR.P2(1n+Nat.add(20n, 3n)), Nat.add(Rd.e8(X), 64n), Arr.AR.P2(e32), E8T.g(X, 20n, {==}, h), Nt.lt.le1(Arr.AR.P2(1n+Nat.add(20n, 3n)), Arr.AR.P2(e32), Arr.AR.p2.lt(1n+Nat.add(20n, 3n), e32, hk)))
  TOUP(Nat.add(Rd.e8(X), 64n), e32, h4)

# 8 |z| < 2^K, K = k + 3, gives |z| < 2^k
def Z29.g(c: Bool, +Z: Nat, +k: Nat, +K: Nat, +eK: {Nat.add(k, 3n) == K : Nat}, +hc: {Nat.is_lt(Z, Arr.AR.P2(k)) == c : Bool}, +hz0: {Nat.is_lt(Rd.e8(Z), Arr.AR.P2(K)) == True{} : Bool}) -> {Nat.is_lt(Z, Arr.AR.P2(k)) == True{} : Bool}:
  match c:
    case True{}:
      hc
    case False{}:
      +hz = Equal.trans(Bool, Nat.is_lt(Rd.e8(Z), Arr.AR.P2(Nat.add(k, 3n))), Nat.is_lt(Rd.e8(Z), Arr.AR.P2(K)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Rd.e8(Z), Arr.AR.P2(v)), Nat.add(k, 3n), K, eK), hz0)
      +K3 = Arr.AR.P2(Nat.add(k, 3n))
      +h1 = Nt.le.rw(K3, Rd.e8(Arr.AR.P2(k)), Rd.e8(Z), Equal.sym(Nat, Rd.e8(Arr.AR.P2(k)), K3, E8P(k)), E8LE(Arr.AR.P2(k), Z, Nt.nlt.le(Arr.AR.P2(k), Z, hc)))
      +h2 = Nt.le.lt(K3, Rd.e8(Z), K3, h1, hz)
      Arr.C1.Bool.clash.ft({Nat.is_lt(Z, Arr.AR.P2(k)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(K3, K3), True{}, Equal.sym(Bool, Nat.is_lt(K3, K3), False{}, Nt.le.flip(K3, K3, Nt.le.refl(K3))), h2))

# 8 |z| < 2^32 gives |z| < 2^29
def Z29(+Z: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hz: {Nat.is_lt(Rd.e8(Z), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(Z, Arr.AR.P2(29n)) == True{} : Bool}:
  +eK = Equal.sym(Nat, e32, Nat.add(29n, 3n), Equal.trans(Nat, e32, 32n, Nat.add(29n, 3n), h32e, {==}))
  Z29.g(Nat.is_lt(Z, Arr.AR.P2(29n)), Z, 29n, e32, eK, {==}, TOP2(Rd.e8(Z), e32, hz))

# 2 2^k = 2^(k + 1) (stated over k: closed powers would expand)
def DBL(+X: Nat, +k: Nat, +h: {Nat.is_lt(X, Nat.double(Arr.AR.P2(k))) == True{} : Bool}) -> {Nat.is_lt(X, Arr.AR.P2(1n+k)) == True{} : Bool}:
  h

# 2^(k + 2) = Bd(k) (over k: closed, both sides expand in unary)
def BD(+k: Nat) -> {Arr.AR.P2(2n+k) == Lk.Bd(k) : Nat}:
  {==}

# The facts
# ---------
def to20(+w: U32, +h: {U32.is_lt(w, 1048576) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(w), Arr.AR.P2(20n)) == True{} : Bool}:
  Lev.LTU(w, 1048576, U32.to_nat(w), Arr.AR.P2(20n), {==}, Lev.P2U(20n, {==}, 1048576, {==}), h)

# Exported: cs > 0, and cs >= 64 KiB
def HC0(+cs: U32, +r: CR<cs>) -> {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool}:
  match r:
    case CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      Nt.u.lt(0, cs, f0)

def HC64K(+cs: U32, +r: CR<cs>) -> {Nat.is_lt(U32.to_nat(cs), Arr.AR.P2(16n)) == False{} : Bool}:
  match r:
    case CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      (%Lev.P2U(16n, {==}, 65536, {==}) : {Nat.is_lt(U32.to_nat(cs), _) == False{} : Bool}; Nt.u.nlt(cs, 65536, f6))

# Exported: a view (at most cs + look bytes) and 15 bytes fit 2^17 words
def HC1(+cs: U32, +r: CR<cs>) -> {Nat.is_lt(Nat.add(U32.to_nat((cs + 130048 : U32)), 15n), Lk.Bd(17n)) == True{} : Bool}:
  match r:
    case CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      +L = U32.to_nat((cs + 130048 : U32))
      Lev.LTU(((cs + 130048 : U32) + 15 : U32), 524288, Nat.add(L, 15n), Lk.Bd(17n), Lev.SUM((cs + 130048 : U32), 15, L, 15n, {==}, {==}, f2, {==}), Equal.trans(Nat, U32.to_nat(524288), Arr.AR.P2(2n+17n), Lk.Bd(17n), Lev.P2U(19n, {==}, 524288, {==}), BD(17n)), f3)

# Exported: 8 (cs + cs + look) + 64 < 2^32
def HC3(+cs: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +r: CR<cs>) -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + 130048 : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match r:
    case CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      +X = Nat.add(U32.to_nat(cs), U32.to_nat((cs + 130048 : U32)))
      +e = Lev.SUM(cs, (cs + 130048 : U32), U32.to_nat(cs), U32.to_nat((cs + 130048 : U32)), {==}, {==}, f1, f2)
      E8T(X, e32, h32e, Nt.lt.rw(X, U32.to_nat((cs + (cs + 130048 : U32) : U32)), Arr.AR.P2(20n), Equal.sym(Nat, U32.to_nat((cs + (cs + 130048 : U32) : U32)), X, e), to20((cs + (cs + 130048 : U32) : U32), f4)))

# Exported: |z| + cs < 2^32, from 8 |z| < 2^32
def HZC(+z: List<&2, U32>, +cs: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +r: CR<cs>) -> {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match r:
    case CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      +Z = Pk.lenn(z)
      +hZ = Z29(Z, e32, h32e, hz)
      +hc = Nt.le.lt(U32.to_nat(cs), Arr.AR.P2(20n), Arr.AR.P2(29n), Nt.lt.le1(U32.to_nat(cs), Arr.AR.P2(20n), to20(cs, f5)), Arr.AR.p2.lt(20n, 29n, {==}))
      +h1 = Nt.addlt(Z, U32.to_nat(cs), Arr.AR.P2(29n), Nt.lt.le1(Z, Arr.AR.P2(29n), hZ), hc)
      +hk = Equal.trans(Bool, Nat.is_lt(1n+29n, e32), Nat.is_lt(1n+29n, 32n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(1n+29n, v), e32, 32n, h32e), {==})
      +h2 = Nt.lt.le(Arr.AR.P2(1n+29n), Nat.add(Z, U32.to_nat(cs)), Arr.AR.P2(e32), DBL(Nat.add(Z, U32.to_nat(cs)), 29n, h1), Nt.lt.le1(Arr.AR.P2(1n+29n), Arr.AR.P2(e32), Arr.AR.p2.lt(1n+29n, e32, hk)))
      TOUP(Nat.add(Z, U32.to_nat(cs)), e32, h2)

# Exported: |z| < 2^32
def Z32(+z: List<&2, U32>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +Z = Pk.lenn(z)
  +hZ = Z29(Z, e32, h32e, hz)
  TOUP(Z, 32n, Nt.le.lt(Z, Arr.AR.P2(29n), Arr.AR.P2(32n), Nt.lt.le1(Z, Arr.AR.P2(29n), hZ), Arr.AR.p2.lt(29n, 32n, {==})))
