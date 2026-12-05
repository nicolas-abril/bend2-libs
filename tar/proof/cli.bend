# tar's command line (D): the args parsed (PC, PX), and boot's first
# answer starting the run they ask for (CS, XS).
import Base
import ../core.bend as Tar
import ../world.bend as Wo

def AL(xs: List<&2, String>) -> {Tar.args_list(Wo.str_list(xs)) == xs : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, String>, List<&2, String>, l => Con{h, l}, Tar.args_list(Wo.str_list(t)), t, AL(t))

def CF(z: Bool, v: Bool, k: Nat) -> String:
  String.append("-c", String.append(Wo.zs(z), String.append(Wo.vs(v), String.append(Wo.ds(k), "f"))))

def XF(z: Bool, v: Bool) -> String:
  String.append("-x", String.append(Wo.zs(z), String.append(Wo.vs(v), "f")))

# -c[z][v][0-9]f F, then the names
def PC0(z: Bool, v: Bool, k: Nat, +f: String, +ms: List<&2, String>) -> {Tar.parse(Con{CF(z, v, k), Con{f, ms}}) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ms) : Tar.Opts & List<&2, String>}:
  match z:
    case True{}:
      match v:
        case True{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
        case False{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
    case False{}:
      match v:
        case True{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
        case False{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}

def PC(z: Bool, v: Bool, k: Nat, +f: String, +ns: List<&2, String>) -> {Tar.parse(Tar.args_list(Con{CF(z, v, k), Con{f, Wo.str_list(ns)}})) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ns) : Tar.Opts & List<&2, String>}:
  %AL(ns) : {Tar.parse(Con{CF(z, v, k), Con{f, Tar.args_list(Wo.str_list(ns))}}) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, _) : Tar.Opts & List<&2, String>}
  PC0(z, v, k, f, Tar.args_list(Wo.str_list(ns)))

# -x[z][v]f F
def PX(z: Bool, v: Bool, +f: String) -> {Tar.parse(Tar.args_list(Con{XF(z, v), Con{f, []}})) == (Tar.Opts{2, z, v, f, 6}, []) : Tar.Opts & List<&2, String>}:
  match z:
    case True{}:
      match v:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match v:
        case True{}:
          {==}
        case False{}:
          {==}

# boot's answer: tar c of the names, into f, at the level, verbose or not
def CS(z: Bool, v: Bool, k: Nat, +f: String, +ns: List<&2, String>) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Wo.c_args(z, v, k, f, ns)}) == Tar.create_start(ns, z, v, Tar.path_out(f), Wo.lvl(k)) : Tar.Go}:
  %Equal.sym(Tar.Opts & List<&2, String>, Tar.parse(Tar.args_list(Con{CF(z, v, k), Con{f, Wo.str_list(ns)}})), (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ns), PC(z, v, k, f, ns)) : {Tar.start(_) == Tar.create_start(ns, z, v, Tar.path_out(f), Wo.lvl(k)) : Tar.Go}
  {==}

# the archive file the create's args name
def CFN(z: Bool, v: Bool, k: Nat, +f: String, +ns: List<&2, String>) -> {Tar.cli_file(Wo.c_args(z, v, k, f, ns)) == Tar.path_out(f) : String}:
  %Equal.sym(Tar.Opts & List<&2, String>, Tar.parse(Tar.args_list(Con{CF(z, v, k), Con{f, Wo.str_list(ns)}})), (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ns), PC(z, v, k, f, ns)) : {Tar.opts_file(_) == Tar.path_out(f) : String}
  {==}

# boot's answer: tar x reads f
def XS(z: Bool, v: Bool, +f: String) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Wo.x_args(z, v, f)}) == Tar.Go{Tar.QRead{Tar.path_in(f)}, Tar.SXRead{z, True{}, v}} : Tar.Go}:
  %Equal.sym(Tar.Opts & List<&2, String>, Tar.parse(Tar.args_list(Con{XF(z, v), Con{f, []}})), (Tar.Opts{2, z, v, f, 6}, []), PX(z, v, f)) : {Tar.start(_) == Tar.Go{Tar.QRead{Tar.path_in(f)}, Tar.SXRead{z, True{}, v}} : Tar.Go}
  {==}
