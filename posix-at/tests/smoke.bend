# posix-at smoke: list the current directory, stat each name, read a
# symlink, make and remove a directory
import Base
import ../at.bend as At

def say2(+what: String, p: U32 & U32) -> IO(Unit):
  (k, v) = p
  IO.print(what ++ " " ++ U32.show(k) ++ " " ++ U32.show(v))

def st_show(+h: String, r: U32 & U32 & List<U32>) -> IO(Unit):
  (k, ev) = r
  (e, ws) = ev
  match ws:
    case Con{t, Con{m, Con{u, Con{g, Con{sh, Con{sl, rest}}}}}}:
      IO.print(h ++ " type " ++ U32.show(t) ++ " mode " ++ U32.show(m) ++ " uid " ++ U32.show(u) ++ " size " ++ U32.show(sl))
    case _:
      IO.print(h ++ " stat failed " ++ U32.show(k))

def show(xs: List<String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{h, t}:
      +n = h
      do IO<Unit>:
        r : U32 & U32 & List<U32> <- At.stat_raw(At.cwd(), n, 0)
        Unit <- st_show(n, r)
        show(t)

def listed(r: U32 & List<String>) -> IO(Unit):
  (err, names) = r
  do IO<Unit>:
    Unit <- IO.print("readdir errno " ++ U32.show(err))
    show(names)

def link_show(r: U32 & String) -> IO(Unit):
  (e, t) = r
  IO.print("readlink " ++ U32.show(e) ++ " -> " ++ t)

def who_show(r: U32 & U32 & U32) -> IO(Unit):
  (+eu, gu) = r
  (eg, um) = gu
  do IO<Unit>:
    nm : String <- At.uname_raw(eu)
    gn : String <- At.gname_raw(eg)
    IO.print("euid " ++ U32.show(eu) ++ " " ++ nm ++ " " ++ gn ++ " umask " ++ U32.show(um))

def with_dir(o: U32 & U32) -> IO(Unit):
  (k, +fd) = o
  do IO<Unit>:
    r : U32 & List<String> <- At.readdir_raw(fd)
    Unit <- listed(r)
    l : U32 & String <- At.readlink_raw(fd, "lnk")
    Unit <- link_show(l)
    m : U32 & U32 <- At.mkdir_raw(fd, "newdir", 493)
    Unit <- say2("mkdir", m)
    m2 : U32 & U32 <- At.mkdir_raw(fd, "newdir", 493)
    Unit <- say2("mkdir again", m2)
    u : U32 & U32 <- At.unlink_raw(fd, "newdir", 1)
    Unit <- say2("rmdir", u)
    x : U32 & U32 <- At.open_raw(fd, "lnk", 17, 0)
    Unit <- say2("open nofollow symlink", x)
    s : String <- At.strerror_raw(2)
    Unit <- IO.print(s)
    wo : U32 & U32 & U32 <- At.who_raw()
    Unit <- who_show(wo)
    c : U32 <- At.close_raw(fd)
    IO.pure(Unit, Unit{})

def main() -> IO(Unit):
  do IO<Unit>:
    o : U32 & U32 <- At.open_raw(At.cwd(), ".", 33, 0)
    with_dir(o)
