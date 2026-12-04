# gralha-crc32's foreign effect: update_raw uses the ARM CRC instructions
# where the C target has them, a table elsewhere. The same function in
# plain Bend (pure, fast) is crc32.bend, which imports no effects.
import Base

# n bytes of a from byte start, after prior; the Array comes back
def update_raw(a: Array<U32>, +start: U32, +n: U32, +prior: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, U32>):
  import "./effs/words_crc32.c"
  import "./effs/words_crc32.js"

def update_got(what: String, r: Array<U32> & Result<&1, &1, U32 & String, U32>) -> IO(Array<U32> & U32):
  (a, v) = r
  match v:
    case Done{c}:
      IO.pure(Array<U32> & U32, (a, c))
    case Fail{e}:
      (code, msg) = e
      IO.die(Array<U32> & U32, 1, what ++ ": " ++ msg)

# update_raw, exiting with what and the error on a failure
def update(+what: String, a: Array<U32>, +start: U32, +n: U32, +prior: U32) -> IO(Array<U32> & U32):
  do IO<Array<U32> & U32>:
    r : Array<U32> & Result<&1, &1, U32 & String, U32> <- update_raw(a, start, n, prior)
    update_got(what, r)
