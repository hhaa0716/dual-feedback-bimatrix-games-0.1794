"""Generate literals for the grouped checker with shared slope parameters.

Each nonzero 45-bit integer uses three 15-bit digits. The first
codepoint carries a different offset so that the reader can jump
over the 83 padding bits. '}' denotes an all-zero lane and '~' marks
the end of one 33-lane natural number. The output is UTF-8.
"""
def _lane(x):
    if x == 0:
        return '}'
    if not (0 < x < 2**45):
        raise ValueError("multiplier exceeds 45-bit packed range")
    return chr(65536+(x>>30)) + chr(12288+((x>>15)&32767)) + chr(12288+(x&32767))


def _data(w):
    result=[]
    for i in range(50,len(w),198):
        for c in range(6):
            result.append("".join(_lane(x) for x in w[i+c:i+198:6][::-1]))
            result.append("~")
    return "".join(result)


def make_witness():
    """Create a local deduplication table for exactly one shard."""
    seen={}
    def witness(k,raw,b):
        if len(raw) % 6:
            raise ValueError("partial word")
        w=[int.from_bytes(raw[i:i+6],"little") for i in range(0,len(raw),6)]
        if (len(w) - 50) not in (198*12, 198*24, 198*36):
            raise ValueError("wrong number of controls")
        axes=" ".join(map(str,w[:4]))
        prior=""
        if axes not in seen:
            seen[axes]=k
            prior=f"""private def ps{k} := fastParams% {axes}
private theorem params{k} : Stitch.Packed.Fast.make (Stitch.Packed.Fast.axes {axes}) = ps{k} :=
  by decide +kernel
"""
        p=seen[axes]
        g="fastGroup% ["+",".join(map(str,w[6:50]))+"]"
        return prior+f"""private def mass{k} : Stitch.Packed.Fast.Group := {g}
private def words{k} : List Stitch.Packed.Fast.Six := wideSix% "{_data(w)}"
theorem leaf{k} : Stitch.Packed.Fast.Checked {b} :=
  Stitch.Packed.Fast.use_params {b} mass{k} words{k} ps{p} params{p} (by decide +kernel)
"""
    return witness
