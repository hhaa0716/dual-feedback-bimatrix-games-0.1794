"""Emit ordinary literals for the pure kernel packed check."""
def witness(k, raw, b):
    if len(raw) % 6:
        raise ValueError("partial word")
    w = [int.from_bytes(raw[i:i+6], 'little') for i in range(0, len(raw), 6)]
    if (len(w) - 50) not in (198*12, 198*24, 198*36):
        raise ValueError("wrong number of controls")
    if any(x >= 2**45 for x in w[50:]):
        raise ValueError("multiplier exceeds 45-bit packed range")
    def words(xs):
        return ','.join(hex(sum(x << (128*i) for i,x in enumerate(xs[t::6])))
                              for t in range(6))
    g = 'fastGroup% [' + ','.join(map(str, w[6:50])) + ']'
    m = 'fastSix% [' + ',\n'.join(words(w[t:t+198]) for t in range(50, len(w), 198)) + ']'
    return f"""private def mass{k} : Stitch.Packed.Fast.Group := {g}
private def words{k} : List Stitch.Packed.Fast.Six := {m}
theorem leaf{k} : Stitch.Packed.Fast.Checked {b} :=
  Stitch.Packed.Fast.checked {b} mass{k} words{k} (by decide +kernel)
"""
