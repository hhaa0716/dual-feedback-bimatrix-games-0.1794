"""Exact endpoint checks for mixed_cap.md."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Do not disable assertions")
for r,cap in [(F('.16999'),F('.9887794866')),(F('.16998999'),F('.98878'))]:
    R=1-r
    lam=F('.349')
    t=F('.05')
    h=F('.013')
    assert (1-t)*(1-h)+t<cap
    for z in (F('4.8'),R/r):
        s=z*(r-h)+2*r-1
        assert s>0 and z*R*lam<s+r*z+r/lam
        assert 1-t-t*lam*z>0
        bound=1-t+t*(R-lam*(z*r+2*r-1))
        assert bound<=cap
    print('PASS',r,cap)
