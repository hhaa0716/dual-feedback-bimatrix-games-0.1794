"""Exact checks of the dynamic constants. No static LP claims here."""
from fractions import Fraction as F

def check():
    r = F("0.1794")
    L = (1 - r) / r
    assert L < 5 and r * (1 + L) == 1
    B = 10**14
    K = 765 * 12 * 10**12
    assert K % 765 == K % 12 == 0
    N = 10**18
    eta, eps = F("1e-11"), F("1e-14")
    # Delta <= 10^-18 / (D+1). Avoid materializing n_K.
    d = F("1e-18")
    eps0 = 2 * (1 + 2*L) / N
    assert eps0 < F("3e-17")
    assert eps0 + (1 + L) * 4 * d + 2 * d < eps
    loss = 1001 * (eps + eta) + 5 * (2 * eta + 2 * d) + 6 * (F(1,B) + F(1,K))
    assert loss < F("2e-8") < F("1e-6")
    grid = [".22",".45",".65",".8",".9","1","1.15","1.4","1.7","2","2.5","3.5","4.60"]
    vals = [".26",".205",".14",".115",".095",".086",".078",".068",".061",".055",".05",".041",".031"]
    grid, vals = list(map(F,grid)), list(map(F,vals))
    lip = max(abs((v-w)/(b-a)) for a,b,v,w in zip(grid,grid[1:],vals,vals[1:]))
    assert lip == F(".325")
    assert max(vals) + F("1.3") * lip < 1
    assert F(".162")+F(".021") < 1
    print("dynamic constants OK, loss <=", float(loss))

if __name__ == "__main__":
    check()
