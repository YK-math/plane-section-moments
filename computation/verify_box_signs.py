"""Signs of the second order coefficient for long boxes at q = 7.578 and q = 7.579.

The program evaluates the midpoint sum of H_q(b,c) T(b,c) on a grid of 900 x 900 squares
and adds the error bound that is proved in the paper. It does not check that bound.
Python 3.10+ standard library, no network access. Run without -O.
All operations that affect the result are exact integer or rational operations.
"""
from fractions import Fraction as F
from math import comb, isqrt

N = 900
L = 2*N
B = 1 << 16
S = 1 << 48
D = 1000

def power_table(numer, denom, xmax):
    """Enclose S * (i/B)**(numer/denom) by dyadic square roots."""
    whole, rem = divmod(numer, denom)
    bits = []
    for _ in range(36):
        bit, rem = divmod(2*rem, denom)
        bits.append(bit)
    out = [0]
    for i in range(1, xmax*B+1):
        x = i*(S//B)
        lo = hi = S
        for _ in range(whole):
            lo = lo*x//S
            hi = (hi*x+S-1)//S
        u = v = x
        for bit in bits:
            u = isqrt(u*S)
            v = isqrt(v*S)+1
            if bit:
                lo = lo*u//S
                hi = (hi*v+S-1)//S
        # Residual exponent is between 0 and 2**(-36).
        lo = lo*min(u,S)//S
        hi = (hi*max(v,S)+S-1)//S
        assert 0 <= (hi-lo)*10**9 <= S
        out.append(lo)
    return out

def interpolate(table, num, den):
    i, r = divmod(B*num, den)
    if not r:
        return table[i]
    return table[i] + (table[i+1]-table[i])*r//den

def coefficients(k):
    q = F(k,D)
    b, c = [], []
    a = F(1)
    for j in range(15):
        b.append((S*a)//(2*j+1))
        mu = sum(F(comb(j,r),2*r+1) for r in range(j+1))/(2**j)
        c.append((S*a*mu)//1)
        a *= (j-q)/(j+1)
    assert abs(a)*F(2,2**15) < F(1,10**9)
    return b[::-1], c[::-1]

def polynomial(coeff, num, den):
    # degree 14, evaluated at floor(S*num/den)/S
    z = S*num//den
    y = coeff[0]
    for v in coeff[1:]:
        y = v + y*z//S
    return y

def evaluate(k):
    m = k-4*D
    pow_phi = power_table(m,2*D,2)
    pow_h = power_table(k+D,D,1)
    b, c = coefficients(k)
    def phi(i,j):
        s = i*i+j*j
        coeff = D*(m-6*D)*s*s + m*(m-2*D)*(i*i-j*j)**2
        return interpolate(pow_phi,s,L*L)*coeff//(D*D*s*s)
    def h(i,j):
        # a=i/L, b=j/L with a>=b. Both are strictly positive.
        u = interpolate(pow_h,j,2*i)
        v = interpolate(pow_h,2*i-j,2*i)
        part1 = 4*i*D*u//(2*k+D)
        part2 = 2*i*D*(v-u)//(k+D)
        p = part1 + part2 + 2*j*polynomial(b,j,2*i)
        e = i+j-L
        if e>0:
            p += e*(polynomial(c,e*e,2*i*j)-2*polynomial(b,e*e,2*i*j))
        else:
            p -= e*S
        return p//L
    edge = {i:phi(L,i) for i in range(1,L,2)}
    acc = 0
    for i in range(1,L,2):
        for j in range(1,i+1,2):
            acc += (1 if i==j else 2)*h(i,j)*(edge[i]+edge[j]+phi(i,j))
    midpoint = F(acc,S*S*N*N)
    # Full product evaluation error, then the two-dimensional quadrature error.
    error = F(1,10**5) + (F(2248)+1404*F(21,10))/(12*N*N) + F(648,N**3)
    assert error < F(55,10**5)
    certificate = (midpoint-error, midpoint+error)
    print("q =",F(k,D), "  midpoint * 10^9 (floor) =", (midpoint*10**9)//1)
    print("enclosure * 10^9 (outward) =",
          (certificate[0]*10**9)//1, -((-certificate[1]*10**9)//1))
    return certificate

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run Python without -O.")
    assert evaluate(7578)[1] < 0
    assert evaluate(7579)[0] > 0
    print("Both signs certified.")

