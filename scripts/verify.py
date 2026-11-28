"""Independent numerical checks of the theorems (brute force from the OEIS definitions)."""
from itertools import product
from math import comb, gcd
from sympy import divisor_sigma, primeomega, isprime, factorint

def stufe(n):
    sq = {x*x % n for x in range(n)}
    reach, s = {0 % n}, 0
    while (-1) % n not in reach:
        reach = {(r+q) % n for r in reach for q in sq}; s += 1
    return s

def A227781(N=400):
    for n in range(1, N):
        a = stufe(n)
        assert (a == 4) == (n % 8 == 0) and (a == 3) == (n % 8 == 4), n
    print("A227781 ok for n <", N)

def A008578(N=200000):
    for k in range(1, N):
        assert (divisor_sigma(k) > k*primeomega(k)) == (k == 1 or isprime(k)), k
    print("A008578 ok for k <", N)

def A087412(E=7):
    for e in range(2, E+1):
        n = 3**e; cnt = {}
        for x in range(n): cnt[pow(x,3,n)] = cnt.get(pow(x,3,n),0)+1
        tot = sum(c*cnt.get((1-r) % n, 0) for r, c in cnt.items())
        assert tot == 2*3**e, e
    print("A087412 ok for e <=", E)

def nil(n):
    return sum(1 for a,b,c,d in product(range(n), repeat=4)
               if (a*a+b*c) % n == 0 and (b*(a+d)) % n == 0 and (c*(a+d)) % n == 0 and (d*d+b*c) % n == 0)

def A087726(N=40):
    for n in range(1, N):
        sf = all(e == 1 for e in factorint(n).values())
        assert (nil(n) == n*n) == sf, n
    print("A087726 (a(n)=n^2 iff squarefree) ok for n <", N)
    for p, K in [(2,5),(3,3),(5,2),(7,2)]:
        for k in range(1, K+1):
            f = (1+3*p*p+2*k*(p*p-1)+(-1)**k*(p*p-1))*p**(2*k-2)//4
            closed = p**(4*(k//2)) + ((k+1)//2)*(p*p-1)*p**(2*k-2)
            assert nil(p**k) == f == closed, (p, k)
    print("A087726 Israel formula / closed form ok for 2^k k<=5, 3^k k<=3, 5^k, 7^k k<=2")

def periodic(f, x):
    y = x
    for _ in range(len(f)):
        y = f[y]
        if y == x: return True
    return False

def T_row(n):
    row = [0]*n
    for f in product(range(n), repeat=n):
        rec = [periodic(f, x) for x in range(n)]
        row[sum(1 for x in range(n) if not rec[x] and rec[f[x]])] += 1
    return row

def A216971(N=7):
    oeis = {1:[1],2:[2,2],3:[6,18,3],4:[24,156,72,4],5:[120,1520,1260,220,5],
            6:[720,17310,21000,7020,600,6],7:[5040,232932,363720,187320,32970,1554,7]}
    for n in range(1, N+1):
        r = T_row(n); assert r == oeis[n], n
        assert all(t % n == 0 for t in r)
    print("A216971 definition matches OEIS rows 1..%d and n | T(n,k)" % N)

def S_cubes(m, n):
    """Number of x in (Z/n)^m with x_1^3 + ... + x_m^3 = 1 (mod n), by convolution."""
    cnt = [0] * n
    for x in range(n):
        cnt[pow(x, 3, n)] += 1
    d = [0] * n
    d[0] = 1
    for _ in range(m):
        e = [0] * n
        for a in range(n):
            if d[a]:
                for b in range(n):
                    if cnt[b]:
                        e[(a + b) % n] += d[a] * cnt[b]
        d = e
    return d[1 % n]

def totient(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)

def cube_sums(N=300):
    for n in range(1, N):
        good = totient(n) % 3 != 0
        for m in (2, 3, 4):
            assert (S_cubes(m, n) == n ** (m - 1)) == good, (m, n)
        if good:
            for m in (1, 5):
                assert S_cubes(m, n) == n ** (m - 1), (m, n)
    print("Sums of cubes: S_m(n) = n^(m-1) iff 3 does not divide phi(n), m = 2,3,4, n <", N)
    for m in range(1, 7):
        M = sum(1 for x in product(range(3), repeat=m) if sum(v ** 3 for v in x) % 9 == 1)
        for e in range(2, 6 if m <= 3 else 5):
            assert S_cubes(m, 3 ** e) * 3 ** (2 * m - 2) == 3 ** m * 3 ** ((m - 1) * e) * M, (m, e)
    print("Sums of cubes: S_m(3^e) = 3^m 3^((m-1)(e-2)) M_m for m <= 6")
    for p in [p for p in range(7, 200) if isprime(p) and p % 3 == 1]:
        for m in range(1, 6):
            assert S_cubes(m, p) % 3 == 0, (m, p)
    print("Sums of cubes: 3 | S_m(p) for primes p = 1 mod 3, p < 200, m <= 5")

if __name__ == "__main__":
    A227781(); A008578(); A087412(); A087726(); A216971(); cube_sums()
