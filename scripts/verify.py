"""Independent numerical checks of the theorems (brute force from the OEIS definitions).

Usage: python3 verify.py
"""
from itertools import product
from math import gcd
from sympy import isprime

def A087412(E=7):
    for e in range(2, E+1):
        n = 3**e; cnt = {}
        for x in range(n): cnt[pow(x,3,n)] = cnt.get(pow(x,3,n),0)+1
        tot = sum(c*cnt.get((1-r) % n, 0) for r, c in cnt.items())
        assert tot == 2*3**e, e
    print("A087412 ok for e <=", E)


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


# A227784: least s with -1 a sum of s fourth powers mod n
def a227784(n):
    if n == 1:
        return 0
    fourth = {pow(x, 4, n) for x in range(n)}
    reach = {0}
    for s in range(1, 16):
        reach = {(r + f) % n for r in reach for f in fourth}
        if (n - 1) in reach:
            return s
    return None


def check_a227784(N):
    for n in range(1, N + 1):
        v = a227784(n)
        if n % 16 == 0:
            assert v == 15, n
        elif n % 16 == 8:
            assert v == 7, n
        else:
            assert v <= 4, n
    print(f"A227784: ok for n <= {N}")


if __name__ == "__main__":
    A087412(); cube_sums(); check_a227784(1000)
