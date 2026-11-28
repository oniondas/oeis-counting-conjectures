"""Independent numerical checks of the theorems (brute force from the OEIS definitions).

Usage: python3 verify.py
"""
from itertools import product
from math import gcd
from sympy import isprime
import itertools
import sys
from math import isqrt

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


def sigma(n):
    s, i = 0, 1
    while i * i <= n:
        if n % i == 0:
            s += i
            if i * i != n:
                s += n // i
        i += 1
    return s



# A367175: a(k) | sigma(k) iff k in {1,2,3,6,14,15,35}
def check_a367175(N):
    spf = list(range(N + 1))
    for i in range(2, isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    sig = [0] * (N + 1)
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            sig[m] += d
    found = []
    for k in range(1, N + 1):
        s, m = 0, k
        while m > 1:
            p = spf[m]
            s += p
            while m % p == 0:
                m //= p
        a = sig[k] - 2 * s
        if sig[k] % a == 0:
            found.append(k)
    assert found == [1, 2, 3, 6, 14, 15, 35], found
    print(f"A367175: ok for k <= {N}")


# A277548: a(n) = 4n iff base-5 digits of n are 0/1
def check_a277548(X):
    def term(k):
        while k % 5 == 0:
            k //= 5
        return k % 5 == 4

    def digits01(n):
        while n:
            if n % 5 > 1:
                return False
            n //= 5
        return True

    n = 0
    for k in range(1, X + 1):
        if term(k):
            n += 1
            assert (k == 4 * n) == digits01(n), n
    print(f"A277548: ok for a(n) <= {X}")



# A334386: equilateral triangles in the tetrahedral grid touching all faces
def a334386(n):
    pts = [p for p in itertools.product(range(n), repeat=4) if sum(p) == n - 1]

    def d2(p, q):
        return sum((x - y) ** 2 for x, y in zip(p, q))

    cnt = fix = 0
    for i, p in enumerate(pts):
        for j in range(i + 1, len(pts)):
            q = pts[j]
            d = d2(p, q)
            for r in pts[j + 1:]:
                if d2(p, r) == d and d2(q, r) == d and all(
                        p[c] == 0 or q[c] == 0 or r[c] == 0 for c in range(4)):
                    cnt += 1
                    T = {p, q, r}
                    if {(x[2], x[0], x[1], x[3]) for x in T} == T:
                        fix += 1
    return cnt, fix


def check_a334386(N):
    data = [0, 0, 4, 8, 12, 16, 32, 36, 28, 32, 60, 100, 80, 84, 64, 80, 96, 88]
    for n in range(1, N + 1):
        c, f = a334386(n)
        assert c == data[n], n
        assert f == n - 1, n
        assert (c - 4 * (n - 1)) % 12 == 0, n
    print(f"A334386: ok for n <= {N}")



if __name__ == "__main__":
    A087412(); cube_sums(); check_a227784(1000)
    check_a367175(10 ** 5); check_a277548(2 * 10 ** 5); check_a334386(10)
