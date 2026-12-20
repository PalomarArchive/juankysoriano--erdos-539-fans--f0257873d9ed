"""Independent finite tests for the fan proof, using only Python's standard library.

The universal inequalities are proved in the paper. These tests check the
combinatorial maps, sign choices and arithmetic, including tied coordinates.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, prod
from random import Random

checks = Counter()
SIGNS = (1, -1)


def nonempty_subsets(points):
    for bits in range(1, 1 << len(points)):
        yield tuple(x for j, x in enumerate(points) if bits & (1 << j))


@lru_cache(maxsize=131072)
def diff(x, y):
    return tuple(max(a - b, 0) for a, b in zip(x, y))


def fan(S, a, sign):
    if sign == 1:
        return {diff(x, a) for x in S}
    return {diff(a, x) for x in S}


def maxima(S):
    return tuple(max(len(fan(S, a, t)) for a in S) for t in SIGNS)


def split(S, I):
    def blocks(z):
        return (tuple(x for i, x in enumerate(z) if i in I),
                tuple(x for i, x in enumerate(z) if i not in I))
    return {blocks(z): z for z in S}


@lru_cache(maxsize=131072)
def mask(a, x):
    return frozenset(i for i, (c, e) in enumerate(zip(a, x)) if e > c)


def ratio_bin(a, b):
    # floor(log2(a/b)) by integer comparison, with no floating point.
    r = a.bit_length() - b.bit_length()
    if (b << max(r, 0)) > (a << max(-r, 0)):
        r -= 1
    assert (b << max(r, 0)) <= (a << max(-r, 0)) < (2*b << max(r, 0))
    return r


@lru_cache(maxsize=32768)
def fixed_bin(f, n, k):
    # First closed-right endpoint with f^k <= n^i.
    lo, hi = 1, k
    while lo < hi:
        mid = (lo + hi) // 2
        if f**k <= n**mid:
            hi = mid
        else:
            lo = mid + 1
    assert n**(lo-1) <= f**k <= n**lo
    return lo


def transfer(S, E, I, A, B):
    """Test both signs and every column of each nonempty bin."""
    pairs = split(E, I)
    X = {x for x, _ in pairs}
    Y = {y for _, y in pairs}
    assert len(X) <= A and len(Y) <= B
    checks['orthants'] += 1
    if not I:
        assert len(E) <= B <= A
        return
    rows = {y: [x for x, z in pairs if y == z] for y in Y}
    f = {(x, y): tuple(len(fan(rows[y], x, t)) for t in SIGNS) for x, y in pairs}
    d = len(S[0])
    k = 16*d*d
    bins = defaultdict(list)
    for (x, y), (a, b) in f.items():
        bins[('ratio', ratio_bin(a, b))].append((x, y))
        bins[('fixed', fixed_bin(a, len(S), k), fixed_bin(b, len(S), k))].append((x, y))
    for label, T in bins.items():
        if label[0] == 'ratio' and d <= 4:
            median_test(T, f, len(I), d-len(I))
        X0 = {x for x, _ in T}
        Y0 = {y for _, y in T}
        row = max(([x for x, v in T if v == y] for y in Y0), key=len)
        assert len(row)*len(Y) >= len(T)
        h = maxima(row)
        for i in range(2):
            assert h[i] <= max(f[z][i] for z in T)
            if label[0] == 'fixed':
                assert h[i]**k <= len(S)*min(f[z][i] for z in T)**k
        for x in X0:
            V = [y for u, y in T if u == x]
            for i, sign in enumerate(SIGNS):
                a = max(V, key=lambda y: len(fan(V, y, sign)))
                vertical = fan(V, a, sign)
                full = fan(S, pairs[x, a], sign)
                largest = {}
                for y in V:
                    w = diff(y, a) if sign == 1 else diff(a, y)
                    part = fan(rows[y], x, sign)
                    # Compare actual full vectors, including possible gaps in I.
                    for u in rows[y]:
                        z, anchor = pairs[u, y], pairs[x, a]
                        v = diff(z, anchor) if sign == 1 else diff(anchor, z)
                        h0, v0 = next(iter(split((v,), I)))
                        assert h0 in part and v0 == w and v in full
                    largest[w] = max(largest.get(w, 0), len(part))
                threshold = min(f[x, y][i] for y in V)
                assert set(largest) == vertical
                assert len(full) >= sum(largest.values()) >= threshold*len(vertical)
                assert (A, B)[i] >= len(full)
                checks['signed concatenations'] += 1
                checks['both blocks nonconstant'] += int(threshold > 1 and len(vertical) > 1)
        assert max(sum(u == x for u, _ in T) for x in X0)*len(X) >= len(T)


def audit(S, all_masks=False):
    d, n = len(S[0]), len(S)
    A, B = maxima(S)
    if A < B:
        S = tuple(tuple(-t for t in x) for x in S)
        A, B = B, A
        assert maxima(S) == (A, B)
        checks['reflections'] += 1
    classes = defaultdict(list)
    for a in S:
        for x in S:
            I = mask(a, x)
            if len(I)*2 <= d:
                classes[a, I].append(x)
    assert 2*sum(map(len, classes.values())) >= n*n
    order = sorted(classes, key=lambda key: (-len(classes[key]), -len(key[1])))
    assert len(classes[order[0]])*2**(d+1) >= n
    for a, I in order if all_masks else order[:1]:
        transfer(S, classes[a, I], I, A, B)
    checks['sets'] += 1

def compression(S, i):
    fibers = Counter(v[:i] + v[i+1:] for v in S)
    return {v[:i]+(j,)+v[i:] for v, n in fibers.items() for j in range(n)}


def sums(A, B):
    return {tuple(u+v for u, v in zip(a, b)) for a in A for b in B}


def projections(S):
    d = len(next(iter(S)))
    return {J: {tuple(x[i] for i in J) for x in S}
            for J in [()] + list(nonempty_subsets(tuple(range(d))))}


def extract(S):
    n = len(S)
    d = len(S[0])
    A, B = set(S), {tuple(-x for x in z) for z in S}
    prev = len(sums(A, B))
    K = Q(prev, n)
    original = projections(A)
    for i in reversed(range(d)):
        A, B = compression(A, i), compression(B, i)
        cur = len(sums(A, B))
        assert cur <= prev
        prev = cur
        assert B == {tuple(-x if j < i else x for j, x in enumerate(z)) for z in A}
    assert A == B and len(A) == n
    proj = projections(A)
    assert all(len(proj[J]) <= len(original[J]) for J in proj)
    cells = set()
    small = []
    r = ratio_bin(2*K.numerator, K.denominator)
    for z in A:
        I = [i for i, t in enumerate(z) if t]
        box = set(product(*([2*x, 2*x-1] if x else [0] for x in z)))
        assert len(box) == 2**len(I) and not cells & box
        cells |= box
        if len(I) <= r:
            small.append(z)
    assert cells <= sums(A, A) and 2*len(small) >= n
    M = max(len(y) for J, y in original.items() if len(J) <= r)
    counts = Counter(tuple(u+v for u, v in zip(a, b)) for a in small for b in small)
    assert max(counts.values()) <= 2**(2*r)*M
    assert 16*K**3*M >= n
    checks['projection and cell tests'] += 1


def median_test(T, f, p, s):
    # Compare P and the signed estimates after raising to 2^(3s+1).
    # Caps apply only to these finite examples.
    den = 2**(3*s+1)
    num = den//2-1
    powers = {z: f[z][0]**num * f[z][1]**(den-num) for z in T}
    middle = sorted(powers.values())[len(T)//2]
    low = [z for z in T if powers[z] <= middle]
    high = [z for z in T if powers[z] >= middle]
    assert 2*min(len(low), len(high)) >= len(T)
    L = max(([x for x, v in low if v == y] for _, y in low), key=len)
    a, b = maxima(L)
    r = ratio_bin(*f[T[0]])
    g = num - ((r > 0) - (r < 0))
    assert abs(g-den//2)*2**(3*p) <= den
    assert a**g * b**(den-g) <= middle * Q(2)**(den-abs(r))
    for z in high:
        assert f[z][0]**den >= middle * Q(2)**((den-num)*r)
        assert f[z][1]**den >= middle * Q(2)**(-num*(r+1))
    checks['median tests'] += 1



def arithmetic():
    primes = (2, 3, 5, 7, 11)
    vals = {}
    for z in range(1, 13):
        b = z
        exps = []
        for p in primes:
            count = 0
            while b % p == 0:
                count += 1
                b //= p
            exps.append(count)
        assert b == 1
        vals[z] = tuple(exps)
    for A in nonempty_subsets(tuple(vals)):
        quot = {a // gcd(a, b) for a in A for b in A}
        out = {diff(vals[a], vals[b]) for a in A for b in A}
        assert quot == {prod(p**e for p, e in zip(primes, u)) for u in out}
        zero = (0,) + A
        assert quot | {0} == {a // gcd(a, b) if a or b else 0 for a in zero for b in zero}
        checks['integer sets and zero extension'] += 1


def layers(W, d):
    if d == 1:
        return [(x,) for x in range(W)]
    F = layers(W, d//2)
    L = 2*max(max(v[i] for v in F)-min(v[i] for v in F) for i in range(d//2))+1
    G = [tuple(z+j*L for z in x) + tuple(z-j*L for z in y)
         for j in range(W) for x in F for y in F]
    def counts(points):
        return (len({diff(x, y) for x in points for y in points}),
                len({tuple(a-b for a, b in zip(x, y)) for x in points for y in points}))
    a, b = counts(F)
    assert len(set(G)) == W**(2*d-1)
    assert counts(G) == (a*a + 2*(W-1)*b, (2*W-1)*b*b)
    checks['layer identities'] += 1
    return G


def constants():
    u = [None, Q(1)]
    v = lambda d: Q(1, 2) + Q(1, 8*d-4)
    for d in range(2, 257):
        assert 2**(d+1)*(16*d*d)**2 <= 2**(11*d)
        u.append(min((u[p]+u[d-p])/(1+u[p]+u[d-p]) for p in range(1, d)))
        assert Q(d, 2*d-1) <= u[d] <= u[d-1]
        for p in range(1, d//2+1):
            s = d-p
            t = v(p)+v(s)
            assert t-(1+t)*v(d) >= Q(1, 8*(d-1)*(2*d-1)) > Q(1, 16*d*d)
            t = u[p]+u[s]
            eps = Q(1, 2**(3*s))
            beta = (1-eps)/2
            assert (beta+u[s])/(1+t) <= Q(1, 2)-Q(1, 2**(3*d))
            assert 2+t*(d+3*s+6) <= 7*d*t
            checks['dimension splits'] += 1
    # Deliberately wrong variants.
    S = [(0,), (1,)]
    assert max(prod(len(fan(S, x, t)) for t in SIGNS) for x in S) < prod(maxima(S))
    A, B = maxima([(0, 0), (0, 1), (1, 0)])
    assert A > B
    assert A**6 * B**4 > (A*B)**5  # swapped exponents for p=1, s=2
    checks['rejected variants'] = 2


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are active.")
    arithmetic()
    constants()
    for w in (1, 2, 3, 4):
        layers(w, 2)
    for w in (1, 2):
        F = layers(w, 4)
        audit(F)
    for grid in [(3, 3), (2, 2, 3), (2, 2, 2, 2)]:
        for S in nonempty_subsets(list(product(*(range(k) for k in grid)))):
            audit(S, all_masks=len(grid) == 2)
            if len(grid) <= 3:
                extract(S)
    rng = Random(539)
    for _ in range(100):
        d = rng.randrange(3, 9)
        S = sorted({tuple(rng.randrange(4) for _ in range(d)) for _ in range(30)})
        audit(S)
    for key in ('reflections', 'both blocks nonconstant'):
        assert checks[key] > 0
    for key, count in sorted(checks.items()):
        print(f"PASS  {count:>8}  {key}")
