#!/usr/bin/env python3
"""Exact finite and algebraic checks for the five-party pentagram law.

The general four-point and tree arguments are in the Lean files. Here we
check the cycle tables, projections, line coefficients, regular ratio and
rank-nine positive semidefinite certificate using only integer arithmetic.
"""
from functools import lru_cache
from itertools import combinations, permutations


def need(ok, what):
    if not ok:
        raise SystemExit("verification failed: " + what)


def parity(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2

def canonical_cycle(cyc):
    idx = cyc.index(0)
    f = tuple(cyc[idx:] + cyc[:idx])
    b = (0,) + tuple(reversed(f[1:]))
    return min(f, b)

# 1. Partition of 12 Hamiltonian 5-cycles of K_5
even_cycles = sorted({canonical_cycle(list(p)) for p in permutations(range(5)) if parity(p) == 0})
odd_cycles = sorted({canonical_cycle(list(p)) for p in permutations(range(5)) if parity(p) == 1})
need(len(even_cycles) == len(odd_cycles) == 6 and
     set(even_cycles).isdisjoint(odd_cycles), "cycle partition")
print("1. 6+6 Hamiltonian 5-cycle partition verified.")
print("   Even:", even_cycles)
print("   Odd :", odd_cycles)

# 2. All 10 two-party mergers identical
edges = list(combinations(range(5), 2))
def cycle_edges(c):
    out = []
    for k in range(5):
        u, w = c[k], c[(k + 1) % 5]
        if u > w:
            u, w = w, u
        out.append((u, w))
    return out

for u, v in edges:
    def merge_proj(c):
        d = {}
        for a, b in cycle_edges(c):
            aa = u if a == v else a
            bb = u if b == v else b
            if aa == bb:
                continue
            if aa > bb:
                aa, bb = bb, aa
            d[(aa, bb)] = d.get((aa, bb), 0) + 1
        return tuple(sorted(d.items()))
    need(sorted(map(merge_proj, even_cycles)) == sorted(map(merge_proj, odd_cycles)),
         f"merger {u},{v}")
print("2. All 10 two-party mergers have identical projected edge multisets.")

# 3. Count crossings of each of the four gaps between ordered positions.
def gap_counts(c):
    return tuple(sum(a <= i < b for a, b in cycle_edges(c)) for i in range(4))

target = (2, 4, 4, 2)
for cycles in (even_cycles, odd_cycles):
    need(target in map(gap_counts, cycles), "line maximizer")
    need(all(x <= y for c in cycles for x, y in zip(gap_counts(c), target)),
         "line upper bound")
print("3. Both line maxima equal 2a + 4b + 4c + 2d for nonnegative gaps.")

# Elements of Z[sqrt(5)] are pairs (a,b) representing a + b*sqrt(5).
def mul(x, y):
    a, b = x
    c, d = y
    return (a*c + 5*b*d, a*d + b*c)

def total(terms):
    a = b = 0
    for x, y in terms:
        a += x
        b += y
    return (a, b)

def positive(x):
    a, b = x
    if b == 0:
        return a > 0
    if b > 0:
        return a >= 0 or 5*b*b > a*a
    return a > 0 and a*a > 5*b*b

# 4. Each diagonal replaces one unit side by phi > 1.
def diagonal_count(c):
    return sum(b-a in (2, 3) for a, b in cycle_edges(c))

need(sorted(map(diagonal_count, even_cycles)) == [0] + [3]*5, "even diagonals")
need(sorted(map(diagonal_count, odd_cycles)) == [2]*5 + [5], "odd diagonals")
twice_phi = (1, 1)
five_r_gold = (2, 1)
twice_even = total([(4, 0), mul((3, 0), twice_phi)])
twice_odd = mul((5, 0), twice_phi)
need(mul((5, 0), twice_even) == mul(five_r_gold, twice_odd), "regular ratio")
print("4. Regular pentagon ratio (2 + 3*phi)/(5*phi) = (2 + sqrt(5))/5.")

# 5. Exact symbolic Q(sqrt(5)) SOS lower bound from 5 cyclic (BN_i + 2*Ptol_i >= 0)
# Coordinates: x_i = d(i, i+1), y_i = d(i, i+2), u_i = x_{i+3} (all indices mod 5).
# Check that E_i = (y_{i-1}+y_i+y_{i+1}) + (u_{i-1}+u_{i+1}) are indeed the 5 non-perimeter even cycles!
edge_label = {}
for i in range(5):
    a, b = sorted((i, (i + 1) % 5))
    edge_label[(a, b)] = f"u{(i - 3) % 5}"
    a, b = sorted((i, (i + 2) % 5))
    edge_label[(a, b)] = f"y{i}"

even_formulas = sorted(tuple(sorted(edge_label[e] for e in cycle_edges(c))) for c in even_cycles)
expected_E = [tuple(sorted([f"y{(i-1)%5}", f"y{i}", f"y{(i+1)%5}", f"u{(i-1)%5}", f"u{(i+1)%5}"])) for i in range(5)]
expected_perim = tuple(sorted([f"u{i}" for i in range(5)]))
need(sorted(expected_E + [expected_perim]) == even_formulas, "mixed cycles")
print("5a. All six even cycles match the cyclic edge indexing.")

# 10 times the homogeneous quadratic bookSOS from pentagram_sos_identity.
# Factor 10 clears the denominators of rGold and phi in the product.
def form(z):
    u, y = z[:5], z[5:]
    terms = []
    for i in range(5):
        sides = u[i-1] + u[(i+1)%5]
        diagonals = y[i-1] + y[(i+1)%5]
        E = sides + diagonals + y[i]
        Q = ((u[(i+2)%5] + u[i-1])**2 + 4*u[i-2]*y[i-2]
             - (y[i] + y[(i+1)%5])**2)
        W2 = total([(6*u[i] + 2*diagonals, -2*u[i]), mul(twice_phi, (sides, 0))])
        deficit5 = total([(5*E, 0), mul(five_r_gold, (-sum(y), 0))])
        terms.extend([mul(deficit5, W2), (-10*Q, 0)])
    return total(terms)

# Polarization on the standard basis recovers every coefficient.
# M is 20 times the original Gram matrix in the order (u0,...,u4,y0,...,y4).
basis = [tuple(int(i == j) for j in range(10)) for i in range(10)]
def entry(x, y):
    return total([form([a+b for a, b in zip(x, y)]),
                  mul((-1, 0), form(x)), mul((-1, 0), form(y))])

M = [[entry(x, y) for y in basis] for x in basis]
v = [(2, 0)]*5 + [twice_phi]*5
need(all(total(mul(a, b) for a, b in zip(row, v)) == (0, 0) for row in M),
     "regular kernel")

# Laplace expansion along the last row, memoized by the remaining columns.
# Delete row and column zero, where v is nonzero, to apply Sylvester's criterion.
@lru_cache(None)
def det(cols):
    k = len(cols)
    if not k:
        return (1, 0)
    return total(mul(((-1)**(k-1+j), 0),
                     mul(M[k][col], det(cols[:j] + cols[j+1:])))
                 for j, col in enumerate(cols))

for k in range(1, 10):
    need(positive(det(tuple(range(1, k+1)))), f"principal minor {k}")
print("5b. Regular kernel verified. All nine leading minors after deleting u0 are positive.")
