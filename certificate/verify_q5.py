"""Check the counting certificate that 5 colours lose on K_{4,4}.
Input: rows.txt from enum.c, one line per distinct 5-box configuration type in [5]^4:
  n0 n1 n2 n3 n4 n5 |M| d
  n_j = number of points in exactly j of the 5 boxes, M = points in >= 2 boxes,
  d = 256 - max over boxes B of |B & M|  (box deficiency of M).
Claim checked: every level-3 set has at least 126 points, so 5 disjoint ones cannot fit in 625 points."""
import sys
from fractions import Fraction
N, Q, BOX = 625, 5, 256
rows = [tuple(map(int, l.split())) for l in open(sys.argv[1] if len(sys.argv) > 1 else "rows.txt")]
for r in rows:
    assert sum(r[:6]) == N and sum(j * r[j] for j in range(6)) == Q * BOX and r[6] == sum(r[2:6])
profiles = sorted({r[:6] for r in rows})
pairs = sorted({(r[6], r[7]) for r in rows})

def ceil_div(a, b):            # ceiling of a/b for b > 0
    return -((-a) // b)

def count_bound(total):        # |T(S_1..S_5)| >= (sum |S_i| - 625)/4, rounded up
    return max(0, ceil_div(total - N, Q - 1))

def removable(n, budget):      # most points of M(r) that removals of total size `budget` can drop to multiplicity <= 1
    out = 0
    for j in range(2, Q + 1):  # a point in exactly j boxes needs j-1 removals; cheapest first is optimal for a count
        k = min(n[j], budget // (j - 1))
        out += k; budget -= k * (j - 1)
    return out

def box_part(D):               # min over box configurations of |M(r)| minus what budget D can remove
    return min(sum(n[2:]) - removable(n, D) for n in profiles)

INF = float("inf")
# minS[D] = least total size of 5 M-sets whose box deficiencies add up to exactly D
minS = {0: 0}
for _ in range(Q):
    nxt = {}
    for D, S in minS.items():
        for s, d in pairs:
            if S + s < nxt.get(D + d, INF): nxt[D + d] = S + s
    minS = nxt
print("level 1: min |M| =", min(s for s, d in pairs), " max deficiency =", max(d for s, d in pairs))
print("level 2, plain bound:", min(max(box_part(D), count_bound(S)) for D, S in minS.items()))

# Level 2 with deficiency tracking: an L2-set built on best boxes r_b (row n, M(r) of size msz and
# deficiency dr) with total M-deficiency D loses l <= removable(n, D) points of M(r). Then
#   |L2| >= max(msz - l, count_bound(minS[D]))   and   deficiency(L2) <= dr + l.
# Using the largest l gives the weakest (smallest size, largest deficiency) pair.
cand = {}
for r in rows:
    n, msz, dr = r[:6], r[6], r[7]
    for D, S in minS.items():
        l = removable(n, D)
        sig = max(msz - l, count_bound(S)); e = min(BOX, dr + l)
        if sig < cand.get(e, INF): cand[e] = sig
print("level 2, with deficiency: min size bound =", min(cand.values()))

# Level 3: L3 = T(five L2-sets). |L3| >= box_part(sum of deficiencies) and >= count_bound(sum of sizes).
best = {0: 0}
for _ in range(Q):
    nxt = {}
    for E, S in best.items():
        for e, s in cand.items():
            k = min(E + e, Q * BOX)
            if S + s < nxt.get(k, INF): nxt[k] = S + s
    best = nxt
bound3 = min(max(box_part(E), count_bound(S)) for E, S in best.items())
print("level 3: every L3-set has at least", bound3, "points")
print("5 *", bound3, "=", 5 * bound3, ">", N, "?", 5 * bound3 > N)
assert 5 * bound3 > N
print("VERIFIED: 5 colours lose on K_{4,4}, so HG(K_{4,4}) <= 4")
