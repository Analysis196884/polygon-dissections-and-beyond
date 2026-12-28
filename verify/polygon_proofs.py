#!/usr/bin/env python3
"""Exact certificates for four congruent dissections, plus a hexagon generator.
Run with Python 3.9+ (standard library only). Example: python polygon_proofs.py 10
All checks use integers in Z[sqrt(3)]. The inputs RAW have denominator 12.
The calculation uses denominator 48. Both axes use the same scale.
H is a hexagon. D, C, B are dodecagons, C is path connected.
A tile may consist of multiple polygons. All pieces of the tile move together.
To verify a tiling, orient the component boundaries counterclockwise and subtract
the host boundary. Track the signed endpoint counts on every supporting line.
When all counts vanish, the line chains vanish (they have compact support).
By winding numbers this gives multiplicity one everywhere off the edges.
Closure gives coverage of the entire host, and no two interiors overlap.
"""
from collections import Counter
import sys

# (a,b,c,d) corresponds to ((a+b*sqrt(3)) + i*(c+d*sqrt(3))) / 12.
RAW = {
    'H': [
        [(-3, 0, 0, 3), (0, 0, 0, 4), (-6, 0, 0, 6)],
        [(-6, 0, 0, 6), (-12, 0, 0, 0), (-6, 0, 0, 2)],
        [(0, 0, 0, 0), (-6, 0, 0, -2), (0, 0, 0, -4)],
        [(-9, 0, 0, -3), (-12, 0, 0, -4), (-6, 0, 0, -6)],
    ],
    'D': [
        [(-18, 6, 6, -6), (-6, 0, -6, 0), (-18, 6, -18, 6), (-9, 0, 0, -3)],
        [(6, -6, 6, -6), (-24, 12, -24, 12), (-12, 6, -6, 0)],
        [(-12, 6, 18, -12), (-12, 6, -6, 0), (-6, 2, -6, 2)],
        [(-24, 12, -24, 12), (-6, 0, -12, 6), (-6, 2, -6, 2)],
        [(-18, 4, 0, -2), (-12, 0, -24, 12), (-12, 0, 0, 0)],
        [(-6, -2, 6, -2), (-30, 12, 12, -6), (-12, 0, 0, 0)],
        [(-12, 0, 24, -12), (12, -12, -12, 12), (-18, 6, 18, -6), (-12, 0, 0, 0), (-18, 4, 0, 2)],
        [(6, -6, 18, -6), (-3, 0, 0, 3), (6, -6, -6, 6), (-6, 0, 6, 0)],
    ],
    'C': [
        [(-9, 3, 9, -9), (-12, 4, 0, -4), (-36, 18, -6, 0)],
        [(6, -6, 6, -6), (-36, 18, -6, 0), (-6, 0, -6, 0)],
        [(-24, 12, -24, 12), (3, -3, -9, 3), (-3, 0, 0, -3), (6, -6, 6, -6)],
        [(-9, 3, 3, -3), (-6, 0, -12, 6), (18, -12, -12, 6)],
        [(0, -6, -18, 12), (0, -6, 6, 0), (-9, 0, 0, 3)],
        [(-9, 3, -9, 9), (-3, 0, 0, 3), (6, -6, -6, 6), (-36, 18, 6, 0)],
        [(-6, 0, 6, 0), (-18, 6, -6, 6), (-9, 0, 0, 3), (-18, 6, 18, -6)],
        [(-12, 4, 0, 4), (-36, 18, 6, 0), (-6, 0, 6, 0)],
        [(-9, 3, -9, 9), (-12, 4, 0, 4), (6, -6, 18, -6)],
        [(-12, 6, -6, 0), (-24, 12, 12, -12), (6, -6, -18, 6), (-3, 0, 0, -3)],
        [(3, -3, -9, 3), (-6, 2, -6, 2), (-12, 6, 18, -12)],
        [(-9, 3, 3, -3), (-6, 2, -6, 2), (-24, 12, -24, 12)],
        [(-6, 2, -6, 2), (18, -12, -12, 6), (-12, 6, -12, 6)],
        [(0, 0, 0, 0), (0, 0, -24, 12), (-12, 6, 18, -12)],
        [(0, 0, 0, 0), (-12, 6, 12, -6), (-12, 6, -18, 12)],
        [(0, 0, 24, -12), (-12, 6, -18, 12), (-12, 6, 6, 0)],
        [(-12, 6, 6, 0), (3, -3, 9, -3), (-3, 0, 0, 3)],
    ],
    'B': [
        [(6, -6, -24, 12), (6, -6, -6, 2), (-24, 12, -24, 12), (36, -24, 36, -24), (9, -9, 21, -15), (36, -24, -24, 12)],
        [(30, -18, -18, 10), (30, -18, 0, 0), (0, 0, 0, 0), (-24, 12, -24, 12), (60, -36, 0, 0)],
        [(30, -18, 18, -10), (30, -18, 0, 0), (60, -36, 0, 0)],
        [(-12, 0, 0, 0), (-12, 0, -12, 8), (-42, 18, -30, 18)],
        [(42, -30, -6, 6), (0, -6, -18, 12), (-12, 0, -12, 8), (-12, 0, 24, -12), (6, -10, -6, 6)],
        [(36, -24, 24, -12), (0, -4, 24, -12), (9, -9, 9, -3)],
        [(18, -14, -6, 6), (9, -9, 9, -3), (-18, 6, -6, 6), (9, -9, -21, 15)],
        [(12, -12, -12, 12), (6, -6, -6, 10), (6, -6, -42, 30), (18, -12, 0, 6), (36, -24, -36, 24)],
    ],
}

ZERO = (0, 0)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def mul(u, v):
    a, b = u
    c, d = v
    return a * c + 3 * b * d, a * d + b * c


def sign(u):
    a, b = u
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return 1 if (a > 0) == (a * a > 3 * b * b) else -1


def cross(u, v):
    return sub(mul(u[:2], v[2:]), mul(u[2:], v[:2]))


def edges(p):
    return list(zip(p, p[1:] + p[:1]))


def area2(p):
    return tuple(map(sum, zip(*(cross(a, b) for a, b in edges(p)))))


def side(a, b, c):
    return sign(cross(sub(b, a), sub(c, a)))


def between(a, b, c):
    u, v = sub(c, a), sub(c, b)
    return sign(mul(u[:2], v[:2])) <= 0 and sign(mul(u[2:], v[2:])) <= 0


def meet(a, b, c, d):
    s, t = side(a, b, c), side(a, b, d)
    u, v = side(c, d, a), side(c, d, b)
    return ((s * t < 0 and u * v < 0) or (not s and between(a, b, c)) or
            (not t and between(a, b, d)) or (not u and between(c, d, a)) or
            (not v and between(c, d, b)))


def simple_ccw(p):
    n = len(p)
    require(n >= 3 and len(set(p)) == n and sign(area2(p)) > 0, "vertices or orientation")
    for i, (a, b) in enumerate(edges(p)):
        require(side(p[i - 1], a, b) != 0, "straight or doubled corner")
        for j, (c, d) in enumerate(edges(p)):
            if 1 < j - i < n - 1:
                require(not meet(a, b, c, d), "self-intersection")


def turn(p, k):
    """Rotate by k multiples of 30 degrees."""
    for _ in range(k % 12):
        a, b, c, d = p
        nums = (3 * b - c, a - d, a + 3 * d, b + c)
        require(all(x % 2 == 0 for x in nums), "unexpected denominator")
        p = tuple(x // 2 for x in nums)
    return p


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def scale(p, s):
    return tuple(a * s for a in p)


def conj(p):
    a, b, c, d = p
    return a, b, -c, -d


def ccw(p):
    return p if sign(area2(p)) > 0 else p[::-1]


def prototype(name):
    return [ccw([scale(p, 4) for p in f]) for f in RAW[name]]


ONE = (48, 0, 0, 0)
ALT = (-48, 48, 0, 0)
AXES = [turn(v, k) for v in (ONE, (48, 0, 96, -48)) for k in range(6)]


def copies(proto, n, t=ONE):
    m = n // 3
    for layer in range(2):
        for r in range(m):
            for flip in (False, True):
                def move(p):
                    if layer:
                        p = turn(add(p, t), 4)
                    return turn(conj(p) if flip else p, r * (12 // m))
                yield [[move(p) for p in (poly[::-1] if flip else poly)] for poly in proto]


def check(proto, n, t=ONE, radius=1):
    for poly in proto:
        simple_ccw(poly)
    v = (48, 0, 0, 16) if n == 6 else (48, 0, 96, -48)
    host = [turn(scale(v, radius), k * (12 // n)) for k in range(n)]
    counts = Counter()

    def record(poly, w):
        for a, b in edges(poly):
            v = sub(b, a)
            direction = next((j for j, u in enumerate(AXES) if cross(u, v) == ZERO), None)
            require(direction is not None, "unrecognized edge direction")
            counts[direction, a] -= w
            counts[direction, b] += w

    record(host, -1)
    k = 0
    for tile in copies(proto, n, t):
        k += 1
        for poly in tile:
            record(poly, 1)
    require(k == 4 * (n // 3), "wrong number of copies")
    require(not any(counts.values()), "uncancelled endpoint")
    a = tuple(map(sum, zip(*(area2(p) for p in proto))))
    require(scale(a, k) == area2(host), "area mismatch")


def shape(p):
    # All cyclic distance matrices, including reversal, have a canonical minimum.
    def dist2(a, b):
        v = sub(a, b)
        return add(mul(v[:2], v[:2]), mul(v[2:], v[2:]))
    return min(tuple(dist2(a, b) for a in u for b in u)
               for v in [p, p[::-1]] for j in range(len(v)) for u in [v[j:] + v[:j]])


def contacts(proto):
    # For interior-disjoint polygons, closure contact is segment intersection.
    clusters = list(range(len(proto)))
    touch = set()
    for i, p in enumerate(proto):
        for j, q in enumerate(proto[:i]):
            for a, b in edges(p):
                for c, d in edges(q):
                    if not meet(a, b, c, d):
                        continue
                    pts = {x for x in (a, b, c, d) if not side(a, b, x) and
                           not side(c, d, x) and between(a, b, x) and between(c, d, x)}
                    require(len(pts) == 1, "unexpected crossing or shared edge")
                    touch.update(pts)
                    clusters = [clusters[i] if t == clusters[j] else t for t in clusters]
    return len(set(clusters)), sorted(touch)


def window():
    # An open square of half-width 1/24 in D, centered at (-5/8,-1/2).
    p = prototype("D")
    w = [(x, 0, y, 0) for x in (-32, -28) for y in (-26, -22)]
    def S(q):
        a, b, c, d = q
        return -a-48, -b, c+48, d
    for f, corners in ((p[0], w), (p[7], list(map(S, w)))):
        for a, b in edges(f):
            require(all(side(a, b, x) > 0 for x in corners), "window outside polygon kernel")



def path_window():
    """A triangular window whose free tip stays attached to each remainder.
    Check that both sides except the apex lie strictly inside convex faces.
    """
    q = prototype("C")
    apex = (24, -24, 24, -24)
    tri = [apex, add(apex, (-2, 0, -6, 0)), add(apex, (-5, 0, -6, 0))]

    def L(p):
        return p[2:] + p[:2]

    def M(p):
        a, b, c, d = p
        return -c-48, -d, a+48, b

    def S(p):
        return M(L(p))

    require(L(apex) == apex and M(apex) == S(apex), "anchors")
    for f, pts in ((q[1], tri), (q[6], list(map(S, tri)))):
        require(pts[0] in f, "apex")
        for a, b in edges(f):
            require(all(side(a, b, x) >= 0 for x in f), "convexity")
            require(all(side(a, b, x) > 0 for x in pts[1:]), "free base")
    require(contacts(q)[0] == 1, "path connectivity")


def split_edge_count(proto):
    """Count straight edges, splitting at a point of contact in an edge interior."""
    c, touch = contacts(proto)
    return sum(1+sum(x != a and x != b and not side(a, b, x) and between(a, b, x)
                    for x in touch) for f in proto for a, b in edges(f))


def sites(d):
    # p_i = 2*Re(lambda * conjugate(omega^i)), omega = exp(2*pi*i/3).
    return {(p, q, -p-q) for p in range(-2*d, 2*d) for q in range(-2*d+1, 2*d+1)
            if (p-q) % 3 == 0 and -2*d < -p-q <= 2*d}


def neighbor(p, j):
    i, s = j % 3, 1 if j % 2 == 0 else -1
    return tuple(x + s * (3 * int(i == k) - 1) for k, x in enumerate(p))


def ring(d):
    # Walk the exposed cells of the Voronoi patch. Directions j are omega^j*(-1)^j.
    v = sites(d)
    w = v - sites(d-1)
    require(len(w) == 8*d-4, "ring size")
    start = p = min(w)
    cycle = []
    while True:
        cycle.append(p)
        out = [neighbor(p, j) not in v for j in range(6)]
        ends = [j for j in range(6) if not out[j] and out[j-1]]
        require(len(ends) == 1, "not a single exposed arc")
        p = neighbor(p, ends[0])
        if p == start:
            break
        require(len(cycle) < len(w), "walk failed")
    require(set(cycle) == w, "incomplete tour")
    return cycle


def matching(d, phase=0):
    w = ring(d)
    if phase % 2:
        w = w[1:] + w[:1]
    r = len(w)
    axes = [next(j for j in range(3) if abs(p[j]-q[j]) == 2) for p, q in edges(w)]
    left = [set(range(3)) for _ in w]
    pairs = []

    def link(a, i, b, j):
        a, b = a % r, b % r
        left[a].remove(i)
        left[b].remove(j)
        require(i != j and abs(w[a][i]-w[b][i]) == 2, "bad matched edge")
        pairs.append((w[a], i, w[b], j))
    # Even edges are single. Preserve the neighboring double-edge labels.
    for t in range(0, r, 2):
        i = axes[t]
        a, b, other = t, t+1, axes[t+1]
        if i == axes[t-1]:
            a, b, other = b, a, axes[t-1]
            require(i != axes[t+1], "three straight steps")
        link(a, i, b, min({0, 1, 2} - {i, other}))
    # Odd edges are double. Cross-match the two remaining labels at each end.
    for t in range(1, r, 2):
        i, u = axes[t], (t+1) % r
        link(t, i, u, min(left[u] - {i}))
        link(u, i, t, min(left[t] - {i}))
    require(not any(left), "unmatched label")
    return pairs


def hexagon(d, phase=0):
    """Return 6*d*d triangles, denominator 48, for the host of inradius d.
    Divide all coordinates and the translation by d for a unit inradius.
    Bit (h-1) of phase toggles the matching on ring h independently.
    """
    tri = [(0, 0, 0, 0), (24, 0, 0, 0), (24, 0, 0, 8)]
    q = []
    for h in range(1, d+1):
        for p, i, u, j in matching(h, phase >> (h-1)):
            lam = (24*p[0], 0, 0, 8*(p[1]-p[2]))
            s = (u[i]-p[i]) // 2
            f = [scale(turn(add(z, lam), -4*i), s) for z in tri]
            if (j-i) % 3 == 1:
                f = list(map(conj, reversed(f)))
            q.append(f)
    require(len(q) == 6*d*d, "triangle count")
    return q


if __name__ == "__main__":
    for key in RAW:
        p = prototype(key)
        n = 6 if key == "H" else 12
        check(p, n, ALT if key == "B" else ONE)
        c, touch = contacts(p)
        classes = Counter((len(f), shape(f)) for f in p)
        print(key, "OK. Closed components:", c, "interior components:", len(p),
              "edges (split at junctions):", split_edge_count(p), "congruence groups (sides,count):",
              sorted((k[0], v) for k, v in classes.items()))
    window()
    path_window()
    print("Both local exchange windows OK.")
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for d in range(1, limit+1):
        for phase in (0, (1 << d) - 1):
            check(hexagon(d, phase), 6, radius=d)
        print("Hexagon t = 1/%d, both uniform phases OK." % d)
