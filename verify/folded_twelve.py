#!/usr/bin/env python3
"""Check the reference 12-to-16 example, its folded pairs and seam markings.
Use Python 3.9+ with only the standard library. The coordinates in RAW
are (a + b sqrt(3), c + d sqrt(3)) / 12. Internal arithmetic uses /48.
The inradius is 1 here. The corresponding value of the shift measured
in circumradii is cos(pi/12). This checks a finite example, not the
asymptotic theorem.

On each supporting line, signed endpoint counts determine the oriented
multiplicity of the intervals, even with T-junctions. If the interior
chains cancel and the outside chain occurs once, winding numbers imply
coverage exactly once away from boundaries. Closures include all edges.
"""
from collections import Counter

RAW = {'D': [[[-18, 6, 6, -6], [-6, 0, -6, 0], [-18, 6, -18, 6], [-9, 0, 0, -3]],
       [[6, -6, 6, -6], [-24, 12, -24, 12], [-12, 6, -6, 0]],
       [[-12, 6, 18, -12], [-12, 6, -6, 0], [-6, 2, -6, 2]],
       [[-24, 12, -24, 12], [-6, 0, -12, 6], [-6, 2, -6, 2]],
       [[-18, 4, 0, -2], [-12, 0, -24, 12], [-12, 0, 0, 0]],
       [[-6, -2, 6, -2], [-30, 12, 12, -6], [-12, 0, 0, 0]],
       [[-12, 0, 24, -12],
        [12, -12, -12, 12],
        [-18, 6, 18, -6],
        [-12, 0, 0, 0],
        [-18, 4, 0, 2]],
       [[6, -6, 18, -6], [-3, 0, 0, 3], [6, -6, -6, 6], [-6, 0, 6, 0]]]}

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



def fold(parts):
    result = []
    for poly in parts:
        options = []
        for j in range(4):
            for rev in (False, True):
                image = [turn(conj(p) if rev else p, 3*j) for p in poly]
                if all(sign(x[2:]) >= 0 and sign(sub(x[:2], x[2:])) >= 0 for x in image):
                    options.append(ccw(image))
        require(len(options) == 1, "piece crosses a chamber wall")
        result.append(options[0])
    return result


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



def split_edge_count(proto):
    """Count straight edges, splitting at a point of contact in an edge interior."""
    c, touch = contacts(proto)
    return sum(1+sum(x != a and x != b and not side(a, b, x) and between(a, b, x)
                    for x in touch) for f in proto for a, b in edges(f))


def paired_edges(proto):
    """Extract both actual directions of each folded pair.
    Keep the same vertex order until support correspondences are recorded.
    """
    def place(poly):
        image = fold([poly])[0]
        for j in range(4):
            for rev in (False, True):
                seq = [turn(conj(z) if rev else z, 3*j) for z in poly]
                if set(seq) == set(image):
                    return seq
        raise ValueError("missing chamber isometry")

    result = []
    for index, poly in enumerate(proto):
        a = place(poly)
        b = place([turn(add(p, ONE), 4) for p in poly])
        for left, right in [(a, b), (b, a)]:
            actions = []
            for j in range(12):
                for rev in (False, True):
                    rotated = [turn(conj(z) if rev else z, j) for z in left]
                    v = sub(right[0], rotated[0])
                    if all(add(y, v) == x for x, y in zip(right, rotated)):
                        actions.append((j, rev, v))
            require(len(actions) == 1, "ambiguous folded map")
            for start, end in edges(left):
                result.append((start, end, *actions[0], index))
    return result


def propagate(proto):
    """Start at all folded vertices and apply every defined pairing in parallel.
    The last pass checks that the union of the eight layers is invariant.
    """
    moves = paired_edges(proto)
    seen = {x for x, *_ in moves}
    layers = [seen.copy()]
    for expected in (6, 2, 2, 2, 2, 1, 1, 0):
        extra = set()
        for p in seen:
            for a, b, j, rev, v, _ in moves:
                if not side(a, b, p) and between(a, b, p):
                    extra.add(add(turn(conj(p) if rev else p, j), v))
        extra -= seen
        require(len(extra) == expected, "unexpected growth of seam markings")
        if not extra:
            break
        layers.append(extra)
        seen.update(extra)
    require(len(seen) == 37 and len(layers[0]) == 21, "wrong final count")
    segments = set()
    for a, b, *_ in moves:
        row = [p for p in seen if not side(a, b, p) and between(a, b, p)]
        from functools import cmp_to_key
        def compare(p, q):
            w = sub(p, q)
            return sign(w[:2]) or sign(w[2:])
        row.sort(key=cmp_to_key(compare))
        segments.update(zip(row, row[1:]))
    require(len(segments) == 52, "unexpected number of elementary segments")
    return layers


def seam_orbits(proto, layers):
    """All incidences at a point are allowed. Directed segment states
    distinguish the two orientations of a non-midpoint placement.
    """
    from functools import cmp_to_key
    from collections import defaultdict
    def order(x, y):
        v = sub(x, y)
        return sign(v[:2]) or sign(v[2:])

    def sizes(graph):
        seen, counts = set(), []
        for a in graph:
            if a in seen:
                continue
            todo, part = [a], {a}
            while todo:
                x = todo.pop()
                for y in graph[x]:
                    require(y in graph and x in graph[y], "missing inverse motion")
                    if y not in part:
                        part.add(y)
                        todo.append(y)
            require(not (part & seen), "components intersect")
            seen.update(part)
            counts.append(len(part))
        return sorted(counts)

    marks = set.union(*layers)
    vertices, directed, undirected = [defaultdict(set) for _ in range(3)]
    for a, b, j, rev, v, _ in paired_edges(proto):
        def image(x):
            return add(turn(conj(x) if rev else x, j), v)
        chain = sorted((p for p in marks if not side(a, b, p) and between(a, b, p)),
                       key=cmp_to_key(order))
        for p in chain:
            vertices[p].add(image(p))
        for x, y in zip(chain, chain[1:]):
            u, w = image(x), image(y)
            directed[x, y].add((u, w))
            directed[y, x].add((w, u))
            undirected[frozenset((x, y))].add(frozenset((u, w)))
    points, pairs, intervals = sizes(vertices), sizes(directed), sizes(undirected)
    require(points == [4, 7, 11, 15], "marked orbits")
    require(intervals == [3, 3, 4, 5, 5, 6, 13, 13], "interval orbits")
    require(pairs == sorted(2*intervals), "directed segment orbits")
    print("Orbit sizes of the 37 marks:", points)
    print("Orbit sizes of the 52 open segments:", intervals)
    print("All seam-point orbits have at most 15 positions. This is sharp.")


def main():
    q = prototype("D")
    check(q, 12)
    require(len(q) == 8 and split_edge_count(q) == 28, "size of prototype")
    window()
    layers = propagate(q)
    seam_orbits(q, layers)
    print("Seam counts:", [sum(map(len, layers[:i])) for i in range(1, len(layers)+1)])
    print("Fixed point checked. There are 52 elementary segments.")
    print("The two removed squares lie strictly inside components 1 and 8.")
    print("Checked 16 congruent copies, 8 components per copy, 28 edges per copy.")
    print("Oriented boundary and area errors are exactly zero.")
    parts = list(copies(q, 12))
    a, b = fold(parts[0]), fold(parts[8])
    require(all(area2(x) == area2(y) for x, y in zip(a, b)), "folded pair areas")
    print("Eight pairs in the basic chamber. Coordinates have denominator 48.")
    for j, (x, y) in enumerate(zip(a, b), 1):
        print(j, x, y)


if __name__ == "__main__":
    main()
