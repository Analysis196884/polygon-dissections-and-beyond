#!/usr/bin/env python3
"""Integer certificates for 2m -> 3m (N=2m, m>=3).
Python 3.9+, standard library only.  No geometry is rounded.
Usage: python fan_certificate.py [d_max], e.g. python fan_certificate.py 60

Take the circumradius d and translate by +1. The maps are all N rotations
of Q and the m rotations through even steps of Q+1.  A cell (x,y) in
sector j stands for rho**j * (x + y*rho + triangle), rho=exp(pi*i/m).
The first board uses triangle=(0,1,rho), the second (1,rho,1+rho).
Boundaries are taken by closure. A word "cell" always means the full
triangle with those vertices.  Rows are indexed from zero.

Related construction: github.com/4454aa/even-sided-regular-polygons-in-eight
(proof/sector3.py). This checker uses rotations alone, full triangles, and
independently generated board certificates. No third-party code is needed.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def board(r):
    return {(x, y) for x in range(r) for y in range(r-x)}


def patterns(odd):
    # Positions of the two selected neighbors relative to the omitted center.
    # First neighbor translates to even-numbered sectors, second to odd ones.
    if odd:
        return list(product(((-1, 0), (0, 1)), ((1, 0), (0, -1))))
    return list(product(((-1, 0), (1, 0)), ((0, -1), (0, 1))))


def possible(r, odd):
    b = board(r)
    for x, y in sorted(b):
        for (a, c), (e, f) in patterns(odd):
            if (x+a, y+c) in b and (x+e, y+f) in b:
                yield (x, y, a, c, e, f)


def cells(t):
    x, y, a, c, e, f = t
    return [(x, y), (x+a, y+c), (x+e, y+f)]


def count(r, odd):
    labels = {p: 1 << j for j, p in enumerate(sorted(board(r)))}
    groups = defaultdict(list)
    for t in possible(r, odd):
        mask = sum(labels[x] for x in cells(t))
        for x in cells(t):
            groups[labels[x]].append(mask)

    @lru_cache(None)
    def rec(v):
        if v == 0:
            return 1
        return sum(rec(v ^ u) for u in groups[v & -v] if u & v == u)
    return rec((1 << len(labels))-1)


def validate(r, odd, tiling):
    used = Counter()
    valid = set(possible(r, odd))
    for t in tiling:
        require(t in valid, "illegal triple")
        used.update(cells(t))
    require(used == Counter(board(r)), "not an exact board covering")


# Tiling a staircase by L's. Each entry (x,y,s,t) has center (x,y)
# and arms (x+s,y), (x,y+t).  Boards 8 and 9 were chosen together
# to keep the number of straight segments small.
SEEDS = {
    8: [(0, 0, 1, 1), (0, 2, 1, 1), (0, 5, 1, -1), (0, 6, 1, 1), (1, 3, 1, 1), (2, 1, -1, 1), (2, 4, 1, 1), (3, 0, -1, 1), (3, 3, 1, -1), (4, 2, 1, -1), (5, 0, -1, 1), (6, 0, 1, 1)],
    9: [(0, 0, 1, 1), (0, 2, 1, 1), (0, 6, 1, -1), (0, 7, 1, 1), (1, 4, -1, 1), (2, 1, -1, -1), (2, 3, -1, 1), (2, 5, 1, 1), (3, 2, -1, -1), (3, 4, 1, -1), (4, 0, -1, 1), (4, 3, 1, -1), (5, 2, 1, -1), (6, 0, -1, 1), (7, 0, 1, 1)],
    11: [(9, 0, 1, 1), (0, 9, 1, 1), (0, 0, 1, 1), (2, 7, 1, 1), (3, 6, 1, -1), (7, 2, 1, 1), (5, 4, 1, 1), (3, 0, 1, 1), (8, 0, -1, 1), (0, 2, 1, 1), (0, 4, 1, 1), (0, 8, 1, -1), (5, 1, -1, -1), (2, 1, -1, -1), (1, 6, -1, 1), (6, 1, 1, -1), (4, 4, -1, 1), (6, 2, -1, 1), (2, 3, -1, 1), (4, 3, 1, -1), (2, 5, -1, 1), (3, 2, -1, 1)],
    12: [(10, 0, 1, 1), (0, 10, 1, 1), (0, 0, 1, 1), (8, 2, 1, 1), (6, 4, 1, 1), (4, 6, 1, 1), (2, 8, 1, 1), (3, 0, 1, 1), (7, 0, 1, 1), (0, 2, 1, 1), (0, 4, 1, 1), (0, 7, 1, 1), (5, 0, 1, 1), (9, 1, -1, -1), (1, 9, -1, -1), (2, 1, -1, -1), (1, 6, -1, -1), (2, 7, 1, -1), (7, 3, -1, -1), (4, 5, 1, -1), (3, 4, -1, -1), (5, 3, -1, 1), (6, 2, -1, -1), (2, 3, -1, -1), (4, 2, -1, -1), (3, 5, -1, 1)],
}


def odd_board(r):
    require(r % 3 in (0, 2), "wrong board size")
    out = []
    for i in range(0, r, 3):
        h = r - i
        # Leave the top two rows of each slab in a single L.
        for y in range(h-2):
            out.append((i+1, y, -1, 0, 1, 0))
        out.append((i, h-2, 0, 1, 1, 0))
    return out


# A six-row band. Row number h means x+y=b+h.
# The left cap is expressed by (x,h,dx,dy); the right by (y,h,dy,dx).
LEFT = [(0,1,1,-1),(0,2,1,1),(0,4,1,1),(1,1,1,-1),(2,1,1,-1),(2,5,-1,-1)]
RIGHT = [(0,0,1,1),(0,3,1,-1),(0,4,1,1),(1,2,1,1),(2,1,-1,1),(2,4,1,1)]


def band(b):
    require(b >= 8, "caps too close")
    out = [(i, b+h-i, a, 0, 0, c) for i,h,a,c in LEFT]
    out += [(b+h-j, j, c, 0, 0, a) for j,h,a,c in RIGHT]
    for h, s in [(1,1), (4,-1)]:
        for i in range(3, b+h-2):
            out.append((i, b+h-i, s, 0, 0, -s))
    return out


def even_board(r):
    a = {2: 8, 3: 9, 5: 11, 0: 12}[r % 6]
    require(r >= a, "board too small")
    out = [(x, y, s, 0, 0, t) for x,y,s,t in SEEDS[a]]
    for b in range(a, r, 6):
        out += band(b)
    return out


def prototype(m, d):
    require(m >= 3 and d % 3 == 0 and d >= (3 if m % 2 else 9), "outside stated range")
    steps = {(-1, 0): 0, (1, 0): m, (0, -1): -1, (0, 1): m-1}
    q = []
    for down in (0, 1):
        r = d-down
        t = odd_board(r) if m%2 else even_board(r)
        validate(r, m%2, t)
        for i,j,a,b,c,e in t:
            for u,v in [(a,b), (c,e)]:
                q.append((steps[u,v], i+u, j+v, down))
    return q


def shifted(m, j, x, y):
    dx,dy = {0:(1,0), m:(-1,0), -1:(0,1), m-1:(0,-1)}[j]
    return x+dx,y+dy


def verify(m, d, q):
    # Count the actual cells in every sector, not just the board triples.
    expect = Counter((j,x,y,o) for j in range(2*m) for o in [0,1] for x,y in board(d-o))
    got = Counter()
    for j,x,y,o in q:
        for a in range(2*m):
            got[(j+a) % (2*m),x,y,o] += 1
        X,Y = shifted(m,j,x,y)
        for a in range(0,2*m,2):
            got[(j+a) % (2*m),X,Y,o] += 1
    require(got == expect, "cell multiplicity")
    require(len(q)*3 == 2*d*d, "area")


def segment_count(m, q):
    # Unfold the two adjacent sectors at each end of the real axis
    # onto independent square grids. Keep a corner wherever a line
    # crosses the fold. At a junction split segments; never join across it.
    edges = set()
    for j,x,y,o in q:
        offsets = [(0,0),(1,0),(0,1)] if not o else [(1,1),(1,0),(0,1)]
        def unroll(a,b):
            return {0:(1,a,b), -1:(1,b,-a), m:(-1,a,b), m-1:(-1,b,-a)}[j]
        p = [unroll(x+a,y+b) for a,b in offsets]
        for u,v in zip(p,p[1:]+p[:1]):
            edges.symmetric_difference_update({tuple(sorted((u,v)))})
    adj = defaultdict(list)
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    n = len(edges)
    for (_,x,y), around in adj.items():
        if len(around) != 2:
            continue
        (_,a,b),(_,c,e) = around
        if y == 0 and b*e < 0:
            continue
        if (x-a)*(e-y) == (y-b)*(c-x):
            n -= 1
    return n


def hexagon_check(m):
    # The d=3 output consists of one central triangle and the five
    # triangles forming the concave hexagon in the note.
    expected = {(0,0,0,0), (m,2,0,0), (m,1,1,0), (m-1,0,2,0),
                (m,1,0,1), (m-1,0,1,1)}
    q = prototype(m,3)
    require(set(q) == expected, "six-triangle certificate")
    # In the alternate pattern the left arm moves to the bottom
    # and the inner opposite triangle changes sectors.
    other = expected - {(0,0,0,0),(m,1,1,0)} | {(-1,0,0,0),(m-1,1,1,0)}
    verify(m,3,q)
    verify(m,3,other)
    require(segment_count(m,q) == 9, "nine-edge drawing")


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for odd, r, correct in [(1,2,1),(1,3,2),(0,3,0),(0,5,0),(0,6,1),(0,8,16),(0,9,232),(0,11,12144),(0,12,132690)]:
        ans = count(r,odd)
        require(ans == correct, "board count")
        print("m", "odd" if odd else "even", "r =", r, "tilings =", ans)
    for m in range(3,24,2):
        hexagon_check(m)
    for m in (3,4,5,6,7,8,9,10,11,12):
        for d in range(3 if m%2 else 9, limit+1, 3):
            q = prototype(m,d)
            verify(m,d,q)
            e = segment_count(m,q)
            if d == 9 and m%2 == 0:
                require(e <= 83, "83-segment cap")
            if m in (4,5):
                print("m =",m,"d =",d,"cells =",len(q),"segments <=",e)


# Part II. Exact movable-area calculation for the 28-edge dodecagon.
# All polygon clipping is in Q(sqrt(3)), with coordinates multiplied by 12.
from fractions import Fraction as Fr
from itertools import combinations


class Quad:
    __slots__ = ('a','b')

    def __init__(self, a=0, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __neg__(self):
        return Quad(-self.a,-self.b)

    def __add__(self,t):
        return Quad(self.a+t.a,self.b+t.b)

    def __sub__(self,t):
        return self+(-t)

    def __mul__(self,t):
        return Quad(self.a*t.a+3*self.b*t.b,self.a*t.b+self.b*t.a)

    def __truediv__(self,t):
        v=self*Quad(t.a,-t.b)
        w=t.a*t.a-3*t.b*t.b
        return Quad(v.a/w, v.b/w)

    def sign(self):
        a,b=self.a,self.b
        if a*b >= 0:
            return int(a+b>0) - int(a+b<0)
        return 1 if (a > 0) == (a*a > 3*b*b) else -1

    def __repr__(self):
        return '(%s + (%s)*sqrt(3))' % (self.a,self.b)


DOD = [[[-18, 6, 6, -6], [-6, 0, -6, 0], [-18, 6, -18, 6], [-9, 0, 0, -3]], [[6, -6, 6, -6], [-24, 12, -24, 12], [-12, 6, -6, 0]], [[-12, 6, 18, -12], [-12, 6, -6, 0], [-6, 2, -6, 2]], [[-24, 12, -24, 12], [-6, 0, -12, 6], [-6, 2, -6, 2]], [[-18, 4, 0, -2], [-12, 0, -24, 12], [-12, 0, 0, 0]], [[-6, -2, 6, -2], [-30, 12, 12, -6], [-12, 0, 0, 0]], [[-12, 0, 24, -12], [12, -12, -12, 12], [-18, 6, 18, -6], [-12, 0, 0, 0], [-18, 4, 0, 2]], [[6, -6, 18, -6], [-3, 0, 0, 3], [6, -6, -6, 6], [-6, 0, 6, 0]]]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def delta(a,b):
    return a[0]-b[0], a[1]-b[1]


def cycle(p):
    return zip(p,p[1:]+p[:1])


def area2(p):
    return sum((det(a,b) for a,b in cycle(p)),Quad())


def positive(p):
    return p if area2(p).sign() > 0 else p[::-1]


def clip(p, boundary):
    for a,b in cycle(boundary):
        if not p:
            return []
        z=delta(b,a)
        q=[]
        for u,v in cycle(p):
            f,g=det(z,delta(u,a)),det(z,delta(v,a))
            if f.sign()>=0:
                q.append(u)
            if f.sign()*g.sign()<0:
                t=f/(f-g)
                q.append(tuple(x+t*(y-x) for x,y in zip(u,v)))
        p=q
    return p if area2(p).sign()>0 else []


def dodecagon():
    parts=[]
    for i,row in enumerate(DOD):
        p=[(Quad(a,b),Quad(c,d)) for a,b,c,d in row]
        if i == 6:
            # Split the only reflex face at its fifth vertex.
            parts.extend(positive([p[4],p[j],p[j+1]]) for j in range(3))
        else:
            parts.append(positive(p))
    for p in parts:
        for a,b in cycle(p):
            require(all(det(delta(b,a),delta(c,a)).sign()>=0 for c in p),"convexity")
    require(all(not clip(p,q) for p,q in combinations(parts,2)), "source overlap")
    total=sum((area2(p) for p in parts),Quad())
    require((total-Quad(432,-216)).sign()==0, "dodecagon area")
    # Independently certify all 16 rigid placements in the regular
    # dodecagon of apothem 1. Coordinates are still scaled by 12.
    def turn(p, j):
        x,y=p
        for _ in range(j%12):
            x,y=Quad(0,Fr(1,2))*x-Quad(Fr(1,2))*y, Quad(Fr(1,2))*x+Quad(0,Fr(1,2))*y
        return x,y

    def place(p,first,flip,j):
        x,y=p
        if not first:
            x,y=turn((x+Quad(12),y),4)
        return turn((x,-y if flip else y),3*j)

    images=[]
    for first,flip,j in product([True,False],[False,True],range(4)):
        for part in parts:
            q=positive([place(p,first,flip,j) for p in part])
            require(all((turn(p,h)[0]-Quad(12)).sign()<=0 for p in q for h in range(12)), "exterior")
            images.append(q)

    for f,g in combinations(images,2):
        # For convex polygons it suffices to exhibit a separating edge.
        def separates(r,s):
            for a,b in cycle(r):
                u=delta(b,a)
                if all(det(u,delta(c,a)).sign()<=0 for c in s):
                    return True
            return False
        require(separates(f,g) or separates(g,f),"two faces overlap")
    require((Quad(16)*total-Quad(6912,-3456)).sign()==0, "dodecagon total area")
    # Preimage of the prototype under S. Label q=0,1,2,3 means i**q.
    # The returned functions are the actual S maps. Invert by (potential)
    # reflection or negating the vertical shift of the glide.
    def rot(x,y,j):
        for _ in range(j%4):
            x,y=-y,x
        return x,y

    def back(label,p):
        x,y=p
        kind,j=label
        a,b=rot(Quad(12),Quad(),-j)
        if kind=='mirror':
            # S(z) = conj(M_u z), an involution
            u,v=rot(x,-y,j*-1)
            return u+a-Quad(12),v+b
        if kind=='half':
            return -x+a-Quad(12),-y+b
        # glide: S(z) = -conj(z)+12*(u-1), u=+i or -i
        return -x-Quad(12),y+b

    expected = {('glide',1):Quad(1,Fr(-4,9)),('glide',3):Quad(1,Fr(-4,9)),
                ('half',3):Quad(Fr(-1,3),Fr(2,9))}
    windows={}
    for label in [('mirror',1),('mirror',2),('mirror',3),
                  ('half',1),('half',3),('glide',1),('glide',3)]:
        images=[positive([back(label,p) for p in f]) for f in parts]
        cuts=[c for f in parts for g in images if (c:=clip(f,g))]
        ratio=sum((area2(p) for p in cuts),Quad())/total
        require((ratio-expected.get(label,Quad())).sign()==0, "bad movable area "+str(label))
        if cuts:
            windows[label]=cuts
    require(all(not clip(p,q) for a,b in combinations(windows,2)
                for p in windows[a] for q in windows[b]), "overlapping windows")
    fraction=sum(expected.values(),Quad())
    require((fraction-Quad(Fr(5,3),Fr(-2,3))).sign()==0,"movable fraction")
    print("Dodecagon. Nonempty windows and total movable fraction:", expected, fraction)
    return windows


if __name__ == '__main__':
    dodecagon()
    print('All exact checks passed.')
