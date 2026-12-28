#!/usr/bin/env python3
"""Two positions and three ratios. Standard Python 3.10+.
Run python two_positions.py to check the boards and the finite exclusions.
Optional --count recomputes exact prototype counts for the 3:5 family.
The largest frontier can require a few GB of memory.
In a board symbol the low 8 bits list outgoing arrows, and the high 8
bits list incoming ones. No numerical geometry or solver is required.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd


def check(test, why):
    if not test:
        raise AssertionError(why)


def ones(v):
    while v:
        b = v & -v
        yield b.bit_length()-1
        v -= b


def bits(items):
    return sum(1 << i for i in items)


def candidates():
    # Degree pairs (i,j),(h,l) with i>j and h<l are both necessary
    # because the global numbers of starts and ends agree.
    C = set()
    for i in range(1,9):
        for j in range(i):
            for l in range(1,9):
                for h in range(l):
                    den = i*l-h*j
                    p,q = F(2*(l-j),den),F(2*(i-h),den)
                    if not 0<q<=p<=2 or (2/(p+q)).denominator==1:
                        continue
                    if any(p*a+q*b==2 for a in range(3) for b in range(3)):
                        C.add((p,q))
    return sorted(C,key=lambda x:(sum(x),x))


def flip(v):
    return ((v&0x33)<<2) | ((v&0xcc)>>2)


def flags(u,v):
    # Word u: 2 signs at vertex i and 2 at its antipode in A,
    # followed by 4 analogous bits for B. Word v belongs to i+1.
    # For flag (i,+) count X at i and Y at i+1 with reversed signs.
    # Reverse both roles and signs for (i+1,-).
    def query(a,b,rev):
        mask = 0
        for word,offset in [(a,0),(b,4)]:
            for k in ones(word):
                j = offset + k%4 + 8*(k//4)
                if (offset==4) != rev:
                    j ^= 1
                mask |= 1<<j
        return mask
    return (query(u,v,False),query(v,u,True),
            query(flip(u),flip(v),False),query(flip(v),flip(u),True))


@lru_cache(None)
def ports(p):
    # West, east, south, north. Equality across a common side
    # matches all four label bits transmitted across that side.
    return ((p>>8)&3 | p&12, p&3 | (p>>8)&12,
            (p>>12)&3 | (p>>4)&12, (p>>4)&3 | (p>>12)&12)


def angular_supersets(p,q,even_length=False):
    # Along half the angular circuit, the first vertex word becomes
    # its antipodal swap. Intersect all allowed symbols while walking.
    # Dropping the exact duration and frequency constraints is a relaxation.
    masks = [[bits(a) for a in combinations(range(8),i)] for i in range(9)]
    degrees = [(i,j) for i in range(9) for j in range(9) if p*i+q*j==2]
    P = [a+(b<<8) for i,j in degrees for a in masks[i] for b in masks[j]]
    full = (1<<len(P))-1
    needed = [bits(i for i,z in enumerate(P) if not z&~mask)
              for mask in (0x030c,0x30c0,0xcc33,0x33cc)]
    edges = [[0]*16 for _ in range(4)]
    for i,z in enumerate(P):
        for j,v in enumerate(ports(z)):
            edges[j][v] |= 1<<i

    @lru_cache(None)
    def trim(S):
        # The two tips, origin and diagonal must have allowed symbols.
        # Any nonempty port must match some port of the opposite side.
        while S and all(S&c for c in needed):
            before = S
            for j in (0,2):
                for v in range(1,16):
                    a,b = edges[j][v],edges[j+1][v]
                    if not S&a or not S&b:
                        S &= ~(a|b)
            if before==S:
                return S
        return 0

    @lru_cache(None)
    def one(k):
        return bits(i for i,z in enumerate(P) if (z&k).bit_count()==1)

    vertices = []
    for u in range(256):
        if p==2 and u&15 != 15:
            continue
        # At the x-tip only X labels can occur.
        a,_,c,_ = flags(u,0)
        b = ((a & 0x5555)<<1)|((a & 0xaaaa)>>1)
        d = ((c & 0x5555)<<1)|((c & 0xaaaa)>>1)
        if not (needed[0] & one(a) & one(c) & one(b) & one(d)):
            continue
        vertices.append(u)
    graph = defaultdict(list)
    for u in vertices:
        for v in vertices:
            S = full
            for k in flags(u,v):
                S &= one(k)
                if not S:
                    break
            S = trim(S)
            if S:
                graph[u].append((v,S))
    wins = []
    for root in graph:
        queue = [(root, full, 0)]
        seen = defaultdict(list)
        while queue:
            u,S,Z = queue.pop()
            if any(S&T==S for T in seen[u,Z]) or any(S&T==S for T in wins):
                continue
            seen[u,Z].append(S)
            for v,e in graph[u]:
                T = trim(S&e)
                if not T:
                    continue
                if v == flip(root) and (not even_length or Z==1):
                    if not any(T&k==T for k in wins):
                        wins = [k for k in wins if k&T!=k]+[T]
                else:
                    queue.append((v,T,1-Z if even_length else 0))
    return [tuple(P[i] for i in ones(S)) for S in wins]


def rows(P):
    choices = defaultdict(list)
    for p in P:
        w,e,s,n = ports(p)
        choices[e,s].append((w,n))

    @lru_cache(None)
    def step(width,old,first,last):
        # Fill from right to left. East and north of the first site
        # lie outside the triangle. West is free at an artificial cut.
        result = set()
        def visit(j,east,new):
            if j==width:
                if not last or east==0:
                    result.add(new)
                return
            south = (0,) if first else ((old[j],) if j<len(old) else range(16))
            for s in south:
                for w,n in choices[east,s]:
                    if j:
                        visit(j+1,w,new+(n,))
                    elif n==0:
                        visit(1,w,new)
        visit(0,0,())
        return frozenset(result)
    return step


def two_successive(P,h):
    # Relaxation to the h outer diagonals with free interior ports.
    # A repeat of the frontier set AND previous answer proves periodicity.
    step = rows(P)
    @lru_cache(None)
    def finish(w,old,first=False):
        if not w:
            return True
        return any(finish(w-1,z) for z in step(w,old,first,True))
    last = True
    for r in range(1,h+1):
        ok = finish(r,(),True)
        if last and ok:
            return True
        last = ok
    V = step(h,(),True,False)
    seen = set()
    while (V,last) not in seen:
        seen.add((V,last))
        ok = any(finish(h,v) for v in V)
        if last and ok:
            return True
        last = ok
        V = frozenset(w for v in V for w in step(h,v,False,False))
    return False


def exact_board(P,r):
    step = rows(P)
    V = {()}
    for j in range(r):
        V = {w for v in V for w in step(r-j,v,j==0,True)}
    return bool(V)


def exclude():
    cases = candidates()
    check(len(cases)==28, 'initial cases')
    print('Initial pairs:',len(cases))
    kept = set()
    for p,q in cases:
        k = p+q
        if p==q:
            continue  # unequal checkerboard color sizes
        if k in (F(3,2),F(3)):
            kept.add(k)
            continue
        W = angular_supersets(p,q)
        A = [P for P in W if two_successive(P,2)]
        B = [P for P in A if two_successive(P,3)]
        print('  ',str(p),str(q),'angular, width 2, width 3:',len(W),len(A),len(B))
        if B:
            check(k==F(5,3) and p==1,'unexpected ratio')
            for P in B:
                check(not exact_board(P,4) and not exact_board(P,10),'smaller d')
            kept.add(k)
    check(kept == {F(3,2),F(5,3),F(3)},'list of ratios')
    W = angular_supersets(F(1), F(1,2), even_length=True)
    for P in W:
        check(not (exact_board(P,2) and exact_board(P,3)), 'd=3 for even half-size')
        check(not exact_board(P,5), 'd=6 for even half-size')
    print('Even half-size, ratio 3/2, tested alphabets:',len(W))
    print('Surviving ratios:',list(map(str,sorted(kept))))


# START DATA
# In each list row y goes from bottom to top; x increases to the right.
# Pairs of hexadecimal digits are masks of the outgoing labels of a cell.
# Boards have sizes d and d-1. On the first use the half-triangle
# 0 < v < u < 1, u+v<1; on the second use 0 < v < u < 1, u+v>1.
# For zeta=exp(2 pi i/n), x=i+u and y=j+v, label l represents
# sign*(x + y*zeta**b) for l<4, sign*(y + x*zeta**b) otherwise,
# where sign=(-1)**(l//2%2) and b=(-1)**(l%2).
FIVE = (
    (
        "11 00 28 00 0c 03 00 30 30 00 0c 30 30 00 0c",
        "00 44 00 44 11 00 41 00 00 44 11 00 00 44",
        "82 00 44 03 00 c0 30 03 00 03 00 00 0c",
        "00 44 30 22 00 14 00 14 41 00 00 44",
        "c0 11 00 00 44 00 06 00 14 c0 c0",
        "30 00 0c 41 00 88 00 0c 00 0c",
        "00 14 03 00 60 00 44 00 0c",
        "03 00 30 41 00 c0 00 44",
        "03 00 00 14 41 00 c0",
        "00 44 30 00 0c c0",
        "c0 11 00 00 0c",
        "03 00 00 44",
        "03 00 c0",
        "00 44",
        "c0",
    ),
    (
        "11 00 28 00 0c 11 00 30 00 0c 30 30 00 0c",
        "00 44 00 44 11 00 c0 00 44 11 00 00 44",
        "82 00 44 03 00 90 03 00 03 00 00 0c",
        "00 44 30 00 14 00 0c 41 00 00 44",
        "c0 11 00 c0 00 06 00 14 c0 c0",
        "11 00 09 00 82 00 44 00 0c",
        "00 0c 30 c0 00 44 00 0c",
        "03 00 00 14 c0 00 44",
        "00 44 30 00 0c c0",
        "c0 11 00 00 0c",
        "03 00 00 44",
        "03 00 c0",
        "00 44",
        "c0",
    ),
)
SEVEN = (
    (
        "01 00 04",
        "00 04",
        "40",
    ),
    (
        "00 04",
        "40",
    ),
)
ODD = (
    (
        "11 00 0c",
        "00 44",
        "c0",
    ),
    (
        "00 0c",
        "c0",
    ),
)
EVEN = (
    (
        "00 0c 20 09 10 03 00 00 0c",
        "c0 11 40 30 80 28 c0 c0",
        "02 04 11 00 28 00 0c",
        "90 03 00 22 00 44",
        "01 08 82 00 44",
        "30 82 00 44",
        "00 0c c0",
        "00 0c",
        "c0",
    ),
    (
        "00 0c 01 08 03 00 00 0c",
        "c0 11 40 80 28 c0 c0",
        "10 04 88 60 00 0c",
        "80 08 06 00 44",
        "30 82 00 44",
        "00 0c c0",
        "00 0c",
        "c0",
    ),
)

# (x, y, label, 1 if removed else 0). These 12 cycles have disjoint slots.
CYCLES = (
    (
        [(4, 8, 0, 1), (4, 8, 7, 0), (4, 6, 5, 1), (4, 6, 0, 0), (6, 6, 2, 1), (6, 6, 5, 0), (6, 8, 7, 1), (6, 8, 2, 0)],
        [(3, 5, 6, 1), (3, 5, 1, 0), (5, 5, 3, 1), (5, 5, 6, 0), (5, 3, 4, 1), (5, 3, 3, 0), (3, 3, 1, 1), (3, 3, 4, 0)],
        [(6, 4, 1, 1), (6, 4, 4, 0), (6, 6, 6, 1), (6, 6, 1, 0), (8, 6, 3, 1), (8, 6, 6, 0), (8, 4, 4, 1), (8, 4, 3, 0)],
        [(5, 3, 2, 1), (5, 3, 5, 0), (5, 5, 7, 1), (5, 5, 2, 0), (3, 5, 0, 1), (3, 5, 7, 0), (3, 3, 5, 1), (3, 3, 0, 0)],
        [(0, 2, 6, 0), (0, 0, 4, 1), (0, 0, 1, 0), (2, 0, 3, 1), (2, 0, 4, 0), (2, 2, 6, 1), (2, 2, 3, 0), (0, 2, 1, 1)],
        [(0, 2, 7, 1), (0, 2, 0, 0), (2, 2, 2, 1), (2, 2, 7, 0), (2, 0, 5, 1), (2, 0, 2, 0), (0, 0, 0, 1), (0, 0, 5, 0)],
    ),
    (
        [(4, 5, 3, 0), (3, 6, 7, 1), (3, 6, 0, 0), (5, 6, 2, 1), (5, 6, 7, 0), (4, 5, 1, 1)],
        [(4, 5, 0, 0), (6, 5, 2, 1), (6, 5, 7, 0), (5, 4, 1, 1), (5, 4, 3, 0), (4, 5, 7, 1)],
        [(2, 5, 3, 1), (2, 5, 6, 0), (2, 3, 4, 1), (2, 3, 1, 0), (3, 4, 7, 1), (3, 4, 2, 0), (1, 4, 0, 1), (1, 4, 5, 0)],
        [(3, 2, 1, 1), (3, 2, 4, 0), (3, 4, 6, 1), (3, 4, 3, 0), (2, 3, 5, 1), (2, 3, 0, 0), (4, 3, 2, 1), (4, 3, 7, 0)],
        [(0, 2, 6, 0), (0, 0, 4, 1), (0, 0, 1, 0), (2, 0, 3, 1), (2, 0, 4, 0), (2, 2, 6, 1), (2, 2, 3, 0), (0, 2, 1, 1)],
        [(0, 2, 7, 1), (0, 2, 0, 0), (2, 2, 2, 1), (2, 2, 7, 0), (2, 0, 5, 1), (2, 0, 2, 0), (0, 0, 0, 1), (0, 0, 5, 0)],
    ),
)


def read(data):
    return [{(i,j):int(hex_label,16) for j,row in enumerate(t)
             for i,hex_label in enumerate(row.split())} for t in data]


def actions(data,n,bits=None):
    # A and B are lists of (j,e). The maps are z -> zeta^j times
    # z (e=1) or conjugate(z) (e=-1); B first adds 1.
    check(n>=4 and n%2==0,'even n')
    m=n//2
    A=[(i,1) for i in range(n)]
    if data==FIVE:
        check(n%6==0,'n multiple of six')
        B=[(i,1 if i%3==2 else -1) for i in range(n) if i%3]
    elif data==SEVEN:
        A += [(i,-1) for i in range(n)]
        if bits is None:
            bits=[0]*m
        check(len(bits)==m and set(bits)<={0,1},'diameter choices')
        B=[z for i,b in enumerate(bits) for j in [i+b*m]
           for z in [((j+m)%n,1),((j+1)%n,-1)]]
    else:
        check(data==(ODD if m%2 else EVEN),'wrong parity')
        B=[(i,1) for i in range(0,n,2)]
    return A,B


def coverage(Q,A,B,n):
    # Count every directed flag, with the fractional parts in a fixed order.
    for k,q in enumerate(Q):
        r=len(set(i for i,j in q))
        check(set(q)=={(x,y) for x in range(r) for y in range(r-x)},'bad board')
        got=Counter()
        for (x,y),s in q.items():
            for l in ones(s):
                b=1 if l%2==0 else -1
                sign=1 if l//2%2==0 else -1
                for shift,acts in enumerate([A,B]):
                    xx=x+shift*sign*(l<4)
                    yy=y+shift*sign*(l>=4)
                    check((xx,yy) in q,'sector exit')
                    for i,e in acts:
                        j=i+(n//2 if sign==-1 else 0)
                        if l<4:
                            got[xx,yy,j%n,b*e]+=1
                        else:
                            got[xx,yy,(j+b*e)%n,-b*e]+=1
        check(got==Counter((x,y,i,e) for x,y in q for i in range(n)
                           for e in (1,-1)),'missing or overlapping flag')


def vertices(k,x,y,l):
    # Twice the integer-chart coordinates, with the negative and positive
    # real half-axes kept apart. The two sides meet along the zero row.
    s=(-1)**(l//2%2)
    b=(-1)**(l%2)
    out=[]
    for a,c in [(2*k,2*k),(2,0),(1,1)]:
        u,v=2*x+a,2*y+c
        if l>=4:
            u,v=v,u
        out.append((s,u,v*b))
    return out


def segments(Q):
    # Cancel common edges in the conforming half-triangle mesh. At the
    # axis a true turn is always retained. Count any meeting at 0 separately.
    edges=set()
    for k,q in enumerate(Q):
        for (x,y),v in q.items():
            for l in ones(v):
                t=vertices(k,x,y,l)
                for a,b in zip(t,t[1:]+t[:1]):
                    edges.symmetric_difference_update([tuple(sorted((a,b)))])
    adj=defaultdict(list)
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    E=len(edges)
    for (_,x,y),z in adj.items():
        if len(z)!=2:
            continue
        (_,a,b),(_,c,d)=z
        if y==0 and b*d<0:
            continue
        if (x-a)*(d-y)==(y-b)*(c-x):
            E-=1
    return E


def flip_cycle(Q,k,cycle):
    for x,y,l,old in cycle:
        check(Q[k][x,y]>>l&1==old,'bad exchange')
        Q[k][x,y]^=1<<l


def count_binary(m):
    rot=sum(2**(gcd(r,2*m)//2) for r in range(2*m) if m%gcd(r,2*m))
    return (rot+m*2**((m+1)//2))//(4*m)


def constructions():
    for data,nlist,max_e in [(SEVEN,[4,6,8,10,12,14,16,20,22,24],7),
                            (FIVE,[6,12,18,24,30,36],202),
                            (ODD,[6,10,14,18],9),(EVEN,[8,12,16,20],83)]:
        q=read(data)
        check(segments(q)<=max_e,'edge bound')
        for n in nlist:
            coverage(q,*actions(data,n),n)
        print('d =',len(data[0]),'half-triangles:',sum(x.bit_count()
              for b in q for x in b.values()),'edge upper bound:',segments(q))
    for m in range(2,8):
        q=read(SEVEN)
        words=set()
        for i in range(2**m):
            bits=[i>>j&1 for j in range(m)]
            coverage(q,*actions(SEVEN,2*m,bits),2*m)
            w=bits+[1-i for i in bits]
            words.add(min(tuple(t[j:]+t[:j]) for t in [w,w[::-1]] for j in range(2*m)))
        check(len(words)==count_binary(m),'Burnside')
    used=set()
    for k,cycles in enumerate(CYCLES):
        for cycle in cycles:
            q=read(FIVE)
            for x,y,l,old in cycle:
                key=(k,x,y,l)
                check(key not in used,'shared slot')
                used.add(key)
            flip_cycle(q,k,cycle)
            for n in [6,12,18]:
                coverage(q,*actions(FIVE,n),n)
    print('Independent exchanges:',sum(map(len,CYCLES)))


def board_count(r):
    """Count all fixed-grid prototypes for a single 3:5 board B_r.
    See pages 5 and 13. r=15 may use several GB of RAM. Sweep right
    to left so that only an east port and the current row need storing.
    """
    allowed = [v for v in range(256)
               if (v & 0xa5).bit_count() == (v & 0x5a).bit_count() == 1]
    allowed += [v << 8 for v in range(256)
                if all((v & group).bit_count() == 1 for group in (5,80,170))]
    check(len(allowed) == 32, 'source and sink masks')
    choices = defaultdict(list)
    for symbol in allowed:
        west,east,south,north = ports(symbol)
        choices[east,south].append((west,north))
    # The low nibble stores the common horizontal port.
    # At column i replace the south nibble by the new north nibble.
    states = {0:1}
    for y in range(r):
        end = r-y-1
        for i in range(end,-1,-1):
            new = defaultdict(int)
            pos = 4*(i+1)
            keep = ~((15 << pos) | 15)
            for key,number in states.items():
                for w,n in choices[key & 15, (key >> pos) & 15]:
                    if (i == 0 and w) or (i == end and n):
                        continue
                    new[(key & keep) | w | (n << pos)] += number
            states = new
    return states.get(0,0)


def count_all():
    counts = {}
    for r in [4,5,9,10,14,15]:
        counts[r] = board_count(r)
        print('B',r,':',counts[r],flush=True)
    check(counts == {4:0,5:4,9:428,10:0,14:621094482,15:45780429938},
          'unexpected number of boards')
    product = counts[14]*counts[15]
    print('Fixed coordinates:',product)
    # At most 14 directed hull edges ending at a full corner,
    # and at most two isometries per corner (see proof on p. 13).
    print('Up to congruence, at least:',(product+27)//28)


if __name__=='__main__':
    import sys
    constructions()
    exclude()
    print('All checks passed.')
    if '--count' in sys.argv:
        count_all()
