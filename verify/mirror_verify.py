#!/usr/bin/env python3
"""Two simultaneous mirror obstructions for a fixed 16-piece dodecagon.
Run under Python 3.10+ (standard library only, no input or tolerances).
Based on prototype C and the baseline check from exchange_verify.py.
Coordinates (a,b,c,d) mean ((a+b*sqrt(3)) + i*(c+d*sqrt(3))) / S,
with denominator 12 for the RAW data and 48 for reconstructed triangles.
Use old,new,positions = build(CERTS[0]) to inspect the first change.
Each word has four characters per pair, as explained in the accompanying note.
"""
from collections import Counter, defaultdict
from functools import cmp_to_key
from fractions import Fraction
RAW = {'C': [[(-9, 3, 9, -9), (-12, 4, 0, -4), (-36, 18, -6, 0)],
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
       [(-12, 6, 6, 0), (3, -3, 9, -3), (-3, 0, 0, 3)]],
 'D': [[(-18, 6, 6, -6), (-6, 0, -6, 0), (-18, 6, -18, 6), (-9, 0, 0, -3)],
       [(6, -6, 6, -6), (-24, 12, -24, 12), (-12, 6, -6, 0)],
       [(-12, 6, 18, -12), (-12, 6, -6, 0), (-6, 2, -6, 2)],
       [(-24, 12, -24, 12), (-6, 0, -12, 6), (-6, 2, -6, 2)],
       [(-18, 4, 0, -2), (-12, 0, -24, 12), (-12, 0, 0, 0)],
       [(-6, -2, 6, -2), (-30, 12, 12, -6), (-12, 0, 0, 0)],
       [(-12, 0, 24, -12), (12, -12, -12, 12), (-18, 6, 18, -6), (-12, 0, 0, 0), (-18, 4, 0, 2)],
       [(6, -6, 18, -6), (-3, 0, 0, 3), (6, -6, -6, 6), (-6, 0, 6, 0)]]}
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
        p = tuple(int(x // 2) if x % 2 == 0 else Fraction(x,2) for x in nums)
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


def rz(p):
    a,b,c,d=p
    return 3*b,a,3*d,c

def lin(k,s,p):
    return turn(p if s==1 else conj(p),k)

def sep(P,Q):
    return any(all(side(a,b,x)<=0 for x in Q) for a,b in edges(P))

def check_disjoint(boxes):
    # Exact sweep in the x coordinate followed by the separating axis test.
    key=cmp_to_key(lambda a,b:sign(sub(a,b)))
    spans=[]
    for j,poly in enumerate(boxes):
        xs=[p[:2] for p in poly]
        ys=[p[2:] for p in poly]
        spans.append((min(xs,key=key),max(xs,key=key),min(ys,key=key),max(ys,key=key),j))
    spans.sort(key=lambda t:key(t[0]))
    active=[]
    for a,b,c,d,j in spans:
        active=[t for t in active if sign(sub(t[1],a))>0]
        for _,_,y,Y,k in active:
            if sign(sub(y,d))>=0 or sign(sub(c,Y))>=0:continue
            P,Q=boxes[k],boxes[j]
            require(sep(P,Q) or sep(Q,P),('overlap',k,j))
        active.append((a,b,c,d,j))

# We keep a common denominator S.  A triangle below is a list of 3 points.
from functools import lru_cache
S=48
roots=[turn(ONE,i) for i in range(12)]
proto=prototype('C')
zero=(0,0,0,0)
def fold(P,sheet):
    for m in range(4):
        for s in (1,-1):
            R=[lin(s*sheet+3*m,s,t) for t in P]
            if all(sign(p[2:])>=0 and sign(sub(p[:2],p[2:]))>=0 for p in R):
                return R
    raise ValueError('chamber crossing')
def transform(P,k,s,l):
    return [sub(lin(k,s,t),scale(ONE,l)) for t in P]
def shift(T,d):
    return [add(t,d) for t in T]
def old_in(P,c):
    require(all(side(a,b,x)>=0 for x in P for a,b in edges(proto[c])),'old triangle outside')
def decode(word,start,end):
    require(len(word)%4==0 and word,'length')
    items=[]
    for i in range(0,len(word),4):
        c=ord(word[i])-65
        k,d,r=[int(j,16) for j in word[i+1:i+4]]
        require(0<=c<17 and k<12 and d<=3 and r<12,'symbol')
        l=d%2
        s=1-2*(d//2)
        items.append((c,k,s,l,(s*(k+4*l))%3,(s*(k+4*(1-l)))%3,r))
    require(items[0][4]==start,'start sheet')
    for n,(c,k,s,l,i,j,r) in enumerate(items):
        z=items[n+1][4] if n+1<len(items) else end
        opts=[(K,B,L) for K in range(12) for B in (1,-1) for L in (0,1)
              if B*(K+4*L)%3==j and B*(K+4*(1-L))%3==z and (6*L-B*K)%12==r]
        require(len(opts)==1,'new edge')
        yield c,k,s,l,i,j,r,opts[0]
def times(q,p):
    return mul(q,p[:2])+mul(q,p[2:])
def build(raw):
    head,label,*words=raw.strip().splitlines()
    t,n,*par=map(int,head.split())
    require(t in [0,1] and n>=1 and len(par)==4,'header')
    alpha=scale(tuple(par),S//2)
    u=ONE if not t else add(ONE,roots[1])
    v=turn(u,4)
    step=(1,0)
    for _ in range(n):step=mul(step,(2,-1))
    L=mul(step,(0,1))
    def pt(x,y):return add(alpha,add(times(x,u),times(y,v)))
    O=(0,0)
    def half(q):return tuple(t//2 for t in q)
    def mid(p,q):return half(add(p,q))
    A0=pt(O,O);A1=pt(O,L);A2=pt(L,L)
    T=[A0,A1,A2]
    require(len(set(T))==3 and sign(area2(T))!=0,'base')
    B=pt(O,step);C=pt(step,step);D=pt(step,L)
    cuts=[[A0,A1,mid(A0,A2)],[A0,B,mid(A0,C)],[C,D,mid(C,A2)],[B,A1,D]]
    # Images under the four local involutions, in corresponding vertex order.
    reflections=[[A2,A1,mid(A0,A2)],[C,B,mid(A0,C)],[A2,D,mid(C,A2)],[D,C,B]]
    for f,V in enumerate(cuts):
        k,s=(10+t,-1) if f<3 else (6,1)
        a=sub(reflections[f][0],lin(k,s,V[0]))
        require([add(lin(k,s,p),a) for p in V]==reflections[f],'triangle involution')
    occ=[ccw(fold(T,0)),ccw(fold(shift(T,roots[5]),1))]
    old=[transform(T,11,-1,1)]
    old_in(old[0],13)
    new=[]
    order=list(map(int,label.split()))
    require(sorted(order)==list(range(4)) and len(words)==4,'order')
    print('type',t,'parameters',n,par,'word lengths',[(a,len(b)//4) for a,b in zip(order,words)])
    for f,word in zip(order,words):
        last=(2-t-(f!=0))%3 if f<3 else 1
        V=cuts[f]
        X=shift(V,roots[5]) if f==0 else V
        for count,(c,k,s,l,i,j,r,newinfo) in enumerate(decode(word,1 if f==0 else 0,last)):
            Y=shift(X,roots[(6*l-s*k)%12])
            if count==0:
                require((k,s,l)==(11,-1,int(f!=0)),'locator')
                require(Y==(V if f==0 else shift(V,roots[5])),'first active node')
            else:
                oldtile=transform(X,k,s,l)
                old_in(oldtile,c)
                old.append(oldtile)
                occ.extend([ccw(fold(X,i)),ccw(fold(Y,j))])
            new.append(transform(Y,*newinfo))
            X=shift(Y,roots[r])
        expect=reflections[f]
        require(fold(X,last)==(fold(expect,0) if f==0 else fold(shift(expect,roots[5]),1)),
                'terminal isometry')
    require(all(sign(area2(p))>0 for p in occ),'degenerate window')
    check_disjoint(occ)
    print('Exact disjoint positions:',len(occ),'old/new triangles',len(old),len(new))
    return old,new,occ

# Both bits use only boundary endpoints. Directions are multiples of 15 degrees.
axes=[turn(ONE if j%2==0 else add(ONE,roots[1]),j//2) for j in range(12)]
@lru_cache(None)
def coeff2(z):
    a,b,c,d=z
    ints=tuple(2*h for h in (a-d,2*b,2*d,c-b))
    require(all(i%S==0 for i in ints),'outside half-lattice')
    return tuple(i//S for i in ints)
def bits(z):
    return sum((a%2)<<j for j,a in enumerate(z))
def vertex(z):
    return int(bits(coeff2(z))==0)
def potential(z):
    return bits(tuple(a//2 for a in coeff2(z)))
@lru_cache(None)
def direction(v):
    for j,d in enumerate(axes):
        if cross(v,d)==ZERO:
            return j,sign(add(mul(v[:2],d[:2]),mul(v[2:],d[2:])))
    raise ValueError('bad direction')
def tt(V):
    return [turn(add(p,ONE),4) for p in V]
def parity(P):
    a,b=fold(P,0),fold(tt(P),0)
    n=0
    for (x,y),(z,w) in zip(edges(a),edges(b)):
        j,f=direction(sub(y,x));k,g=direction(sub(w,z))
        require(j%2==k%2,'direction class')
        if f!=g and vertex(x)!=vertex(y):n^=1<<(j%2)
    return n
def bar_readings(old,new):
    # Evaluate all 4x4 linear forms simultaneously.  Bit (4*i+j) is p_i times q_j.
    boundary=Counter()
    for P in old+new:
        for x,y in edges(P):
            j,_=direction(sub(y,x))
            require(all((2*t)%(S*S)==0 for t in cross(axes[j],x)), 'mirror support')
            for p in (x,y):boundary[j,p]^=1
    terms=[(j,p) for (j,p),v in boundary.items() if v]
    out=Counter()
    for k in range(12):
        for s in (1,-1):
            step=roots[(-s*k)%12]
            weight=sum((a//2%2)<<(4*i) for i,a in enumerate(coeff2(step)))
            for j,x in terms:
                y=lin((-s*k)%12,s,x)
                d=s*(j-2*k)%12
                h=tuple(4*t for t in cross(axes[d],y))
                require(all(t%(S*S)==0 for t in h),'height grid')
                ht=tuple(t//(S*S)%2 for t in h)
                require(ht==(0,0),'non-mirror line')
                out[d,ht]^=weight*potential(y)
    return {k:v for k,v in out.items() if v}
def copycheck(old,new):
    # Independent direct test on the changes from all sixteen placements.
    # At every vertex and for every unoriented direction the signed endpoint
    # multiplicity of the boundary must vanish.
    counts=Counter()
    for signum,pile in [(-1,old),(1,new)]:
        for P in pile:
            for Q in (ccw(P),ccw(tt(P))):
                for x,y in edges(Q):
                    d,_=direction(sub(y,x))
                    counts[d,x]-=signum;counts[d,y]+=signum
    total=Counter()
    for k in range(0,12,3):
        for s in (1,-1):
            for (j,x),a in counts.items():
                if a:total[(2*k+s*j)%12,lin(k,s,x)]+=s*a
    require(not any(total.values()),'boundary defect')
def verify(cert):
    old,new,occ=build(cert)
    copycheck(old,new)
    p=0
    for P in old+new:p^=parity(P)
    reads=bar_readings(old,new)
    print('16-copy boundary OK. Mirror bits:',p&1,(p>>1)&1,'Nonzero unfolded coordinates:',len(reads))
    require(not reads,'unfolded homology')
    require(p==1<<int(cert.split()[0]),'mirror parity')
    return occ

CERTS = (
    (
        '0 4 -83 49 -89 51\n'
        '0 3 1 2\n'
        'Nb27F417J429P830J924N70aK007G800C70aM520P529G712Bb3aQ502Nb24Ja25O722F009G602D922H529P809C632E404'
        'J029Ob32E304J500Ma25D007B420C922G529Q700O302G219N622F912Jb24P337J42bM42bP42bG629F024Q62bO229F502'
        'O529C419J005N420E304J500Nb27F417J429P83aG415M330G502C700O232E720Lb12G019C417N632J917G125C301F500'
        'J937P800G437B21bQ229E427D634J500Ma25D007B420C922G529Cb04P337H930D130G217C619G702H107E617G802Q437'
        'G617P417K419B21bQ229E429J622P820G415J500Nb27F417J429P83aG415K817H612P019J522F910G134F739E517C522'
        'P910J824Pa22G217J302N129F21aC013B716Q924Eb23F104N23bG601J80bP017N632J916G714N129F219J622Q820G417'
        'N42bL60bP60bG800C824Fa22E217N532Qb10J924N709F839J007P417J42bO809G712Cb13G534P336Gb24Qb09F500Na37'
        'Ga09J005N202E529F702O435C432G010Ja27Q417J42bN007Jb05P107A522G109Pb34N717J41bF429N622F910G134C532'
        'G333J70aN925F612Q019B429P512N139K835G008L42bD722Eb12G107Qb22P134B025P912K914B717P809J419J004D502'
        'H106K302N809Pa22Bb14J302N128L622H820P229G429J62bPa30G217A432P529Hb22G529C420F621N914K332B13bD520'
        'E334Ob09F032E010Ca27P418J21bF229N114J332Bb26M129G602C502G109Pb30H219C62bQa32F437Ga39P839M837C41b'
        'Bb12Q520E720J925Pb24Na25P800B130Q302E502J70aN925F615J229N104P520Q335G910J937E715L007G800E332G52a'
        'J722N925Ea09J005N420Fb1aF700O327C617J203N22aE503Jb27Q125Gb12P910H427Ga22C922G527O637J419J005N202'
        'F132J709D005Ea11O42bF302N030P135L61a\n'
        'Nb36J518B103C601G206L106G90bC80bG406O513J815F823N71aJ936E73aN011Ja13I62bM823P823Ga21J809Na06F539'
        'Qb31G118J534Fb06J331P203G403J60bN924C102P136N51bAa38Pb26G125Qb08O70aG616J42bNb06C403G008Lb06E738'
        'O226C718G516M32bG406P831Na16J535Eb08J104Ob26Ga31C231Da11F118G714M129G604O711Ja13A60aLb08G701C60b'
        'O601Da26G901P338N311J03bF401Ja38P701G821Q206Ga31I438O316F738Fb26J311G72bL621E011G208Qa31G011Pa11'
        'A038P611N038J311G72bC908N32bF018Q613G433P236A531P118J42bO809G715J32a\n'
        'Nb38G90aJb05Q106O908G811Mb38G901Oa11Ca13D231G118C518G613La11E503Jb28G701Q528P738J103P305G023A60a'
        'Lb06Pb06G106J301Q503G736P536L531N038C736D518Ga31C231Da13G538M211G628O73aF318F701E538N213J231Aa26'
        'L328Gb21P118J421E205J401N028F318J521Q72bG518P318M311J038Gb21P118J421Fa11Ja25N028E701F528O613F434'
        'C23bG033D718J211G436C005N128K621P107B838Jb06N521Fa1aP418J211C601O333E82aM938C31aD938G613I01bF403'
        'N60aF93bE31aQ118G930Ma15Ga23C028F226Q823J618Ea3aC003P235Ga23Q005J23aG800C825P613A50aG126Q90aN723'
        'E008J421Qa1bG031P428B51aJ908M908D128E518G701Q52aNb06C401O401G318M521G205Q821N808Eb21F118F90aO128'
        'G033C430E602Ja25N028E703F538Ab05L401D70aEb3aG126J32aN521E206J22aQ428G811E601D03aL938Ga31C231G336'
        'L738N311Ka13B815Q821O428C518J104Ob23J038Ga0aC623P813H538D938G613Ca13Gb1aL318N736C518D738Fa31G433'
        'P236L516N534C715G92bOa31Q234Ga1bC21bDa38J104Ob23Ca13J60bNa26E90aJb06N521Fa11Ja23P233J60bNa26F515'
        'E738N521E208Fa31I62aD32aP401Q218Ga31E821Da13G538Fb31E110Qb1aGb3aP931A038P611N038J31aF128N213J231'
        'Ba23Pb18N733K231B03bQ403O008Fb33Q538F128N213J231F203N138J311G208Pa33N818J733G305C128Nb08Ja06P008'
        'G033C433G535J50aE125J301Q503G738\n'
        'Nb39C210G232J807Q639Ba07K007G800E332Q132J709P90bI304M500P500G702Jb27Q125F720O302G217C619B112J500'
        'Nb27F417J42bN722C304Gb09La09G602E534G729Q514F107P027Qa32F437G615Oa07G910C112B817Ga30L922G529C429'
        'G022O132C130Db14J619G419P219D219I514Jb27D429I024P107G227Q800G437J210E232C809\n'
    ),
    (
        '1 4 85 -48 -82 47\n'
        '2 0 3 1\n'
        'Nb36J519P024B916J104N32bF01bJ821P034J128N301F031Q42bE62bJ823N809M104P104G306F90bD60bC62bG226C201'
        'P031M03bBa39Q60bE80bJa06P008I601M808Gb24Qb06J33bG701C926P516M518B319J42b\n'
        'Nb27F415J027N22aF11aJ720Pb33J027N400Fb30J907Qb09G130Pb30Lb30Nb15J433F005N330G505Q73aB907C205Ga00'
        'P235J302O922D70aEb3aG125C300Pb32J609F83aE415N33aJ112C50aP932N917J635Fa0aQ403O005Gb1aF513O235E00a'
        'F033G638Ca07N22aF118G930C139E90bF32a\n'
        'Nb3bP030Ja36G92bP319J11bN211G62bJ821P032G019M734G106C304O636Eb21I118G716P514G106Q921F326G92bOa39'
        'J211E011Qa1bB62bP316J22bF01bJ821P032G019K41bG426P811J926F514Ab26N126J028P226Ga1bJb06N521Fa1bJ621'
        'N824F711Q118B32bC821G426O538Q931F336J104N301F031J808D106H90bP428A201G426P811J926E901F336Ib23D823'
        'Db26C106G901Q336G716P831Na16J531G503Da26G90aCb08G703Q538G514L916A418M516J518B106P831Na16A531P116'
        'N531C03bD011G336C736G83bH236P831Na16J531G505O613G205F823J618Pb26C311E72bJ906Q538Bb06K106G901P336'
        'J201E426F811G233M601A50bLa09G602E534G72bQ503Fb06J332F104N239J21bBa07Pb26C31bG134K534B33bP314N33b'
        'J010E428F801G206D128Cb06Ob08D52aBb06E93bJ70aN823K126G92bP316J22bE406F838C633I205M403A301L80bG403'
        'Q621E82aF415F008D90aH503Ea11O500Aa07\n'
        'Nb3bP034L718A211D23bJ936G737J304P714J128N301F031Q42bE62bJ823N809M104P621G821Ja26Q024F62bN824F714'
        'J126P536F811G218L106G90bE231G426Q811F404P924J534J128N32bF019Ga3bO226C716J302O924G83bK03bBa38D22a'
        'G428E716G90bQ326P538J003E62bJ823N808F73bQ134G911C80bG406P831Na16J534Fb09E132O104G019C41bBb14G738'
        'K106G90bC724P711K03bBa39Q60bE80bJa06P008A621P404Gb24Qb06J33bG701C926P516L51bN011Ja16G024C401N908'
        'P924Gb24J128N32bE404J028Q226Ga1bJ836E814L106G90bC80bG406O516J534J129D62bH226E736G92bQ316Fb06J33b'
        'G226L126G921E21bQ01bJ823N809L106G90bC80bG406P83bJ906E92bF316G738Ob26Ga31C23bB936G912Kb26P80bN709'
        'F83bJ809Na06F536J302N60bP024B609G024P005C230G217E007D635G910C111G332P134G921E219O90bE62bJ824Pa22'
        'G217C618Ga39P83bG426P81bNa36J518Ib24M126A027N301F034O711Ja14P72bBb08Pa31G62bQ401E601J809N821J723'
        'P921G602E534Q336G716P516K516N533C816G838J201E426F811F404D106H90aKb06N401P226G106Q924Eb24J128N301'
        'F031J809Na06E921F306O83bF216Q811B824C126G921D60bC621N709F83bJ808D106H90bE21bG404C028F226Ea13Q811'
        'B823P106\n'
    ),
)

if __name__ == '__main__':
    check(proto,12)
    for poly in proto:
        require(all(side(a,b,x)>=0 for x in poly for a,b in edges(poly)), 'convexity')
    windows=[verify(r) for r in CERTS]
    check_disjoint(windows[0]+windows[1])
    print('The two changes are mutually disjoint. All four combinations verified.')
