#!/usr/bin/env python3
"""Exact verification of three height reflections for the dodecagon.
Run this single file under Python 3.10+ (standard library). No downloads or input.
The baseline prototype C and two main words come from exchange_verify.py.
A four-tuple denotes ((a+b*sqrt(3)) + i*(c+d*sqrt(3))) / S.
The three triples of auxiliary words are stored as compressed ASCII data.
They can be inspected by importing this file and printing PATHS.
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


# Letters A..Q select a polygon. Three hex digits encode k, 2*[s=-1]+l, r.
WORDS = [
(
    "Nb39C21bJa07O229G134I73bO019G80bF229J012P529G712Bb39P024G019F614P72bG514L912N139J21bF229N114J332"
    "F104N239J212G109Pb34N719C21bG319D112O334C332Jb26N50bE224Fa1bF602D304Hb09P229C014Ea22J609O514Q912"
    "Jb26O104G019C419D839Fb32J50bDa09B622Cb24G729O839J21bJa07N004F334J50bQ701G534P334M330I134J302N129"
    "E604F639I226Db26E714O206C734G537L429G024Cb24G729P514B40bG224Pa19N834J716F924J519P027G224Qa1bG030"
    "Ja07N622E109Fb32I72bD42bD722E534G729Q514G534Pa19N834J716F924J519P024B914Q72bG514J139G90bC722N50b"
    "Fa3bJa06D302C924M302D722Eb12G109Qb32B50bCa09G604P639Jb06O126D302C922G527Q712B924Eb12G109Qb32Gb12"
    "P91bKa39B837Q809J634Ea1bJ834G206C102P134I009G602C502G109O219C219N834J716F922O104G019C419G514L914"
    "Ga1bJb04F334J502P912Jb26N50bFa3bJa09P219J621M622G109Pb34N719J834G206C229Nb06Lb24G72bC62bG224O334"
    "C332D914G639F034O714J332Jb26N129F219J622Db24H72bP60bG80bJa07N004E729F514G537L429G024Eb12G106J302"
    "N50bE224Fa1bF602D304Hb09E419G604Q639F229J014Gb09La09G602C502G109O21bJa39B622Cb24G72bC906P539L219"
    "N834J716F924J519P024G019J104N32bF010Ca15Gb08Qb26E125Fb06J331P203C038Ea0aJ621N824Eb09F126N32bF01b"
    "J824Qa22G21bP01bM013Ia1bJ621Na06E922Jb26O821D808Gb24C129F32aN011Ja13F62bN824F714J129Q327G914P712"
    "Ja26P024B914Q72bG514C917E126D518Ga31C23bG030Ja07N622F912Jb24P336J202P404G839N004F333C13bG316K716"
    "B519D907Gb09Ca09G604O714J332Jb27Q126O924G839O024C914J500Nb27E80bJa07N622F91bOa39J21bAa06L304Gb09"
    "Ca09G604P639Jb06O126D302C922G527Q712B924Eb12G109Qb32Gb12P91bKa39B837Q809Ea09J004P206Ga31Jb26N50b"
    "Fa3bJa09P218Ga31K23bH034P639Jb04F336Fb24Ob09Ca39J621Na06E922Jb26N50bFa3bJa09P218Ga31M916Gb24C129"
    "F327Q924Eb24J128M129G604P639Jb04E729F514F106O924G83bC039B734Jb26N50bFa3bJa09P218Ga31M916Gb24C129"
    "F327E910Na39J837I80bMa09A908N622F913C718G80bQ229J012E434C609P83bJ906F539Qb32Gb12P439N212K916Gb24"
    "C129F327E912O529F612Q019F809N732J914B502P439N212A139P512N139J21bF229J012P529A102G529Cb04P334K332"
    "B130Q302Jb39E514J139G90bC807P639I702G107Ea39Q83bG219N622F912Q104J139G90bC724P710"
),
(
    "Nb39C211G019J104M104P104G304J502P911G336L734A23bJ621Na06E922Jb26N50bFa3bJa06Q007O809G712Cb14B619"
    "G031K809N104M924P924C519Gb3bJb04Q334J50bP701G537L429G024Cb26Ob24D50bG224Pa19N834J716F924N619G224"
    "Qa1bG03bP314N332K914B716Q924Eb24J129P327G912Kb26N42bM60bP60bG80bJa07N004E72bJ906O814E109Fb32J50b"
    "Da06G008Cb06N129F217G839M004G72bC907Fb06J33bG224Pa1bJ724F714J126P538J003E62bJ824Pa22G218L104D401"
    "E231G429J622Db24H72bP60bG80bJa07N004E729F514G537L429G024Cb24G729Q514Bb24Pa19N834J716F924J519P024"
    "B914Q72bG514A139O839C837D41bO034J33bG701C926P514J029F219J622Q820G419P219L219N834J716F924J519P024"
    "G019J104M227A129L62bG226E914Gb09Q124P334J50bP701B23bJ621Na06F536J302N50bE227J42bN004F334J50bQ701"
    "F104J13bP404G83bF234Pb09B724Gb09La09G602C502G109O219C212E820J807Q639Ba07K005N50bFa3aC837G930K139"
    "N835F639Ja07O700D924C304Gb0bQ134B302K502G109Qb32Gb1bCa09G604O714C719E327J104N229P404G839P024I62b"
    "M824Gb0bP134J40bE224Fa1bG031O429D004G72bE417Ob09Ca37G83aL722P72bI124G72bP500J112F722J717Pa22Bb14"
    "J302N129F218Ea39Q83bB809Ka09G602E536O024E304J500Nb26Kb06N129F219Q60bJ834G206D126H922Kb24G72bC62b"
    "G224O334C332D914G639Ca39Gb32L334Ea22J609G024Q009P219J621Na06F539Pb34N719J834G206C229Nb06P72bB21b"
    "Q229E429J621Na06F536J302N50bE224Fa1bG031O42bG334M502A401N60bKb06Pb09Ba39Q60bJ834G206C229Nb06P72b"
    "Ab04G72bC62bG226L126G922Q106O90bF234Ea1bJ834G206C229Nb06P722C719E327J102Q134G910K112G729P514J029"
    "F219J621N824Eb09J521Q72bG514J139G90bC722N502J401O104G019C419G514Ib19P514G106Q924J519Eb3bCb04P334"
    "Ha1bD21bG130Pb3bJ939Na37Ga00Q232J039F809N734F537E716Q514F104J139G022P019J522F912Jb26N129E604F639"
    "Aa06L304Gb09Ca07N229K722P72bB21bQ229J014Ga22C609P83bJ906F537E714O72bE80bJa07N622F91bQ319J112F72b"
    "E514N239J21bF226Pb09G134H739P60bC837J42bN004E729F514F106O924Ia09M004G729O839J21bJa06D302E332G529"
    "Q702P911G334P722G920I327E914Gb09Q126N301E429J621Na06F539Pb34N719J834G206C229O229G134C534G639La3b"
    "N014K716B517D619Oa39J211E01bO229F504Gb09D429H024E534G729Q514F104N239J212G109Pb32G720Q302E502J709"
    "P90bG334K502G106Q924Eb21F11bCb14I922Mb26P809C634Ga1bE801G333D130G217C619H227K429G024Eb12Q912Jb26"
    "N50bFa3bJa07N104C60bN722Pb06G106J301Q503Fb06J33bG701K925Ib24M129G604P636J434N534J332F106O924G839"
    "M004G729O839J21bJa07N004F334J502P91bJa06P007Nb06P72bB21bQ229J014Ga22C609P839L839N21bJ014Ga22C60b"
    "N622F912Jb26N129E604F639G416L302D60bE03bG227J42bNb06P72bG514A139P514J029F219J621N824Eb0bF134G912"
    "O104G019C41bBb14J302N129F217G812L700G304Q72bG514Fb1bE132O104F629G024D304Hb09P229C014Ea22J609Q83b"
    "B80bP134J40bFa3bJa09P216J302N129F219Q60bE80bJa07N622F912Jb26N229C724P714K714N331Ca14G636J40bQa3b"
    "Ja07N622F912Jb27Q125Gb12P912M914C33bE701J924N60bCb06M129G604P63bN014J330F504O637C634Ga12J029Q219"
    "J621Na07L027P024G019J104N32bF019G614L502G106Q924Eb24J129P327H922Kb24G72bC906P539K219N836C519Gb3b"
    "Jb06O809Fb24N126J027O924G83bC03aG415K817G025C227Ga20Q217B229E617G80bJa07N004E729F514I106M302P42b"
    "Ca14G639E429Hb32G536D027E617G80bJa06D304Hb09P229G429J621N824Eb09F124Oa1bF034Q639Ba06C302N924L104"
    "P104C13bG319J724Q714J129P327I922Mb26P809Ga0bI404D104E534G729Q514G534Pa19N834K33bE701J924Nb26Kb06"
    "N129F219Q60bJ834G206D126H922Kb24G72bC621M601A50bLa09G601Q428G811C011D039J737E90bF326G92bOa39J211"
    "C609P83bJ906F539Qb3bJ936Fb06N43bJ011F42bNb14G922Q104J139G90bD621C60bM622G106J304P715J517N619Qa3b"
    "Ja06P007Nb06P72bH124G72bC621O62bDa06G922Cb26Ob26Ga31C23bG326H922Kb24G72bC621M60bP60bC837D41bO034"
    "J332F107P024G019L419G516M004G729P514J029E604F639G417O809G714M129G604O714J332Jb26N129F219J62bPa32"
    "Jb26N50bFa3bJa09P219Fb32J500Nb27F414Pa19N836J532G332P134A029G604P639Jb04E72bJ906Q539Fb32J50bDa09"
    "B622Cb26N106J004P206A42bP602B332Q104E304J500Nb27F414O332J916C104N027P602G639B014P639Jb06O809G714"
    "N129F219J621N824Eb0bF134I922Mb26P809Ga09J004D502H106K304Gb09Ca09G604O714C716G814D619Oa39J21bH226"
    "Pb09G132M824Gb0bP131Jb3bN03bJa39F602D304Hb09E419G604Q639F229N114J33bG224Pa19N836C519Gb3bJb04Q334"
    "J500Nb26L429G024Cb24G72bC906P539L219N834J716F922Nb27F414Qa1bG031P42bCa16N519J210E231O11bE601J809"
    "N824F712J926G90bC724P715J518Fb26N41bG429Q602F009Ob3bE428I800D500D809C429G022Q019Ga31L23bA939Ma39"
    "C211B916J104N328J22aP42bG62bJ824Qa22G21bP01bH134G738Pb26G124J50bDa06G922Cb26Ob23Ca14G639J011F42b"
    "Ja13B922P019I124G72bC621M60bP602G639B012D400G602C502G109O219J835G639F034Q639Ba07Ea39G024Q009P219"
    "J621Na06F537P809Q614G639E429L219E90bJ724Gb09Q124P334J500Nb27F414Pa19N837J636Ea09J004P206B734Jb26"
    "N50bFa30E21bQ019F809J634Pb09G429Q60bJ837J42bN62bJ521P722C719E327J104N229P404G839P024G019J104M104"
    "P62bN520L502G109Pb34N719J837F800D502H107P024G019C419G514A139P512N130Jb3aF502N709F839J004Q206Ga39"
    "P839H514D914G639A014O714C719E327J104N229C809N429J32bP529G712F119P024G019I614P72bB21bQ229E428F809"
    "N736J535Eb0bM014J331P206Ga31Jb26N50bFa32O914J332Ab27L429G024Cb26Ob26Ga3bMa07D027E617G802Q434J23b"
    "G03bPa3bMa39C211B916J104N32bF019J42bN622F912Jb27Q125Gb12P91bH319L112G207F809N736K51bE529Jb06N104"
    "K924P924C51bN014J332Ab27L429G024Eb12G109Qb32F722J719G604P639Jb04F334J50bQ701G534P334M330I132C709"
    "F90bQ306P512N139J21bI227M42bP42bG629F024E01bO229G134F739E517C522P91bLa39Gb32B719Pb34N719J837A42b"
    "N622F912Jb26N229P404G83bMb14I91bP314N332J130F304N50bFa3bJa09P219J622P820G702Ab27L429G024Eb10O602"
    "E921F302N039Fa3bJa07N004F334J500N709E024F009Q219D210H232L039A736F90bE334N129E602F629O516C519Gb3b"
    "Jb04Q336B102G527P712A609G022P019F124G720C922O018J319N410Jb3aF502N709F830Q232J039Ga39P839L839N212"
    "J139G90bD622G107Ea39G024Q007N42bC926P514G107C007G802P439N21bJ014Ga22K60bNb06P722C714N332J13aGb32"
    "E92bMa39C21bDa37O614J719G327C102P134G921E21bQ010Ja14E639N112Q335G910E702D912F019J421Qa10G231P033"
    "H106K304Gb0bP134J40bE227J42bN007Jb05P104G307P932N914J719G327C102P132I019G617P417A632P019H124G72b"
    "E419Q219J622P820Aa07N520P104C139E90bJ724Q712G336K734G109Pb32J609F83aE415N330Q11bJb14F924N61bJa3a"
),
]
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

def divquad(x,y):
    # Intersection coordinates happen to have small denominators. Use rationals as needed.
    a,b=y
    den=a*a-3*b*b
    return tuple(Fraction(t,den) for t in mul(x,(a,-b)))

CENTERS=[(85, -47, -41, 23), (27467, -15856, -10558, 6095), (7299, -4212, -3176, 1833)]
from base64 import b85decode
from zlib import decompress
PATHS=[]
PATHS.append(decompress(b85decode(
  b"c-o~?OS0P_5Zvc9^Fe@?782OlPeMn4`yV0=Qj$edsY+$xl7ad3bWiV1ZJxL#L$-M3y)w?qX(D|$vAdD>vBXKpZnOH+sn1MiS80*B"
  b"WiMPvIWqgKQg<fZtn_<53~^NPhr`#X-8^%y>PtT}`Q%8;r1pb;JE;#&O`6oN!hA@_rLw641M*1cV9=|grxOz$>o%!5Rb8C%hTKOJ"
  b"_W|Bw#J{R=GJ=_qI}5OPENWj(bOpA8UqVdw<X0y9oN44G#7ALY5VtsBZ0Ol%L+@BSe&lv+_pA~Bj|uM%weK1W&L{E{@_>_1d>8N)"
  b"{DtX6k0h$a;_QV^Lnc;o-*yoGz6VH+dJ!~2utV|;fk4(1$t&Rw!#wbI092@~t3b57;Q>K1?y{w}W5DRNCgmYS5N$6A`sIHPXZPuf"
  b"fBcH?BBLLhOfqklBm(R{vk5x-G>~dK-v1^1A=LAHAR5FzfaPBazquNO2fVGoA1iPg9l1}h?T>^PkoBRzZ+!sRghn4v-6eXW2uSR}"
  b"Y#}iVNPAyzzd0y0@kQDG5OZT0gB&xBO$*e;)IrqcDv;L2L%l*goOU2DVVK)NCW!Pmf?%d#F&4OG2n{@O;)|$BcoVuvfJ?g*UvT0V"
  b"?lF@;^db<kt&6ik{6yq$hw&4565L)a4`;p+yG%N*R`p)E30q$C+-u1Y^xkmYS!Ot>Z@I~q?FP{?W6h21x9@eV3@8"
)).decode().splitlines())
PATHS.append(decompress(b85decode(
  b"c-rlK+j=5B&hGhtH9*m6a+rMxq|><sxc`e-c2TB<kYq`gi+uB}gL!7AJ57qJvMs%OH-C=9-N&!x@ol}h`@0#Ie-6v^|A+PKadG!&"
  b"JuLH|e{Y84<7TmWS}yM1?ib6i!*cm_SPsvt^!Ll<=Joe-`L!69AL-9N?iR;C>1SVm51WtWVtBq=EZ<k@vyZF0x8>^YV^|&j{8}wv"
  b"(x1H^R?Dya@9&4@_b}W&rk{UGKmV5g?)$JBzV24bw_n5EpJB0l&7Yq>_c>j|_I`2vyIyS`e=RrP$NZVg<=gMo@##MOp7itYoAm!z"
  b"%d6`hukEn9d;PV{*KvH_td{TTbN=3^@0Pyv$8xp#O5gi6{W<u#&EMa{@nf?Z%J-Un=kaAZEX(hF__bv3&%>`_ygyHi;rP5r*OtEP"
  b")9>N#E#24m)gaz?>U+E$m&@n-<=xls@!4(OkE`Ktx@T{PVfngFpO?N*{&RT$Uw$vg&&c=rE&cDm>AUUHfByVBUDsRsF3-nd^OgSW"
  b">GW^cU+H_kZcfkRIX%1g`_=OAdXcVSxO-Wo-?2{5FMZzk=~=J;q<i|hSmt}R{F}b-Yx?fv^G?_Cn!YFX9(^pvd%G^r`!)UDSNc6q"
  b"={}|Beg7xj_ovlj{Jh=bbf5C|z1=PEp4ZD`xv%;8e5Gr98`9tB@0#9$eZJS}8lI-_ncvUXyVWuO+;&LsWBxtA7vuB&Oh5aW{{A~%"
  b"!^dWM_p%u_<@fFvm(S;87?$~dzfbq(<vzU=!aYd$d!65_xAc8K53BLJ|4sMpBYpnMI^W~`z7FH}e@OTIPkIk`>3{!C|9RTv?~*<{"
  b"{p|N?4UG3>zdT+4%W8T2KK;G{th+T{Gw;)yc}So0mVW2o^gBQ9SLxc*&!ubGrgtc<hv7N>{_=dz@5+Y${*USX`ySu5)7k;weaP#l"
  b"eD*_n{`<Rs_v-DqT7KvIlKywT_vJa|@0hRoJ6&gfelO|YJg5J^&G%~hPVjzxruF<c{pT$`hu6GkY!*lS4!p0H=kE&F{dQXSZ^uQx"
  b"U*md!?<)Mx+w?P^>CfNNyYrns|0BKsZ|VJiO7H*Q^i1>hJ&)@-{qOYqzS4e>_LJqyuf^~&J<qaFZ1c5%cXgMpliSBWPw(u-`!YS#"
  b"<KM+neBVCP?=1J`BRz}fw2#64m0Qo>hjbRC&++cBWewN%?3Z#DfV}~JCiQ*GJ${|;G1%jdf7AE<KA!g5m-M`(pMA;u-73B3)B1it"
  b"-LvyEPy6ELaabO{(>3P3D1XLx{;YJb{+!Osd@s*GpZE8_%Zoi``6unq=sn-;(ltG%_vw3DLofNAPyhctUGMJny^l}nyXL*W?89)M"
  b"^PaC|EmP;K^sMsQ;GPw;j}P4WI;}IjhSy~udrCi>_a*eKuFkI4@;;_N-%t1KC7rWyZ%oe>UI$rk;Qco}+fr|&wVK|Y16>>BJsi~r"
  b"<M)F5L*BQ_wS1;)@thUg^k=HGBK^L7x<<U0y^iaNzQ0fB{rYE~5taAq>Urk(^Ev&UuwQPz4~xU=Y41+YY%xCPk8}?|@AG$G-94sz"
  b"0oPvbdZ{y=x!$Y#5uP`n>GN^z{c!nv;k!ZJBfR&*JuAHf<G+76{Ch@R{gkio<+vJu*K2wgh`oianTd5l)yx;?$d)-rO5H47C$;}Q"
  b"rO$s!pZ}3Q|0{hqQ5RL$#<ce|)laC#IhM~yb;$T0zvg#lI-g4&|B%k%^o%!uQ$7E9f3XJ)UuoaY-}&*7zwhe&dmhuXv8?fYHa<;t"
  b"7d*dkkMca;uT#xZTZ8$}zw$l=K70S``drNYBEC1}nxB6!H(zOg&g%&5$#<UvecxYC_kDaP;eChq1KoFOJzktk+w^-sr<&qz$loi~"
  b"p=ob;Pk+9X&(B<^nASS1Ej4SscFw}*j=#@KUQcQ7drJ2rU(@?(9bDBex&Qf_*2QCbhPf8c&zO5g57&F$#n}eyW%!QgUNzUopXu+P"
  b")9-v)EX#cr??J6^`ZS(}-t|shTkR~&dnj`jn!fW@t&(d?rWW#?|D|r$?s3#w1M71<Cm(X{oZi9RG4Iv+UZiK8t}FLIQ!RY-p8wzJ"
  b"&nxFY?w2+NJK0X}qqa_=>ND+iQaBgv!`@DH<5;VdbNh2q?@7k>b-z0PP4`lGUqk8@sy|Ne_$FgT+l`3bo%hDi^q;@!Ke@(!P48Q|"
  b"2l?I2*AD9zE9S%X`_les*&9k7S^7XtKY~Boutw6^yjt$l{Vcu31unL{#IPj13*Mvc^*yTY+tziW#e5#Gd*_SmeNN9|+P}#&`7!-o"
  b"e0Jpf^SN1!zY~7;Hhp$}_g;RF>m{v4`h1AO)To{&`i!vL+lNc+0Dku?EbZkmjL+fq5+~h!{?6w|{hnH}G+Y}zjx|VHZ>d&%oodDX"
  b"Y5i<U-OFGiS2!WAAu+~)YiUJY>cW9uPtVm=lXCArRg=Pfw_vH|KJSkiPcc8M^LdHaHN-Mr){F6d%6qzq=bzTucwR{ulYj?y*@w#+"
  b"S@z-mdUdXca!>i1F@teFlm1*@tJRu;s$;ntJ!9anCk$NdcVA9D#CRq?+%K-yZNVO2mW%QI`THw9+x&M7c2(IAFZK^bpH}LR<I`%H"
  b"`r754fPt~^7`(p`{SS3-8N6}q#~<$L=l8(WP`K84*(?VNr+M7`JF99nj~1tSNI$n{aOHxJbA5X00n40BdIzR;yZ*dit@FQmALw<~"
  b"fP1Lx__8KnCcHV<rPJq%Gmpo+%l!yrRr_>r{w#*gL;CX?PF2I{;kx}!d&=9d(^-el8HhtXEl-$C-Y4_3D%Xzd9tv~j=HOCqpnbo!"
  b"J;EF~2UW-8wS{pg=6SJoA(+dL@8UlF{GVZYt_vW({Ft6usb?OhdWOIy#{FQM{*2o@TY5Kmwo>?0>D>x<0Pat0@0PCRX*j+6y)h0v"
  b"4}VLallG1Deh=dFd7a*q27G6np+4st^nS6SFiYV%jc453aEYlr9tIVT6gc;A?U%1|ACGG<k~?&MA9Oh1xE{6zk3{nd>N6>xi>8i;"
  b"^NO#0&-4A5_N-DrNqZW{h2l6liZhMFdq{3ht=8o5aA6K{-ZKbZjCz0jocbI%N3d{;3igF@$cwtWVgAgV7cN{pUn_@;f8=$a-to)}"
  b"dC%(`y@MJ|3HFrH9IePRn40NZ<^hF2^RSTnZSFIvzU3=F7iO<c`xMFV%4;tDo(+0`$usgP*L)e<No%6U$+_YJWKIsK<v@+uWiB3p"
  b"i{taby6+e<k84ayf%j=SPa00C7LTxSN-OK5IwzO7r4lY)ush9+ykM@c_v!D4VQAq+;xj-0+q7<u@98>rQy(f}f^g03mSQh?wZD)&"
  b"IOCeL@LV!iH@_d6vw04VOQ|C=r;VB2kIxnJkhh>;<8Vx{uU_%lAf^QQY#4*v0d5wvuY}-0)7doEg%9ax_NTgV+&gl=|C;`sT61}i"
  b"IrrU4Je;}*HO?qi8^9W(+;hdg%k~^oZ*zf{Lw-k|M{@ijihqqcM37_2_1U;)f}Bjt{)lljxR*!b%f#H^%m;*cnr6=K?LE1<5v&Wb"
  b"R)E=m%rhftb_iy1V$WS>HV~Wi=nwEr!Kgt{%_D{Sq-#B;m>JB<hs-!jSzq`)$20jY;!9KK#d+ONHO0vNM(?{9OMFni<F(mT**iR3"
  b"No##2%=KnjO912Be5Ge{o~xpn*T_AX-h=IF&26;(aj6lgd48Ekap!T?98j30g>O>h;?2Q9wa#CVK4C3!vL-C#%$v&f2G(LY>(uHw"
  b"@l*Fn*mp`e55$rSU!KBj_L;}LNY8b8Pj>(M1l0`OQkSB4#?%Xbr9MoW1x4dJr5}G@r@i!Y4kFIzA+Curmb}k$^T_w>edK~mLGYdb"
  b">8)~oFx{`+G`E|2751FMxThB1;jk>?93CF;_;n!l3SNAS!=b32TEfNv|M2P=Yj~rj52tijxJT9WHFz(~=kV9*JCHcd+_MxfMlbBK"
  b"$M0XO`*PNQ{yOsnj*o}o0MGgey%^OOYA~~!PEefjrFV3k@umBlpY`@s?_6p1iXOCJ5X3qSou^#XN9j5XCun=Z{x`W6`&Q0~B&@K8"
  b"SK#`nb}k@p%esZ{I>T&A)JNueU#r!%a*?H)(^4z7&Z4Y33I!k6ucMGPg&~|2scy3HQpz3z`4a@6%DPXI98&l@jO*osyH8<jnx49*"
  b"Dei>9USa4p9RtQ@%I8a5(hhS+ww9(aUcBdev`CVMSkfbDctt&Ut^#Hp%2SEd=SVyitYwF55znehKOE(4gE@VV>34YW|5nXrS(~l1"
  b"Do2fK);oE8C%D;#6%%-vL8C2UkeCOonYS1{Z)#^;buW@Qbd;XH@PW#@jNG3d()}y?4{goes}7?$9hsx>kUnRB!uiHtdg4>UdxUFH"
  b"l~%U!mnCl$s~1fE?3eXWxIkBR7uT;#`-+BFs<{VO_jkJXZQef!{R*e=74;o?-Z4Fssiv#WNtJcUcrI+Ou|4*CQd%|5?5#Ji4Dy}c"
  b"foBRlo8Y?S?qA^;P-ieRyA*3gj~2*-zgv1=3%^lw&y4R}Hx3@=Gg{saipTkO97sKD=Iy~gMADMYF|Vt6#J!w&=y!h?t980R$7oHn"
  b"=2|(vawoq7*O}0p7uBP;aN<|pb+`C)8??8U{q@3oEw5LknR8>boF5aVh0=JzM0gxf&n2((@3hV-Ej@VVB5wJUW_fdCjoP(L`P6a#"
  b"7(!jcV{OxZxUbZQ8t*lXH$pxHgEtPsY`L4ymxZHO{C+5op4H<EYtw6b8Eu^xIZuWhrH}MJWxg_lOAPyTo;{@Jd8JhXznjx5o%^@d"
  b"YTQc|vt`krru0@1|Mm&7x8nR36dZq-hi!x}k%aF@_!4S$4Kwj!T-<H0N5JpN7W5<A%e~a>R~F$-*n)LYb+Ol*P^--c9!tv_2Bn#I"
  b"m-X?u9+sN=9c%BQ_WxxV*2S|t>lrWb-(Qz=qzIm^g|F{fD?glv!PYGKyGLW(z$4zJVbbz3v~@m(AzC!9QoT>i$1dlhzhs^<_B+vd"
  b"E!XCvEqsCqKLpME0P7zxjsn+*5>IaO)``^MTl}-UItVRC+@mk)p@*n)l$8E)65htWTT$n=<XdFM+@|mOk-q11`ks&Z`%hReIFHv+"
  b"KBMsL&Y!LI*Ae><T2D^q2h{kilul2>W#u>@MSJ@_c|~!4I+S-MtYhK5s$im`cA(~=qv0!+b8)YDA0qhO1UFzjD;aLU@#A-TuLb{I"
  b"V@?g(j}zZZg$cH<2aDc;@=M`*Jx&`pH;<3=AoBW2wE8SNX2+x!I`6aJ_y72Q#u`1u3!yUy$*rHJeoliewD>6(Zp3@qLv}(>YT-C5"
  b"JdH(vsoq*Gj}L-Ir)A~n)p#)yM%hX0+UyO><YJw9h`X#`*(}!(v!(W2ocmE*1D$7oS8H0z`Ke@%HE9~7aWxAU#iF;AJmR!#7<<H}"
  b"cVMjJA-`b@_<PY>OQ|>IaJ27Xv4*~26pvDarD1Nw{)FL-*=D5{;JnkQoIrsG(gi#7%)$+I@0~N}%IfKS%)WhBJ$698SIe_0`6vbN"
  b"XweYhxnB(@gMFdLlc{#Tmv{d8u)OFY$LCP-p_4R!7JeC(rFrE^lzD$hbE}!BXluEbynm!#`DyHj>YPN<`(LNOUvvKdFh{Y0CsWn8"
  b"qR({eTX)l3obuK!{QH)?2a3m5^FP-3!`A9->`O=0dfYR99%sxWZZe*$n!E($-NkB1B)$aRS4#a;^Y{>+hneTW%}iJy_GxW@rSJ88"
  b"s$a;Q!xk))^W3Iz-0iimILncu_`-Ph!0oNDf2R7-TV}s#`a7v_)XqmV+Gz`B1N%IvCy3ypw0M1R8A;mwMeW?yI=c?Q?5{9kYTjPS"
  b"{4n{e7k{;~f4vW}xi22BtTuNt!pF+v5A~j&*LXhNU2A)U=QbNh6LM#%v(U?*^=cC&oLusQ68-OH^j)`VSfevEYuLVbf18n)Qmvo0"
  b"8pcqrxiUWsYWB7DRja42nU4Z8zqKCmWX-m5==5*ENAdKa4-Whu>d-Zw9IUpUnD1yZt0LwBtyo%XzwF7(v+&Q${@joqzovM$5~fzG"
  b"XIgMI<@%YW_x0wxX?<)sZU@$bAPnHbYZ!iR&1<;m4&ZgAetq+ve#dUAtEsxE<g`**b8ye*e3fx;o9lAPQ-6D{BkaOYw))?00f%WT"
  b"^cdP%H<&Hd&e7@|eW%Z8vtf~=fBUMc-@L$!6uOdp?Ew2AbGNM?gI?{g)@zXP=@7jJDSeLx3p{=QLCmkJ-P`hBbG>-36Cn>7&;LA}"
  b"nOZL)omCVbtMQZ4)TR<wn&V-Ag1k5G+{gQubVhmS>QUZNnz|I{LOSaTwa1`x4^%xbiZ{>YQ*1XnO`3<_uHA>MzJroS_Y>f|a=wE<"
  b"0RzvoKq;R~>eDpd71n#|J>MpMXGqStGoR4pA>KM;)@IB{W&mmC&6>PIZ~sWm9eZ)vVZ9AFGaHIKQuC1T_>}F8ycuo(C}k?v_>Rh~"
  b"*eb7;(?8}Jqa|}5dR^lAdxS?v@634(hHA;A=;aA#(Ghsg(+ajy-Je^%L=`xTE012YKR3=^=sbGCBLioNSuks^zwebJto1i&@d)<J"
  b"t117EmOOK;HEW$y*D`GdpJ%a8lCYN7^bA__3b{F|<r-VC#t0AK=4?gZ+7)q4h<~*D+-UTfxTne33OBDUwL>Mxvx&nmWwdGZnN~av"
  b"V7*5Uca=N{B|ne~2kAeh^*3l-ntX|@yj@9O0C{x}*ZpR<+$;_or+B5Ub8%`;X2>G1>&$e%^Cq7goLeDy7=+jN+_UoZP}&@IB5Q}M"
  b"na0{>yXI%ZturL;`7Urt#5GJj1C`fHkBkpVlVjyaTIO6{?U#keHb*asdBl%*vS)+U7hS7+p|t6}vkfT^BT91=f%STOiT|p<ZV$e&"
  b"H@7iT2ONRl_R<nU9s=YSWiH!x>=*ss9-bU3j>}8&F+DzP8o$uO54n+NU3Xty&skvg;o>wUk(@0HUIS~dAT4B#^B9`tCDftky+VVb"
  b")N+aOOj<e{DtSbq=Pc(5dh2uc>YjpGQ;!_(NQ~C&VT|(?EIBBu3<-eclzU0>P9=S+$G6O?HQ+EkIFH1+pN6c4=B&Ah^Oo|*t>AoW"
  b"Tmtu;-dq!nKTnkYHOdd6_=@ItxYU!}OjD78N#es6?8xF%hI|;v^9Adg^4|8CKF2a!Z0QL(E}<4P_v9<~;HyyBbdAf`!F!9Xv$(u^"
  b">$#xG>Ql~Qd*gT^Jqz|2xA2pDoV%speN4~JqGz2;_rdABFivIhY?tut$lOAhe`Cp%!FVwA&jCD0$@4JvPD@ozd#PhaE+|@CxE2(("
  b"^M*XMmR`rAg|KSqdt?+^{4FUA8)Em-8h>dXCCozC+B1UUPDnmeb9h_^@#G}#a@Xt$Pv#iqc}d|&TupuU`kC@P0LFHuGuQ&{2bJLg"
  b"b7B#nwpkOWsS{fK@uEGaTD1q>dA6iqzL+PT@>P2A%vNuU<^AXH^mhd-BzOW5GX*UtemYx^e^;v!AJ1MPnWOwQ?m@#9Ur6ICTDb8B"
  b"A1ao+PI0Gdo{5(8!!=6)c^}y0o#Fa>^LI6xe3yTMlml(S?`oba4LQ4A=LwNI>ViS-ncO*?6Q6xXzSFfzJ|pniM`ZNDbM0|+!VS)I"
  b"!297M7g@rLC2u^`KQ?Ja2n|%V_J{9;zy(qHx>r1;S#KWBKMV8sDBVz*9rc<W;2bw;-;L<EJ-&okuU^yampyY=(Wr8HHv4P7X_t)A"
  b"nSE7b{gD_C4$Ak1!c<@LIWa6*A3CpZc&+~O=I*p|^tH1U=!;a*5QrIk+<WQ4ayYFm#eL(nws=<fm}dw1vo<t7&S_3LPiKcdO*}i^"
  b"Pg-}DpNKLtO#DPCBg4Wa_hu=XW{_xamOKPB`c*4evBp(lJZmpJO`!f9dzwHDbU$IB+X@D1t=VzU!qslAwL9VMc+BT0<=rIJz1UNN"
  b"^LNgk2-J+1!78d*?p*Hyxph)bS0vZ6<}Xm;``-UK<aM6=X5G8mtG3tZS%a}FlNXxRZ#)|F@znTPXZ$^$&jx)C;|nm>_X79ZqBA6N"
  b"n?kYDp7}u3d{67irR89><^;{;k!r5_DLo6SzsUUvdz0hbDBMG(dSpDGcLIlj^O3SVD{kFc_!trXH<CxWGWQ_-{3x@eq9^tG&(_Wl"
  b"MQ-}V*<r;R=I~{S^bOI@3OxPf9C~yw*HL?36z^+pF3{rNOMPdpKlv^5`IK`O(NoS+U*x_T<k?qqO?q-MFSHNob0{t*_HEL<FBIn("
  b"Y9((}znEs*dB1;1-)Vn()|8+9VGnw5X|}@UJyHErjV~<lE5rCd(S2{EUyYyv_4AO^yI-9FAs-+sCzI2PdgfMO|KR+|nmuaZ@1XLv"
  b"G#)kiy!ptvKv{ozn*H|ls1fr4%G|Ez<E7!}Vz1BVQ!nK4Qa7)0&ZiL0@me#-6*b#sR#*C&ol<itz59~xUeZxH_`Ukv1%fjmc`0f*"
  b"0~#+mEf-V6N!H}rY4oQ>BS7(S@hsZO9jMlD&?gw?CfDYo9&A_Zrzl~(g_A?gOKzQAEzPVVxqFmPIf*~;d|Gu*^+&o6;1MO_gLC;1"
  b"S}_w!!_?|&-{Rp(dE58!3#R-jC2xCa{#Vn<YHAMx<8bHYwR(3&Wd}n~V3PZ$^aBPs@A2!9=fr2<Oz3lPgtJE_))e9sp;$ZB{9R2i"
  b"CS^oX+^y;iW+qP!YmJA`_#WOGmb{vtUiBQmLo>VSsn_w&I|(nGCH5TV_BJbbAWBPE<{PEHt9Vb5_hb%zIh<4FGaO?^lTP@Ig>f1>"
  b"OKlW6)3@faIrAo2j}ix$c%9ejKCRP-lBaiQ($8GwKug*0o~)v3E}IgkkT_nH-@hl5jmr>d@zBM6H1ut6@u|{sc_eRBix0w8o_PAq"
  b">^(%yUAZ|?FDzT~?X-9xNb`3%lPGn1Z;ZGlOTNn4Zonp5XLXXtL=;c8AzzT3F-v+;3zkRqV>iIDU0&-!S$1L;WMmILx7P%vbtrvi"
  b"pieW&y%0Rns=5!s&ta_F@|ya{b@TmVL-C+FKhRnR6{l}_pYjeOed|y@*e2?}Vm-aZXH}EG6VZcM=LZzes`TE}=WBXb{EW9Cw+iPo"
  b"=5<@kXXNsrCvJ32_wCBwvHBFW_Uuu)3ErNr)INEwM9kT7?oLE*t2C>%YSgVdZx45Y+AHVKyP$oT<y*GQ^}X7c2>p&VD^H7&SoS;I"
  b">sdH4l24*=&#1Mp@?obu&x(hQ)$>f#@0Gbl$v;J&l{HOeckdJIvC=X(<?eIpy)V4wYF<GX+8=pND0*aB`e4#$&fpouaUqTQ(|B#D"
  b"@C=Lpg~XSoG@>5AIZI#oV9<?vJ%xJeHX^*w7_3CB%ennQtC98iGI2d0hwW+SfD(@*%1@4(ZT0Yz^X8*)vjt95@n6s7QSklPx`^}q"
  b"Hfl7)oSW9XVhU%s=7)H2cB=NOWr%t+PYv8U)yx!Q?3`bLHm?W!B6~d!y`H!=9hOGJ3;E|D^MS?8HN2wt^lob~AgxE<_TT&3g*yvp"
  b"E@id~_4R+&OOba%&2pM+L&h%y^Csb%Zt#*+WpQRsuEH<6iAw-I-#r{8jnAak8=|H5@^WaSHE#-@-N91J{d6A{VlTG%;;HLnjw68m"
  b"7POqzyjL^16QlQr<c~6!Uz#>6ttGFO(s{S=RH45B_Tz%jMatB{TqnvytR;WTF(X#{<w7qS>^-N*X}$1MfwRRL9<{&pUp~(u-qU^E"
  b"8NFY&#N4XqclPX+E!@Fdtl<tCYH!Zze@^qB=NYJOJyKYn(l6OJA4MD*?aUebZ$Zx}ueXzTb~&dG-ohb`@<ODvK2S$jaBJ*wubGS0"
  b"JdwKSxs99vi$}dC!!F97-Z}d<XJAv=4G0Sx9`E=)yf*Ktaf>*dq{bU;;rK}&K3jnOXzpY0{)^(_K)v?INr!sY1$pv9qjZZ}kMCO6"
  b"JI8_7czM(^RPvrs%OYs$4XF2r;->Xji;dbva~=)8msF-?UZ+5}O=`a@JbG0PWH}2)PVJ@ssMLP$8VJv#sD32x{Z|-au91wKL{Da;"
  b"g^Q@DHOG6AwZ4SUP#69cp7~6BPt`k8rN3?UYIDxWYrJl$$HIFx<#p)c`GWJNsu{I-AZu|GoY(obTx_=4Cp6!8noHBob6xXJ!aPI`"
  b"Cy?`urMOg*HnXbH81LUj?NZe$GI@_z8QjokvdnHIU4nFOShM2r+%obUuB~ftmYLQ2I*R))al&pf=cBSYl)n1v=Uv-ZdS_qOe50eW"
  b"Snd40g%e)E72I0p8ZUs$gXQw0d*_x(9@bcQSv${fky}Reg63RD$;%6`3(1qh>pvFhQ*HGyC}$w<odwTCm6w@iwuisJS0~?t8&3Fq"
  b"k-Q;|_lAIDU(~glJ&C&KHEx{b?PZyH_sk3NWL;96Mcf-g4TQ!MMY|tI`@Qa_`5mQEQD~<(k0+nL<CPa^)-`W3cVrlOao!wpFQ=ZX"
  b"r3C%7<;-a2d2?Rl!kKr`f0Q0(3u>R5k9Do?w|EV_9EJ<80W?Rx#q3VPQ|`E#GO8=DuzyY$FJUN@wko3k*E}0M_lCKN@7Gwoy0^CC"
  b"X>(%UE%{|p9<;4E6qB{ul*jJn?^tI4N*t}bme85^ZORa-)sC%Ru)BZR6e<q|Ek@1F0;0GJD7P=t<B!y=LR_`x%YZ${VLxSA>jLl6"
  b"o#jrQFB0FfrYorF<)`nao>f}7wwkQ3Rvt){o?Fs0O8TMR8DCbf^Jq>;#90mJ@$h|$;6hQkOjJIx#5MPFnk_R2FV+SzpN7nhrh6MS"
  b"i(vN{MgCQo7EZ$8DxTs!b$ez^%96Fv+EW=k6{`4<=WK@WeW~R%{{P(htkK6<W*;1fNZ?{=vHPnUisC(R{(Dh=D<r3S(kN}m_mb7q"
  b"&B=GJa?yHaa2mNzO?-s%PAE7PH_>ot*UZR6n6#yEo<wO&Yx$6^Uf2?5Qgm+=W+KgpYg&Yimpx})#8QuyQ65b#`5s08$a(tK^q@@t"
  b"?(*uga@&NO*3WBGW>#UokHv#qn~ec^A!=@5r)&(X$Jt}<^^lj$?$S#p+_S=}$>TWD8vV4CCE@VoRC&EP@{e2k<<J_I(|L2+e`gI_"
  b"^}3$wNfLKEzeAueE9;-r_fQ#0oGzk<ZL*ojo8}CN<M*%Cec6XTf1R~G<m}PmJ*W0pqBv1_KiU$$TN+Lacg|IOkZ09jNuHnHnK#9Q"
  b"Q226@xeJPZPLpNSGu!pzECikvX8bb3FPy`0Fn6WqA%S@rxxQm_nlnEtXJ4kz&GlpM2`BDvt~XQtw8DNaSL+JbrgL-5Bk(1y$CAZc"
  b"$}%6(X0U+gf6<RxvshYYkJfX(*X)tv&Ive#$oK8-buP`PsI}VSaZOzBxURM!|ET6UBlU85=91r=?V;lDW8kWIXJ44BB4u1@JkNX1"
  b"6r;V~HJNE#ZkVNZ1hw52J|l2Hyc&MFr&pfEy|{9<JS<~=SaT0b&8s7MK((1_i^is--^I<d*14G>_l{GTZ`AoaqhI1pae+v_HF|$N"
  b"eCu_MFQ({2FSt7eTd>S9TCzxc@KLnB4O*Y1h|I}oEYpflRr=%6vn$#I4(?SFHc-tdN`G$Qj#+gDls~VOf$?w{uI9YZccG;(MxImj"
  b"Ol6uufxOF$c|gq<0$<<zbynE<8qc#a4vz$y^(~Xvf;nH1D@xQZ1EtHCywf7`8nA}8%xa>t8fq9M=SQaW2wiJ^>aCim7Az8R0VMyt"
  b"<9GV+)C*ng^@<*u>H%4;ktYk#`Rv!8oCuEl3g7FRXR*Z5;`lc~zQt=VcRdO>^ZF8cynQ-wG(!FD!{_)!cBMDdEGh?@J73|9iNH9>"
  b"v#W5}nZ1hAAE`Y;dV2a$xMGw??S*fSLk9=<l!)A2SOeg5T7wsG{tTS&!%qHQO?e9x*Obc>uVqTLa7sKLJ~gitq&vC$vq-gHKIa4T"
  b")8_VG^yZohdC<LbP1k{3S1pg|CUYN2vxT`0mVN@xR=xOllLpeD)r!tc>y?X5WCwM@YPEjr1n=`A2OH*0WIm-jS7aH>RnhqOSkK+k"
  b"b4%xLtA7ce?_rM-NrRkm!|(fl@Bb}z2(9-zLJOtP!-nwJYqK+gZ#(XbTz>C<s;NQ!Qu7>fWd}*#*HoSsHJ3)&oLauRIt%4>6YjO*"
  b"!hAFtjfAI!=rdl!c$qo<8hbA8Pw&YlU=Bm-&?s#S;SCw3D^h2hTC%dGHR0t?&zYxH@V>7@_H`f5bx&(PmA4MH_L?4#Hjigv$t-&Q"
  b"HC)t&mRZo8{%4uflJ@&6PAhdEz2}*9A78I$7@W2T?=k;LO_rbsZ0eJg9B_ONsMcE4>|WsdsXWsv>qV8bc<XcA>Q~3{z`TAH9KKa%"
  b"x%=x`ZpN0@f01`=>+HsI9vXdB&HOqN!|s%m7L}Lxv^nkldB4l+;`6jmYd$yKw`K8XTmuc&v2YHcuU7FvLpT6lYsY*Y)GW598LDAl"
  b"@E!TeXCN^ztL%a2_ws4AD%^;%uL1MQ<FxLN5%+WA92^^Qysmp<Cm+dK_C(6V)3YyXyd=kcG2PFyFHXGX5I;!=?#Qm)pSllH{8AIg"
  b"_!^h9@QmkLs~R0r2v!~D*9Wj_fd6a+Zs1u*Q^OcZo><o4XI)zQS(pp<eCDvxxnOvXtL(W*?>+@j?8te0dN~kKH^$8gu@?-b6Uuul"
  b"*Kbw!-Zh8w6&^Xt%RbLs1W$<L?u5CE8m#=?w$~ZWcuweElegZ}ux>(~6YAX499*>Yx#>NuXon)QXteJqSK~2Roa4LlaO$s*e-4-2"
  b"&5z8v$TNs3GYdbjv>y)N$Gkq5cQ{|<;hxpBa=xEK=2E2nYmx5t`t`8*{eO8=+f9W*X=v~ldEaF7>*YD*Y>uD^uL%<)7BiW#c?^iG"
  b"rUF`#Wo?KcfM_8G8)XyJkg;7sF+GSwmj>GB>$VapdWWPiL`YLmO0>CmYcQ20$S8wVO|jNobO#FiC?SnS*!OlE(m}R554$MRza~7^"
  b"YZh7?z(o?5n1N1MxQBPRQ8i|t2B(FD_PC)5?-o$ra)xP*rqVMW_L+G1Yqil91RB%dN|C7-Jp`GKY0S|qf*`9|Mkao9#vfLKWUvWK"
  b"5#EgV{c|y>%o3c0<ttG(ckV};h<io38WY-{L@!Txhaz~l3anTL$(4{(mBCg=(^)Y{$}_BxOc*21gj<M#W+WY5?KM3HN*ckfHn=lV"
  b"B#Hra2>#{0XP55FWBSZo&s>~|r}aIqS!T~u3vdZ>>?ZPDkcbzSXK%fiMR5CmXggm$CT9#mw0i%vz4H4tU`U1t)V?#<Ge;5oL0vcx"
  b"L0Ksx)b!0-kXs7KO8dy%0a<P`V?!U^6q2P0>8%nl!JtMPx{=o+6~tT&eZ`(+diHx>5H+;))wO^pDIAhAV&Y6WORp)_=1^dt$?Tdw"
  b"Olj1r8o<H&2!@4Of+21pu(IM55yC1f8J=4soMD-jkOT*H+L{y^ComY+0iKT*q7xwFHXDh7;mWZk`~dY2SD^wx49A*_I)dez1QI!{"
  b"g)?N-hG9uUYh@Ug8^36&v&y-_^Z_*jL)e)C#i`L@6E#u1fP;qwr*h^lQ3B11VZKU;{V=b&_i_JwHME9WQzQznaJ*vTy(!@V+*uYd"
  b"3#tZcU=#oH4wm;Vomuzb9T?6%_+$+Im5Gk0+0fC_Yj_1Swc3?CmpSqZoU2P=O48nA3Qh#36W&l#j|rC6$eAL7T8%ksct-Txpw)b`"
  b")=LQH>P=xmn!r&kT#pPJrO0DiOqmP$5yNwGy}w*+w(0-B<a09BVNZGX!H5KZf_PmM<|`2bOR&i6L7eHR4OTUTz#u$Wthr&3S5!E?"
  b"GZZt##EB7%v6vfWj3kBEw$8UOPMCk^I}tq5DnctWO1w{SI5TBJE7buKKglz{jphK|A`CTB*w-vxKkdQCk3*`fhQ(Sini+Pv9yAK6"
  b"C2pW4G=$nS31Vy$7NQY&z+ecAKnuS6C5+{R5T;88wxGu`<AlaJs{1UK>TSsw;#S;CEk{KVI$oK`Q~Oq}zo^Y4zk!hpzCV~((qd8>"
  b"#kaK@^k`;E3f@LFxRK(7)J)vqEc!8j#x&2|PCayf_a|Q1IoxJ<;vPoy;~Oo%q_<&=mXisw#*80<@F_AxQwTNU3}hi6;mRZvnh)1-"
  b"eQW4r?&-gl3z2IQWky}*Mp5gT5ld8O_?D1LSg&eKC?r#AI5#6gm)VfKa^7tJ;XAFS_aaBi8W^O(Cb{16ftd%_0wVG3IlsH#Q{Vcs"
  b"NzZJ;5182i#{<0BvowMCa1SsB%k|{MalD%*yd^69mz!Zc1nFM58AeN}jWoxonGp5nj$Q=n8Vql5F=ye<c4~IT&HYO-^V`IKz`OxP"
  b"*q7NvxP%f!VinMYC<{-&#`E(U@2i;y2ZjPggu=6Di-zlC=$osdalr;DRWsQLt~(RFrV@Nl@7Q>5BGG2mNU|0zyPE>_pw`Z6I){VD"
  b"IPt%e!%XtMDr?tf3^esj(k#Fl2*u&o-gC7xejUNj4>gsi3?R#A?xs3fqc^T`N2#-4c^0JFaRB0M-}#DbP@!f$hfd@Evlb%b;YUZ|"
  b"*AZOYV$x*g;$}Wt3F?$)&0Wk^1)S2t3$V@%ExdqeKAH8*(1f69I1E(JTxR9eJ8jXTdvydFo*S$qGy#j|058JiTEL`7EdJwEdzr)b"
  b"a9v>y!HwW7Fu`3U&w~n*r%ZWoW?%$DalX_2MkY41)p{0A52tgg)O~7wnU@Qy<$gTp`^6jQS2g(7utaJ$g83O^Kl!iz3B^@WxX{R@"
  b"m@w<}jDQPBpaTCm&Cr~N$uJ-|-;)}T5!aU66Ia#ZX;D4<t@~b}K3BUZnP(_9odGpp)yx|;SiysGKfPs0YT3ujO!W1zBKH+8&{N`N"
  b"ab7hPwl45~&7ax2R^|*H6SUz?c;Q}w7e<9~NEj^UW^g=!-EncAF>g;?s0}`gEWwytP=i#sZEn53!9dhKL*Z(`yvIGJ=VY1rSh$K%"
  b"+n4I>gJs|1v>><kwxGCwHJ&QuNnq1=IG^$OlWBG4<Jy?&zlZc5K_4c_k>q%VnqbskvnkEqU8{3SFSr9-(o{2#XZdb=|D|A-RzEP~"
  b"d0_5C3!l~!{@TNLB_gycd)aUSa&UHm`3DX2zup>xZhFne;JY=|zi~RvGONk!$l@=i&@`K7FCJc^M^{tpxhbxNWHe40@y?|Wn8Qmd"
  b"l9PDB2XJ~xp>-&Fx>)fR@!6MJ6!<hyIILCg(=ww{>h>?*yQqLr3(tq+CK`E3S9>CUza*>*?-SmzmIgCxR-a8^=%R7-=QKa`==PoG"
  b"0lN=z{J@?XOiR7`zoNnP)B-IUOzzC~>KGe?vE0E7+<qr{=SA^YJi%AdI!vmz5_sS$zI084$?y(Ij8=nBQa<Jt{QXD!gSUpuYqX0R"
  b"FCeZL{+#A)@0(7%MMLe^d$z*yp@RIvyU$h>bp^|{VSI9%y{2(+O+^>inr{%|8QyEA!i2PU3C7f5KQ-Q`Rg;XhJzVIQvPY`Ur8HP!"
  b"3w{<IF6ynF7%s@5shOl;T>~b-o)IngmE*BOZ}J|RItO1|#R*dAcU8DChi6aE2=<7le*e@*sl4&anfp2K?9Zjc*W$;}zkaT8P_36U"
  b"HDk;?C(9bd+!=|3NogyK4=)!K7UA1s<px=F(_T$-u7w{{{qYxs*m>}#2>!d*8?QG$>k0g(^uU5|@?j6=_MC?a;Z1n;z7qUscer#-"
  b"L%m<fHMKR<Mp?g@w1~YtV>NzE8or;A_oLEILy!FJ{qp#g_e~~*wwx1@^8sz`TdNCa!rs+hg+GPIqVY53G{L<*UZVU=sdqc~!!>Sa"
  b"E6;1hSJLOb4JZ7t791MQVX@{0NIoyPR#D=G1FpZY{-XCxt%jutXY0AX*<~K#X1RtM4eL6A9$_u|P7n68&$U4V?$c}jhu>>$-WYd="
  b"alXZ*wg5esR$f)B|3`TTO5eitfa<!0>u>Q{TKJrqV_dGA(kVIT17yYw+)H|A%vk;EAjT_s6nMG8k@aA0)<WsQyuMHc8_H)H=TngP"
  b"(9BJxc=|o@A?n=Vyr=S6m~$*R->JZBb$P{?cVFwZ0z7X-p0LI1uu=z|Ggq?b-s_05r1vMtKabMzYx0Ef+1ZkXLijJKdMHZIRO2^W"
  b"Ik=58!s_`=acnd>9K;z%=F=#&;8$lHgOyo*u0pfsJo&+u`a{eRu4O<(`8>FEngKlZ+PP)bF>7*1rF;p|>m$9dpAK)##_S+9uSly`"
  b"x9}t*F^^g=r|}EDrPq&@FBRdX=HW^;@Bu=6ay@xby*%qH{*o@=pL0!|-r?P*4;OuI54{;Oc-4OO#QVISn~&bgKQr>{)PDb#oS$2H"
  b"OU}hP=k&GkoVR++YPjZDd&Kn(UhR>^2W0L%`$m0~OQWj6_vfC;N|_qiZ}y#;l?3D;s61V*yzQ1VsYjl+*1sNNRgqk{8VCAT7-ucZ"
  b"c028PQ5+mA{{q&Woc1NxP?0!JBri^*^`<nF8h(P8KO3R#FJ8IjJ)!){s5-s$l&|2uvSe$2%b6agZ0*eJ?UAkBX=XAD=51Nmwf?&B"
  b"7O9%5U?+Qo#ZmJ{j9F^(1<-q|!jL~FKPpZepz*FFvYDFBU9tcF<(dggdP9tVh`8eWb+2(#F4SCStk?IWG6$Q5H}RV8MQblz))V9P"
  b"Fxxy)%Qg38Nr!o;q|bUgERKwq{y}peq}ok8ld$r7VC}2rAkVozYu=^*|DN{KR=#eW`9J~l4KGK;;u$4rF17PiZQZN!RlT*3b*=7&"
  b"IXV>Q7S_CwKW?2Nc(j(@nW~|#YSLONvj@X-B5`J(*B`R-9B-0id)9h^*%j1smvyDpV%BB^lAp82%fFUs9Hgmh(zj~!w=iB#&CtEN"
  b"Oo6AX&W45h%z|Bd^_iR>E|qbn(PwJ7XklK7VCK!$N>(jlkDO$!=DCx9QxgwQbCy8Ao`-9^Pv_O{I7eFY8#Gv>*0-kMBcBX5QR5}Q"
  b"1Kn-De;h|A^EM%FB4rmm4ks_^a>ljJ&NW$p7LQ$gKFl<$X!eoM=X3P=>&d#IvNE+=<_DnLenc9BmP||yzc?t@wptrvuNT2{`idhY"
  b"d4+j#Tu)AHWZrqXAGN%5OaAp-b8_i9ak?5wms@=KBfYO8uz*|TbkC8IX|1cg{G%D_sjiuh+UvAv%X|5>Te9q-_aXGnu=rn6+(e`Q"
  b"WvCa2aQ23HB6Hd2HBa6jqTg?-wLIA!+<X{n^YdAqGrh8A$LiHieWs(9s`3}nOkADe(Srj*)#(&A{&pNVJ_y#qoZsW}eaiFh>5(Mi"
  b"t`VLHw>UREo(Q!}BJSK6IaQOk3u=9@vc3$S2vjdQ?Jc9{Kk6B*zC$XV>s;Pl(rntop~OC(=f0_NZ<Df)h_lV4bAec5es&M(oY<eP"
  b"$?e-C;ZxfD)~I_or_Ma$tgU!pb@L?jV&6d+#*aBCD%gGZOpma9O`F%om2UcbSZy@3c#WPa$ghF(dkg1Tao?NGGB$9mq)fm_?~+RP"
  b"_xdMb8+c|kXP%~ni)+0#0(!M@&aG8*RmqtV`vFUic3v-!cXD2?2jj42X`izw^8U!oj;6Dj^a#KljN-ivx$3F58tcRgmZ9=;Z_#C_"
  b"bF|a_c+MJzihs1F57ltddY%i>8W+hQ333r6ogFhPT)(C3gdR1|>EBei8LRYJ_vw9HZ_Akzn4R#@kQ?$-wHSqy2IdP_{C1DOBi!S@"
  b"^4vr4^qJ0uEB*)9H*SqwzlsMcnX!m{CbZraT7Q%pr|&0ZCn#{^^#`4gd&M2oU_>}OvBtNH@|%v(IT~j`SJ@JgUjH0Fx1}fW=o{zY"
  b"b4O(*Sh>eDX%@%xFY}c1zTcu*>*@K>f&~`cqN8uh{IAVR{@v-`yswrTPHTvFe|h(#@^YAb^@}~M;Ewoy5^GD#f3o6Q<Fl=;FOFZ6"
  b"|IKz<&-gv6^0lY)>os5NVK_qWzNQDk^}AxmXzoFzJVL7{>aDmFZzoJUy|2Tp89BE)Grbu@-dt%dpALI;mi?c?&Nyyb!@k-BixjoE"
  b"cxIR1$rc_zK2P)KRybrTKM{!az>JZ!Zy#}wVetd<cxT_r6Ntjx;oM3)LnY1xlGEJCyQcadw{E?L;j8vp!dqUE<K9i%>(#tOXU;)i"
  b"%$jG$Px3@-S;Jb4xy4Vu#y92kjx*FvSKbcT2M}_NaR#U*dm+fDD9r0mdR9oEamAm5emc?oIgMT)XX0|t>%Wj8ZP8ZWDxa~pU(yAC"
  b"{<>CTzblu~%W3mGIlWx=ZSGUPr<}5{sh<?i&JbKmtG%z~$3^S!H5%d`+?fb`kI14EGtInS4PMQy(x=JnOK9~1W;jw(cKTJmiPx7y"
  b">PyEt>50#MjLL1L^cK`vKxqy=ydrN#7ncKNSSvU4dGzQfBQrP*9+@s5wVv1AqF--)=HXm80atC+q<Q;k@7}J#q0kx~JUIqdKhyWL"
  b"x9^m7W8oo1-M=|;YRr4sO`d+x`!1brBj;#0-3O8{gtAyXSanbqxrql?`chBN#nlOv4<I+QuI1e+abXn~z``9?YX0v39P;nTSobC0"
  b"4D^jwUELM7Msbp1UFh*<lGYs5-{<eK1^usr8$t4r3sykwy%mn(vheY;7w$IIlP_80y;!ZE(mR8B;$Cdeb7p9I?jF5>Ca)!8{x%0D"
  b"KzT3adJ1!+6dHUjXY@kfc-DqqV)JK=SMnpMWMPHs(Ql<QjrM!;=8qY5Qq_H^6*s4N+2}JxE$Li7PFLAQ%1k(l6VG`VQkt%u%l&ei"
  b"HIDO9OLkA`sf8SNG7qlctQ_{F@Z{*pElJN{F+64e5`-stvv(sroT6uluVtS+obZ-%eedZ#+|}nQB<~e^6I*gS@VtA^bK<Z1%I|bN"
  b"9A5|4w;HaFq!oaA`Nz%ajIw5OOY@6bUR^DJQtG?#o{;@KwHcvh22{~-tp6<1XJ&tffE@M?*>z@4<}KzTQodM3uXJl4fethCYF{Vy"
  b"ybs1X1w5}jyiG#C-=%-n&I4-v^imVNr+#jn4}gBk>XFkkXV&BSCHdvdnc+q72S^MT-2+uVEZ1W_9_e$T<UV`q+KAqY%Wl;87E?2u"
  b"S~j!Phf}lEeEz&0mrIC&DR?MSjdi8f*Kn5pBeRqiFBf$${QWESA-TrB<n)QYQg9vteOeuSDDj*i>WlGNY}ay4g|Kb*-9PW&1dkv2"
  b"hm;usi$lXc<vU#y#ib<lGVJ-QnICW0E`E{7@!+(2+H6P5xxjf)fSO#B8yn%H=F-DeW)M}}7wRs5LRJg#h&z6z_qP0wK;0Snz86ki"
  b"O>ZdS6cV?*@R9Ob+)g^1yk@38@A!AM8uytU@EX(Ts<gR!Z@-6wCBF~zZ?#xQR3=I!Psx%uccF3K_&u1)tnZdyA3byStiDkdT<^^N"
  b"vS3V}zO|M+LhvmL*Q|wW;hk}5W}fPqTFpa8n@OVdin!oz6a3yQE=-w!7CeinPfdHbChxw*bA{_K3f61!T+TQ=$I<NJk!?8}J@1>t"
  b"-)0H99h?^<fg^~T-c~<qN?X#4Cl8-_Bu{=0&a$UBjnva{+`efxCg!~Ko~?48y?6!z^<JFUvmsZ&UB@at3PsJ1re~pi_EP`M;*SoW"
  b"#VhS$uGggO7dWp$bCqU2I>p@<_GNXyTEnv`zBKcFRh}qR{(I|LP5B~FIByTWYYmT!oP(A7z~yj6WV30!>os~10e9)13&X8-PcBS3"
  b"2e`dfT3-zwiA_F+E&O+lzZ0y>7(O<+e&^1Qsb$x<oIR0P=}($fa(%CqPo%~5g)><6L4f?$a<1NbR_XA?ZPp|AT*nstfb;0I@@>4{"
  b">(l%FZ+4P<!s)C$*9QQzD*H9XTTuFDhhizpoTZRGl;ZkX^%+#H89kS$X8#&Zopye%!Q?7_2^SnGm^1U9-rXIc<q5`G%s%K`Mq;g&"
  b"*UX;q>~xF#(Qwv*)K6>pe^Fi?7-Q39&{4A{jEO6?UY2u&^uXfsh&|bu&_CCr>$K#6dT@2g``fCGHfB<<HTsAs%m=O!>g<EL>j-b#"
  b"V9hqpU1hif7rZab*@YaT*Ypf6SthUbK3CS3Fy|KMyQJlkmAMz(qoZ<>x&F=T(<t$Cl{KGgh9S+pT0L)j;5#tqwbsuEW^}1IXOc&o"
  b"#fM6fFDzlvXHTW#>nid2Ykt<Xti4y{#m?3Gpg-L}Of!4lPyNI3JI}~|5BE>`JW4;a8*@BXn@`|n2J^34@n_hh&*69N#hoqu9)b5q"
  b"Vxm%w9mGdsG3}D+m^o>;<g3o@@6xG;3FXY^XZ3u)TEE;c*MjD@g}c|>+hcr%<2F&fNrf9p&L=PMqWrE^&JSD<evW(4QmdmPv)OCB"
  b"Rl=LvosH|wmV(?6#~QksE;`6(R;*`GO|IhCNgRTR*;1|za825(VZ~fCsA1Lk?0Ptt)V-xLfS)E#HOX5P{47iT&2b}Z{Iz$)U(;eV"
  b"k`}OrM=3RX+`YWQ;kkFImFLpxU%>IooO;(<ZX!GXjb5YpzJ`0U7q3I)6&%f})2_|JXOlR^xNao)5Ym3qGY6gZW76`SC`__52mYw>"
  b"RgLDsTYHfxeuiaza=mq=PMPyIMYF!D_KeDKXYw+Keg5oUt4+;+OzVd`r*EUz4-e1(sptRjZ;s~X`RxvQ9i8gJXg{3P``+y;&k6bm"
  b"%sm^VG)~bRWQ~rhMO!Q7W^3y&RL`?mbH*zu{NFRf@_OMzt>mqGjc8p<P_Lol$Vj?5oKL~|J$$B`mCP{Ce~vt>evsFLCfkDLEr?mD"
  b"^1Nq!mRpqFPVr^R%+QgA&gzw=^Madm_0Dv=c%LTRyyzdcr>snNMi?<Cl4e{C)_LWn)5--e*N|r(ACvc|woZq*ANEbXRc=GaJQDVN"
  b"P|Sa;erjm15&hJ}y~gM*2zwsNSD4ElY0*A@4~wq3wv>K`^N{6cOP$Y&Dj&d^N3-$zt6?3;o<B#b^^_*>yf)XZ%|m|rdZuOt7G6h9"
  b"!`sS>@n#omW^?$QZ_#)L&Maor0BiTm7Cm?ATX#Z^E9cb^SnvG^t;739w;w4v=_F6LM=##fpHrLjw*~ss?d5yV;`I?ZW(Akw_NJO1"
  b"!-H$|;ykzHl$1TlqSN+b<KDT@H_$QGw9l_2-(cAtA1AWcsx?ofp1i?ty^G#GU|!GW7)9j56@2v_@!lveE`~#TeuglI2zy%O{pcfO"
  b"S?TxYxk5xuF7XJ>99?ieZYLg}!1+^U=;B;ZGv9H-JaQj}wSm+O4R|M-c>S&Yq?9Si`3Ti~d^P#2+<oqyEl~Dg?V9vtiz)RIDql{D"
  b"U)<nt(1bgBv!-e~O(piO=GGT3!Jg03W_xsPc7sL>tnsYJGuzLJ55)D2c<-k?yeWNgO}CTp8JCg5`D9YhKRm0eE%Tb}lPp;R(HUKq"
  b"OsOajJ5Q!V=73=>mL_LZ=_7F7*Yf)WG$k(GgvM`S1|OfQudK9R8gTk%U#dK3C1-pxJ~T);Wb0WA^`lXm)E>MlZl164-;4ChE_p<l"
  b"=ibxX3wv9DY=?{AS>u3VUt_B$O8_rd#U-6PTl}Igm~==G$2HUnO}uX|U%k@|@JHl9v|Mk*Ss~QGt#jRQjGpt*uIZz+9CVFGIj8UO"
  b"a1;gIU6Zf!H}HU+u!GSfx%BZ@HH|R)_hzPYea1VXS@PsBar`Y#8)(g5%4=Hk{g&QU>#Sq$tcZ#q+1l&xdF!l*2z`PUYx^nMELUb_"
  b"FlGt8*`+zyjrbXA|97K?!p;AW=tH%*r8VzZ=~rORn5=kan|;s>?}OK?%9Kq~&bb}%T-Es1a$ZKgvYQkc9T%MUY5qs88M8-HRo83u"
  b"u%$ScmKk#4iWcti`$4XOKt{p(Ii2C(ppK((m6qAzEzT0_jH2T0G>eW#%bP>{+o%Qm{+DIX`ngiLFXm`U-j@-%Q%rqj!quPi83?@J"
  b";W~#i5>D&k@x{7@?}gyK*=4Th(OGKNN`*J7^71MAiCgH4$=O(XW~0vbF5j!=`MtHyCNQr)N~bSrfw7Og#{ZS*E3W!*A#W-q2gj3x"
  b"S@y{6MfA9=W|p_)+PO1dYO@Ce-_u%CRdtpV4v*_lvsZVpAE25qsqu*8bbC@JT_eu1`B>zdi|@_wtb_9@E9bj~hiJ`snG35#-Z5UR"
  b"@|eHRG#fbA5Rd746}<9h?Yp^VPuI1dYWD3RR<mT)i_WcWU}_MyZkK%f9`pABy|lrLxjF~gE$jS0FE=iq%Ma=I?l<awP3?hy>s;H`"
  b"n%UA@{x8fFZ<*nF%Z#QD*}*r}!u90cM`(W__kr`{+g*EVg>w4fy2_roN<FdJ$6w&(54m^ySPjjY3AOs$;`vVH(ZgA;g+nZOO!vyo"
  b"n9VOlxTo5lhV=^BqMtW-hKx9XG%Ih(qp0L=n>h;jtoXj1x52(=&D2;2s6Fk$<Baf2v--dy&P0<pJjDT3XG9ylA8Ohor$>Bs=J;UD"
  b"0ORmp!k_4_rW1(PMmT4T#p}9;FIDfQ!f)H1sYcBpGG}d{&O*FjX|x7E)sH#K^Yn`24ZNQsvS3<pIgF!n{12on7+O8sl-YA(XPD$y"
  b"&_k=u;Cj4Y(L&a)Q+cj=|EK!>$Q&gLw_4KDb)TW>{draUWM$sG(O@82jfXTptLXy0-1=HZGgs4T&ONV=SmQ${>2XkQ#6|9$$Co+#"
  b"vgh6va<eBMP`-}i-_;7AEoALndmkQ0uhZpbuk>(~G{(KW(xi;jh}jS4UqqcX-0Y{|mx|iHi+&Mk<0On@t<6T!?m<%KH#{RM8Sbp_"
  b"X(v9q+Ossh?_8E-tzOb{(l0P7h`&ON@BJ`dXUT^+ex!TwH|-aMh6~rlqxUQ2S<>sgt!bISUJE_9kCD1C1;%o9b|KFauith=J`Kyq"
  b"gBsWiF8*o-`{twY`RRQ<)ywG&TTgS?;XS=e#6EI<_lvJw<;*$ezL4{cmi9)tKT*$@no&qus+b=FYwzh^<=%aqM?GGjJ+SvUZqvV;"
  b"`drFO_kKTdXx=ufMLNsZuZP9&|NEPM;bU(2^UXm;4kUgdU@>3BkPg&MKGdG40s#pK@P;H3at%X7wO~XNp-{j$YGSQMo15>$;$Q_="
  b"o&X_&D~_U?d8v?-K(!LCfk_1_Gu3}VYU{th&!k3;P<_n}F?t)3K;W*tyPv>h4F?}#1C@yN!x2bXQ1E`Wo{F#I_c9NLhBK%(T{}0p"
  b"6&tl^BX%SNUQ2^8K#Dgtlai@*1$?fC6qIXhX?QdZaBg_4rZ@($*KLG@2{j|(XF5OfLA0I7iuszS-#6Zq_w;$YQ^1$XctB$uS&B;T"
  b"4A@W43J^M6Mx0iHN{xumg_KqRo@TQf4ty7iJ{34gfG&rxJP<w=w5L$Y>0Pl9%vJB}1S(GAObcO#6fx9-a-xFbyx>vbpe<BH;t7kk"
  b"4j`fgiH&A3gI7cn6&PJ>?plmwzLCM6B)Y-%t|cTyJNU-|&f4(5PQhZSxgCLuW2&DIl8~flFh`W2gaEj10)VRtfrbDtOWj}2aaY}+"
  b"!Svx&8#6{`8*MG!F*v$v$Y0D8wZtciaL&Ce%=vz?CaHigq4%A|0LvmksnzpP6w!I0-6Y<viTdCWCBL6z{f*8_Eno<PL!(UdoTRJS"
  b"On#%y@}dnO<_g>q$U=ib<X;u-;_&JkVMsC~KzocYpv6vtsO~kmR?uPxoUyvc98nYE6>0j)nRz;lw9J8bRuTu?Gt2w<a2VVq4&`1c"
  b"hO}@7dC=&W6J5L$0}YO7p$$N^^l7>8fI+Mg!LuBmwM+l|F@0uU$AmcLDiEO6cu5i>LQ=3KMC8c6rCy!z_^aU@u@|{;*CN{f<Ou;y"
  b"AyHh7f@?>u;5wSTNbJ8q&V0#p{?2WT=paB}5w^Jicr6)13gsb#l=$I!Jv0ZIf@Bgb!ou&<-={UY$o=v7J+<cL72?kjWvrwW*q^bZ"
  b"A{u_5z7PC2y@WG0vl=gHRMVSPh=@AO>{neVV<d~xL=J?7W0DNUC75vfGx6YQlWU)0d~dKR07WJT!qOq{{}CqV%3dfutlT=sZxL#j"
  b"_aGW0g5;X~Jn~!(V#N_bWD^PJyw1+1C-=kQGoO3F06@BKs(!|tgi6TzF_S~_9#)y@-vtDft7o$o16t0AZi|dnH3qbl37r*NCie2R"
  b"bWUhy3{G<W@G^=U{^8J^_zSPMR)M9*B(;@j-!fOI5$*B*a1rXNB-^)|SG^sF<^IGoIJ6pDL<;Y%LMgA&sp6V1`sbQpw}n8f70qgD"
  b"MWWy5Yo*KeDfZ@;K-#%O+N4^*Vx~r|d229~WxY%Nxh2TiJ2%oAxZL90gELiV=Kc;uFh7Zp0K?!T@o|can)ge^EXHL{hD9pc;AG7i"
  b"i|c>EBz*`LVqS2eCA=1|4T}8kSr-b--o=ad@DTI<_L1&U#vL(!z<n={4{qff<n{DAT#9-;ICxM^IG34ac|XPHFA3xGJ<A*nY+}lB"
  b"PD)LXKNFgHX@hWE&)gF9K-C+Zap2p@9Ixzgq)`uE*RbZnYZZlcw{W%1V)^_I)VKxMM5o{c`MF3z=ov@Y9!T!eIQRNKUh-@Vq2(^F"
  b"nkD!$G(<4a>=>WddnDxJgqSn%4Z0Z6)I_Sge<G-Sf72N@bmd98x%G@8P2Pi~Gi`2zHm}goQlAz<E2nF)VnSPno4|!1=DMjCKE|25"
  b"6`Yt0HG{%?h@01h_nB{3M8KI#z!@QN-^X(=nI79JrWFk=TY}p>9CX<KYYm#D9thW#k-Y3kT!%R0uDA?y7;dY>KC^MJ()3UYF4xxb"
  b"OyC2YWgH<_1Ai_PTG2h|6Ni&9*k}`<h2lKURfl*?!(cem)H_gmOKad+v&MuoL%{vI#G~W18>Ln?nq93YF8e6V{}#9qJp)V1JW(=p"
  b"L8g$bcKIV?P-$OzJe@^i9q$OM46o<C29vNa_TWJjR$BV2qLDFTLRFo7;eKS?=Joi`MCUVyxPxcjqD#qV%42$8c1qLl+-sM8thd<}"
  b"4mZg?N#Pv=ZTKA%WIjX~Tfu;lvmp+n<1acFiQfS0o*pv|jsq%j3$!6p)O-23T%O;{hs||}by?@NAOene*J7TI{Sm18T)GcZ(5IE}"
  b"Uz-(ieY17;sNq0)4D)KUJ*%eL8cs=_d+__^=ZMXpaNlRq^JwQ~<qYVdS19{m<V>b#D6XSMtm3ORQ(_!gLgCykhEJ5P7V-B){t(7D"
  b"tfrEfk6uE$7`{XkADx?NNO*Ru{-DNdxeC=Du4cZjppr_+)5Z``qB?6iV>*g|UH0e4ybs?k&jB7<eXNE{2X(zsyhrKmlJ?fX{>`QB"
  b"w9GIRK^o_?vo}U7o%3bJhPcSpeGG?NS<d?D>=-x>>YPDD&~!BK$)BUIifAG!zOz<N<oB<Wrs4H2^?{4!VGlGZ+`FK854o`KpRV`h"
  b"_$*jk-qRPtqO*ea35QKlb!ZEROXK~~QUBkSOI+EHv>GNh(0b1s6-U>;F0FyG{`Gm3Z2D<D0e+<Adz-OwjUND4PjjaF7F_)G8b1~1"
  b"tGm3{ZI<g=NJWIE%+e><JhfUh14J;ES6@bAA`lO!&JbZ<bisYe{gB1%{C%J`BR>isN5KS^5Ks^HrmerUnypq%*@YL#qygQIbAkGv"
  b"Z`CAo-a?$u(Ya5r_?tp(#H)ph)Cue>IstUO;rsfnbpjTDm$SxvdiNgE=j=ECjNG%ibe_xaz@K4#pO&N8%af_>4bQm;s%W8cxKgiq"
  b"=1<^RS<YAOjIp;SujO2+&8v-me`*il)OT*)(|6uYX9<aQPJ1ZWt7^TRrG6GMN{rcA`?$G0OEr8ftVyBvu~JV^-tUNOtq!F|H57@5"
  b"3m(>2*nr3P$m0Jigp-(ciyj|X+=qDj;F{Nw(N{|y;I8y97jZ;SICks2O4)N<&APE?59X3W53A>Op8qee_7pZ~DSfu!S<`*4D|zl!"
  b"ye-&ZEbKSii@#3lasXE(;}>5ipKJI0N_#eFG&z>As*W1xXkVc)|7fa*Ei+GC>vEWK!@1%09g?_J7hZA7HBj~7vxc~9YgWkZ;k1HL"
  b"UPBK`?GIP8J_H9Z8?^4l=Xx`fUujoA-#L0Gi{C%BZan!#H63uxFR6w@Vw|KFeps|6L`ZG4XQPYD0zH_q-gpOcn3R}6_#8M|!`dTY"
  b"oy&sK^4%=~mOX;8d->rA0nJsubK#Xr{5MS~H}t9)IRWYKg`SV?A-NnLj0<86kPFUM_-)?ObMi-@8y*iF28$>85@-&v(dZnJZs%fl"
  b"fdi(A96+_^k<!j;eBP|{p!f9qcFI|h*E1r3cfGdwa?RkItUiOO_sGJ-!k8_A-~9-mee1dVljbj2AH1FXhzNX#^$r5_FjMc%Y4xml"
  b"H$G!MUic2b<XiPS9<G_o=eMUmAA8&?{2IIDL0Nn4n$D@#Yv=W>ofijc-@`q+u|N5gxj^c&anCAw+>|h8s{d*5+TuM?g&fjKSpC)P"
  b"LDOI7ngNA}AF135ZEuaSe5luJ)s(xlF&IsG#Qa68N73@<yf|75$4~1Wt@SgM)`?Y10oM!kip1Gf8eOFZ7pHV6PA~fqe<04Q+~N_0"
  b"eX?u*R}q;5Tz$yQd9G@0sozKWcO&P&a2mLG#Dk+-y+tB>XH6Z_n&;Dk_s@OK*Ej(`oi_!stk;db9x?a~TYSLPKA;uu$_4Jv<zQ2@"
  b"gox~5NxvDLty9x*dVDE+^^A&)yO5qSa!t?GGZH=i1vc}V*Jrx!s0>uaxoXkEk~1>SZ-J`O5I#q0I<en}r0=(6q+_ihu30rbJ>`v2"
  b"_SKg2ANy9lA7Z%q#u?5gQUhJ{8tIM2_TWij?;<Ov&-s91E^Y4fc1p|y&Ps)6c!d*ty_#C_oEBWWyZ1BjBdYa4k$fl(Z@=uL!CH!N"
  b"ei_E|Uneb3gy%Dy?dH$Sec9`JNWI?jyf>3`snatfxmpc=aiu=4dVX8DfRI<9;R514fbt)rw51kYx?}d5S`RmI3~G66CO_Ja_}IEx"
  b"k7Ufer1%&f4}!?|Qd(Qsdxr6OTRSqDLo-2`x!z5A6BJKM<2!~k>nQK!TWMmg^@2vbG-tgK;a^B)gJ8^A<7Z8*bCzGH@KA5oC`mnc"
  b"jSto08y)S7F(*zM;fZ0H*;2h?>4RFb<beOlO}J3o^k*u+x%3`$nFE5>+oheB=6Wo@3}8gL9`N2v+=G7Bdr;Q9uFP1exix|HG@tog"
  b"Ep45jdG$%N)_(#Y>OKAJ#D@yc=!R!)o+oX=JPGIdq<82F*B{S>^gG`U|K8n_9R&9S%1;vSANhCX?=baUHBLpnFU43O=p!xnRl_^x"
  b"y#2Q{wkOUaYk2|O>|;OeCpCZPNFVo-X;tbiZ>Cig_E~1pz5B0--i6!8oV@aAZ#C7PCY?2$wnFK7Thjt+eKtrO9&6{pTH4h9-8h3Y"
  b"^vbXK{Y5;d*6&cTMCh}idFST#+>Oc;sLaYl-(6`=7M(Fo%u`ifNgCfF+=oPY#%lb|Yksk04)(9MOx)n}qN{#Jq4Swd_uC`i>K6Q;"
  b"xx7>;o<6sCc(VX3{5UUPU#qdSVnANct>|oc%)2P-RO%g6`CE*J*vlK{cs&rC2;fy+oGZWsPs}qF{6^W#v|7G`#ittT7Jx>XJXi7g"
  b"|8f|v_9Bblj+Y-3;ag+zNYrqrrL!NN&m7O$v$nOq&y}^UUN5DllC<o5+OO*ToxJn;*7`o<1CNu|nd3iMax^NqCRuw!yp1}qG3S0x"
  b"e7oj#rNOqf98oQIMw6r4I`cs_S(8@9%DJ@eV^&>PD~=7%25}}Z;d)$F8`eu{_Qqa$8nv11cH+%(9EOPtfzN@9xk35aIr<nbvq0Eu"
  b"RP$`XQ{w*5A^)z7HHz6gP2PJL2LfJ(A|B97C*N8Rn)8>^dxx<g++(-u=^}FCVIBAi_!}C10rpkqxM|v4$%sD6lM|rj4b(CMq#UMb"
  b"e;#Viteq1TEi}d9F?bkO&lAWQx6A-;?R})pv_KkMI)CEVzq-Vdb#>MIF`i1emV6xkWnjO892;(r!kqc2d+GJH@9Bfd`82h9m14ez"
  b"RDUq~aIrrq&$N7ggjTbn3pZ=zdf>DQ{t;WtK)y`tdFJ)YBkD{RZ|ISK6VV%4YZ@ujm(%Xoa(%x+rWB}AFZO@pEFU#Z5BD~IP0Y<n"
  b"@AsH*QMqqTGcK%w)?hNkjGSBxTpkLXy?&3+z{HJQMxVV}&w9@Ps<IcWyz#W$AI<*G@T5uHXUF8H<UUKnT_~RK!#^(mAo<l(-?hwb"
  b"EZNO99jn9*L^aj$nVxIfFYaE_cmDu+TX~&qkF<BA<1DNC{%g1k9$xLoD%IF&4=HmhO4B->FXOX8@4R%LQERCi&xYGOEIEFuAK(1>"
  b"Jydh0DQ_Rm`ReiZ3D|?Xd6q_JKo%@^&v^D*`~)?#vYHl5(&=$~n})yGFjvvs%k>lR{-yd!s<+^B)mmpPHO`xKZ}T2HX#t18oD=uC"
  b"n=|#e%m&d@=Hw}nem?D!2im(qnN_-ZIV=v@=RJMDHOQTI&8{rx6X~;0_<OyqhoW7r`r>Fci$sm*^4_ZTSys<|!k0|zt)kW!ShU$S"
  b"zokYGo@#9@X-g<vs)er>bmm>u48V)g%k>P;Jo4;;J<k`*+@A8F*ZP!LX26pEo6+}#a&T&XIg%f<b0!=<Z-Km9%)7xHEckv|u_<X@"
  b"ADjzta~!vpUmndV)Ozl5T9+D^h00^XnhXs;7~*kKT{uVH4u!GK#V3@qcC_=es2MWk9?i^exu^#vzM{p8Rl`AR%`@`k;Xy0{?w49V"
  b"0mTOddWqv#TF2#gSpA(e`P=6VJi)KUQlk_d(e_juUfd%FlVi2Y(hOPhVpnDiy0B~tV|X6VgR}pM%4gi`quV+cApHtYUP|X{wrF8{"
  b";JFgVAt(!du;v0-e8j!$rL0@PFC%k}G_%m&v-e&ZPM&Nbcn_(1CgO8@?q$f+kj=W!UT?(gFz+{KAG9dl8OJ;4cntXr`AR>_aSh7%"
  b"m-Y#($8^T;sJQ_5Yy_VwQ+~uQ{Y<K@*U#xYmA%)RF}?-o#s{OR1$e>cE8XMLPn3K&0*`I>nYQMk!*?L-JI9_7;mAMHZ#pv1M9Q}A"
  b";e$}>vr<=B&V8?kux5TB;N0rGUP(J!o8wV+6PGjO;L0@R4@k8*^yVYHb;%qF%rS@WZs{*M|3QJb?V1y4d+o=ZXA3mbcoxd^!>qm)"
  b"dY*c?SKPJcylRwj?BbIXdb|tY68wJDxSkY;IFiRR;rd6(*LpfD^L;vgWla#6T|{g4sNOo)*6^IlH2}iE&!270r<tD7;U(8IWhS1!"
  b"XUUu=@IMkee*7)hKpLHw*6*6|*;c<BHJ=FupN7j&B=x>gXD{v{xS5}YpH%Y;dgi^{s@Na(p7ijsb$HfX?S;M0-$-BJNDWogj4sNX"
  b"NTW;Oe4X;Xo%ItiPost@^_rV#>r164?s-0+F)Lv|{-4ag(DL9pouA~vVD;fFdjhjRHTRKP9|9>qF~Yl~H9zq+{drYqOYlLp+G>l("
  b"2IB>|=D6@R{9Ma1uk}Kl9!WcsU^qolXGH`@Dw2a~o;hM4<h@YG*7TZCs|S0rh+G?szZ#QWBIZ*nxIA4oKB}G=V7gnNftR!{kv=9;"
  b"9!Tq4wA4|!zSHz>m3P84!z(=2m#phgXUJ2oe+)I)h0b8&fIg(>zfXNe=_BBG<2dVhPK-UPH8Wz5FM`3}&g2~vnsJHz+S6K2zia5K"
  b"F_31uRGrt#7p!^ZH}=Xm@w-#bAhf;^Zg0qd47KqZb5B*gZr;=TxvS@{k@GY-W5%-`DPO6^&ExzQtv))vyfCh6I^azW>%X6p?GoX8"
  b"r`_MM9;VEuVP8=5TH@wJU+EgO`Q|OYOI&7nsb8eLL5K<Ex*l>RvFCz0(;LiJVShSDCX&)0>&nMCV>C(*(M4@Wafo{7r&7J^7SyJa"
  b"kCVpV7U~uyUIg|eu;h_tANf4Du=w*stq{iUDXkFTh_iaCd~ZL}`hQLDam_PYTeFsD{rzioDDxRuixzxyJ8=r~GkG2NrPDhD&pIw!"
  b"Am5XGUjO68T=QHhE_&)E(>c7jnqPbU9$I+wT(6_$97KAuwO~c?dEGj933Ci64;0QvUXz2en>^I=49}~@<#JshCem6@8m{f9_;0wp"
  b"D5ai~%V(v$sU!0Ot-S=756<jGQGLW!pUCY85&4S{H;4C=%`v*HWzKt54UewjKc3mW2LI9CV@=j>&y2fBosuPYUYkXz@fWjjxo~ev"
  b"%q`QqHC*6lpqFGh1vRhx?c_<u`B!;-0SbrY`LJ})Vj?pP;N04?w@X=@8t=^rFJP-*6V^~^c~j*b-d^jLwRvaVbyGOo1+I~g@!iaM"
  b"g7H44miq@i2D#6o=6W3OiQ?xQGH^qB0LkY_!2{7{)KBYWJLPOgo~0D_7Wu5L`#r~_?2#Sn<yc4=BAmXgoMDPQM7Kv;t@h?PK|vgr"
  b"Se=wDTVBn{tMRx!eW2u15#0-R$OyU8baQ)bRCctMyGm#@%~%GWiD>8STn3dkUk7_tSoz%LXC-fBk7m-d=it7Os!6T<`0vXZv6;`!"
  b"on!ER&2^4Je)xN;Lp<D&)=ayWxh3bj7MX#8xPBqE0fC{0;H?_3SB-zUA@4=>0f}6%*32xX2Ajp(ptZ-qyg|hI(&|~NK2;J9T;W4i"
  b"&;BS+TGjeg?04FH0m<Vif|Ew|@|rW#nkQh%S$`Mw<IuB`^MxhO4vL4w-cP{QFY7w3yCG};4^JZoaKibDXYFIw_vC&k?X`KGr~5O!"
  b"r0bP3FFN9<D*Qid*g5SUUXzc<(>0KO$rJAZa?mt9#m;_I>%4w;S*LNgI`+y__(}P{wG1h0?!)8&o7d}png>FSK<YQfy?m$iSS*=N"
  b"#2LkDvd(MM$|tVzQZ@dn6i>XTPQHhZMS+R-)UlYk-g99EHEtDtKRLd8Mek~=J$uXsFn8^J)9w{X={yQoAWBC7`D%u_K+OYJg>#2x"
  b"as|zfDNh1Ci`ViyZ#g@ztOHhm)|;0gVFgjyARJBr>PhoVED(2LXU2FQX7LTsV0ae21vh8Z%wvRpww4QTy0>$3Nwa5YWM;DDlgDvB"
  b"YZ;?0URW*qMzzn&b(SdHi^O@AhyNh@oX2vhNgpO$hu1tSOYev?T!}N!bp2cwK#PYJ#~aejl3RE~y|8zpUYhL;Xz+mS>i^}*;kC}X"
  b"BXnRl<qTE4$=?C)A!*DadIJs<GkB%BGbelUts^}*Bwryex0cFfYMn=Ly}!f(#PeqB%tup?x8_$s-<GVg|2m!5cMbk{!!G^*$MpOl"
  b"k5cTvkq!y%F~j5C!k2Sq^uA%<$Kq)^P+s)dOWB(5H8&4e!!b<vhnvAPX_q;!A?5FN^8dK-;;ZV|3f}Xb>Q`s>s}D2$y*Nzwb$}dV"
  b"j1zy3dhI3YlZZ98$j@V4@ou>A8u4TYptJTc>CEyR=ML_vRNq1QHhXj@<sFtX12nl2+?>ps8KA|_nEqYtjfgs<n=h?)mhSO?z!?GG"
  b"|2z`Ji~u7J;o>sFGX?C|Av~?#nKCu)9i?@(U=-!-;W%e+$K?|GN>g5hH9rLph6%Mm9EOQM_mlZtPD2}+72xH-&ZXUyaA1KqW}bn5"
  b"GBeQk^!e5qC^ZWy8X}E%l~%v&)HHX^YQsHz#e01T_aV!y)|z`%^<2ySxFN6Yp)xa&)`#&rt$8d>UJ^Y#zBrB;mCI4M2;lr6b(7re"
  b"vt?h3;Lk*G1Y5Kzl7~!%i|INy9xk)LOWhk@cSLYdIlLcxbX#&m6uCmPdcZ;)AI{lIZeFh4Jh^$)_p)S&<Yxu@EnKtBjosGHRtKjm"
  b"#KUmcps$d8iMZa{dX`YS&zd&6l@C7$|4zc%G55~Hx#T!^wR0|lcWL$Tis&;M{RGW^uU?O_XfL$h{hB7*O}lr@G2f#y1`rog#K$=u"
  b"qoUS!WeZ$zc@X{_ku4CN?IZC}xNO<LXYcj<9oN^E$OCT4>b3eFOEopF>$vkwi|1N(`O4Yx@O-~o=eZE>t2mtq$6M5LsUvlbHJ#`!"
  b"v{6pZQK&B1svE#HT?=mp=1Rf&vy^8dVe7^Byq1Yr({DxS0S)hXSe;?X7l3|%Wu0qhev)s%clHYe=SVF}Pr^x=d{vUiyhC{SF5Ndz"
  b"?`X|RqGng#3`%8xAI47t+3#Wg&%JU6@GOPuXC=(ifXQsM`U?vVnR>K43+8L}s<3J~seG$Ba_zYu17UlckDRe^zZlPi$MkO@f9cje"
  b"I?URjJP|pr!tOH5rK_I+<>#sFEzR>)jh0XHOXa-UxjC583u>GN6@0Sf@WMG(@sGr~x+ZJxakFH-uxtJ<-dtALUwM4Cwb{T{o~H$W"
  b"%+E7I53B9B^E+G1{chdwG@P6sn52i3L*(@>_lz%fZH5IrrcC~vJ+<G2rlpm;7Lqa7f^(pHi>yKC<h~l_Y@|k+(vZMCiRzgj4#Um*"
  b"U`w{Ekq-ws+wA;z4{{?2P3sl!L#cZ=<K#+Tu}JQR$XT}Lx@q+hxS!Mb>RGe58H|M712}E2MVoE)Z=Iu0pw7)GUpuK*s%hfTyK%*t"
  b"dr#-rj?q^*a_PzboO^bF&vP*+_yIX&B(}$C!l}B{it%Z^9wZF|<*i+K3`NIa<uPbx3J~ieW-xYc|7ou|ejIY9&|*Ekqw6wXqWTlh"
  b"Jucs0Q)^i7Gr*<T8IxyzMP*|Xdc<@+`K-RK2_AmS-m{t4{hhT1zXxhBQqL{9d5$N4ql%%@y5(c8v!r|)DKm}uzHV-e;oQ#W;*q#M"
  b"GBX#?rlk7XpqnJ?Yk|*xF`KMm+f0qZdUZ>Ba!PCPw7AAl%AB(S7p`U;d$P~89HWL@m#T+vPj7k1(<N{MQTq?hQPy`aDqp9UuBNBg"
  b"hi4{xm2;i$Th>YDnsAyQ<o@mWceP^uG+<2>>EoxJ%Np`9j<@9VQ~OWNgIvIMuJlb0={cn{{(gU|*$0?a4*KzPul+vt+UI>dU5k}-"
  b"uJDkq&Q7q-L&*`+WG-Id1X@j|rxsGov%NiYbC#-cerEQ21(|*L+`Sj{CTq*t>&ZU<3EW=%E-SbRKAofRUU_O9hxb2))0wbBjgH>R"
  b"y`!+$)=U^Jw#jiaEc$6_{aW}w!aHoyZHhP|haIQ=cGGkIUBk1|UVSj<Zf4BU=93)GtF~lX{@3``wfo6t=r&{_wq}FY?%~LJVRS^1"
  b"y5ibw(XIDa>f$JU7|vENdNMrIDjLOifZsHG)CqjKXF6BuqVLIlPMHVpE_0nXQXQ(v>ce%uhc9Ts&onb(is#{|zrFJ|w^t0cpX6uu"
  b"2rxa0KRBb`v`Wie;gGU3GQ)Z!aZn51M%1T6=?^u0eJw7Cb6+XWl;B6P-XZS-qMjc8OQ9D@qfYMfT}(gIkWF#%&V5h)0p}5<^=7Qq"
  b"GM)TP#;k$&bbaMrkTlfUS19}Zey>kwKt4nF)3f-<9Ov|R`%8ZjHMg30AI0^+ajTin)^f^2W&<@&J?S4dJ?|@@;?uKsWs>7FN6LZ+"
  b"_p#a6LE^trJt;H8zyD6Z8_wVeFF}cO>cz_4Jul}oTlTqI&h9N5Cd4^4XS0b}Pp7?K^gT0ar~@*KAm2OdAfeB}cEU)Re&^rbm;O!O"
  b"`!pIw4;KPxhlZ#0xj!Lel)~mC^tv3T!p&x&u2Ax9#krD@CvW8mdATN3?-s>1;dmguyhbs8UGp)D)R1vLeHiO6GZpA(l4s_UzwaJo"
  b"e?;WNPG|CnH*N>lK3|;&<MpS}_-TCGaes&VRj9GdXUZ0wDGJQ7c(mqsZ>VONH*)cta!>B^GrOJ{D6%-#={-x&by@m;mY4B7?n$Tn"
  b"0W?`_&QlEONL)F)Rc^|4{@UT`QaeQcyP|LS{&n@c&i5kKqw8EJJ!V}^=9W$S7vsgeegfJwqRu%^{fM;p9FYfOs(V)JkLmm`J;Uyh"
  b"pJ95Z2(1*VSJu0F2Gc#z+l_z!dRSCFM-AMFqu{kNeh-M%wdUzac_`X*c$`lxhw<7b?2bP({_)Gt&u*IcTIy(ce-AHdua(|m;%vV!"
  b"_xf=$+-GjrpT**L-jn|C{{f0l+w="
)).decode().splitlines())
PATHS.append(decompress(b85decode(
  b"c-rk<+j`<UtiIn*lT&H9<P4>h@(ASpA7V?1O%+G7WyjFYUi)IcwWdRZW6L`0|G&C=@$pu6ho)G3w{`h-FX8WXd3Y=8?Y&wYmPNO#"
  b";O|YfxV2@uZmaUUEEiw!nR79Ge)Cqghef&AHf48(pMBiR`eRXaUv1Iu-|P0Hgl8>^@>s!lbnwiwT71;i{p+nNckr|Qy(+IIJY!ju"
  b"x4K>&-phIepFhCA-R@O=T~y`1EEZpNQSR~i@Z2r@{RC_KZmM<--+$}ynPqu+ue!|=zUQr89AUlN0)7V1+%N0$dN0e3S(|<4bqW8i"
  b"%KqIB@SgVFR`6bSKk)sw@31cT4Eb#R4bM2hetf__-HNK&!{5J_<zoL{mcl;3y5Qg2y2IbcHJspQ7kDq+-*0&C$Ff@NU?29wJ~Y>^"
  b"Sge|&{DS9vHdX(=hyHW0Z*TBS`1dc^-+fgtu5UkQw}Jims*2ivetoYe&);`dy@mB3;WN8s-5$ECyumr_mqpt@hpcIj&#tTX`@QZy"
  b"+NyTnsXtG%4p)xcwQy^{!Je$)nHzW>$^o9$M`6C}{`mfh%-rDTTljN%>-W3=-EVlekLn>S-FH#qI-9S$>h|#e-;1*RD&YGadHIBA"
  b"I6rUA?>yFF_ihF2{xmX5_wE4y4|~*}L0;BxKk|gK0P@jY;Ve%z-m9wIychjvKjF_;J-qK8&w99%?YjKAlV|*UUEXhScTi?GAlG;g"
  b"zVF4oms@z(6MX-+moNOcpMAU8^BnGUeS~$K;oLcyI}I{XZ@X&rUTfHgjqp1lM?Z23zxVwP`-0~S@_kw2U9A>tkns(i1?m}2PCtcb"
  b"+dFWAf4>a+=yAR~_&mPrsVV9U+>b5XkDHM(?oOLCfW3jc4SRTi^TW@hEZt!Lw(#eIatEJVFNW`d_pf)b*SCAw?crxu?y0`n!h5Y?"
  b"&%QwxP`A<j_R2oqXZW3CJIIlhefRyWuE0IrEMZOe;m&@;_Z+&y)ho?sImp+p8uU8et-bj?%GGceest-L$j}9URt)EE_iY1mc_?9j"
  b"y1K=)+n8ruQJ3HAa^Jwu>vFN{P^ZEjFlTmvJ=;{Edq5}R=Pz()4j_9UXhYz8%x8V~sQX0yjXDW*YRp|a;~BPPvxV=zzEAIyJ)bk4"
  b"k4Jw>a!K!htj@A_4%YLqb9hIN@E+grPAHe|xg3YR67_+VccMQ=HXY7vvUdkKvkg2G<?>jS*>(M@>g`&)gYURGzjy0pwG8R|&e|s;"
  b">%A|rg3o-y8nyS+>WJ^Mg6|xB0{idhv7Ud(rn}x0`?Q1e$!(uDy)ROCN6-tdp9DH$A>HlIVtiJgAOjxXt^=RpPVaoc$Ln>9)mb2i"
  b"kM&sp=K40=Lvx1R7WN%wgZO=}e7k$q`+Y~__ep+@SErc0)!1j0vy<^zH?S7RH>P&9-3+qW`+csylx)GC+&S0Yf$n_RJ3-dO`)U2l"
  b"Uf$u)0ql$QQ4b*F_>QY(@pwnaFQ0YqKZX6Uez=ugR~B(U!RCswhUAZ<AB1)r_m0LHRIc_`7r@Uyhx^-6U&QtAiJUfW%wc8E=r)yI"
  b"FuGn9U!nf~0GY<Kk@gbL2G4L$<n&17bO$;E{fsL-?`C~h;hwIhGSw1W9n?iD__>X%w)h@!&s<$$*BpokN4kCk&)>lwef0Jj_5kkM"
  b"p#q&xd>i_1*7w-se%5t=hxYKiE9zp1{Tw*}zZurLK!4HfcLCqofV{!G90ytI_3^GL`ul|b)5Au?Jvh99-)Q_^>*pNmuzYC!o!HnR"
  b"<nKuSg0&4cmS4Sj{AKVL_Dj&o7;`)C7xHyzOds4wIM)=t`YFdJb&MZzz`e*2-yS-!xuDmqoY9yKbX$Ek|0ekyq3_}BhmGHMAjeny"
  b"ou)3`*km`nf6(8!kUK8<EH(z%fE;b%JFWkJDN%R)*q$xy@e%j9sqH(D;%O-t!PxBP2C}k)bNK*0_6_fNz<Ar^moe`=`F^`*^hxmZ"
  b"7;l*G55~P#Zhig$XaB68#`}D$r*bCw4!(Sss}EuQ_bd9K^^Y$;^0(kSPA#r)u%Y<*ONV+H<puWvYy~{~iuYz}A6a|r_;G9u>4_J7"
  b"K9Qtn#Tdi&*=_zWHpbWtceVA!l3OP~LH&jme9x<VBgyts8|m{IcJ_Yqeq|G~!A9m<(4)QnS;Lv*8J^AW+53cYG_mtWmQN&iEBNXU"
  b"yX4wLpT4p>&z>XdOVo{P_`6b1u=d-NGi7s@uADmg8TMXj>^botyKk`9p*uzMYB}Q!>#sZ`&fxM$b8`z+4z2I#+XGJjuHMRtt_k_X"
  b"k{{3c#D|A$j&g%9%lC=?Fv(eI;`2GVvy^<ld)Ea&NbQrv+;v6%r#}yKZ(GcruP}#h?C%NwzIF06ntZ=~H|n3EE<Hgk#OznnJ>+~p"
  b"E3<zkS2n8U1nOZ_x4&ZTl3WJj3iwRb>kMnF-5RH6y*4J6a?l&tpB==+9}p8`Otc1j8yl06`oLn>mTZ2K)^Sn4#ny2Hew?T)sSgtL"
  b"W#97pvB7#S{G5|R`p!9GTVIa+P*;6?g+Iqw6@TC4nS-?(kA4(=?bFmZNXm&zah2=4GUqSm`rNyRc@T_0;k)ZY2ePTDF_~JQ>u0{g"
  b"m%&^zm*dm!EtliNJdqo}#ONPyUMR5!=HyqnJ{4~b%;w&#&bGDTV9id*W5v`xZ{su3pD)CQ8s9qBUyVH9SYP_j-0d8B{7?-!)b~Q~"
  b"cS7x7mCv7Z*FF7AwUkG=VgB<C<8vpMkG_SI%a`&2jPB~??8Njw%*mT+^PH#l=iZ;ly|+16^x1FAac!CUosz8i@`zksi}SPgt-lV;"
  b"^~>#SA6_6|CdIHBYQUi!$84WVis9CE#pabiYLGv)0ropUUK4A=`FpEiug{p9g=e51I1Mp)yTfyVIB^5Nhj-yP=)+0A%=RX7btPNd"
  b"+0}Jz^Jsy6=}Zkx)G4v{Maq8$`V_o*PvPAjbvEh~oM105=<B}MPq!~KdKBj5J)>$(s8?1H{|UZXwmgfb$Isfqm9Zh8@LZw)P3-f5"
  b"SmqH6(OBl;Gj?^*_l~I_XzU`rH=`KL<Wu*!_Z|8m<FmdnvSH=d<c=Qk+Yz357UD@aemUB+gS)+MhjrfG%Sqk97b9am!tJZrnEQ5|"
  b">Yq`4`2)`O0)Mvf^BeYP54nR!ZtT$4qGVs6)<Q;h!o*)R7pAEbJhN9grDou%!%h0B{!qQZ&BH|H88p6~C#N^NpDME7(Hlzye2}Pq"
  b"G*_q0$%)3UJvIkUW!LJ0&$p?65~}+fJB~UX?sL_jEA8>2`GJ|eEKzkY)YH3r-G%%OF1HZM#nRe}CRdu+R~w2W`)64DvZ)6@&ezN4"
  b"_7=s~z*6hdA^*&+w_t3&?_jN%pELfB)F)_TL5R1&2N-gKR)0zPQ)+*O_-s;xk>(3Lb!s-Zq|Ga=o4U-gw@Tl)@3q-sTnBe}1E1sa"
  b"d%pbX6Y9Y^YC3(N*UsEm>r)E-P$*ZyIX7Sbw(Sc!8yOA7@18u)#6E|5w?k*A?ce5VTJ~M&nZ@+bhV)Kq9!nEzpv<6Mv$ZoW&cK|J"
  b"YgcpSe>H1Qp4B5hbpPG(JR`^4xlDSNV&*HUPw$)C68nhw9AmpF;N7Zv!TBDf=kMWr2r<GPdz(HReAhnj@Aj8Z^evMMd#r`{DfOns"
  b"T14IZ2{$4$uKs8AUuqxc<6TyRuA;FVu7}PhKJ6W5<Y?Lc36z1$I7h(dCdvG*C>vJpY%i0QC0bi`?)mZy`+I+6uf~{Gs%tSlIN}~M"
  b"wm7)%N1lkR!>#YXTArQvsITxYCO^aGExEWL_ub@VAx5sH{%T)t#g_|L%&pup*4Q?fOD!jTT-^Q%d2d)_!RA`D@-ylWF?&aJh`4Xu"
  b"jPl3^331L}(`mlm9k<>>b2zSDoI7{N_-<aC7l^liMJ`fw+#`3`RgK&ClA@d4_|V2k=#$#Jh`vp#PV?zzl3$OO;{+Yn?}xkJDf<_B"
  b"_NqJhDqBo(7jo)d>r<K<U$(u<aL&o{IoEe!uupznR&)9cf!LyZ;T==$pIWzO&`$|=HcD<Co7TNbZl9^Ae&fu4Io3(iRewxQ{|P&q"
  b"!*BXkos`kvi?#pw{aRfVvj6|Ge7bt{t0}oVo+PKww4H%HpCzZvx}SQ#pJhW`x&2pT6DhW{{X`eJpQ!l_+xbeJ8sjr**YN~jKgkEk"
  b"<@3erD$>*W^4RoPC+n!EtXHrHPm51E9rc2|c5YpjwEmbFC2;<a{NJXkJ3Gsd>o~%{1!Q1(h5w&mWa;!)!>uXN9~5(#YuL+Iyo0r$"
  b"8RM5O6hjeNZcM%Xe(q;Zs`j$L-zl0+31?b^jee`jJ?O=cULJ~8kY8377+eQwAG>{7HMW=K2<swtvhO=o;t6%wTY*?5rva<PVj%T>"
  b"<LhznXS0I$75ZaXe3~`vi`)Ax)XJL^?8gN^&)@6D?Xx$%xefRioyi%x`%t<w0JQf?n89kc<~=?J+@v1A>SF8g%KbFG8@cCzn~(AS"
  b"yR-EgTvwFerpKQts%8WFYE=$<W_kcRryerdTf9^2y2d`gj_etSN2^*d?IV?Jhpj)G9`){2PwE8^8HuUsP^@U7|4Qulm*jFK<5M>p"
  b"tTnhNkA1;DOq}5`cc!uPD6|jLhb6mj{qlFk{+e`r7VJ6dZg7uX{EAfkJ=5peUGH^iaWOpedR;$@&=7q)wG-Ojx{jL#KY@%&eRTvU"
  b"q6y%3u+LWF)^(}6+tGJXGE8*qEE%?VfmVjEcxT5wr?I;GZtN??K(qF8V)sB7_4Wt*w!mI4Vr&=n$>{rdW<f{$dSQGM&A!ISEQk9R"
  b"lB*Tz>DS1Wt2?a?K@1hUR#S6t>`YB0erB|MSv<<QI?{)~<LXJ<PblE?`EX7etzL9yQ=3rF@yI^H^Ummt{%|Pte)Syr67&|u_3Nw;"
  b"<<1JA{onUJj&RR@=1g3lz}sW3>?;oWur<y-?F_HP_kh{E{A>4iHT63t{p+^h<zjk7e``;F)3!)=Ut?Ryj7rdNiJ7%<FfZV~Oma&-"
  b"KJIE+iGFK}&tl}LdCbo<@r8up?#>inVJ`@0LoZkBGCae>J@drO%$UCU?pl@od&S5*o~<z3($DBwe=?Wf=jyn9U9ec3RLA}1eY83b"
  b"^Bz0ApC%3=GV&|_UT=?w_Z{Iwn|Tf?H<iUdabsNVY!H=UPTqt$jYq7%sj5C^v}dy^MzYefxEJHxR8a3b@;7>>{r-!9?Q8Qa#!moQ"
  b"DOfC9A<rBgZ%XkH>Vgl9=U|<Qb9SB4r(&LC!1*iLS)Nd?;cW7Hh>d$1=CmhgAF_{Dcc5;yGV94Dxw`dXzfQ(}tr2q!_K%s{3-#j1"
  b"VhnRQP<?*gzWd3}C%uK|Lal9NVh`O+=yd+C*)7XPi%DnZUl1RBaRQxSWWNAi)a>uY`~M)x(%FK?MGS)G1ocT8C^Bo+0?)(({H+25"
  b"-DaP<9VmpkASFlUUFQrv%>^R#DmDk8%o25RU@}Oe<*dJPz$d)J%ufgLj7<FHAY`*eqhne0KsyLxZyoYgTZ|gQX~4`8xpB&8(un^q"
  b"gWVrN?$5$-a*iR#30Rjoi?eeUgf!_f;KG5Xc?ztf!D9**?SP!HfdA6an}&?-(*v#*0%UX7PXXDKLx}3ZbYYOq8_<V9M=uQMs7q8q"
  b"22;el|5QRYJ7^jJ#LW%j>jh%?(V@vi73A)+h5Kg!sb7QvU5=<tA|^-zel&y0F+^=lkl*?Ss&ftcKZ8Ux7fD;}kbf#jpU3&;k`|oa"
  b"^@3}e#*tnxTTn4q$I`uK2zPUVJWU$Xm4u2dLm<W49|HK%e{Q|3r1wk-CMIAa4rqiI(A}pGG(Z{(VE31U5yujaMF5qSTA->Fa0eeq"
  b"m15v1`|zlSw2@0F(V<ohnkRq^W-lKAmIOd3(jT7Xzf)3T!C!k27;A{R=a8p_?ji@CFWqwv^v?wn^bJX9L4(+&(*k|ZpJwmBKq%<m"
  b"?=|erSuwQhCXMMGi2*qBk+2B>PT5J=j2`ag;^Vz^8wylJCov$oqh?kakTeQ>%RMV)euqtry98B8a^{{-irnVPvmI<sOaYW10~X~a"
  b"eoVI;$!pifQyzdp@41J_o@0HeUbmVYS+3%%1P++9InR=?txRJtNyy8<Ny>cB99<P6V5Gj*&E$GmAYvmw5#XBMcw8cmOab?HK+A%J"
  b"5jGzy62c@9)N4VN@tzDh-=D%0m;ds`W*VYqO^!Pi{5?dbP4_@qJhHxlibRCV%`iTQmvs2^u8XHb<RP>{jQWjK_s=1Z)DVjLfS`Q@"
  b"+njGe{q>amCr8pu$v8DR;8YM*iJXrs?B*cn^EIwp9b*A}q}WE%r?CXpPXQ}d0BrvTahvPYbA%j`z@9v)WhQ^^RkfeLO4LST>-LId"
  b"UPiZ(hV4E_eMMi10fp2MQET)2NOtbp5KYe9(_|y&_jBnwF3<mJ0yoEBu}w^)yich9>Z_sC9J27-(Z1&*G||{&iMY%YYd&=k>HBho"
  b"q{1Kstp$Yg<WD7KNU0ZT2%Oh<)U{PGCV_Kok8mbu;j@|=hU+KzNH_w6>*5;GPS`cF#3Lq7CcfOH)~^N7(~^tRx)MiPA`!3Ws*42("
  b"H@pDYvE)FR2}7cq>PC4Z+EDjOvIPfd8+FZz=o(-CH6>QC1dbu{q?Ec?&UhgN5D@^X)Dw>xQtB1R8rLtvfp*U!9izS#4s&y)Nm9>%"
  b"BpY-3LvoUj$B;au9t`;ul!Q_uuF92@=17=x*Ty0Ucf`IGO|Ry8JOm!qC+2I=9ubz2S{V+z-HffmA+IC+UJOZ=&Eewb&jt2C4Z{>J"
  b"zy*`fR@E~ia=6j5ZQpOsu%j>UF8QS~#Kej_9z{yb^pQ;B1|M*2jLj#5jnQBZ+St(Ed74+GIaBF9HMzwQ!Q83EGp&0)BlRONLk_`s"
  b"CMIWKW5OfsHRs!<5Hy8yB)JKnpVU{E(x0D=oH%Ds07t@T$-VaVl!#G7BAR<fB2<@gV-*H4KpTIn`sF5dlY|&y_TUXUuN&-%hFDC@"
  b"e`2f=d2h5mVAQVBo=|O#M&mEo9;%ppkSZ21H3al)Y`ibcKsZFb-FkYiB6%v!fo_IaqZRtb>s<%F5b=LgNE(%KL4E7+_ex97VMz!d"
  b"@nYXwBGqwCf9kPKn~``WIhz?KZXJJY;_th%Vc-3D*Za<|BxJLM?J)$!-kyJ99_r8&7RG^V9f}^PD%p34to=)ahp+4>4fO!%a!_w+"
  b"b5#<lIRn_m`US6;(a1z@m{fCf>y8o;8_N30_#8~%Zxj(53x;U=Ww^ZhTvD9>8u^-*q$)6@p#k+*0YJwByt}?Y#`OkCs$yam?YaLJ"
  b"fuKGAT=JU(P&t7(?w=y!dj>FgVE?^6)EWEG?|+#<FcutqjxJ89twxiqy;62l$pa;T<tGrt1<4HlFbUVI$Sjg&mjSB!PZC%CCgIw@"
  b"N@S!Z-PjlqG6u9%tUW4v)E>_a%$$z;u`xI5_I1XBq<MUvKA%G|JRESn`dk(6{DB1<ANjqZeoJo7oYp5?QqmCq#j^-@{}BSRSOS&o"
  b"cZSZ%VIAsXzVrX}&+|zh6UcPC|C-!pw(r@<N&jV^F2~yc&l3OrBV?pf?C~EVdHyqGq^~6Z%VbM`olGr-{5eGS_1ivSZ2s&okgNTM"
  b"Z4KqhVu=9%DzTdO?qwwWPRjXZkO2<3Ju5k!j}XkGf4d0Z)&=0MpFqHyPOyge#YeCvklShHBKMt4AvBLA+LP9<A&8>{2$b+_hkXbr"
  b"dxkvaIP}59^cqnzroJB==XH@dC4$^w`E|$MF6`6)0nK*hR7*U?^j$1(ID;w>#+>Xs7ZW_Z9^@Z;8x&Z0B4Jo8*-$9QmV>n9H%Xkd"
  b"fc~}@k&{u<yDar5Oi05*Bpj58;9nx)$UzPh%CmaO*QR8b+4c|nxL!esV01dlx9vlI^o9}~zGnMAe9mIXFqjdIhD?ehyo@9YQ4t~}"
  b"%)#}#80V%a=)Pb>R5M6g3{G=i906W7f&`{#B8c;Bv4l>ZK1>bqC5KI^oaYkXH=$oE7j{sH<Ws`I>wM&_p|cCgkW!aqm7g55z=Ra8"
  b"Co`0KibMUg8HqNs-piSC>hl%*US{eOgz$Azu;8?0vQiJYKpqs;pDW-&aQ-1X!>z=x9AiAeXMA&Qe_ijz5aHy|dnq_+0*>S?j5ITc"
  b")2(6s0!A7<7tR>=)44a+UlL;q&W}A~eH@<0_)2}8?9Q3S^qbqbFWKi1aDq6}Ve6w(J0)O7Jz`2bD;m?Ysli0fc?Uh%pxV7nzKfdK"
  b"1sC7Njm2DfqVXGt6~+*e1?`3~v)}vKCyAFt!1eNA_=gC~Co_&*9|@DA>s%}&Gt=&kkvJX&JBMI(#wW&2&J1Q~R?x0v`&PST-fC_H"
  b"Mg~Us_e_35o}VCRWk@P}pGHB7Ji&hn%?e8S1W6~lm?Iqdo(BgeXDlX?t9kIEmzSzqn%TYL^9P&Zhh*&=g4#7EU7RG^aarFtCfWPR"
  b"0Li<_Fa_9$7vxm~CTJSFdQj^Sp_eq2xqqu#-vxDnS}r=EmQDgXrGr@J*^hzBP!nJ(`9y#b{iy@!J}{LSfbUULm;n=^24r0$(|N&y"
  b"`91>(Mg%$bB$9mKktu+-T9UocKpO>DVTmj}q+UVbS)D^P(GzBn*5`1EL!NeEF;p-KfHmEB3)oB0Ba*WuDOyWRVaYzg>FF*78Y6II"
  b"K$cBW?7`Bh0Z<PO^jp9r#*nxm8|wT23^L7YKOkInv4h<qhXUnEdaeT8MI8PK4P0v-G&>aSCI+&Cb{A|g3U;V!?2xY}`TVTG=#)S|"
  b"37juK+pU<~)DkVYGU1X%Xl)5IwEt(p`6NQe(6BW99tU8wk-(%igl3wg?HnLC4fv1*&=&w8R}n#J0Es0K?<atUL<MMpChb1~Agc%>"
  b"ecwF-D{_)~qZo!3Up;rB_AuS^1fw3H7)mxG5H>~w6338QJ%c1B2QUmJIFX1}oJ5kYxzGddkV-a*jc9WT#x=3yeo@xo*Wb^?H|B<_"
  b"eBhEUc%=^%&rR^Tz)7SDroRhrQaBgMxV8{u0g-&*v5xO15)Ml`pUX{Xz$-O?^wvkUiMI;@+(cR4fi1K8W-f7SWGvpFKLy@$$-rGO"
  b"xW5`V#5A61d_xMPBn>(Gh=eErFUl6?wzho&_NUO|4pGK}sA>t663A`6`|8^R4=G0HDc;W`!%zZx&yfcvRtOH!W&*bqo8D6F!Yndw"
  b"Pwq1(G3QhAh#83jHHB7>U6}yA{exu7>Nw43qm;Ssrw~D7F3#SCSIA^6c%N^uUh+XH0H_vBnTwwy{5p|v*avVN3j~{~K}-eOXZ=YE"
  b"_DG39LnP`<j3<&SyI^WB@a<<4WIcr#0zrNlLhmd#D<iR#C)YfiXe9@M+*}~iXM)5(KuH-e+Zd92x^_vfW9wBM5GBclyRqb`X3ddU"
  b"YwmiCFX<&v9|Pb_i0CiNs&802g3O=c3{N22?!G7nk9nfsa1&6dxy|QuMdw+i*h9LX3=mm(h*_T-P{&N6{IJ)qMUWFqb=^6>tGf2$"
  b"kQGZrs-bvA<Lgjg!3Dy{Jh>&V)&kRdiLQk@zK@)i@qMC5ia7$5g!>hYE2X@)xnm34M<Mw<u`#O#@S6jb3IU!AO?h4dL#fs=rw+FX"
  b"kZdy~St9}`DgXB>f?BPAA=Tb8`$N(7$`A>q2o%APisgtO)(9|Qa@f+4qK5Rr?PCh*z*zDrW)M=77ZP&>`0lRl@qq`W4sL1*4?-l7"
  b"D>LYMK^-*^FLdX7u{eQ$YtM8AXZkth&RHTYmzYC}$wxXdk{Fcw1KJu_h-5_aV{DF})2-YfL1bS_ls&{f4aJwA9x{y(;j|QcaB*gc"
  b"bosB5(}jp4Lb(QI&z#rhhI&$50K<<yt|@5zmqbJ(`JlN7u3tr7<s*&O$VI58m`d2;BfaJNEV%liq>E`xCJZb}HOJo1c~<|A>mzCU"
  b"?r)wPZLmjiIy4uRw`K^<TI$ERefN}TQmP3%Ir-5L5xuV(lE6b(mRpEvT%ra_(j1$w+=TR@l0-8A`0?<8d@{x5Fix#A&~0MpxrD@S"
  b"eBsNrYDwpF5j6(#*0YJ{6`*X7`zqA0Me_N`T6#9ZQ<@ubhj_U@wS?IKUk_!>konu;edr6e{_(DbbH3NP^Vv%z$n6Ql92u8tT{x(g"
  b"LhK$fwEyyYmnQE+b&`#5-MbUvbHxw#KFQ~rQ@c)yOJA_wY_nytz5q*TIpnoUPrrV!r&8*74v_+LKxN!))-%ZGVgVa{Bqu7cL#LlL"
  b"P>YWyo{AuB>Sllh)=X|l<qw+kt-;r7Z4atMIzW5hIlUh62ie)34Ixm_u356LfnE-{M{r&s2O(dUoH^PK&AR6hUp!qe`FzBf9viYh"
  b"YQplqMjIfW)q;}H`KJ(xr_@7`vo9^wGZv~h(jI-QpC$itd#@(@M*NpDRM*qS85$yE&1`P4rpM3bW&?;-g7LQp(A{<&EI8}}?8Bmb"
  b"fR92<(m(431mWEt^wkFR)p}9abROBfPrWj6xjRqb=#XUH6f;*RkkHh)7G>W$H}4y)Z^q^`Jj9cAM34Pwtqk$cgrtbZups~K9_vNR"
  b"a#YKJSgntFzl*9lg524dK&Y|M`4Q3Xhx$kq#BhBN%ctpYv9my5#qbUTAW$B;&4?o*5mZH!N%`hhV`^o#hlpU1AW#d~FVLq9rh%h3"
  b"rT2;P@fJQAHF?MTr>Q>*x~cvca$Duc8=SR3baWbWc`XOnjF<veKJ2VfU)xveS_X)!O}XPSfLi|rLM#`kJr{A|v&k=fYlr=-_ptUI"
  b"JXfLDUt&LF=1x+;mX$v3Eb=`9oL<v8AI!IJeL!A<4bkYN6|sM$R;A4;N@p7rZ>H)TtzG2q(Gqnk`UP89H^GT$NYB#!s{nt;_znhq"
  b"u&*Iq?&`cqZSDIB_VMzT#YbY#ecNCSWCT8D?ZjhEBVgEwIu+wrxxjQw7i>BPPb1K~Cj#F&bx5{v?}c+c55L38$<gF-V&=}Jeh@qR"
  b"hd_HyEu)L+69~<>&&6{1mu3J`@-Al~ACL;LP5t%Q{u>TRfAu6=M%Q=}^6eCyn5(_7ia}N*@!lRXLv0zgm1iCwioK7tMrv!GLd|uw"
  b"w=?H?8XM0=5@aOx1aNcjS}^X=?C~7^V{j0<gq&JW=JEwLEOTyR);^$~;s8Tc{m~3Q<;K&`^d$Woyr<4HvF}Rt%tT){dG3zG)ZprA"
  b"0gS)c{we-lNnMef=?>xPr0BWpvX5W8K!4uonODq*P^=>5To8T6g^wS*(9D8_Dd*;-eL%~ap3ED(pY7Gz)%7D*p}7jFpI*X!34m4i"
  b"{@ic(V@fiV^DeqQ5vboaIlVct^c)-N!=BX2tFK39GFvmAZ5-t#1=4B1?SN<Evq!m~nfMqQzYhB-V*EO(|2)TBjl#x7gT<%zfakyy"
  b"<K|`Ec><TrE;ffgcSc&mm!Wx7D*H#U#r=IWzr)q0ogSAc!i-QIJ+xlhi{Yyyaz3UHD~;ZzP*0LOvoPx2a`1pKuWaK`-&~Qe$5HZi"
  b"ERn_y{%c9=xVjnQyL}SBRU&X?aA&jhNGN5Iz5CMsJ#6C7T-4k-{;1w`mnidDn7Ix)P8K}W1VSJ$?hq1C?Cy1^!L|<UWqmg1N&1p$"
  b"eJ&brU7AzW;H~@cOhZH>$@4$~jP(>8$e0{eEZJiSdqy#b{Vc-F)<a%XYvT@DBT2y;^wpVZEJtxEt^9iUFQhru#>TLA*7s&`>=f8Y"
  b">RiC49qxzqCC_7A{ipd`oIEhSVPo=OqDNxnEVidYQzMjo?@-<|Hc#iXeK~x~9JK<1q2kTA&%x3r7$TEi8ifzuxbp7yQBq7*f=3o@"
  b"ubA&16J+zanv=Y$tG}c^<Uda|%IFv$cZV;RpdpZp*>6fpj(uUSy_hjy{<Qs8+=Y(LQEcFyJfxN)u_oy+ZZx?yCjZg>^w0TubIfeU"
  b"h=`6OYWMl)ZVbnfuaX*ga|K_3<0n%1V<R2v5RTKcYp^fC;1}FMo)=e?eeCrZIH{0WatX0ecWJ66?B)G`{ueiPTY&"
)).decode().splitlines())

# All scales are fixed. Global points have numerator (a,b,c,d) and denominator S.
from math import isqrt
S = 48*10**9
one = (S,0,0,0)
roots = [turn(one,j) for j in range(12)]
x0 = scale((8937,0,-2974,0),S//10000)
u = add(scale(one,2),roots[1])
for _ in range(9):
    u = sub(u,turn(u,1))
v = sub(rz(u),u)
proto = [[scale(t,S//48) for t in poly] for poly in prototype('C')]
kappa = (-168,97)
lo, hi = (Fraction(-43,10**7),0), (Fraction(112,10**7),0)
def sq(x):return mul(x,x)
def length2(p):return add(sq(p[:2]),sq(p[2:]))
def lattice(p):
    a,b,c,d=p
    t=(a-d,2*b,2*d,c-b)
    require(all(i%S==0 for i in t),'not a lattice vector')
    return tuple(i//S for i in t)
def origin(y):
    return add(x0,(0,0,y[0]*S,y[1]*S))
def h(p):
    return tuple(Fraction(2*x,S*S) for x in cross(u,p))
def coordinates(p):
    r=divquad(sub(p,x0)[:2],u[:2])
    s=divquad(sub(sub(p,x0)[2:],mul(r,u[2:])),(S,0))
    return r,s
def fold(Z,sheet):
    p=turn(Z,sheet)
    x,y=p[:2],p[2:]
    if sign(x)<0:x=scale(x,-1)
    if sign(y)<0:y=scale(y,-1)
    return x+y if sign(sub(x,y))>0 else y+x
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
        require((j,z,r) in allowed,'new edge')
        yield c,k,s,l,i,j,r
allowed={((s*(k+4*l))%3,(s*(k+4*(1-l)))%3,(6*l-s*k)%12)
         for s in (1,-1) for k in range(12) for l in (0,1)}
def main_bands():
    check(prototype('C'),12)
    for poly in proto:
        require(all(side(x,y,z)>=0 for x,y in edges(poly) for z in poly),'convex')
    require([len(word)//4 for word in WORDS]==[476,1392],'lengths')
    boxes=[]
    w=sub(origin(hi),origin(lo))
    for m,(word,base,width,goal) in enumerate([(WORDS[0],origin(lo),v,add(origin(lo),u)),
                                         (WORDS[1],add(origin(lo),v),u,origin(lo))]):
        x=base
        for n,(c,k,s,l,i,j,r) in enumerate(decode(word,0,0)):
            y=add(x,roots[(6*l-s*k)%12])
            if (m,n)==(1,0):require((y,j)==(add(x,roots[5]),1),'B(x)')
            if (m,n)==(0,475):require((y,j)==(sub(goal,one),1),'L(x)')
            for p,sheet in ((x,i),(y,j)):
                q=[p,add(p,width),add(add(p,width),w),add(p,w)]
                if p==x:
                    old=[sub(lin(k,s,t),scale(one,l)) for t in q]
                    require(all(side(a,b,z)>0 for a,b in edges(proto[c]) for z in old),'old outside')
                B=[fold(t,sheet) for t in q]
                require(all(sign(t[2:])>0 and sign(sub(t[:2],t[2:]))>0 for t in B),'mirror')
                require(any(all(lin(sg*sheet+3*d,sg,t)==z for t,z in zip(q,B))
                            for sg in (1,-1) for d in range(4)),'inconsistent fold')
                boxes.append(ccw(B))
            x=add(y,roots[r])
        require(x==goal,'return vector')
    check_disjoint(boxes)
    print('Old prototype, enlarged band and both returns verified.',len(boxes),'main windows.')
    return boxes

# Exact lower bounds for disk-to-line distance. Sign is taken in Q(sqrt(3)).
def farther(z,a,b,R):
    w=sub(b,a)
    det=cross(w,sub(z,a))
    return sign(det)>0 and sign(sub(sq(det),scale(length2(w),R*R)))>0
# Exact floor, including for negative irrational products.
def index(x,grid):
    a,b=x
    q=isqrt(3*b*b)
    return (a+(q if b>=0 else -q-1))//grid
class Clearance:
    def __init__(self,main,R):
        self.R=R
        self.pairs={}
        self.guard=defaultdict(list)
        self.mesh=S//800
        for poly in main:
            indices=[]
            for axis in (0,2):
                vals=[index(x[axis:axis+2],self.mesh) for x in poly]
                indices.append(range(min(vals)-1,max(vals)+2))
            for a in indices[0]:
                for b in indices[1]:
                    self.guard[a,b].append(poly)
        require(R<self.mesh,'mesh')
    def put(self,p,i):
        q=fold(p,i)
        R=self.R
        require(sign(sub(q[2:],(R,0)))>0 and sign(sub(sub(q[:2],q[2:]),(0,R)))>0,'chamber')
        # The diagonal bound uses sqrt(3)*R > sqrt(2)*R.
        a,b=index(q[:2],self.mesh),index(q[2:],self.mesh)
        for P in self.guard.get((a,b),()):
            require(any(farther(q,d,c,R) for c,d in edges(P)),'hit a main window')
        a,b=index(q[:2],2*R),index(q[2:],2*R)
        for j in range(a-1,a+2):
            for k in range(b-1,b+2):
                for p0 in self.pairs.get((j,k),()):
                    require(sign(sub(length2(sub(q,p0)),(4*R*R,0)))>0,'disk collision')
        self.pairs.setdefault((a,b),[]).append(q)
def gate(center,R,words,main):
    # First old edge is a locator. The connector begins with the following new edge.
    C=scale(center,-1)
    entry=[(center,0,add(center,roots[5]),1,C,0),
           (add(center,roots[5]),1,center,0,C,0),
           (sub(sub(center,one),roots[11]),2,sub(center,one),1,sub(C,roots[5]),1)]
    require(len(words)==3,'three connectors')
    for typ,(word,(x,i0,y0,j0,end,hend)) in enumerate(zip(words,entry)):
        if typ<2:
            clearance=Clearance(main,R)
        for n,(c,k,s,l,i,j,r) in enumerate(decode(word,i0,hend)):
            y=add(x,roots[(6*l-s*k)%12])
            if n==0:
                require(y==y0 and j==j0,'locator')
            else:
                z=sub(lin(k,s,x),scale(one,l))
                require(all(farther(z,a,b,R) for a,b in edges(proto[c])),'disk outside C')
                clearance.put(x,i)
                clearance.put(y,j)
            x=add(y,roots[r])
        require(x==end,'wrong connector endpoint')
    print('  Connector pair counts (including locator):',*[len(w)//4 for w in words])

def prove():
    main=main_bands()
    require([k%2 for k in lattice(u)]==[1,1,0,1] and [k%2 for k in lattice(v)]==[1,1,1,0],'mod 2')
    require(h(roots[3])==kappa and h(one)==(433,-250),'height')
    require(h(one)[0]*kappa[1]-h(one)[1]*kappa[0]==1,'full height lattice')
    require([(k,s) for k in range(12) for s in (1,-1) if cross(u,lin(k,s,u))==ZERO]
            ==[(0,1),(6,1)],'long-side stabilizer')
    require(not any(cross(u,roots[k])==ZERO for k in range(12)),'side direction')
    periods=[(1,0)]
    for n in range(13):periods.append(mul(periods[-1],(2,-1)))
    A=divquad(periods[13],kappa)
    B=divquad(periods[12],kappa)
    require(periods[13][0]*periods[12][1]-periods[13][1]*periods[12][0] in (-1,1),'basis')
    a,b=A,sub(B,A)
    require(sign(a)>0 and sign(b)>0,'generator orientation')
    centers=[scale(p,S//4) for p in CENTERS]
    rz0=[coordinates(p) for p in centers]
    ss=[q[1] for q in rz0]
    require(scale(sub(ss[1],ss[0]),2)==a and scale(sub(ss[2],ss[1]),2)==b,'center differences')
    floor= sub(ss[1],scale(B,Fraction(1,2)))
    roof=add(floor,B)
    require(sign(sub(floor,lo))>0 and sign(sub(hi,roof))>0,'main range')
    require(sign(floor)<0 and sign(sub(roof,(Fraction(2,10**6),0)))>0,'original range')
    for n,(c,(r,s),extent,rad) in enumerate(zip(centers,rz0,[b,B,a],[590,788,226])):
        print('Center',n,CENTERS[n])
        lattice(scale(c,2))
        require(sign(sub(r,(Fraction(101,100),0)))>0 and sign(sub((Fraction(17,10),0),r))>0,'r-range')
        R=rad*(S//10**8)
        for e in (-1,1):
            corner=add(scale(u,Fraction(e,50000)),(0,0,*scale(extent,S//2)))
            require(sign(sub((R*R,0),length2(corner)))>0,'gate radius')
        gate(c,R,PATHS[n],main)
    print('All exact checks passed.')

if __name__=='__main__':
    prove()
