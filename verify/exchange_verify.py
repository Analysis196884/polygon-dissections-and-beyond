#!/usr/bin/env python3
"""Exact finite certificates for local exchanges on a regular dodecagon.
Run with Python 3.10+ (standard library only).  No numerical tolerances.
Raw prototypes and the basic boundary check use the earlier polygon_proofs.py
data for D and C. The two return paths, three auxiliary paths and overlay are additional.
A point (a,b,c,d) denotes ((a+b*sqrt(3))+i*(c+d*sqrt(3)))/SCALE.
The raw arrays use denominator 12; use 48 for the baseline tiling check.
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
BRIDGE=(
    "Nb36J51bG404L028H226Pb06C331G118Eb08L736G838J201G426Q811G231P116N533C816G838J203Ob06Ga11Na26F516"
    "Q908Eb08J104N32bF01bJ821P031F118G714M128P128C111G336C734G538D211J916J106P514J029E601J809N824F713"
    "E534Q337F939C734Ab27L42bP428Ia21G426P811J926E901F336Ib23D823P823Ga21J808D106H90bP428G811C011G118"
    "A531P118J421Fa11Ja23P235J301P503G73aAb13P008G033D718O931J03bF401Ja36G92bP318L311Na16C518D736G811"
    "F216Q811G233P621G820Q404Fa07"
)

LINK_A=(
    "Nb26K42bP428B518Qb26J311G72bC906P538J003F233J601Pa1aJb06M42bP428Ha21G428E716Q516J32aN103E62bJ823"
    "N808F73aF328O701C231Ja26P024G011P336Gb21P116N531Ja13A60bN808F738J106P514J029E601J809N824F713E534"
    "Q337F939C734Ab27L42bP428Ia21G426P811J926E901F336Ib23D823P823Ga21J808D106H90bP428G811F218Pb23G118"
    "A531P118J421Fa11Ja23P235Fb06N431G406O518J736I90bP428B518Qb23G118F711Q118G93bC821G426Q811G233P621"
    "G820Q404Fa07"
)
LINK_B=(
    "P711L031Na16J531G503Da26G90bE231G426Q811B821P116N533C816G83bI236P838J636N736C518G616D41bO031Ja13"
    "J60aQ80bO401G316F91bOa31E403J60bNa26F516J32bQ52aO128F60bJ834G729P512N13bC011D03bG316M431I236O514"
    "G109O216J519P024G019J104Ob26Ga31F436E814C22bP010Ja14P72bB211J60bNa26F516J32aN521E208Fa31F62aD328"
    "Hb23E433G628Q613G433P234B718Jb06N520La23G62bQ401E601J808Pa0aG234L128P60bG801Aa26L328Gb23E011G208"
    "Qa31G011Pa1aL938Ga31B818Pa33N816J518J103D60aG800C70a"
)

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

def rotor(verbose=True):
    power=6
    S=48*10**9
    one=(S,0,0,0)
    roots=[turn(one,i) for i in range(12)]
    x0=scale((8937,0,-2974,0),S//10000)
    u=add(scale(one,2),roots[1])
    for _ in range(9):u=sub(u,turn(u,1))
    v=sub(rz(u),u)
    w=(0,0,2*S//10**power,0)
    require([(k,s) for k in range(12) for s in (1,-1)
             if cross(u,lin(k,s,u))==ZERO]==[(0,1),(6,1)],'long-side stabilizer')
    require(all(cross(u,lin(k,s,w))!=ZERO for k in range(12) for s in (1,-1)),
            'transverse direction')
    def mod2(p):
        a,b,c,d=p
        # coefficients in the integral basis 1, zeta, zeta^2, zeta^3
        t=(a-d,2*b,2*d,c-b)
        require(all(h%S==0 for h in t),'outside the lattice')
        return tuple(h//S%2 for h in t)
    a,b=mod2(u),mod2(v)
    require(a==(1,1,0,1) and b==(1,1,1,0),'mod 2 vectors')
    require(len(WORDS)==2 and [len(word) for word in WORDS]==[4*476,4*1392],'word size')
    def height(p):
        return tuple(Fraction(2*j,S*S) for j in cross(u,p))
    h0,h1=height(x0),height(add(x0,w))
    for h in (add(h0,h0),add(h1,h1),add(h0,h1),sub(h0,h1)):
        require(h[0].denominator!=1,'coincident signed height classes')
    require(h0==(Fraction(4369353,10000),Fraction(-2522728,10000)),'height at 0')
    require(height((0,0,S,0))==(-168,97),'height slope')
    if verbose:print('Bottom and top heights, in basis (1,sqrt(3)):',h0,h1)
    proto=[[scale(p,S//48) for p in poly] for poly in prototype('C')]
    for poly in proto:
        require(all(side(x,y,z)>=0 for x,y in edges(poly) for z in poly),'convexity')
    boxes=[]
    result=[]
    center=scale((85,-47,-41,23),S//4)
    deltaC=scale(center,-2)
    h=scale(u,Fraction(9,100))
    dh=(0,0,S//10**7,0)
    J=sub(sub(center,h),dh)
    h2=scale(u,Fraction(4,100))
    J2=sub(sub(center,h2),dh)
    top=add(J2,deltaC)
    root5=roots[5]
    last=sub(sub(J2,one),roots[11])
    # Each path is encoded starting with an old edge. For the two odd links
    # the first old edge locates the starting point and is omitted in the link.
    branches=[(WORDS[0],x0,v,add(x0,u),w,0,0),
              (WORDS[1],add(x0,v),u,x0,w,0,0),
              (BRIDGE,J,scale(h,2),add(J,deltaC),scale(dh,2),0,0),
              (LINK_A,add(J2,root5),scale(h2,2),top,scale(dh,2),1,0),
              (LINK_B,last,scale(h2,2),sub(top,root5),scale(dh,2),2,1)]
    bridge_boxes=[]
    for idx,(word,base,width,end,w,start_label,end_label) in enumerate(branches):
        startbox=len(boxes)
        desc=[(ord(word[i])-65,int(word[i+1],16),1-2*(int(word[i+2])//2),
               int(word[i+2])%2,int(word[i+3],16)) for i in range(0,len(word),4)]
        require(all(0<=c<17 and 0<=k<12 and 0<=r<12 and s in (-1,1)
                    for c,k,s,l,r in desc),'letter')
        def label(t):
            c,k,s,l,r=t
            return (s*(k+4*l))%3
        require(label(desc[0])==start_label,'initial sheet')
        x=base
        rows=[]
        for n,(c,k,s,l,r) in enumerate(desc):
            i=label(desc[n])
            j=(s*(k+4*(1-l)))%3
            h=label(desc[n+1]) if n+1<len(desc) else end_label
            z=add(x,roots[(6*l-s*k)%12])
            def tile(origin,K,S1,L):
                return [sub(lin(K,S1,p),scale(one,L)) for p in
                        [origin,add(origin,width),add(add(origin,width),w),add(origin,w)]]
            old=tile(x,k,s,l)
            require(all(side(a0,b0,y)>0 for a0,b0 in edges(proto[c]) for y in old),
                    ('old edge outside',n))
            for origin,sheet in [(x,i),(z,j)]:
                pts=[origin,add(origin,width),add(add(origin,width),w),add(origin,w)]
                def fold(p):
                    a0,b0,c0,d0=turn(p,sheet)
                    X,Y=(a0,b0),(c0,d0)
                    if sign(X)<0:X=tuple(-h0 for h0 in X)
                    if sign(Y)<0:Y=tuple(-h0 for h0 in Y)
                    return X+Y if sign(sub(X,Y))>0 else Y+X
                # The entire strip lies in one D4 chamber; one linear map folds it.
                q=[fold(p) for p in pts]
                require(all(sign(p[2:])>0 and sign(sub(p[:2],p[2:]))>0 for p in q),
                        'on a mirror')
                require(any(all(lin(sg*sheet+3*m,sg,p)==y for p,y in zip(pts,q))
                            for m in range(4) for sg in (1,-1)), "strip crosses a mirror")
                boxes.append(ccw(q))
            possibilities=[(K,S1,L) for S1 in (1,-1) for L in range(2) for K in range(12)
                           if (S1*(K+4*L))%3==j and (S1*(K+4*(1-L)))%3==h
                           and (6*L-S1*K)%12==r]
            require(len(possibilities)==1,('invalid new edge',n))
            K,S1,L=possibilities[0]
            new=tile(z,K,S1,L)
            rows.append((x,i,z,j,old,new,(k,s,l),(K,S1,L)))
            x=add(z,roots[r])
        require(x==end,'wrong endpoint')
        if idx<2:
            require(rows[0][0]==base,"wrong branch")
        else:
            # Entire entry window lies inside the indicated old station.
            gates=[(952,953),(953,952),(950,951)][idx-2]
            for j,target in enumerate(gates):
                require(all(side(a,b,y)>0 for a,b in edges(boxes[target]) for y in boxes[startbox+j]),"gate subset")
            del boxes[startbox:startbox+2]
            if idx==2:
                bridge_boxes=boxes[startbox:]
                del boxes[startbox:]
                check_disjoint(boxes+bridge_boxes)
        result.append(rows)
    require(result[0][-1][2:4]==(sub(add(x0,u),one),1),"last station")
    require(result[1][0][2:4]==(add(add(x0,v),root5),1),"first partner")
    require(result[2][0][2:4]==(add(J,root5),1),"bridge starts on correct edge")
    require(result[3][0][2:4]==(J2,0) and result[4][0][2:4]==(sub(J2,one),1),"odd-link sources")
    check_disjoint(boxes)
    if verbose:
        print("Gate words (old-new pairs including the two locator edges):", [len(x) for x in result[2:]])
        print("Checks on both independent auxiliary systems passed.")
    boxes=boxes[:3736]
    # Check the common center, the two root windows and their horizontal domains.
    R0=divquad(sub(center,x0)[:2],u[:2])
    S0=divquad(sub(sub(center,x0)[2:],mul(R0,u[2:])),(S,0))
    require(sign(sub(R0,(Fraction(26,25),0)))>0 and sign(sub(R0,(Fraction(11,10),0)))<0,'gate horizontal range')
    require(sign(sub(S0,(Fraction(14,10**7),0)))>0 and sign(sub(S0,(Fraction(15,10**7),0)))<0,'gate vertical range')
    if verbose:print("Root coordinates (1,sqrt(3)):",R0,S0)
    require([len(p) for p in result[2:]]==[103,99,109],"auxiliary lengths")
    mod2(scale(center,2))   # 2*center is a lattice translation
    # Check the two surgeries as *formal* equalities in the group ring.
    # X is the coordinate of the upper root. Phi maps it to the lower root.
    phi=(6,1,scale(center,2))
    H=[(k,s,ID[2]) for k in range(0,12,3) for s in (1,-1)]
    F=H+[group_prod(t,(4,1,roots[4])) for t in H]
    def candidate(row,side_index,origin):
        k,s,l=row[6+side_index]
        return (k,s,sub(row[4+side_index][0],lin(k,s,origin)))
    def formal(A,B):
        def images(A):return Counter(group_prod(f,t) for f in F for t in A)
        require(images(A)==images(B) and len(images(A))==16*len(A),"gateway group ring")
        require(set(A).isdisjoint(B),"redundant gateway")
    ab=[[group_prod(candidate(row,k,J),g) for g in (ID,phi)
         for row in result[2]] for k in [0,1]]
    formal(*ab)
    A=[candidate(row,0,J2) for seq in result[3:] for row in seq[1:]]
    B=[candidate(row,1,J2) for seq in result[3:] for row in seq]
    # At the upper root remove the incoming new edge. At the lower root
    # remove the outgoing old edge.
    k,s,l=result[0][-1][7]
    A.append((k,s,sub(lin(k,s,scale(one,-1)),scale(one,l))))
    k,s,l=result[1][0][6]
    A.append(group_prod((k,s,scale(one,-l)),phi))
    formal(A,B)
    if verbose:print("Formal gate switches: %d to %d, %d to %d." %
                     (len(ab[0]),len(ab[1]),len(A),len(B)))
    # A bound on first returns: the largest gap between N translated
    # centers on R/(sqrt(3) Z) is strictly less than the window length.
    for n,width in ((19,Fraction(18,100)),(26,Fraction(8,100))):
        seq=[]
        for j in range(1,n+1):
            t=(j,0)
            while sign(sub(t,(0,1)))>=0:t=sub(t,(0,1))
            seq.append(t)
        seq.sort(key=cmp_to_key(lambda x,y:sign(sub(x,y))))
        for x,y in zip(seq,seq[1:]+[add(seq[0],(0,1))]):
            require(sign(sub((width,0),sub(y,x)))>0,"return bound")
    if verbose:print("First return bounds verified: 19 and 26.")
    # Extra direct boundary test: F on the new windows and on the old windows
    # has the same total polygonal chain, with no dependence on the graph proof.
    w=branches[0][4]
    directions=[]
    for side_vector in (u,w):
        for k in range(6):
            for s in (1,-1):
                a0=lin(k,s,side_vector)
                if not any(cross(d,a0)==ZERO for d in directions):
                    directions.append(a0)
    counts=Counter()
    # Acting by rotations by 90 degrees and reflection respects the set of
    # directions.  Sum the two layers first; then symmetrize by H.
    diff=Counter()
    for rows in result[:2]:
        for _,_,_,_,old,new,_,_ in rows:
            for P,sg in ((ccw(old),-1),(ccw(new),1)):
                for poly in (P,[turn(add(t,one),4) for t in P]):
                    for y,z in edges(poly):
                        d=sub(z,y)
                        idx=next(i for i,D in enumerate(directions) if cross(D,d)==ZERO)
                        diff[idx,y]-=sg
                        diff[idx,z]+=sg
    for k in range(0,12,3):
        for s in (1,-1):
            trans=[next(j for j,vv in enumerate(directions) if cross(lin(k,s,d),vv)==ZERO)
                   for d in directions]
            for (i,y),c in diff.items():
                if c: counts[trans[i],lin(k,s,y)]+=s*c
    require(not any(counts.values()),'boundary difference for switched bands')
    if verbose:print('Direct boundary check passed for the complete band.')
    if verbose:
        print('Two branches:',[len(path) for path in result[:2]], 'disjoint folded parallelograms:',len(boxes))
        print('Height 2*10^(-%d). Mod 2 vectors (1,zeta,zeta^2,zeta^3):'%power,a,b)
    return S,x0,u,v,w,boxes,result

def divquad(x,y):
    # Intersection coordinates happen to have small denominators. Use rationals as needed.
    a,b=y
    den=a*a-3*b*b
    return tuple(Fraction(t,den) for t in mul(x,(a,-b)))

def bounds(P):
    key=cmp_to_key(lambda a,b:sign(sub(a,b)))
    X=[p[:2] for p in P]
    Y=[p[2:] for p in P]
    return min(X,key=key),max(X,key=key),min(Y,key=key),max(Y,key=key)

def misses(a,b):
    return any(sign(sub(a[j],b[j+1]))>=0 or sign(sub(b[j],a[j+1]))>=0 for j in (0,2))

def clip(P,Q):
    # Intersect two CCW convex polygons; remove zero-area results.
    for a,b in edges(Q):
        if not P:return []
        Z=[]
        v=sub(b,a)
        A=[cross(v,sub(x,a)) for x in P]
        for (x,y),(s,t) in zip(edges(P),edges(A)):
            if sign(s)>=0:Z.append(x)
            if sign(s)*sign(t)<0:
                f=divquad(s,sub(s,t))
                d=sub(y,x)
                z=add(x,mul(f,d[:2])+mul(f,d[2:]))
                Z.append(tuple(int(r) if isinstance(r,Fraction) and r.denominator==1 else r for r in z))
        P=Z
    return P if len(P)>2 and sign(area2(P))>0 else []

def group_prod(a,b):
    # Compose x -> zeta^k conjugate_if_s_negative(x) + t.
    k,s,t=a
    j,r,u=b
    return ((k+s*j)%12,s*r,add(lin(k,s,u),t))

def act(g,P):
    k,s,t=g
    return [add(lin(k,s,p),t) for p in P[::s]]

def inv(g):
    k,s,t=g
    return (-k*s%12,s,lin(-k*s,s,scale(t,-1)))

ID=(0,1,(0,0,0,0))

def fold_cells(name):
    T=(4,1,turn(ONE,4))
    def into(poly):
        possible=[(k,s,ID[2]) for k in range(0,12,3) for s in (1,-1)
                  if all(sign(p[2:])>=0 and sign(sub(p[:2],p[2:]))>=0
                         for p in act((k,s,ID[2]),poly))]
        require(len(possible)==1,'no unique chamber')
        return possible[0]
    for i,poly in enumerate(prototype(name)):
        A=into(poly)
        B=group_prod(into(act(T,poly)),T)
        parts=[poly]
        if name=='D' and i==6:
            # fan from the reflex corner
            j=next(t for t in range(len(poly)) if side(poly[t-1],poly[t],poly[(t+1)%len(poly)])<0)
            v=poly[j:]+poly[:j]
            parts=[[v[0],b,c] for b,c in zip(v[1:],v[2:])]
            require(sum2(area2(p) for p in parts)==area2(poly),'fan area')
        for p in parts:
            require(sign(area2(p))>0 and all(side(a,b,x)>=0 for a,b in edges(p) for x in p),'fan')
            for j,(a,b) in enumerate([(A,B),(B,A)]):
                yield act(a,p),group_prod(b,inv(a)),inv(a),i,j

def sum2(seq):
    q=ZERO
    for p in seq:q=add(q,p)
    return q

def overlay(verbose=True):
    cells=[list(fold_cells(n)) for n in 'DC']
    bds=[[bounds(v[0]) for v in rows] for rows in cells]
    host=[(0,0,0,0),ONE,(48,0,96,-48),(-48,48,-48,48)]
    work=[(host,ID,())]
    done=defaultdict(list)
    for stage in range(24):
        new=[]
        for poly,g,path in work:
            total=ZERO
            box=bounds(poly)
            for (reg,m,unfold,j,l),cb in zip(cells[stage%2],bds[stage%2]):
                if misses(box,cb):continue
                A=clip(poly,reg)
                if not A:continue
                total=add(total,area2(A))
                h=group_prod(m,g)
                V=act(m,A)
                record=path+((group_prod(unfold,g),j,l),)
                if stage%2 and h==ID:
                    if stage==1:require(record[0][0]==record[1][0],'distinct parallel edges')
                    done[stage//2+1].append((V,record))
                else:new.append((V,h,record))
            require(total==area2(poly),'uncovered cell')
        work=new
    require(not work,'orbits remain')
    require(sum2(area2(p) for items in done.values() for p,_ in items)==area2(host),'total area')
    if verbose:
        print('Period | refined cells | exact doubled area (denominator 48^2)')
        for p in sorted(done):
            A=sum2(area2(q) for q,_ in done[p])
            print(p,len(done[p]),A)
    return done

def switches(done,verbose=True):
    """Group all refined cells into disjoint alternating cycles.  Verify F A = F B
    as multisets of isometries for each cycle, including common cells.
    """
    def key(P):
        return tuple(sorted(set(q for j,q in enumerate(P)
                     if side(P[j-1],q,P[(j+1)%len(P)])!=0)))
    cells=[list(fold_cells(n)) for n in 'DC']
    T=(4,1,turn(ONE,4))
    H=[(k,s,ID[2]) for k in range(0,12,3) for s in (1,-1)]
    F=H+[group_prod(h,T) for h in H]
    def images(A):
        return Counter(group_prod(f,a) for a in A for f in F)
    result=[]
    for p,items in sorted(done.items()):
        reg={key(P):P for P,path in items}
        require(len(reg)==len(items),'two identical cells')
        seen=set()
        before=len(result)
        for P,path in items:
            if key(P) in seen:continue
            g=ID
            chain=[]
            for j,(a,num,l) in enumerate(path):
                V=act(g,P)
                k=key(V)
                require(k in reg and k not in seen,'not a full cycle on cells')
                seen.add(k)
                chain.append(V)
                options=[m for R,m,b,n,h in cells[j%2] if
                         (n,h)==(num,l) and group_prod(b,g)==a and
                         all(side(x,y,v)>=0 for x,y in edges(R) for v in V)]
                require(len(options)==1,'wrong itinerary')
                g=group_prod(options[0],g)
            require(g==ID and len(chain)==2*p,'closure')
            A=[a for a,_,_ in path[::2]]
            B=[a for a,_,_ in path[1::2]]
            require(images(A)==images(B) and len(images(A))==16*p,'formal switch')
            require((A==B) if p==1 else set(A).isdisjoint(B),'redundant switch')
            result.append((p,P,A,B,chain))
        require(len(seen)==len(items),'some cells unassigned')
        if verbose:print('p =',p,':',len(result)-before,'cycles')
    return result

def closed_components(proto):
    """Apply after the tiling test. Polygon interiors are disjoint,
    so intersections of closed pieces are detected at their edges.
    """
    left=set(range(len(proto)))
    n=0
    while left:
        n+=1
        stack=[left.pop()]
        while stack:
            i=stack.pop()
            for j in list(left):
                if any(meet(a,b,c,d) for a,b in edges(proto[i]) for c,d in edges(proto[j])):
                    left.remove(j)
                    stack.append(j)
    return n

if __name__=='__main__':
    for name in 'DC':
        check(prototype(name),12)
    counts=[closed_components(prototype(name)) for name in 'DC']
    require(counts==[4,1],'closed component counts')
    print('Both baseline tilings passed. Closed components of D and C:',counts)
    rotor()
    result=switches(overlay())
    require(Counter(r[0] for r in result)=={1:9,3:3,4:2,6:5,10:14,12:13},"cycle counts")
    print('Nontrivial independent switches:',sum(r[0]!=1 for r in result))
