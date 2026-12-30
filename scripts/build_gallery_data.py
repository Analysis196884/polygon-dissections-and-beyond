#!/usr/bin/env python3
"""Build gallery_data.js from exact dissection certificates in verify/.

Standard library only. Run from repo root:
    python3 scripts/build_gallery_data.py --check

Includes pure animated polygon dissections extracted from verify/ matching the
monograph figures (intro.svg, p1.png, o1.png, t1.png, hex.png, f2.png, g2.png,
g3.png, g6.png) and styled with the exact mineral palettes from those figures.
"""
from __future__ import annotations

import argparse
import cmath
from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import fan_certificate as fc
import glide_tiles as gt
import pentagon_verify as pv
import polygon_proofs as pp
import two_positions as tp


# ---------- Exact mineral palettes extracted from figs/intro.svg, t1.png, g3.png, g6.png ----------
INTRO_COOL = [
    "#027d79", "#344b73", "#348d9b", "#515a9e",
    "#78c4b9", "#7fa6cd", "#a5b4e0", "#acd8d2",
]
INTRO_WARM = [
    "#cc4c37", "#f7c049", "#b34a61", "#e69445",
    "#d57d28", "#ed9594", "#f49873", "#f9d792",
]
# Keep fresh, airy palette for trailing p5-4-2
PENT_PAL = ["#138086", "#f2c166", "#4f7cac", "#e88766"]
TP_COOL = [
    "#175f72", "#60aca1", "#2c74a1", "#9bd2ba", "#118574", "#85acdc",
    "#355497", "#65bbc9", "#345c74", "#a4dbd9", "#0b7c85", "#73b896",
    "#564e9b", "#81c9b7", "#2388a0", "#aac9e6", "#14685b", "#87b5c4",
    "#405889", "#8cd5b1", "#35768e", "#accbcf", "#306c71", "#80a5ca",
]
TP_WARM = [
    "#efad45", "#c64631", "#f7cc63", "#d46740", "#f39661", "#b24247",
    "#f4bd61", "#cf4e27", "#fccd9a", "#ba5046", "#dd823e", "#e8916b",
    "#e6a532", "#d36b50", "#fbc074", "#c94240", "#e88738", "#bf5854",
    "#f3c470", "#d46c30", "#ffcb72", "#b33e33", "#de9563", "#f8b986",
]
GLIDE_INNER = ["#0e6f69", "#c45334", "#f0b34c"]
GLIDE_FIVE = ["#0e6f69", "#c45334", "#f0b34c", "#5f8fb3", "#d97c72"]
GLIDE_OUTER = [
    "#5f8fb3", "#d97c72", "#f2c15d", "#6fb0a2", "#b95948",
    "#89a7c7", "#e59a64", "#2a7b73", "#d06c7a",
]


def _mix_hex(c1, c2, t):
    r1, g1, b1 = int(c1[1:3], 16), int(c1[3:5], 16), int(c1[5:7], 16)
    r2, g2, b2 = int(c2[1:3], 16), int(c2[3:5], 16), int(c2[5:7], 16)
    r = max(0, min(255, int(round(r1 + (r2 - r1) * t))))
    g = max(0, min(255, int(round(g1 + (g2 - g1) * t))))
    b = max(0, min(255, int(round(b1 + (b2 - b1) * t))))
    return f"#{r:02x}{g:02x}{b:02x}"


def _build_monograph_pools():
    """Return strictly unique cool and warm pools derived solely from monograph figs/ pigments."""
    cool_base = TP_COOL + INTRO_COOL + ["#0e6f69", "#5f8fb3", "#6fb0a2", "#89a7c7", "#2a7b73"]
    warm_base = TP_WARM + INTRO_WARM + ["#c45334", "#f0b34c", "#d97c72", "#f2c15d", "#b95948", "#e59a64", "#d06c7a"]

    def expand_unique(base, target, used):
        out = []
        for c in base:
            cl = c.lower()
            if cl not in used:
                used.add(cl)
                out.append(cl)
        # If more unique shades are needed, softly mix with warm paper or deep slate ink (no neon hues)
        for mix_target, t in [("#faf9f4", 0.24), ("#163746", 0.16), ("#faf9f4", 0.40)]:
            if len(out) >= target:
                break
            for c in base:
                if len(out) >= target:
                    break
                mc = _mix_hex(c, mix_target, t)
                if mc not in used:
                    used.add(mc)
                    out.append(mc)
        return out

    used = set()
    cool_pool = expand_unique(cool_base, 48, used)
    warm_pool = expand_unique(warm_base, 48, used)
    return cool_pool, warm_pool


# ---------- 2D Affine matrix utilities: [a, b, c, d, e, f] ----------
def m_id():
    return [1.0, 0.0, 0.0, 1.0, 0.0, 0.0]


def m_mul(m2, m1):
    a2, b2, c2, d2, e2, f2 = m2
    a1, b1, c1, d1, e1, f1 = m1
    return [
        a2 * a1 + c2 * b1,
        b2 * a1 + d2 * b1,
        a2 * c1 + c2 * d1,
        b2 * c1 + d2 * d1,
        a2 * e1 + c2 * f1 + e2,
        b2 * e1 + d2 * f1 + f2,
    ]


def m_translate(dx, dy):
    return [1.0, 0.0, 0.0, 1.0, float(dx), float(dy)]


def m_rotate(angle_rad, cx=0.0, cy=0.0):
    cs, sn = math.cos(angle_rad), math.sin(angle_rad)
    r = [cs, sn, -sn, cs, 0.0, 0.0]
    if cx == 0.0 and cy == 0.0:
        return r
    return m_mul(m_translate(cx, cy), m_mul(r, m_translate(-cx, -cy)))


def m_reflect_line(p1, p2, scale_n=-1.0):
    ax, ay = p1
    ux, uy = p2[0] - ax, p2[1] - ay
    norm = math.hypot(ux, uy)
    ux, uy = ux / norm, uy / norm
    nx, ny = -uy, ux
    k = 1.0 - scale_n
    lin = [1.0 - k * nx * nx, -k * nx * ny, -k * nx * ny, 1.0 - k * ny * ny, 0.0, 0.0]
    return m_mul(m_translate(ax, ay), m_mul(lin, m_translate(-ax, -ay)))


def m_eval_move(mv, t):
    typ = mv["type"]
    if typ == "translate":
        return m_translate(mv["dx"] * t, mv["dy"] * t)
    if typ == "rotate":
        return m_rotate(math.radians(mv["angle"]) * t, mv["center"][0], mv["center"][1])
    if typ == "reflect":
        return m_reflect_line(mv["axis"][0], mv["axis"][1], math.cos(math.pi * t))
    if typ == "glide":
        ref = m_reflect_line(mv["axis"][0], mv["axis"][1], math.cos(math.pi * t))
        return m_mul(m_translate(mv["dx"] * t, mv["dy"] * t), ref)
    raise ValueError(f"Unknown move type: {typ}")


def m_apply(m, pt):
    x, y = pt
    return [m[0] * x + m[2] * y + m[4], m[1] * x + m[3] * y + m[5]]


def m_inv_rigid(m):
    a, b, c, d, e, f = m
    return [a, c, b, d, -(a * e + b * f), -(c * e + d * f)]


def make_move(copies, src, dst, angle_deg=None):
    """Exact relative Euclidean isometry H = M_dst o M_src^{-1} in SVG coords."""
    mf = copies[src]["m"]
    mt = copies[dst]["m"]
    M = m_mul(mt, m_inv_rigid(mf))
    A, C, B, D, tx, ty = M
    det = A * D - B * C
    if det > 0.0:
        deg = math.degrees(math.atan2(C, A))
        if deg > 180.0:
            deg -= 360.0
        if deg <= -180.0:
            deg += 360.0
        if abs(deg) < 1e-3 and angle_deg is None:
            return {
                "type": "translate", "from": src, "to": dst,
                "dx": round_num(tx, 6), "dy": round_num(ty, 6),
            }
        if angle_deg is not None:
            deg = float(angle_deg)
        m00, m01, m10, m11 = 1.0 - A, -B, -C, 1.0 - D
        dd = m00 * m11 - m01 * m10
        cx = (m11 * tx - m01 * ty) / dd if abs(dd) > 1e-10 else 0.0
        cy = (-m10 * tx + m00 * ty) / dd if abs(dd) > 1e-10 else 0.0
        return {
            "type": "rotate", "from": src, "to": dst,
            "center": round_pt([cx, cy], 6), "angle": round_num(deg, 4),
        }
    alpha = 0.5 * math.atan2(C, A)
    if alpha < 0.0:
        alpha += math.pi
    if alpha >= math.pi - 1e-6:
        alpha = 0.0
    ux, uy = math.cos(alpha), math.sin(alpha)
    nx, ny = -uy, ux
    slide = tx * ux + ty * uy
    t_perp = tx * nx + ty * ny
    ax, ay = 0.5 * t_perp * nx, 0.5 * t_perp * ny
    axis = [round_pt([ax - 1.2 * ux, ay - 1.2 * uy], 6), round_pt([ax + 1.2 * ux, ay + 1.2 * uy], 6)]
    if abs(slide) < 1e-3:
        return {"type": "reflect", "from": src, "to": dst, "axis": axis}
    return {
        "type": "glide", "from": src, "to": dst, "axis": axis,
        "dx": round_num(slide * ux, 6), "dy": round_num(slide * uy, 6),
    }


def m_diff(m1, m2):
    return max(abs(x - y) for x, y in zip(m1, m2))


def round_num(x, p=6):
    r = round(float(x), p)
    return 0.0 if r == 0.0 else r


def round_mat(m, p=6):
    return [round_num(x, p) for x in m]


def round_pt(pt, p=6):
    return [round_num(pt[0], p), round_num(pt[1], p)]


def poly_to_d(pts, p=5):
    return "M" + " ".join(f"{round_num(x, p):g},{round_num(y, p):g}" for x, y in pts) + "Z"


def to_svg_mat(m_math):
    f = [1.0, 0.0, 0.0, -1.0, 0.0, 0.0]
    return m_mul(f, m_mul(m_math, f))


def pt_math_to_svg(z):
    return [z.real, -z.imag]


def verify_item(item):
    copies = item["copies"]
    placed = {0}
    for si, step in enumerate(item["steps"]):
        for mv in step["moves"]:
            fm = mv.get("fromMat", copies[mv["from"]]["m"])
            tm = mv.get("toMat", copies[mv["to"]]["m"])
            r0 = m_mul(m_eval_move(mv, 0.0), fm)
            r1 = m_mul(m_eval_move(mv, 1.0), fm)
            e0 = m_diff(r0, fm)
            e1 = m_diff(r1, tm)
            if e0 > 1e-4 or e1 > 1e-4:
                raise AssertionError(
                    f"{item['id']} step {si} ({step['title']}) {mv['type']}: e0={e0:.2e}, e1={e1:.2e}"
                )
            if not mv.get("ephemeral"):
                placed.add(mv["to"])
    if len(placed) != len(copies):
        missing = sorted(set(range(len(copies))) - placed)
        raise AssertionError(f"{item['id']}: unplaced copies {missing}")


# ---------- 1. Pentagon (5, 4) ----------
PHI_T = (math.sqrt(5.0) - 1.0) / 2.0
XI5 = cmath.exp(2j * math.pi / 5.0)


def pent_to_c(v):
    p, q, u, w = v
    return (p + q * PHI_T) + (u + w * PHI_T) * XI5


def cancel_and_merge_boundary(cells_raw, scale_inv):
    edge_counts = Counter()
    for cell in cells_raw:
        pts = [tuple(v) for v in cell]
        for u, v in zip(pts, pts[1:] + pts[:1]):
            if edge_counts[(v, u)] > 0:
                edge_counts[(v, u)] -= 1
                if edge_counts[(v, u)] == 0:
                    del edge_counts[(v, u)]
            else:
                edge_counts[(u, v)] += 1

    def simplify_loop(loop):
        if len(loop) < 3:
            return loop
        changed = True
        while changed and len(loop) >= 3:
            changed = False
            n = len(loop)
            keep = []
            for i in range(n):
                a, b, c = loop[i - 1], loop[i], loop[(i + 1) % n]
                if pv.cross(pv.sub(b, a), pv.sub(c, b)) == (0, 0):
                    changed = True
                    continue
                keep.append(b)
            loop = keep
        return loop

    remaining = defaultdict(list)
    for (u, v), cnt in edge_counts.items():
        for _ in range(cnt):
            remaining[u].append(v)

    loops = []
    for start in list(remaining.keys()):
        while remaining[start]:
            loop = [start]
            cur = remaining[start].pop()
            guard = 0
            while cur != start and guard < 20000:
                guard += 1
                loop.append(cur)
                cands = remaining[cur]
                if not cands:
                    break
                if len(cands) == 1:
                    nxt = cands.pop()
                else:
                    prev_dir = pent_to_c(cur) - pent_to_c(loop[-2])
                    ang_prev = cmath.phase(prev_dir)
                    best_i = max(
                        range(len(cands)),
                        key=lambda idx: (
                            (cmath.phase(pent_to_c(cands[idx]) - pent_to_c(cur)) - ang_prev + math.pi)
                            % (2 * math.pi)
                        ),
                    )
                    nxt = cands.pop(best_i)
                cur = nxt
            if cur != start:
                raise AssertionError("Open boundary loop during pentagon merge")
            loop = simplify_loop(loop)
            if len(loop) >= 3:
                loops.append([pent_to_c(v) * scale_inv for v in loop])

    proto_area = 0.0
    svg_loops = []
    for pts_m in loops:
        a = sum(p.real * q.imag - q.real * p.imag for p, q in zip(pts_m, pts_m[1:] + pts_m[:1]))
        proto_area += 0.5 * a
        svg_loops.append(poly_to_d([pt_math_to_svg(z) for z in pts_m], p=5))

    pent_area = 5.0 * 0.5 * math.sin(2.0 * math.pi / 5.0)
    if abs(proto_area - pent_area / 4.0) > 1e-6:
        raise AssertionError(f"Pentagon merged area mismatch: {proto_area} vs {pent_area / 4.0}")
    return svg_loops


def build_pentagons():
    label_map = {
        (-1, 3): ("3τ − 1", "0.292705", "3t-1"),
        (1, 0): ("1", "0.250000", "1"),
        (0, 2): ("2τ", "0.202254", "2t"),
        (2, -1): ("2 − τ", "0.180902", "2-t"),
        (1, 1): ("1 + τ", "0.154508", "1+t"),
        (2, 0): ("2", "0.125000", "2"),
    }
    sols = list(pv.solutions())
    pnew = json.loads((ROOT / "verify" / "pentagon-new.json").read_text())
    sols.append(tuple(pnew))
    items = []
    for idx, (l, m, B, cells) in enumerate(sols):
        is_new = idx == len(sols) - 1
        lam_str, a_str, slug = label_map[(l, m)]
        lam_val = l + m * PHI_T
        scale_inv = 1.0 / (4.0 * B * lam_val)
        a_val = 1.0 / (4.0 * lam_val)
        center_c = (a_val * (1.0 - XI5**4)) / (1.0 - XI5**2)
        d_list = cancel_and_merge_boundary(cells, scale_inv)
        host = [round_pt(pt_math_to_svg(XI5**k), 5) for k in range(5)]

        m_q = m_id()
        m_sq = m_reflect_line([0.0, 0.0], [1.0, 0.0], -1.0)
        m_tq = m_rotate(math.radians(144.0), center_c.real, center_c.imag)
        m_stq = m_mul(m_sq, m_tq)
        names = ["Q", "sQ", "TQ", "sTQ"]
        copies = [
            {"m": round_mat(to_svg_mat(mm), 6), "color": PENT_PAL[i], "name": names[i]}
            for i, mm in enumerate([m_q, m_sq, m_tq, m_stq])
        ]
        steps = [
            {"title": "翻折 sQ", "caption": "1 → 2 · 沿水平对称轴翻折原型 Q", "dur": 1.35, "hold": 0.42,
             "moves": [make_move(copies, 0, 1)]},
            {"title": "同时旋转 ±144°", "caption": "2 → 4 · 两份同时绕各自旋心旋转 ±144°", "dur": 1.75, "hold": 0.35,
             "moves": [make_move(copies, 0, 2, -144.0), make_move(copies, 1, 3, 144.0)]},
        ]
        items.append({
            "id": f"p5-4-{slug}" + ("-alt" if is_new else ""),
            "title": f"正五边形四等分 · λ = {lam_str}" + ("（新解）" if is_new else ""),
            "subtitle": f"a = {a_str} · {len(cells)} 胞合并为 {len(d_list)} 条轮廓",
            "category": "五边形四等分",
            "n": 5, "k": 4,
            "connected": False, "usesReflection": True,
            "source": "verify/pentagon-new.json" if is_new else "verify/pentagon_verify.py",
            "formula": f"λ = {lam_str},  a = 1/(4λ) ≈ {a_str},  c = a(1 + e⁴πi/⁵)",
            "tags": ["五边形", "图 1.4", "反射", "旋转", "新解" if is_new else "六族解"],
            "host": host, "proto": d_list, "copies": copies, "steps": steps,
            "viewBox": [-1.14, -1.14, 2.28, 2.28],
        })
    return items


# ---------- 2. Dodecagon (12, 16) & Hexagon (6, 8) (intro.svg & hex.png) ----------
SQRT3 = math.sqrt(3.0)


def zsqrt3_to_c(v, denom=48.0):
    return ((v[0] + v[1] * SQRT3) + 1j * (v[2] + v[3] * SQRT3)) / denom


def build_two_round_item(
    item_id, title, subtitle, category, n, proto_raw, t_raw, connected, source, formula, tags,
    denom=48.0, radius=1.0, cool_pal=None, warm_pal=None
):
    cool_pal = cool_pal or INTRO_COOL
    warm_pal = warm_pal or INTRO_WARM
    t_c = zsqrt3_to_c(t_raw, denom * radius)
    m = n // 3
    step_deg = 360.0 / m
    v_host = (48, 0, 0, 16) if n == 6 else (48, 0, 96, -48)
    host = [round_pt(pt_math_to_svg(zsqrt3_to_c(pp.turn(pp.scale(v_host, radius), k * (12 // n)), denom * radius)), 5) for k in range(n)]
    proto_d = [poly_to_d([pt_math_to_svg(zsqrt3_to_c(pt, denom * radius)) for pt in poly], p=5) for poly in proto_raw]

    copies = []
    copies_svg_m = []
    for layer in range(2):
        base_m = m_id() if layer == 0 else m_mul(m_rotate(math.radians(120.0)), m_translate(t_c.real, t_c.imag))
        for r in range(m):
            for flip in (False, True):
                mm = base_m
                if flip:
                    mm = m_mul(m_reflect_line([0.0, 0.0], [1.0, 0.0], -1.0), mm)
                if r:
                    mm = m_mul(m_rotate(math.radians(r * step_deg)), mm)
                sm = to_svg_mat(mm)
                copies_svg_m.append(sm)
                pal = cool_pal if layer == 0 else warm_pal
                copies.append({"m": round_mat(sm, 6), "color": pal[(2 * r + (1 if flip else 0)) % len(pal)],
                               "name": f"{'L2' if layer else 'L1'}-{r}{'s' if flip else ''}"})

    def cidx(layer, r, flip):
        return layer * (2 * m) + r * 2 + (1 if flip else 0)

    # Grouped symmetry-generator choreography (no overlapping ephemeral bridges):
    # (12, 16): 1 -> 2 (180°) -> 4 (-90°) -> 8 (off-center -120°) -> 16 (reflect all 8)
    # (6, 8):   1 -> 2 (180°) -> 4 (off-center -120°) -> 8 (reflect all 4)
    if m == 4:
        steps = [
            {
                "title": "旋转 180°",
                "caption": "1 → 2 · 绕中心旋转 180°",
                "dur": 1.25, "hold": 0.34,
                "moves": [make_move(copies, cidx(0, 0, False), cidx(0, 2, False), 180.0)],
            },
            {
                "title": "旋转 90°",
                "caption": "2 → 4 · 两份同时绕中心旋转 90°",
                "dur": 1.3, "hold": 0.42,
                "moves": [
                    make_move(copies, cidx(0, 0, False), cidx(0, 1, False), -90.0),
                    make_move(copies, cidx(0, 2, False), cidx(0, 3, False), -90.0),
                ],
            },
            {
                "title": "旋入第二轮",
                "caption": "4 → 8 · 四份同时绕各自旋心旋转 120°",
                "dur": 1.65, "hold": 0.58,
                "moves": [make_move(copies, cidx(0, r, False), cidx(1, r, False), -120.0) for r in range(4)],
            },
            {
                "title": "整体翻折",
                "caption": "8 → 16 · 八份同时沿对称轴翻面",
                "dur": 1.75, "hold": 0.35,
                "moves": [
                    make_move(copies, cidx(layer, r, False), cidx(layer, r, True))
                    for layer in range(2) for r in range(4)
                ],
            },
        ]
    else:
        steps = [
            {
                "title": "旋转 180°",
                "caption": "1 → 2 · 绕中心旋转 180°",
                "dur": 1.25, "hold": 0.36,
                "moves": [make_move(copies, cidx(0, 0, False), cidx(0, 1, False), 180.0)],
            },
            {
                "title": "旋入第二轮",
                "caption": "2 → 4 · 两份同时绕各自旋心旋转 120°",
                "dur": 1.65, "hold": 0.55,
                "moves": [
                    make_move(copies, cidx(0, 0, False), cidx(1, 0, False), -120.0),
                    make_move(copies, cidx(0, 1, False), cidx(1, 1, False), -120.0),
                ],
            },
            {
                "title": "整体翻折",
                "caption": "4 → 8 · 四份同时沿水平对称轴翻面",
                "dur": 1.75, "hold": 0.35,
                "moves": [
                    make_move(copies, cidx(layer, r, False), cidx(layer, r, True))
                    for layer in range(2) for r in range(2)
                ],
            },
        ]

    vb_r = round_num(max(math.hypot(x, y) for x, y in host) * 1.13, 4)
    return {
        "id": item_id, "title": title, "subtitle": subtitle, "category": category,
        "n": n, "k": 4 * m, "connected": connected, "usesReflection": True,
        "source": source, "formula": formula, "tags": tags,
        "host": host, "proto": proto_d, "copies": copies, "steps": steps,
        "viewBox": [-vb_r, -vb_r, 2 * vb_r, 2 * vb_r],
    }


def build_polygon_proofs_items():
    items = [
        build_two_round_item(
            "d12-16-D", "正十二边形十六等分 · 紧凑版 D", "8 个内部分支 · 标准平移 t = 1（引图左）",
            "十二边形十六等分", 12, pp.prototype("D"), pp.ONE, False, "verify/polygon_proofs.py",
            "H ∪ H·T,  T(z) = e²πi/³(z + 1)", ["十二边形", "引图", "两轮摆放", "反射", "紧凑版"],
        ),
        build_two_round_item(
            "d12-16-C", "正十二边形十六等分 · 连通版 C", "17 个内部分支 · 道路连通原型（引图右）",
            "十二边形十六等分", 12, pp.prototype("C"), pp.ONE, True, "verify/polygon_proofs.py",
            "H ∪ H·T,  T(z) = e²πi/³(z + 1)", ["十二边形", "引图", "连通", "两轮摆放", "反射"],
        ),
        build_two_round_item(
            "d12-16-B", "正十二边形十六等分 · 短平移版 B", "8 个内部分支 · 短平移 t = √3 − 1",
            "十二边形十六等分", 12, pp.prototype("B"), pp.ALT, False, "verify/polygon_proofs.py",
            "H ∪ H·T',  T'(z) = e²πi/³(z + √3 − 1)", ["十二边形", "两轮摆放", "短平移", "反射"],
        ),
        build_two_round_item(
            "h6-8-H", "正六边形八等分 · 四三角原型", "4 个等边小分支 · 标准平移 t = 1",
            "六边形八等分", 6, pp.prototype("H"), pp.ONE, False, "verify/polygon_proofs.py",
            "H ∪ H·T,  T(z) = e²πi/³(z + 1)", ["六边形", "两轮摆放", "反射"],
        ),
    ]
    for d, phase, label in [
        (1, 0, "格点族 d = 1"),
        (2, 0, "格点族 d = 2"),
        (3, 0, "格点族 d = 3（图 2.4 中）"),
        (3, 4, "格点族 d = 3 外圈换向（图 2.4 右）"),
    ]:
        hq = pp.hexagon(d, phase)
        items.append(build_two_round_item(
            f"h6-8-lat-{d}-p{phase}",
            f"正六边形八等分 · {label}",
            f"{len(hq)} 个三角格元 · 平移尺度 t = 1/{d}",
            "六边形八等分", 6, hq, pp.ONE, False, "verify/polygon_proofs.py",
            f"d = {d},  phase = {phase},  t = 1/{d},  |Q| = {len(hq)}",
            ["六边形", "图 2.4", "格点族", "两轮摆放", "反射"],
            radius=float(d),
            cool_pal=TP_COOL[:8],
            warm_pal=TP_WARM[:8],
        ))
    return items


# ---------- 3. Two-positions three ratios (t1.png!) from verify/two_positions.py ----------
def two_pos_proto_paths(data_tables, n):
    q = tp.read(data_tables)
    d = max(x for x, _ in q[0]) + 1
    C = math.cos(2.0 * math.pi / n)
    S = math.sin(2.0 * math.pi / n)

    edge_map = {}
    vv = {}

    def key(v):
        return f"{v[0]},{v[1]},{v[2]}"

    def add_edge(u, v):
        ka, kb = key(u), key(v)
        vv[ka] = u
        vv[kb] = v
        ek = f"{ka};{kb}" if ka < kb else f"{kb};{ka}"
        if ek in edge_map:
            del edge_map[ek]
        else:
            edge_map[ek] = (ka, kb)

    for k in range(2):
        for (x, y), mask in q[k].items():
            for l in range(8):
                if (mask >> l) & 1:
                    s = -1 if (l & 2) else 1
                    b = -1 if (l & 1) else 1
                    pts = []
                    for u, v in [(2 * k, 2 * k), (2, 0), (1, 1)]:
                        U, V = 2 * x + u, 2 * y + v
                        pts.append((s, U, V * b) if l < 4 else (s, V, U * b))
                    for i in range(3):
                        add_edge(pts[i], pts[(i + 1) % 3])

    adj = defaultdict(list)
    for ek, (ka, kb) in edge_map.items():
        adj[ka].append((ek, kb))
        adj[kb].append((ek, ka))

    def to_svg_xy(vk):
        s, u, v = vv[vk]
        xm = s * (u + C * abs(v)) / (2.0 * d)
        ym = s * S * v / (2.0 * d)
        return [xm, -ym]

    used = set()
    loops = []
    for ek, (ka, kb) in edge_map.items():
        if ek in used:
            continue
        used.add(ek)
        pts = [to_svg_xy(ka)]
        cur = kb
        guard = 0
        while cur != ka and guard < 20000:
            guard += 1
            pts.append(to_svg_xy(cur))
            nxt_edge = next(((e, nb) for e, nb in adj[cur] if e not in used), None)
            if nxt_edge is None:
                break
            used.add(nxt_edge[0])
            cur = nxt_edge[1]
        loops.append(poly_to_d(pts, p=5))
    return loops, d


def build_two_pos_item(item_id, title, subtitle, n, data_tables, kind, tags):
    proto_d, d = two_pos_proto_paths(data_tables, n)
    ang_step = 360.0 / n
    host = [round_pt(pt_math_to_svg(cmath.exp(2j * math.pi * k / n)), 5) for k in range(n)]
    dx = 1.0 / d

    A, B = tp.actions(data_tables, n)
    tp.coverage(tp.read(data_tables), A, B, n)

    copies = []
    for layer, acts in enumerate([A, B]):
        pal = TP_COOL if layer == 0 else TP_WARM
        for idx, (j, e) in enumerate(acts):
            mm = m_id()
            if layer == 1:
                mm = m_translate(dx, 0.0)
            if e == -1:
                mm = m_mul(m_reflect_line([0.0, 0.0], [1.0, 0.0], -1.0), mm)
            if j:
                mm = m_mul(m_rotate(math.radians(j * ang_step)), mm)
            col = pal[idx % len(pal)]
            copies.append({
                "m": round_mat(to_svg_mat(mm), 6),
                "color": col,
                "name": f"{'L2' if layer else 'L1'}-{j}{'s' if e == -1 else ''}",
            })

    nA = len(A)
    name_to_idx = {cp["name"]: i for i, cp in enumerate(copies)}
    steps = []
    if kind == "EVEN":
        # 1 -> 3 (±120°) -> 6 (+60°) -> 12 (+30°, revealing 6 voids) -> 18 (translate all 6)
        steps = [
            {
                "title": "旋转 ±120°",
                "caption": "1 → 3 · 同时绕中心旋转 ±120°",
                "dur": 1.35, "hold": 0.35,
                "moves": [make_move(copies, 0, 4, -120.0), make_move(copies, 0, 8, 120.0)],
            },
            {
                "title": "转角减半 60°",
                "caption": "3 → 6 · 三份同时旋转 60°",
                "dur": 1.3, "hold": 0.35,
                "moves": [make_move(copies, i, i + 2, -60.0) for i in (0, 4, 8)],
            },
            {
                "title": "转角减半 30°",
                "caption": "6 → 12 · 六份同时旋转 30°（留出六个对称缺口）",
                "dur": 1.25, "hold": 0.72,
                "moves": [make_move(copies, i, i + 1, -30.0) for i in (0, 2, 4, 6, 8, 10)],
            },
            {
                "title": "平移补齐",
                "caption": "12 → 18 · 六份同时平移填满缺口",
                "dur": 1.5, "hold": 0.35,
                "moves": [make_move(copies, 2 * s, nA + s) for s in range(len(B))],
            },
        ]
        formula = f"比例 2∶3 · n = {n},  k = {len(copies)},  第二轮：z → ζ²ˢ(z + 1/{d})"
    elif kind == "FIVE":
        # 1 -> 2 (180°) -> 4 (+90°) -> 12 (±30° fan) -> 16 (translate 4) -> 20 (reflect 4)
        steps = [
            {
                "title": "旋转 180°",
                "caption": "1 → 2 · 绕中心旋转 180°",
                "dur": 1.2, "hold": 0.3,
                "moves": [make_move(copies, 0, 6, 180.0)],
            },
            {
                "title": "旋转 90°",
                "caption": "2 → 4 · 两份同时绕中心旋转 90°",
                "dur": 1.25, "hold": 0.35,
                "moves": [make_move(copies, 0, 3, -90.0), make_move(copies, 6, 9, -90.0)],
            },
            {
                "title": "双向展开 ±30°",
                "caption": "4 → 12 · 四份同时向两侧旋转 ±30°",
                "dur": 1.45, "hold": 0.62,
                "moves": [
                    mv
                    for b in (0, 3, 6, 9)
                    for mv in (make_move(copies, b, (b + 1) % 12, -30.0), make_move(copies, b, (b - 1) % 12, 30.0))
                ],
            },
            {
                "title": "平移补入",
                "caption": "12 → 16 · 四份同时平移补入核心",
                "dur": 1.35, "hold": 0.48,
                "moves": [
                    make_move(copies, name_to_idx[f"L1-{j}"], name_to_idx[f"L2-{j}"])
                    for j in (2, 5, 8, 11)
                ],
            },
            {
                "title": "对称翻折",
                "caption": "16 → 20 · 四份同时沿对称轴翻面",
                "dur": 1.6, "hold": 0.35,
                "moves": [
                    make_move(copies, name_to_idx[f"L2-{j}"], name_to_idx[f"L2-{j - 1}s"])
                    for j in (2, 5, 8, 11)
                ],
            },
        ]
        formula = f"比例 3∶5 · n = {n},  k = {len(copies)},  第二轮交替翻面"
    else:
        # SEVEN family: A = [(0,1)..(n-1,1), (0,-1)..(n-1,-1)], every L2 piece is a pure translation of L1!
        if n == 12:
            steps = [
                {
                    "title": "旋转 180°",
                    "caption": "1 → 2 · 绕中心旋转 180°",
                    "dur": 1.2, "hold": 0.3,
                    "moves": [make_move(copies, 0, 6, 180.0)],
                },
                {
                    "title": "旋转 90°",
                    "caption": "2 → 4 · 两份同时绕中心旋转 90°",
                    "dur": 1.25, "hold": 0.35,
                    "moves": [make_move(copies, 0, 3, -90.0), make_move(copies, 6, 9, -90.0)],
                },
                {
                    "title": "双向展开 ±30°",
                    "caption": "4 → 12 · 四份同时向两侧旋转 ±30°",
                    "dur": 1.45, "hold": 0.45,
                    "moves": [
                        mv
                        for b in (0, 3, 6, 9)
                        for mv in (make_move(copies, b, (b + 1) % 12, -30.0), make_move(copies, b, (b - 1) % 12, 30.0))
                    ],
                },
                {
                    "title": "整体翻折",
                    "caption": "12 → 24 · 十二份同时沿对称轴翻面",
                    "dur": 1.65, "hold": 0.58,
                    "moves": [make_move(copies, j, n + j) for j in range(n)],
                },
            ]
        else:
            steps = [
                {
                    "title": "旋转 ±120°",
                    "caption": "1 → 3 · 同时绕中心旋转 ±120°",
                    "dur": 1.25, "hold": 0.32,
                    "moves": [make_move(copies, 0, 2, -120.0), make_move(copies, 0, 4, 120.0)],
                },
                {
                    "title": "转角减半 60°",
                    "caption": "3 → 6 · 三份同时旋转 60°",
                    "dur": 1.3, "hold": 0.42,
                    "moves": [make_move(copies, i, i + 1, -60.0) for i in (0, 2, 4)],
                },
                {
                    "title": "整体翻折",
                    "caption": "6 → 12 · 六份同时沿对称轴翻面",
                    "dur": 1.6, "hold": 0.55,
                    "moves": [make_move(copies, j, n + j) for j in range(n)],
                },
            ]
        l2_trans_moves = []
        for bi, (j, e) in enumerate(B):
            src_name = f"L1-{j}{'s' if e == -1 else ''}"
            l2_trans_moves.append(make_move(copies, name_to_idx[src_name], nA + bi))
        steps.append({
            "title": "平移补齐",
            "caption": f"{nA} → {nA + len(B)} · {len(B)} 份同时平移填满内圈",
            "dur": 1.55, "hold": 0.35,
            "moves": l2_trans_moves,
        })
        formula = f"比例 1∶3 · n = {n},  k = {len(copies)},  第二轮双方向成对补齐"

    cat = "纯旋转平移" if kind == "EVEN" else "双层平移"
    return {
        "id": item_id, "title": title, "subtitle": subtitle, "category": cat,
        "n": n, "k": len(copies), "connected": False, "usesReflection": (kind != "EVEN"),
        "source": "verify/two_positions.py", "formula": formula, "tags": tags,
        "host": host, "proto": proto_d, "copies": copies, "steps": steps,
        "viewBox": [-1.14, -1.14, 2.28, 2.28],
    }


def build_two_positions_items():
    return [
        build_two_pos_item(
            "tp-12-18-even", "正十二边形十八等分 · 比例 2∶3", "d = 9 · 两位置纯旋转平移（图 2.2 左）",
            12, tp.EVEN, "EVEN", ["十二边形", "图 2.2", "两位置", "无反射", "2:3"],
        ),
        build_two_pos_item(
            "tp-12-20-five", "正十二边形二十等分 · 比例 3∶5", "d = 15 · 第二轮交替翻面（图 2.2 中）",
            12, tp.FIVE, "FIVE", ["十二边形", "图 2.2", "两位置", "交替翻面", "3:5"],
        ),
        build_two_pos_item(
            "tp-12-36-seven", "正十二边形三十六等分 · 比例 1∶3", "d = 3 · 最小尺度七边族（图 2.2 右）",
            12, tp.SEVEN, "SEVEN", ["十二边形", "图 2.2", "两位置", "反射", "1:3"],
        ),
        build_two_pos_item(
            "tp-6-18-seven", "正六边形十八等分 · 比例 1∶3", "d = 3 · 七边族最小正六边形",
            6, tp.SEVEN, "SEVEN", ["六边形", "两位置", "反射", "1:3"],
        ),
    ]


# ---------- 4. Fan two-position (2m, 3m) (f2.png) ----------
def build_fan_item(m, d=3):
    q = fc.prototype(m, d)
    n, k = 2 * m, 3 * m
    rho = cmath.exp(1j * math.pi / m)
    host = [round_pt(pt_math_to_svg(rho**j), 5) for j in range(n)]
    proto_d = []
    for j, x, y, down in q:
        pts = [(x, y), (x + 1, y), (x, y + 1)] if not down else [(x + 1, y + 1), (x, y + 1), (x + 1, y)]
        proto_d.append(poly_to_d([pt_math_to_svg((rho**j) * (a + b * rho) / d) for a, b in pts], p=5))

    step_deg = 180.0 / m
    copies = [
        {"m": round_mat(to_svg_mat(m_rotate(math.radians(a * step_deg))), 6),
         "color": TP_COOL[a % len(TP_COOL)], "name": f"R1-{a}"}
        for a in range(n)
    ]
    dx = 1.0 / d
    for s in range(m):
        mm = m_mul(m_rotate(math.radians(2 * s * step_deg)), m_translate(dx, 0.0))
        copies.append({"m": round_mat(to_svg_mat(mm), 6), "color": TP_WARM[s % len(TP_WARM)], "name": f"R2-{s}"})

    # Grouped odd-b (2b, 3b) choreography: bilateral ±stepEven -> halve angle -> translate all b
    step_even = 2.0 * step_deg
    half_steps = m // 2
    steps = []
    cur_pos, cur_neg, count = 0, 0, 1
    for s in range(1, half_steps + 1):
        nxt_pos = (cur_pos + 2) % n
        nxt_neg = (cur_neg - 2 + n) % n
        before = count
        count += 2
        steps.append({
            "title": f"旋转 ±{round_num(step_even, 1):g}°",
            "caption": f"{before} → {count} · 同时向两侧旋转 ±{round_num(step_even, 1):g}°",
            "dur": max(1.05, 1.35 - (s - 1) * 0.12),
            "hold": 0.28 if s < half_steps else 0.42,
            "moves": [
                make_move(copies, cur_pos, nxt_pos, -step_even),
                make_move(copies, cur_neg, nxt_neg, step_even),
            ],
        })
        cur_pos, cur_neg = nxt_pos, nxt_neg
    steps.append({
        "title": f"转角减半 {round_num(step_deg, 1):g}°",
        "caption": f"{m} → {n} · 转角减半旋转 {round_num(step_deg, 1):g}°（留出 {m} 个对称缺口）",
        "dur": 1.3, "hold": 0.72,
        "moves": [make_move(copies, 2 * j, 2 * j + 1, -step_deg) for j in range(m)],
    })
    steps.append({
        "title": "平移补齐",
        "caption": f"{n} → {k} · {m} 份同时平移填满缺口",
        "dur": 1.5, "hold": 0.35,
        "moves": [make_move(copies, 2 * j, n + j) for j in range(m)],
    })

    return {
        "id": f"fan-{n}-{k}", "title": f"正{n}边形{k}等分 · 扇区两位置",
        "subtitle": f"m = {m}, d = {d} · 比例 2∶3 · {len(q)} 个三角胞",
        "category": "纯旋转平移", "n": n, "k": k,
        "connected": False, "usesReflection": False,
        "source": "verify/fan_certificate.py",
        "formula": f"n = 2m = {n},  k = 3m = {k},  第二轮：z → ρ²ˢ(z + 1/{d})",
        "tags": [f"{n}边形", "图 2.1", "扇区构造", "无反射", "2:3"],
        "host": host, "proto": proto_d, "copies": copies, "steps": steps,
        "viewBox": [-1.14, -1.14, 2.28, 2.28],
    }


# ---------- 5. Glide-reflection (g2.png, g3.png, g6.png, glide_lab.html) ----------
def build_glide_item(item_id, title, subtitle, n, shape_fn, tags, m=3, rings=1):
    raw_shape = shape_fn()
    r, v, p = gt.frame(n, m)
    scale = 1.0 / (rings * abs(v))
    host = [round_pt(pt_math_to_svg(rings * v * (r**k) * scale), 5) for k in range(n)]
    proto_m = [z * scale for z in raw_shape]
    proto_d = [poly_to_d([pt_math_to_svg(z) for z in proto_m], p=5)]
    dx = (p - v.real) * scale
    v_svg = [v.real * scale, -v.imag * scale]
    rot_deg = 360.0 / n

    copies = []
    copies_svg_m = []
    idx_map = {}
    ref_map = {(j, k, i): [z * scale for z in poly] for (j, i, k), poly in gt.pieces(n, raw_shape, m, rings)}

    # Strictly unique colors drawn solely from the monograph's cool/warm mineral palettes
    # Alternating cool/warm across adjacent tiles inside each sector matches t1.png / intro.svg.
    cool_pool, warm_pool = _build_monograph_pools()
    ci = 0
    wi = 0

    for j in range(rings):
        row_cnt = m * (2 * j + 1)
        y_ax_j = (j + 0.5) * v.imag * scale
        gj = m_mul(m_translate(dx, 0.0), m_reflect_line([0.0, y_ax_j], [1.0, y_ax_j], -1.0))
        base_j = m_translate(j * v.real * scale, j * v.imag * scale)
        for k in range(n):
            for i in range(row_cnt):
                mm = base_j
                for _ in range(i):
                    mm = m_mul(gj, mm)
                if k:
                    mm = m_mul(m_rotate(math.radians(k * rot_deg)), mm)
                sm = to_svg_mat(mm)
                idx = len(copies)
                idx_map[(j, k, i)] = idx
                copies_svg_m.append(sm)
                if rings == 2 and j == 0:
                    # Inner ring stays cool mineral; alternate dark/light steps by pulling from cool_pool
                    col = cool_pool[ci]
                    ci += 1
                else:
                    # Alternate cool and warm mineral pigments so adjacent glide tiles pop harmoniously
                    if (k + i) % 2 == 0:
                        col = cool_pool[ci]
                        ci += 1
                    else:
                        col = warm_pool[wi]
                        wi += 1
                copies.append({"m": round_mat(sm, 6), "color": col, "name": f"R{j}-S{k}-G{i}"})

    for (j, k, i), idx in idx_map.items():
        for pt_orig, pt_ref in zip(proto_m, ref_map[(j, k, i)]):
            got = m_apply(copies_svg_m[idx], pt_math_to_svg(pt_orig))
            exp = pt_math_to_svg(pt_ref)
            if math.hypot(got[0] - exp[0], got[1] - exp[1]) > 1e-6:
                raise AssertionError(f"Glide mismatch {item_id} ({j},{k},{i})")

    steps = []
    placed_cnt = 1
    for j in range(rings):
        row_cnt = m * (2 * j + 1)
        if j > 0:
            steps.append({
                "title": f"外扩至第 {j + 1} 圈",
                "caption": f"{placed_cnt} → {placed_cnt + 1} · 沿径向平移进入第 {j + 1} 圈起点",
                "dur": 1.15, "hold": 0.3,
                "moves": [make_move(copies, idx_map[(0, 0, 0)], idx_map[(j, 0, 0)])],
            })
            placed_cnt += 1
        # First two glide reflections highlight glide^2 = pure translation
        steps.append({
            "title": "首次滑移反射",
            "caption": f"{placed_cnt} → {placed_cnt + 1} · 沿水平镜轴滑移反射",
            "dur": 1.45, "hold": 0.32,
            "moves": [make_move(copies, idx_map[(j, 0, 0)], idx_map[(j, 0, 1)])],
        })
        placed_cnt += 1
        steps.append({
            "title": "再次滑移反射",
            "caption": f"{placed_cnt} → {placed_cnt + 1} · 重复同一滑移反射（两次合成恰为纯平移）",
            "dur": 1.45, "hold": 0.62,
            "moves": [make_move(copies, idx_map[(j, 0, 1)], idx_map[(j, 0, 2)])],
        })
        placed_cnt += 1
        # Remaining tiles in Sector 0 advance in pairs using the induced pure translation glide^2
        cur_pair = 1
        while cur_pair + 2 < row_cnt:
            pair_moves = [make_move(copies, idx_map[(j, 0, cur_pair)], idx_map[(j, 0, cur_pair + 2)])]
            if cur_pair + 3 < row_cnt:
                pair_moves.append(make_move(copies, idx_map[(j, 0, cur_pair + 1)], idx_map[(j, 0, cur_pair + 3)]))
            nxt_cnt = placed_cnt + len(pair_moves)
            steps.append({
                "title": "合成平移延伸",
                "caption": f"{placed_cnt} → {nxt_cnt} · 以两次滑移合成的纯平移向前延伸",
                "dur": 1.15, "hold": 0.28 if cur_pair + 4 < row_cnt else 0.5,
                "moves": pair_moves,
            })
            placed_cnt = nxt_cnt
            cur_pair += 2

        # Rotate the assembled sector as one rigid block around the center
        def sector_moves(src_s, dst_s, ang_deg):
            return [
                make_move(copies, idx_map[(j, src_s, i)], idx_map[(j, dst_s, i)], ang_deg)
                for i in range(row_cnt)
            ]

        if n == 8:
            steps.append({
                "title": "整组旋转 180°",
                "caption": f"{placed_cnt} → {placed_cnt + row_cnt} · 整组绕中心旋转 180°",
                "dur": 1.3, "hold": 0.3,
                "moves": sector_moves(0, 4, 180.0),
            })
            placed_cnt += row_cnt
            steps.append({
                "title": "整组旋转 90°",
                "caption": f"{placed_cnt} → {placed_cnt + 2 * row_cnt} · 两组同时绕中心旋转 90°",
                "dur": 1.25, "hold": 0.3,
                "moves": sector_moves(0, 2, -90.0) + sector_moves(4, 6, -90.0),
            })
            placed_cnt += 2 * row_cnt
            steps.append({
                "title": "整组旋转 45°",
                "caption": f"{placed_cnt} → {placed_cnt + 4 * row_cnt} · 四组同时旋转 45° 填满",
                "dur": 1.35, "hold": 0.35,
                "moves": [mv for s in (0, 2, 4, 6) for mv in sector_moves(s, s + 1, -45.0)],
            })
            placed_cnt += 4 * row_cnt
        elif n == 9:
            steps.append({
                "title": "整组旋转 ±120°",
                "caption": f"{placed_cnt} → {placed_cnt + 2 * row_cnt} · 整组向两侧同时旋转 ±120°",
                "dur": 1.35, "hold": 0.4,
                "moves": sector_moves(0, 3, -120.0) + sector_moves(0, 6, 120.0),
            })
            placed_cnt += 2 * row_cnt
            steps.append({
                "title": "整组展开 ±40°",
                "caption": f"{placed_cnt} → {placed_cnt + 6 * row_cnt} · 三组同时向两侧旋转 ±40° 填满",
                "dur": 1.45, "hold": 0.35,
                "moves": [
                    mv
                    for s in (0, 3, 6)
                    for mv in (sector_moves(s, (s + 1) % 9, -40.0) + sector_moves(s, (s + 8) % 9, 40.0))
                ],
            })
            placed_cnt += 6 * row_cnt
        else:
            waves = n // 2
            cur_p, cur_n = 0, 0
            for w in range(1, waves + 1):
                nxt_p = (cur_p + 1) % n
                nxt_n = (cur_n - 1 + n) % n
                nxt_cnt = placed_cnt + 2 * row_cnt
                steps.append({
                    "title": f"整组旋转 ±{round_num(rot_deg, 1):g}°",
                    "caption": f"{placed_cnt} → {nxt_cnt} · 向两侧同时旋转 ±{round_num(rot_deg, 1):g}°",
                    "dur": max(1.15, 1.4 - (w - 1) * 0.12),
                    "hold": 0.3 if w < waves else 0.42,
                    "moves": sector_moves(cur_p, nxt_p, -rot_deg) + sector_moves(cur_n, nxt_n, rot_deg),
                })
                placed_cnt = nxt_cnt
                cur_p, cur_n = nxt_p, nxt_n

    return {
        "id": item_id, "title": title, "subtitle": subtitle, "category": "滑移反射",
        "n": n, "k": len(copies), "connected": True, "usesReflection": True,
        "source": "verify/glide_tiles.py",
        "formula": f"m = {m},  rings = {rings},  G(z) = z̄ + ({round_num(dx, 4):g} + {round_num(v.imag * scale, 4):g}i)",
        "tags": tags, "host": host, "proto": proto_d, "copies": copies, "steps": steps,
        "viewBox": [-1.14, -1.14, 2.28, 2.28],
    }


def build_glide_items():
    return [
        build_glide_item(
            "glide-5-15-eq", "正五边形十五等分 · 等边轮廓", "7 条单位边 · 单圈滑移反射（图 2.6 中）", 5,
            lambda: gt.equilateral(5), ["五边形", "图 2.6", "滑移反射", "连通"],
        ),
        build_glide_item(
            "glide-5-60-eq2", "正五边形六十等分 · 两圈扩张", "15 + 45 份 · 逐圈滑移反射（图 2.6 右）", 5,
            lambda: gt.equilateral(5), ["五边形", "图 2.6", "滑移反射", "连通", "两圈"], rings=2,
        ),
        build_glide_item(
            "glide-7-21-eq", "正七边形二十一等分 · 等边轮廓", "9 条单位边 · 连通滑移反射（图 2.5）", 7,
            lambda: gt.equilateral(7), ["七边形", "图 2.5", "滑移反射", "连通"],
        ),
        build_glide_item(
            "glide-8-24-eq", "正八边形二十四等分 · 等边轮廓", "11 条单位边 · 连通滑移反射", 8,
            lambda: gt.equilateral(8), ["八边形", "滑移反射", "连通"],
        ),
        build_glide_item(
            "glide-8-40-arc", "正八边形四十等分 · 圆弧内接折线", "m = 5 · 扇区五份滑移反射", 8,
            lambda: gt.arc(8, 5), ["八边形", "滑移反射", "连通", "圆弧折线"], m=5,
        ),
        build_glide_item(
            "glide-9-27-short", "正九边形二十七等分 · 7 边短轮廓", "7 条单位边 · 菱形短轮廓（图 2.7 左）", 9,
            lambda: gt.short(9), ["九边形", "图 2.7", "滑移反射", "连通", "短轮廓"],
        ),
        build_glide_item(
            "glide-9-27-flip", "正九边形二十七等分 · 9 边翻折轮廓", "9 条单位边 · 菱形翻转轮廓（图 2.7 中）", 9,
            lambda: gt.short(9, True), ["九边形", "图 2.7", "滑移反射", "连通", "翻折轮廓"],
        ),
        build_glide_item(
            "glide-9-27-eq", "正九边形二十七等分 · 13 边等边轮廓", "13 条单位边 · 连通滑移反射（图 2.7 右）", 9,
            lambda: gt.equilateral(9), ["九边形", "图 2.7", "滑移反射", "连通", "等边轮廓"],
        ),
    ]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--config", type=Path, default=ROOT / "gallery_selection.json")
    args = parser.parse_args()

    from build_studio_items import build_studio_entry, load_studio_data
    helpers = {
        "INTRO_COOL": INTRO_COOL,
        "INTRO_WARM": INTRO_WARM,
        "TP_COOL": TP_COOL,
        "TP_WARM": TP_WARM,
        "make_move": make_move,
        "poly_to_d": poly_to_d,
        "to_svg_mat": to_svg_mat,
        "round_mat": round_mat,
        "round_pt": round_pt,
    }

    if not args.config.exists():
        raise FileNotFoundError(f"Missing gallery selection config: {args.config}")

    # Build all base (verify/) items into a lookup map
    base_pool = []
    base_pool.extend(build_polygon_proofs_items())
    base_pool.extend(build_two_positions_items())
    base_pool.extend([build_fan_item(3, 3), build_fan_item(5, 3), build_fan_item(7, 3)])
    base_pool.extend(build_glide_items())
    base_pool.extend(build_pentagons())
    base_by_id = {c["id"]: c for c in base_pool}

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    entries = cfg.get("items", [])
    hd, rd = load_studio_data(ROOT)
    constructions = []
    seen_ids = set()
    for entry in entries:
        if not entry.get("enabled", True):
            continue
        if "kind" in entry:
            item = build_studio_entry(entry, helpers, hd, rd)
        else:
            item_id = entry["id"]
            if item_id not in base_by_id:
                raise KeyError(
                    f"Unknown base id {item_id!r} in {args.config.name}. "
                    f"Available: {sorted(base_by_id.keys())}"
                )
            item = dict(base_by_id[item_id])
            if "title" in entry:
                item["title"] = entry["title"]
            if "subtitle" in entry:
                item["subtitle"] = entry["subtitle"]
            if "category" in entry:
                item["category"] = entry["category"]
        if item["id"] in seen_ids:
            raise ValueError(f"Duplicate item id {item['id']!r} in {args.config.name}")
        seen_ids.add(item["id"])
        constructions.append(item)

    for item in constructions:
        verify_item(item)

    payload = {"constructions": constructions}
    js = "window.GALLERY_DATA = " + json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + ";\n"
    out_path = ROOT / "gallery_data.js"
    out_path.write_text(js, encoding="utf-8")
    print(f"OK: wrote {out_path.name} ({len(js.encode('utf-8')) / 1024:.1f} KiB)")
    print(f"    {len(constructions)} pure animated constructions")
    for c in constructions:
        print(f"    - {c['id']:18s}  ({c['n']:2d}, {c['k']:2d})  {len(c['steps']):2d} steps  {len(c['proto']):3d} paths")


if __name__ == "__main__":
    main()
