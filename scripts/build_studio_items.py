#!/usr/bin/env python3
"""Curated, deduplicated dissection builders extracted from:
  - drafts/polygon-studio.html (原位重组, 折带风轮, 菱形选路, 回文折线, 缩小再拼)
  - drafts/square-rosettes.html (方格花结)

Imported by scripts/build_gallery_data.py. Uses exact Euclidean relative
isometries (zero ephemeral steps, zero fromMat/toMat overrides) and strictly
unique mineral pigments derived from figs/.
"""
from __future__ import annotations

from collections import defaultdict
import json
import math
from pathlib import Path
import re


def _tr(p):
    return (p[0] + p[1] * 0.5, p[1] * math.sqrt(3.0) * 0.5)


def _add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def _mul(a, k):
    return (a[0] * k, a[1] * k)


def _R(t):
    return (math.cos(t), math.sin(t))


def _rot(p, t):
    c, s = math.cos(t), math.sin(t)
    return (p[0] * c - p[1] * s, p[0] * s + p[1] * c)


def _dist(a):
    return math.hypot(a[0], a[1])


def _cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def _clean(poly, tol=1e-5):
    n = len(poly)
    out = [
        poly[i]
        for i in range(n)
        if abs(_cross(_sub(poly[i], poly[(i - 1) % n]), _sub(poly[(i + 1) % n], poly[i]))) > tol
    ]
    return out if len(out) >= 3 else poly


def _key(p):
    return (round(p[0] * 1e6), round(p[1] * 1e6))


def _outline(loops):
    es = {}
    for l in loops:
        for i in range(len(l)):
            a, b = l[i], l[(i + 1) % len(l)]
            x, y = _key(a), _key(b)
            if (y, x) in es:
                del es[(y, x)]
            else:
                es[(x, y)] = (a, b)
    nxt = {k[0]: (k[1], v) for k, v in es.items()}
    k = next(iter(nxt))
    out = []
    while k in nxt:
        nk, (a, _b) = nxt.pop(k)
        out.append(a)
        k = nk
    return _clean(out)


def _mix_hex(c1, c2, t):
    r1, g1, b1 = int(c1[1:3], 16), int(c1[3:5], 16), int(c1[5:7], 16)
    r2, g2, b2 = int(c2[1:3], 16), int(c2[3:5], 16), int(c2[5:7], 16)
    r = max(0, min(255, int(round(r1 + (r2 - r1) * t))))
    g = max(0, min(255, int(round(g1 + (g2 - g1) * t))))
    b = max(0, min(255, int(round(b1 + (b2 - b1) * t))))
    return f"#{r:02x}{g:02x}{b:02x}"


# Exact crisp luminous mineral palettes from drafts/square-rosettes.html & drafts/polygon-studio.html
ELEGANT_WHEEL = [
    "#154766", "#126879", "#168b86", "#54a79a",
    "#abd1ad", "#f4d387", "#eea657", "#e07648",
    "#bd4646", "#8b4057", "#504464", "#304563",
]
ELEGANT_MINERAL = [
    "#0d6570", "#f0af58", "#b94841", "#5ba399",
    "#2f4366", "#dc7850", "#8f4b6e", "#d4bf70",
    "#4c7498", "#6bb1ad", "#b85847", "#3f7d6e",
]
FIVEFOLD_COOL = [
    "#096e64", "#58a896", "#a4cec3", "#e0ecef", "#7b9fba",
    "#175e67", "#6ea8a6", "#b8d4d6", "#cee3de", "#537a99",
]
# Fresh, airy, clear palette for trailing sr-big-* items (no muddy brown/olive/rust)
FRESH_MINERAL = [
    "#138086", "#f2c166", "#4f7cac", "#e88766",
    "#2a9d8f", "#7cc4b5", "#f4a261", "#6f8fbf",
    "#8ecae6", "#d97268", "#4ca1af", "#b5e2c9",
]


def _wheel_color(t):
    t = t % 1.0
    m = len(ELEGANT_WHEEL)
    f = t * m
    j = int(math.floor(f)) % m
    a = f - math.floor(f)
    return _mix_hex(ELEGANT_WHEEL[j], ELEGANT_WHEEL[(j + 1) % m], a)


def _ensure_unique_colors(colors):
    """Ensure every copy has a strictly unique hex via imperceptible deterministic nudge if needed."""
    used = set()
    out = []
    for i, c in enumerate(colors):
        cl = c.lower()
        if cl not in used:
            used.add(cl)
            out.append(cl)
            continue
        r, g, b = int(cl[1:3], 16), int(cl[3:5], 16), int(cl[5:7], 16)
        step = 1
        while True:
            delta = (step // 2 + 1) * (1 if step % 2 else -1)
            nr = max(0, min(255, r + delta))
            ng = max(0, min(255, g + (delta if step % 3 == 0 else 0)))
            nb = max(0, min(255, b - (delta if step % 2 == 0 else 0)))
            cand = f"#{nr:02x}{ng:02x}{nb:02x}"
            if cand not in used:
                used.add(cand)
                out.append(cand)
                break
            step += 1
    return out


def _make_unique_palette(count, base_colors):
    """Return `count` strictly unique mineral hex colors derived from monograph palettes."""
    used = set()
    out = []

    def push(c):
        cl = c.lower()
        if cl not in used:
            used.add(cl)
            out.append(cl)
            return True
        return False

    for c in base_colors:
        push(c)
        if len(out) >= count:
            return out

    # Softly tint toward warm paper / deep slate ink so large tilings stay harmonious
    mixes = [
        ("#faf9f4", 0.16), ("#1d3648", 0.14), ("#faf9f4", 0.30),
        ("#1d3648", 0.26), ("#eef2ee", 0.22), ("#a94a44", 0.12),
        ("#0d6570", 0.12), ("#d9a054", 0.14), ("#faf9f4", 0.42),
        ("#1d3648", 0.36), ("#324664", 0.16), ("#834358", 0.14),
    ]
    for tgt, t in mixes:
        for c in base_colors:
            push(_mix_hex(c, tgt, t))
            if len(out) >= count:
                return out

    # Final deterministic fallback using slight pairwise blends within base_colors
    step = 0
    while len(out) < count:
        i = step % len(base_colors)
        j = (step // len(base_colors) + 1) % len(base_colors)
        t = 0.2 + 0.15 * ((step // (len(base_colors) * len(base_colors))) % 4)
        push(_mix_hex(base_colors[i], base_colors[j], t))
        step += 1
    return out


def _fit_rigid_math(proto, tile):
    """Return 2D rigid matrix [a,b,c,d,e,f] mapping polygon `proto` onto `tile`."""
    c1 = (sum(v[0] for v in proto) / len(proto), sum(v[1] for v in proto) / len(proto))
    c2 = (sum(v[0] for v in tile) / len(tile), sum(v[1] for v in tile) / len(tile))
    p0 = [_sub(v, c1) for v in proto]
    q0 = [_sub(v, c2) for v in tile]
    i0 = max(range(len(p0)), key=lambda i: _dist(p0[i]))
    r0 = _dist(p0[i0])
    for f in (1, -1):
        pp = p0 if f == 1 else [(v[0], -v[1]) for v in p0]
        a1 = math.atan2(pp[i0][1], pp[i0][0])
        for j in range(len(q0)):
            if abs(_dist(q0[j]) - r0) > 1e-4:
                continue
            ang = math.atan2(q0[j][1], q0[j][0]) - a1
            cs, sn = math.cos(ang), math.sin(ang)
            a, b, c, d = cs, sn, -sn * f, cs * f
            e = c2[0] - (a * c1[0] + c * c1[1])
            ff = c2[1] - (b * c1[0] + d * c1[1])
            ok = True
            for v in proto:
                tx, ty = a * v[0] + c * v[1] + e, b * v[0] + d * v[1] + ff
                if not any(math.hypot(tx - w[0], ty - w[1]) < 1e-3 for w in tile):
                    ok = False
                    break
            if ok:
                return [a, b, c, d, e, ff]
    raise RuntimeError("Could not find exact rigid isometry between prototype and tile")


def _convex_hull(pts):
    pts = sorted(set((round(x, 6), round(y, 6)) for x, y in pts))
    if len(pts) <= 2:
        return pts
    lower = []
    for p in pts:
        while len(lower) >= 2 and _cross(_sub(lower[-1], lower[-2]), _sub(p, lower[-2])) <= 1e-7:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and _cross(_sub(upper[-1], upper[-2]), _sub(p, upper[-2])) <= 1e-7:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def _interleave(*lists):
    out = []
    max_len = max(len(x) for x in lists)
    for i in range(max_len):
        for lst in lists:
            if i < len(lst):
                out.append(lst[i])
    return out


def _host_polygon_from_tiles(tiles):
    hull = _convex_hull([p for t in tiles for p in t])
    return _clean(hull, tol=1e-4)


def _normalize_tiles(tiles, host=None, centered=False):
    """Center polygon at exact circumcenter and scale max vertex radius to 1.0."""
    if host is None:
        host = _host_polygon_from_tiles(tiles)
    if centered:
        cx, cy = 0.0, 0.0
    elif len(host) % 2 == 0:
        # Exact center for centrosymmetric polygons (hexagons, even-gons)
        xs = [p[0] for p in host]
        ys = [p[1] for p in host]
        cx = 0.5 * (min(xs) + max(xs))
        cy = 0.5 * (min(ys) + max(ys))
    else:
        cx = sum(p[0] for p in host) / len(host)
        cy = sum(p[1] for p in host) / len(host)
    r = max(math.hypot(p[0] - cx, p[1] - cy) for p in host)
    norm = lambda p: ((p[0] - cx) / r, (p[1] - cy) / r)
    return [[norm(p) for p in t] for t in tiles], [norm(p) for p in host]


def _load_studio_data(root: Path):
    src = (root / "drafts" / "polygon-studio.html").read_text(encoding="utf-8")
    dec = json.JSONDecoder()
    hd, _ = dec.raw_decode(src[src.index("const hexData=") + len("const hexData="):])
    rd, _ = dec.raw_decode(src[src.index("repData=") + len("repData="):])
    return hd, rd


def _build_item_common(
    h,
    item_id,
    title,
    subtitle,
    category,
    n,
    tiles_math,
    steps_builder,
    source,
    tags,
    palette_base,
    uses_reflection,
    formula="",
    host_math=None,
    color_order=None,
    centered=False,
    explicit_colors=None,
):
    tiles_n, host_n = _normalize_tiles(tiles_math, host_math, centered=centered)
    proto_m = tiles_n[0]
    proto_svg = [(p[0], -p[1]) for p in proto_m]
    proto_d = [h["poly_to_d"](proto_svg, 5)]
    host_svg = [h["round_pt"]([p[0], -p[1]], 6) for p in host_n]

    if explicit_colors is not None:
        colors = _ensure_unique_colors(explicit_colors)
    else:
        colors = _make_unique_palette(len(tiles_n), palette_base)
    copies = []
    for i, tile in enumerate(tiles_n):
        mm = _fit_rigid_math(proto_m, tile)
        sm = h["to_svg_mat"](mm)
        col = colors[color_order[i]] if color_order is not None else colors[i]
        copies.append({
            "m": h["round_mat"](sm, 6),
            "color": col,
            "name": f"P{i + 1}",
        })

    steps = steps_builder(copies, h["make_move"])
    return {
        "id": item_id,
        "title": title,
        "subtitle": subtitle,
        "category": category,
        "n": n,
        "k": len(copies),
        "connected": True,
        "usesReflection": uses_reflection,
        "source": source,
        "formula": formula,
        "tags": tags,
        "host": host_svg,
        "proto": proto_d,
        "copies": copies,
        "steps": steps,
        "viewBox": [-1.14, -1.14, 2.28, 2.28],
    }


def _rot_angle_deg(m_svg):
    det = m_svg[0] * m_svg[3] - m_svg[1] * m_svg[2]
    if det < 0:
        return None
    deg = math.degrees(math.atan2(m_svg[1], m_svg[0]))
    while deg > 180.0:
        deg -= 360.0
    while deg <= -180.0:
        deg += 360.0
    return deg


def _cyclic_wave_steps(copies, make_move, sector_indices, group_size=None, label_prefix="整组旋转"):
    """Rotate `sector_indices[0]` (list of copy indices in sector 0) around the origin
    in symmetric doubling/blooming waves to fill all `q = len(sector_indices)` sectors."""
    q = len(sector_indices)
    steps = []
    placed = [0]

    def move_sector(src_s, dst_s, _ang_deg=None):
        return [
            make_move(copies, sector_indices[src_s][i], sector_indices[dst_s][i])
            for i in range(len(sector_indices[src_s]))
        ]

    rot_step = 360.0 / q
    # Choose crisp doubling factor (180 -> 90 -> 45 / 60 / 30) when q is composite
    if q == 2:
        steps.append({
            "title": "旋转 180°",
            "caption": "1 → 2 · 绕中心旋转 180°",
            "dur": 1.35, "hold": 0.45,
            "moves": move_sector(0, 1, 180.0),
        })
    elif q == 3:
        steps.append({
            "title": "旋转 ±120°",
            "caption": "1 → 3 · 向两侧同时旋转 ±120°",
            "dur": 1.4, "hold": 0.45,
            "moves": move_sector(0, 1, -120.0) + move_sector(0, 2, 120.0),
        })
    elif q == 6:
        steps.append({
            "title": f"{label_prefix} 180°",
            "caption": "旋转 180°",
            "dur": 1.25, "hold": 0.3,
            "moves": move_sector(0, 3, 180.0),
        })
        steps.append({
            "title": f"{label_prefix} ±60°",
            "caption": "向两侧同时旋转 ±60°",
            "dur": 1.35, "hold": 0.42,
            "moves": (
                move_sector(0, 1, -60.0)
                + move_sector(0, 5, 60.0)
                + move_sector(3, 4, -60.0)
                + move_sector(3, 2, 60.0)
            ),
        })
    elif q == 12:
        steps.append({
            "title": f"{label_prefix} 180°",
            "caption": "旋转 180°",
            "dur": 1.2, "hold": 0.28,
            "moves": move_sector(0, 6, 180.0),
        })
        steps.append({
            "title": f"{label_prefix} ±90°",
            "caption": "旋转 ±90°",
            "dur": 1.25, "hold": 0.28,
            "moves": move_sector(0, 3, -90.0) + move_sector(6, 9, -90.0),
        })
        steps.append({
            "title": f"{label_prefix} ±30°",
            "caption": "向两侧同时旋转 ±30°",
            "dur": 1.38, "hold": 0.42,
            "moves": [
                mv
                for s in (0, 3, 6, 9)
                for mv in (move_sector(s, (s + 1) % 12, -30.0) + move_sector(s, (s + 11) % 12, 30.0))
            ],
        })
    elif q == 24:
        steps.append({
            "title": f"{label_prefix} 180°",
            "caption": "旋转 180°",
            "dur": 1.15, "hold": 0.25,
            "moves": move_sector(0, 12, 180.0),
        })
        steps.append({
            "title": f"{label_prefix} ±90°",
            "caption": "旋转 ±90°",
            "dur": 1.18, "hold": 0.25,
            "moves": move_sector(0, 6, -90.0) + move_sector(12, 18, -90.0),
        })
        steps.append({
            "title": f"{label_prefix} ±45°",
            "caption": "旋转 ±45°",
            "dur": 1.2, "hold": 0.26,
            "moves": [mv for s in (0, 6, 12, 18) for mv in move_sector(s, s + 3, -45.0)],
        })
        steps.append({
            "title": f"{label_prefix} ±15°",
            "caption": "向两侧同时旋转 ±15°",
            "dur": 1.35, "hold": 0.42,
            "moves": [
                mv
                for s in range(0, 24, 3)
                for mv in (move_sector(s, (s + 1) % 24, -15.0) + move_sector(s, (s + 23) % 24, 15.0))
            ],
        })
    else:
        # Symmetric blooming waves ±rot_step from sector 0
        waves = q // 2
        cur_p, cur_n = 0, 0
        for w in range(1, waves + 1):
            mvs = []
            nxt_p = (cur_p + 1) % q
            nxt_n = (cur_n - 1 + q) % q
            if nxt_p not in placed:
                mvs.extend(move_sector(cur_p, nxt_p, -rot_step))
                placed.append(nxt_p)
            if nxt_n not in placed:
                mvs.extend(move_sector(cur_n, nxt_n, rot_step))
                placed.append(nxt_n)
            if mvs:
                steps.append({
                    "title": f"{label_prefix} ±{rot_step:.1f}°",
                    "caption": f"向两侧旋转 ±{rot_step:.1f}°",
                    "dur": max(0.85, 1.3 - (w - 1) * 0.08),
                    "hold": 0.24 if w < waves else 0.42,
                    "moves": mvs,
                })
            cur_p, cur_n = nxt_p, nxt_n
    return steps


def _order_sectors_by_angle(copies, indices, q):
    """Order `indices` counterclockwise in math (= clockwise in SVG) by angle of copy transform."""
    base_ang = _rot_angle_deg(copies[indices[0]]["m"])
    def rel_angle(i):
        d = _rot_angle_deg(copies[i]["m"])
        a = (d - base_ang) % 360.0
        return a
    ordered = sorted(indices, key=rel_angle)
    assert len(ordered) == q
    return ordered


def _doubling_moves(copies, make_move, indices, title_prefix="展开"):
    """Assemble `indices` starting from `indices[0]` using exact binary doubling waves."""
    placed = [indices[0]]
    rem = list(indices[1:])
    steps = []
    wave = 0
    while rem:
        batch = []
        used = []
        for idx_pos, dst in enumerate(rem):
            src = placed[idx_pos % len(placed)]
            batch.append(make_move(copies, src, dst))
            used.append(dst)
            if len(batch) >= len(placed):
                break
        steps.append({
            "title": f"{title_prefix}",
            "caption": f"{len(placed)} → {len(placed) + len(batch)}",
            "dur": max(0.9, 1.25 - wave * 0.08),
            "hold": 0.24 if len(used) < len(rem) else 0.34,
            "moves": batch,
        })
        placed.extend(used)
        rem = [x for x in rem if x not in used]
        wave += 1
    return steps


# ---------- 2. 折带风轮 (strips curated: 2 distinct examples) ----------
def _strips_tiles(n, a, b):
    tiles = []
    sectors = []
    for i in range(n):
        A, B = (b, a) if i % 2 else (a, b)
        sec = []
        for j in range(A):
            z = (float(j), 0.0)
            l = [z]
            for k in range(1, n // 2):
                d = B if k % 2 else A
                if d == 0:
                    continue
                q = _add(z, _mul(_R(k * 2.0 * math.pi / n), d))
                l.append(q)
                z = q
            poly = [_rot(p, 2.0 * math.pi * i / n) for p in ([_add(e, (1.0, 0.0)) for e in l] + list(reversed(l)))]
            sec.append(len(tiles))
            tiles.append(poly)
        sectors.append(sec)
    # Pair consecutive (even, odd) sectors as fundamental rotational units of order n/2
    pairs = [sectors[2 * r] + sectors[2 * r + 1] for r in range(n // 2)]
    return tiles, sectors, pairs


# ---------- 3. 菱形选路 (flower curated: 3 distinct examples) ----------
def _flower_tiles(n, word):
    hh = n // 2
    L = hh if n % 2 else hh - 1
    u = lambda i: _R(2.0 * math.pi * i / n)

    def cell(i, j):
        t = (0.0, 0.0)
        for x in range(1, j):
            t = _add(t, u(i + x))
        a, b = _add(t, u(i)), _add(t, u(i + j))
        return [t, a, b] if (n % 2 and j == hh) else [t, a, _add(a, u(i + j)), b]

    tiles = []
    for k in range(n):
        i = k
        chain = []
        for j in range(1, L + 1):
            chain.append(cell(i, j))
            if j <= len(word) and word[j - 1] == "1":
                i -= 1
        tiles.append(_outline(chain))
    return tiles


# ---------- 4. 回文折线 (zipper curated: 3 distinct examples) ----------
def _zipper_tiles(n, angle, s):
    a = 2.0 * math.pi / n
    D = 1.0 / (2.0 * math.sin(math.pi / n))
    d = (D, 0.0)
    w = _R(math.pi * angle / 180.0)
    m = _mul(_sub(d, w), 0.25)
    hv = _mul((-m[1], m[0]), math.sqrt(1.0 - _dist(m) ** 2) / _dist(m))
    u, v = _add(m, hv), _sub(m, hv)
    arm = [(0.0, 0.0), u, _add(u, v), _add(_add(u, v), w), _sub(d, u), d]
    shape = arm + [_rot(x, a) for x in reversed(arm[1:])]
    b = _rot(d, a)
    tiles = []
    sectors = []
    for j in range(n):
        sec = []
        for x in range(s):
            for y in range(s):
                if x + y >= s:
                    continue
                t = _add(_mul(d, x), _mul(b, y))
                for f in ([0, 1] if x + y < s - 1 else [0]):
                    sec.append(len(tiles))
                    tiles.append([_rot(_add(t, _sub(_add(d, b), p) if f else p), j * a) for p in shape])
        sectors.append(sec)
    return tiles, sectors


# ---------- 5. 缩小再拼 (repData curated: all 3 distinct rep-tiles) ----------
def _fit_hex_tile(p, q):
    for j in range(6):
        for f in (0, 1):
            for w in q:
                def T(z):
                    zz = (z[0], -z[1]) if f else z
                    rz = _rot(zz, j * math.pi / 3.0)
                    p0 = (p[0][0], -p[0][1]) if f else p[0]
                    return _add(rz, _sub(w, _rot(p0, j * math.pi / 3.0)))
                if all(any(math.hypot(T(v)[0] - b[0], T(v)[1] - b[1]) < 1e-6 for b in q) for v in p):
                    return lambda l: [T(z) for z in (list(reversed(l)) if f else l)]
    raise RuntimeError("unmatched rep-tile")


def _recursive_tiles(d, dep):
    D = d["factor"]
    large = [[_tr(p) for p in l] for l in d["base"]]
    unit = [_tr(p) for p in d["seed"]]
    small = [[_tr(p) for p in l] for l in d["smaller"]]
    tiles = list(large)
    macros = [[i] for i in range(len(large))]
    for lvl in range(dep):
        sc = D ** lvl
        pack = []
        new_macros = []
        for poly in tiles:
            T = _fit_hex_tile(unit, [_mul(z, sc) for z in poly])
            start = len(pack)
            for l in small:
                pack.append([_mul(z, 1.0 / sc) for z in T([_mul(z, 1.0 / D) for z in l])])
            new_macros.append(list(range(start, len(pack))))
        tiles = pack
        macros = new_macros
    return tiles, macros


# ---------- 6. 方格花结 (square-rosettes curated: 5 distinct examples) ----------
_SR_DIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
_SR_LETTER = "ENWS"
_SR_CODES_CACHE = {}


def _sr_codes(t):
    if t in _SR_CODES_CACHE:
        return _SR_CODES_CACHE[t]
    paths = []

    def orbit(x, y):
        while x <= 0 or y < 0:
            x, y = y, -x
        j = max(x, y)
        return 1 << (j * (j - 1) + (y if x == j else 2 * j - x))

    def visit(x, y, d, w, used):
        if max(abs(x), abs(y)) == t:
            paths.append(w)
            return
        oid = orbit(x, y)
        if used & oid:
            return
        for k in (0, 1, 3):
            j = (d + k) % 4
            a, b = x + _SR_DIRS[j][0], y + _SR_DIRS[j][1]
            if a or b:
                visit(a, b, j, w + _SR_LETTER[j], used | oid)

    visit(1, 0, 0, "E", 0)
    _SR_CODES_CACHE[t] = paths
    return paths


def _sr_board(n, half, t, mask=0):
    q = n // 2 if half else n
    hh = (q - 1) // 2 if half else q // 2 - 1
    ang = 2.0 * math.pi / q
    e = [_R(i * ang) for i in range(hh + 1)]
    a, b = e[0], e[hh]
    U, V = e[:-1], e[1:]
    D = (0.0, 0.0)
    for v in e[1:-1]:
        D = _add(D, v)

    def pt(x, y):
        return _add(_add(_mul(a, x), _mul(b, y)), _mul(D, max(x, y)))

    def edge(x, y, u, v):
        if x > u or y > v:
            return list(reversed(edge(u, v, x, y)))
        horiz = u > x
        diag = (x >= y) if horiz else (y >= x)
        seq = (U if horiz else V) if diag else ([a] if horiz else [b])
        if diag and (mask & (1 << (max(u, v) - 1))):
            seq = list(reversed(seq))
        p = [pt(x, y)]
        for w in seq:
            p.append(_add(p[-1], w))
        return p

    proto = []
    for x in range(t):
        for y in range(t):
            cs = [(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)]
            l = []
            for j in range(4):
                l.extend(edge(*cs[j], *cs[(j + 1) % 4])[:-1])
            proto.append(l)
    tiles = []
    sectors = []
    for k in range(q):
        sec = []
        for p in proto:
            sec.append(len(tiles))
            tiles.append([_rot(z, k * ang) for z in p])
        sectors.append(sec)

    def perim(s):
        k = s // (2 * t)
        v = s - 2 * t * k
        return _rot(pt(t, v) if v <= t else pt(2 * t - v, t), ang * k)

    boundary = [perim(s) for s in range(2 * q * t)]
    return dict(n=n, q=q, h=hh, t=t, edge=edge, perim=perim, tiles=tiles, sectors=sectors, boundary=boundary)


def _sr_lift(d, word):
    q, t = d["q"], d["t"]
    ang = 2.0 * math.pi / q
    k = x = y = 0
    spine = [(0.0, 0.0)]
    for c in word:
        dx, dy = _SR_DIRS[(_SR_LETTER.index(c) - k % 4 + 4) % 4]
        if x + dx < 0:
            x, y, dx, dy = y, -x, dy, -dx
            k += 1
        elif y + dy < 0:
            x, y, dx, dy = -y, x, -dy, dx
            k -= 1
        spine.extend(_rot(z, k * ang) for z in d["edge"](x, y, x + dx, y + dy)[1:])
        x += dx
        y += dy
    pos = k * 2 * t + (y if x == t else 2 * t - x)
    loop = spine + [d["perim"](pos + 1 + i) for i in range(2 * t - 1)] + [_rot(u, ang) for u in reversed(spine[1:])]
    return [[_rot(p, ang * i) for p in loop] for i in range(q)]


def load_studio_data(root: Path):
    return _load_studio_data(root)


def _cn_num_py(n):
    d = ["", "一", "二", "三", "四", "五", "六", "七", "八", "九"]
    if 1 <= n <= 9:
        return d[n]
    if 10 <= n < 20:
        return "十" + d[n - 10]
    if 20 <= n < 100:
        return d[n // 10] + "十" + d[n % 10]
    return str(n)


def build_studio_entry(entry: dict, h: dict, hd: list, rd: list):
    """Build a single gallery construction from a gallery_selection.json entry."""
    kind = entry["kind"]
    cat_override = entry.get("category")

    if kind == "hex":
        hid = int(entry["hid"])
        raw = hd[hid]["pieces"]
        tiles = [[_tr(p) for p in poly] for poly in raw]
        k = len(tiles)
        pal = ELEGANT_MINERAL + _interleave(h["TP_COOL"][:8], h["TP_WARM"][:8])
        item_id = entry.get("id") or f"hex-6-{k}-{hid}"
        title = entry.get("title") or f"正六边形{_cn_num_py(k)}等分 · #{hid}"
        subtitle = entry.get("subtitle") or f"{len(tiles[0])} 边原位重组"

        def make_steps(copies, make_move, _k=k):
            if _k in (2, 3, 6):
                ordered = _order_sectors_by_angle(copies, list(range(_k)), _k)
                pos0 = ordered.index(0)
                ordered = ordered[pos0:] + ordered[:pos0]
                return _cyclic_wave_steps(copies, make_move, [[i] for i in ordered], label_prefix="旋转")
            if _k == 8:
                outer = [i for i in range(8) if math.hypot(copies[i]["m"][4], copies[i]["m"][5]) < 0.05]
                inner = [i for i in range(8) if i not in outer]
                if len(outer) == 6 and len(inner) == 2:
                    if 0 in outer:
                        ord_out = _order_sectors_by_angle(copies, outer, len(outer))
                        p0 = ord_out.index(0)
                        ord_out = ord_out[p0:] + ord_out[:p0]
                        steps = _cyclic_wave_steps(copies, make_move, [[i] for i in ord_out], label_prefix="外圈旋转")
                        steps.append({
                            "title": "补入内芯",
                            "caption": "平移补入中央 2 份",
                            "dur": 1.3, "hold": 0.42,
                            "moves": [make_move(copies, ord_out[0], inner[0]), make_move(copies, ord_out[3], inner[1])],
                        })
                        return steps
                    steps = [{
                        "title": "内芯旋转",
                        "caption": "1 → 2 · 中心对偶",
                        "dur": 1.15, "hold": 0.28,
                        "moves": [make_move(copies, inner[0], inner[1])],
                    }]
                    ord_out = _order_sectors_by_angle(copies, outer, len(outer))
                    steps.append({
                        "title": "外推至外圈",
                        "caption": "2 → 3",
                        "dur": 1.15, "hold": 0.28,
                        "moves": [make_move(copies, inner[0], ord_out[0])],
                    })
                    steps.extend(_cyclic_wave_steps(copies, make_move, [[i] for i in ord_out], label_prefix="外圈旋转"))
                    return steps
            if _k == 12:
                g0 = [i for i in range(12) if math.hypot(copies[i]["m"][4], copies[i]["m"][5]) < 0.05]
                g1 = [i for i in range(12) if i not in g0]
                if len(g0) == 6 and len(g1) == 6:
                    o0 = _order_sectors_by_angle(copies, g0, 6)
                    if 0 in o0:
                        p0 = o0.index(0)
                        o0 = o0[p0:] + o0[:p0]
                    o1 = _order_sectors_by_angle(copies, g1, 6)
                    best_shift = min(
                        range(6),
                        key=lambda sh: abs((_rot_angle_deg(copies[o1[sh]]["m"]) - _rot_angle_deg(copies[o0[0]]["m"]) + 180) % 360 - 180),
                    )
                    o1 = o1[best_shift:] + o1[:best_shift]
                    first, second = (o0, o1) if 0 in o0 else (o1, o0)
                    steps = [{
                        "title": "组成双臂扇区",
                        "caption": "1 → 2",
                        "dur": 1.1, "hold": 0.28,
                        "moves": [make_move(copies, first[0], second[0])],
                    }]
                    steps.extend(_cyclic_wave_steps(
                        copies, make_move, [[first[i], second[i]] for i in range(6)], label_prefix="整组旋转"
                    ))
                    return steps
            return _doubling_moves(copies, make_move, list(range(_k)), "旋转展开")

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "原位重组", 6, tiles, make_steps,
            "drafts/polygon-studio.html", ["六边形", "原位重组", f"{k} 等分"],
            pal, False, formula=f"hexData[{hid}] · {len(tiles[0])} edges",
        )

    if kind == "strip":
        n, a, b = int(entry["n"]), int(entry["a"]), int(entry["b"])
        tiles, sectors, pairs = _strips_tiles(n, a, b)
        # Smooth mineral wave across pairs & strips (matching monograph leaf wheel)
        k_tot = len(tiles)
        per_pair = a + b
        explicit = [None] * k_tot
        for p_idx, pair_ids in enumerate(pairs):
            for j, tid in enumerate(pair_ids):
                explicit[tid] = _wheel_color(p_idx / len(pairs) + j * 0.145 / max(1, per_pair) * 2.0 + 0.05)
        pal = ELEGANT_MINERAL
        item_id = entry.get("id") or f"strip-{n}-{a}-{b}"
        title = entry.get("title") or f"正{_cn_num_py(n)}边形{_cn_num_py(len(tiles))}等分 · 折带 {a}+{b}"
        subtitle = entry.get("subtitle") or f"折带宽度 {a} + {b}"

        def make_steps(copies, make_move, _sectors=sectors, _pairs=pairs):
            steps = []
            s0 = _sectors[0]
            for j in range(1, len(s0)):
                steps.append({
                    "title": "平移铺开折带",
                    "caption": f"{j} → {j + 1}",
                    "dur": 0.9, "hold": 0.2,
                    "moves": [make_move(copies, s0[j - 1], s0[j])],
                })
            s1 = _sectors[1]
            if s1:
                steps.append({
                    "title": "翻折成对",
                    "caption": f"{len(s0)} → {len(s0) + len(s1)}",
                    "dur": 1.25, "hold": 0.3,
                    "moves": [make_move(copies, s0[j], s1[j]) for j in range(len(s1))],
                })
            steps.extend(_cyclic_wave_steps(copies, make_move, _pairs, label_prefix="整组旋转"))
            return steps

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "折带风轮", n, tiles, make_steps,
            "drafts/polygon-studio.html", [f"{n} 边形", "折带风轮", "含翻折"],
            pal, True, formula=f"strips({n}, {a}, {b})", centered=True, explicit_colors=explicit,
        )

    if kind == "flower":
        n, word = int(entry["n"]), str(entry["word"])
        tiles = _flower_tiles(n, word)
        explicit = [_wheel_color(i / n + 0.04) for i in range(n)]
        pal = ELEGANT_MINERAL
        item_id = entry.get("id") or f"flw-{n}-{word}"
        title = entry.get("title") or f"正{_cn_num_py(n)}边形{_cn_num_py(n)}等分 · 选路 {word}"
        subtitle = entry.get("subtitle") or f"选路指令 {word}"

        def make_steps(copies, make_move, _n=n):
            return _cyclic_wave_steps(copies, make_move, [[i] for i in range(_n)], label_prefix="旋转")

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "菱形选路", n, tiles, make_steps,
            "drafts/polygon-studio.html", [f"{n} 边形", "菱形选路", "纯旋转"],
            pal, False, formula=f"flower({n}, '{word}')", centered=True, explicit_colors=explicit,
        )

    if kind == "zipper":
        n, angle, s = int(entry["n"]), int(entry["angle"]), int(entry["s"])
        tiles, sectors = _zipper_tiles(n, angle, s)
        per = len(sectors[0])
        explicit = [None] * len(tiles)
        offsets = [0.02, 0.31, 0.14, -0.09, 0.38, -0.16, 0.28, 0.06, -0.33]
        for s_idx, sec in enumerate(sectors):
            for l_idx, tid in enumerate(sec):
                explicit[tid] = _wheel_color(s_idx / n + (offsets[l_idx % len(offsets)] if per > 1 else 0.0) + 0.04)
        pal = ELEGANT_MINERAL
        item_id = entry.get("id") or f"zip-{n}-{angle}-s{s}"
        title = entry.get("title") or f"正{_cn_num_py(n)}边形{_cn_num_py(len(tiles))}等分 · 回文 {angle}°"
        subtitle = entry.get("subtitle") or f"等边十一边形 · θ = {angle}°"

        def make_steps(copies, make_move, _sectors=sectors, _s=s):
            steps = []
            s0 = _sectors[0]
            if _s == 2:
                steps.append({
                    "title": "回文中点半转",
                    "caption": "1 → 2 · 绕折线中点旋转 180°",
                    "dur": 1.25, "hold": 0.32,
                    "moves": [make_move(copies, s0[0], s0[1], 180.0)],
                })
                steps.append({
                    "title": "平移补齐扇区",
                    "caption": "2 → 4",
                    "dur": 1.15, "hold": 0.32,
                    "moves": [make_move(copies, s0[0], s0[2]), make_move(copies, s0[0], s0[3])],
                })
            elif _s > 2:
                steps.extend(_doubling_moves(copies, make_move, s0, "拼合扇区"))
            steps.extend(_cyclic_wave_steps(copies, make_move, _sectors, label_prefix="整组旋转"))
            return steps

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "回文折线", n, tiles, make_steps,
            "drafts/polygon-studio.html", [f"{n} 边形", "回文折线", "纯旋转"],
            pal, False, formula=f"zipper({n}, {angle}, {s})", centered=True, explicit_colors=explicit,
        )

    if kind == "rep":
        k, dep = int(entry["k"]), int(entry["dep"])
        names = {0: "弯钩", 1: "曲尺", 2: "分叉"}
        d = rd[k]
        tiles, macros = _recursive_tiles(d, dep)
        explicit = [None] * len(tiles)
        for m_idx, m_ids in enumerate(macros):
            for sub_idx, tid in enumerate(m_ids):
                explicit[tid] = _wheel_color(m_idx / len(macros) + 0.175 * (sub_idx % 4) + 0.075 * (sub_idx // 4))
        pal = ELEGANT_MINERAL
        item_id = entry.get("id") or f"rep-{k}-d{dep}"
        title = entry.get("title") or f"正六边形{_cn_num_py(len(tiles))}等分 · {names.get(k, k)}自相似"
        subtitle = entry.get("subtitle") or f"12 块 × {len(macros[0])} 缩小副本"
        uses_ref = (k != 0)

        def make_steps(copies, make_move, _macros=macros):
            steps = []
            m0 = _macros[0]
            if len(m0) > 1:
                steps.extend(_doubling_moves(copies, make_move, m0, "拼合母块"))
            placed = [0]
            rem = list(range(1, len(_macros)))
            wave = 0
            while rem:
                batch = []
                used = []
                for idx_pos, dst_m in enumerate(rem):
                    src_m = placed[idx_pos % len(placed)]
                    for a_idx, b_idx in zip(_macros[src_m], _macros[dst_m]):
                        batch.append(make_move(copies, a_idx, b_idx))
                    used.append(dst_m)
                    if len(used) >= len(placed):
                        break
                steps.append({
                    "title": "展开其余母块",
                    "caption": f"{len(placed)} → {len(placed) + len(used)} 组",
                    "dur": max(0.95, 1.3 - wave * 0.08),
                    "hold": 0.25 if len(used) < len(rem) else 0.44,
                    "moves": batch,
                })
                placed.extend(used)
                rem = [x for x in rem if x not in used]
                wave += 1
            return steps

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "缩小再拼", 6, tiles, make_steps,
            "drafts/polygon-studio.html", ["六边形", "缩小再拼", "自相似"],
            pal, uses_ref, formula=f"rep-tile #{k}, factor = {d['factor']}, level = {dep}",
            explicit_colors=explicit,
        )

    if kind == "rosette_unit":
        n, half, t = int(entry["n"]), int(entry["half"]), int(entry["t"])
        mask = int(entry.get("mask", 0))
        d = _sr_board(n, half, t, mask)
        # Exact smooth leaf wheel from drafts/square-rosettes.html (style=2, matching 固定底图!)
        explicit = []
        for k_s in range(d["q"]):
            for x in range(t):
                for y in range(t):
                    explicit.append(_wheel_color(k_s / d["q"] + 0.083 * x - 0.077 * y + 0.065))
        pal = ELEGANT_MINERAL
        item_id = entry.get("id") or f"sr-unit-{n}-{half}-{t}-m{mask}"
        title = entry.get("title") or f"正{_cn_num_py(n)}边形{_cn_num_py(len(d['tiles']))}等分 · {t} 圈花结"
        subtitle = entry.get("subtitle") or f"{t} 圈 × {d['q']} 象限全等小块"

        def make_unit_steps(copies, make_move, _sectors=d["sectors"]):
            s0 = _sectors[0]
            steps = _doubling_moves(copies, make_move, s0, "铺满单象限")
            steps.extend(_cyclic_wave_steps(copies, make_move, _sectors, label_prefix="整组旋转"))
            return steps

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "方格花结", n, d["tiles"],
            make_unit_steps, "drafts/square-rosettes.html",
            [f"{n} 边形", "方格花结", "全等小块"], pal, True,
            formula=f"rosette unit ({n}, t={t}, mask={mask})", host_math=_clean(d["boundary"]), centered=True,
            explicit_colors=explicit,
        )

    if kind == "rosette_route":
        n, half, t, rk = int(entry["n"]), int(entry["half"]), int(entry["t"]), int(entry["rk"])
        mask = int(entry.get("mask", 0))
        d = _sr_board(n, half, t, mask)
        words = _sr_codes(t)
        if not (1 <= rk <= len(words)):
            raise ValueError(f"rosette_route rk={rk} out of range 1..{len(words)} for t={t}")
        groups = _sr_lift(d, words[rk - 1])
        pal = FRESH_MINERAL
        item_id = entry.get("id") or f"sr-route-{n}-{half}-{t}-{rk}-m{mask}"
        title = entry.get("title") or f"正{_cn_num_py(n)}边形{_cn_num_py(d['q'])}等分 · {rk} 号路线"
        subtitle = entry.get("subtitle") or f"第 {rk} 号路线"

        def make_big_steps(copies, make_move, _q=d["q"]):
            return _cyclic_wave_steps(copies, make_move, [[i] for i in range(_q)], label_prefix="旋转")

        return _build_item_common(
            h, item_id, title, subtitle, cat_override or "方格花结", n, groups, make_big_steps,
            "drafts/square-rosettes.html", [f"{n} 边形", "方格花结", "纯旋转"],
            pal, False, formula=f"rosette route #{rk} ({n}, t={t}, mask={mask})", host_math=_clean(d["boundary"]), centered=True,
        )

    if kind == "fivefold_b":
        # Exact disconnected 10-fold decagon dissection from drafts/fivefold-geometry.pdf Fig B
        # F = H u HT, H = <zeta_5>, T(z) = z + 1
        ang5 = 2.0 * math.pi / 5.0
        z5 = complex(math.cos(ang5), math.sin(ang5))
        R_out = 2.0 * (1.0 + (math.sqrt(5.0) - 1.0) * 0.5)
        A0 = [0j, 1 + 0j, 1 + 2 * z5, 2 * z5]
        B0 = [2 + 0j, 2 + 2 * z5, 2 + 2 * z5 + 1 / z5, 2 + 1 / z5]
        ZB0 = [z5 * p for p in B0]
        # Build regular 10-gon host polygon aligned with actual tile vertices
        rim = []
        for k in range(5):
            hk = z5 ** k
            for poly in (A0, [p + 1 for p in A0], ZB0, [p + 1 for p in ZB0]):
                for p in poly:
                    if abs(abs(hk * p) - R_out) < 1e-6:
                        if not any(abs(hk * p - q) < 1e-6 for q in rim):
                            rim.append(hk * p)
        rim.sort(key=lambda p: math.atan2(p.imag, p.real))
        host_svg = [h["round_pt"]([p.real / R_out, -p.imag / R_out], 6) for p in rim]
        proto_d = [
            h["poly_to_d"]([(p.real / R_out, -p.imag / R_out) for p in A0], 5),
            h["poly_to_d"]([(p.real / R_out, -p.imag / R_out) for p in ZB0], 5),
        ]
        # 10 copies: indices 0..4 are H (pure rotations), indices 5..9 are HT (translated by h*1)
        copies = []
        for k in range(5):
            cs, sn = math.cos(k * ang5), math.sin(k * ang5)
            mm = [cs, sn, -sn, cs, 0.0, 0.0]
            copies.append({
                "m": h["round_mat"](h["to_svg_mat"](mm), 6),
                "color": FIVEFOLD_COOL[k],
                "name": f"H{k}",
            })
        for k in range(5):
            cs, sn = math.cos(k * ang5), math.sin(k * ang5)
            mm = [cs, sn, -sn, cs, cs / R_out, sn / R_out]
            copies.append({
                "m": h["round_mat"](h["to_svg_mat"](mm), 6),
                "color": FIVEFOLD_COOL[5 + k],
                "name": f"HT{k}",
            })
        mm_fn = h["make_move"]
        steps = [
            {
                "title": "旋转 ±72°",
                "caption": "1 → 3",
                "dur": 1.35, "hold": 0.34,
                "moves": [mm_fn(copies, 0, 1), mm_fn(copies, 0, 4)],
            },
            {
                "title": "旋转 ±144°",
                "caption": "3 → 5 · 五阶旋转群 H",
                "dur": 1.35, "hold": 0.42,
                "moves": [mm_fn(copies, 1, 2), mm_fn(copies, 4, 3)],
            },
            {
                "title": "同时平移 T",
                "caption": "5 → 10 · 整体补齐 HT",
                "dur": 1.4, "hold": 0.48,
                "moves": [mm_fn(copies, k, 5 + k) for k in range(5)],
            },
        ]
        return {
            "id": entry.get("id") or "fivefold-10-10",
            "title": entry.get("title") or "正十边形十等分 · 双块五重群",
            "subtitle": entry.get("subtitle") or "F = H ⊔ HT · 两块平行四边形合成一份",
            "category": cat_override or "双层平移",
            "n": 10,
            "k": 10,
            "connected": False,
            "usesReflection": False,
            "source": "drafts/fivefold-geometry.pdf",
            "formula": "F = H ⊔ HT, H = ⟨ζ₅⟩, T(z) = z + 1",
            "tags": ["十边形", "双层平移", "不连通"],
            "host": host_svg,
            "proto": proto_d,
            "copies": copies,
            "steps": steps,
            "viewBox": [-1.14, -1.14, 2.28, 2.28],
        }

    raise ValueError(f"Unknown gallery_selection kind: {kind!r}")

