#!/usr/bin/env python3
"""Render figs/teaser.gif showing d12-16-D, d12-16-C, and tp-12-18-even side-by-side.

Uses exact geometry and grouped choreography from gallery_data.js, with:
- 2x supersampled exact evenodd polygon rasterization (supports nested holes)
- Quintic smootherstep easing (ease5), source copy softening, clean color blending
- Edge-on flip strokes matching index.html and reference viewer.js
- ffmpeg palettegen/paletteuse for crisp, compact animated GIF output
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import re
import subprocess
import tempfile

import numpy as np
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent.parent
TARGET_IDS = ["d12-16-D", "d12-16-C", "tp-12-18-even"]

BG_HEX = "#faf9f4"
HOST_FILL = "#f3f5f1"
GHOST_FILL = "#dfe5e1"
GHOST_STROKE = "#b1c1bd"
INK = "#143340"
BORDER_INK = "#163746"


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return (int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16))


def mix_rgb(c1: tuple[int, int, int], c2: tuple[int, int, int], t: float) -> tuple[int, int, int]:
    u = max(0.0, min(1.0, t))
    return (
        int(round(c1[0] + (c2[0] - c1[0]) * u)),
        int(round(c1[1] + (c2[1] - c1[1]) * u)),
        int(round(c1[2] + (c2[2] - c1[2]) * u)),
    )


def ease5(t: float) -> float:
    c = max(0.0, min(1.0, t))
    return c * c * c * (10.0 + c * (6.0 * c - 15.0))


def m_mul(m2, m1):
    return [
        m2[0] * m1[0] + m2[2] * m1[1],
        m2[1] * m1[0] + m2[3] * m1[1],
        m2[0] * m1[2] + m2[2] * m1[3],
        m2[1] * m1[2] + m2[3] * m1[3],
        m2[0] * m1[4] + m2[2] * m1[5] + m2[4],
        m2[1] * m1[4] + m2[3] * m1[5] + m2[5],
    ]


def m_translate(dx, dy):
    return [1.0, 0.0, 0.0, 1.0, dx, dy]


def m_rotate(rad, cx=0.0, cy=0.0):
    cs, sn = math.cos(rad), math.sin(rad)
    r = [cs, sn, -sn, cs, 0.0, 0.0]
    if cx == 0.0 and cy == 0.0:
        return r
    return m_mul(m_translate(cx, cy), m_mul(r, m_translate(-cx, -cy)))


def m_reflect_line(p1, p2, scale_n):
    ax, ay = p1
    ux, uy = p2[0] - ax, p2[1] - ay
    norm = math.hypot(ux, uy) or 1.0
    ux, uy = ux / norm, uy / norm
    nx, ny = -uy, ux
    k = 1.0 - scale_n
    lin = [1.0 - k * nx * nx, -k * nx * ny, -k * nx * ny, 1.0 - k * ny * ny, 0.0, 0.0]
    return m_mul(m_translate(ax, ay), m_mul(lin, m_translate(-ax, -ay)))


def eval_move(mv, t: float):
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
    return [1.0, 0.0, 0.0, 1.0, 0.0, 0.0]


def parse_proto_loops(d_list: list[str]) -> list[list[tuple[float, float]]]:
    loops = []
    num_re = re.compile(r"[-+]?(?:\d*\.\d+|\d+)(?:[eE][-+]?\d+)?")
    for d in d_list:
        vals = [float(x) for x in num_re.findall(d)]
        pts = [(vals[i], vals[i + 1]) for i in range(0, len(vals) - 1, 2)]
        if len(pts) >= 3:
            loops.append(pts)
    return loops


def apply_mat_pts(m, pts, ox, oy, scale):
    a, b, c, d, e, f = m
    return [
        (ox + (a * x + c * y + e) * scale, oy + (b * x + d * y + f) * scale)
        for x, y in pts
    ]


def draw_evenodd_shape(
    canvas_arr: np.ndarray,
    loops_px: list[list[tuple[float, float]]],
    fill_rgb: tuple[int, int, int],
    stroke_rgb: tuple[int, int, int] | None,
    stroke_w: int,
    alpha: float = 1.0,
):
    h, w, _ = canvas_arr.shape
    mask_acc = np.zeros((h, w), dtype=bool)
    for pts in loops_px:
        m_img = Image.new("1", (w, h), 0)
        ImageDraw.Draw(m_img).polygon(pts, fill=1)
        mask_acc ^= np.asarray(m_img, dtype=bool)

    if alpha >= 0.999:
        canvas_arr[mask_acc] = fill_rgb
    else:
        bg_part = canvas_arr[mask_acc].astype(np.float32)
        fg_part = np.array(fill_rgb, dtype=np.float32)
        canvas_arr[mask_acc] = np.clip(bg_part * (1.0 - alpha) + fg_part * alpha, 0, 255).astype(np.uint8)

    if stroke_rgb is not None and stroke_w > 0:
        s_img = Image.new("1", (w, h), 0)
        sd = ImageDraw.Draw(s_img)
        for pts in loops_px:
            sd.line(pts + [pts[0]], fill=1, width=stroke_w, joint="curve")
        sm = np.asarray(s_img, dtype=bool)
        if alpha >= 0.999:
            canvas_arr[sm] = stroke_rgb
        else:
            bg_part = canvas_arr[sm].astype(np.float32)
            fg_part = np.array(stroke_rgb, dtype=np.float32)
            canvas_arr[sm] = np.clip(bg_part * (1.0 - alpha) + fg_part * alpha, 0, 255).astype(np.uint8)


def render_tile(
    item: dict,
    loops: list[list[tuple[float, float]]],
    tile_px: int,
    t_sec: float,
    schedule: dict,
) -> np.ndarray:
    bg_rgb = hex_to_rgb(BG_HEX)
    host_rgb = hex_to_rgb(HOST_FILL)
    ghost_fill_rgb = hex_to_rgb(GHOST_FILL)
    ghost_stroke_rgb = hex_to_rgb(GHOST_STROKE)
    ink_rgb = hex_to_rgb(INK)
    border_rgb = hex_to_rgb(BORDER_INK)

    vb_x, vb_y, vb_w, vb_h = item["viewBox"]
    scale = (tile_px * 0.96) / vb_w
    ox = tile_px * 0.5 - (vb_x + vb_w * 0.5) * scale
    oy = tile_px * 0.5 - (vb_y + vb_h * 0.5) * scale

    img = Image.new("RGB", (tile_px, tile_px), bg_rgb)
    host_px = [(ox + x * scale, oy + y * scale) for x, y in item["host"]]
    ImageDraw.Draw(img).polygon(host_px, fill=host_rgb)
    arr = np.asarray(img, dtype=np.uint8).copy()

    border_w = max(2, int(round(tile_px * 0.0056)))
    seam_w = max(1, int(round(tile_px * 0.0033)))
    ghost_w = max(1, int(round(tile_px * 0.0018)))

    copies = item["copies"]
    copy_rgbs = [hex_to_rgb(cp["color"]) for cp in copies]

    # Determine phase from shared schedule
    intro_end = schedule["intro_end"]
    fade_end = schedule["fade_end"]
    seed_end = schedule["seed_end"]
    acts = schedule["acts"]

    def draw_host_border():
        b_img = Image.new("RGB", (tile_px, tile_px), (0, 0, 0))
        b_mask = Image.new("1", (tile_px, tile_px), 0)
        ImageDraw.Draw(b_mask).line(host_px + [host_px[0]], fill=1, width=border_w, joint="curve")
        arr[np.asarray(b_mask, dtype=bool)] = border_rgb

    # Phase 1: full hold (intro or outro)
    if t_sec <= intro_end or t_sec >= acts[-1][2]:
        for idx, cp in enumerate(copies):
            px_loops = [apply_mat_pts(cp["m"], lp, ox, oy, scale) for lp in loops]
            draw_evenodd_shape(arr, px_loops, copy_rgbs[idx], ink_rgb, seam_w)
        draw_host_border()
        return arr

    # Phase 2: fade non-seed copies smoothly to ghost
    if t_sec <= fade_end:
        u = ease5((t_sec - intro_end) / max(1e-6, fade_end - intro_end))
        for idx, cp in enumerate(copies):
            px_loops = [apply_mat_pts(cp["m"], lp, ox, oy, scale) for lp in loops]
            if idx == 0:
                draw_evenodd_shape(arr, px_loops, copy_rgbs[idx], ink_rgb, seam_w)
            else:
                fc = mix_rgb(copy_rgbs[idx], mix_rgb(host_rgb, ghost_fill_rgb, 0.45), u)
                sc = mix_rgb(ink_rgb, ghost_stroke_rgb, u)
                sw = max(1, int(round(seam_w * (1.0 - 0.45 * u))))
                draw_evenodd_shape(arr, px_loops, fc, sc, sw)
        draw_host_border()
        return arr

    # Base ghost layer for all target slots
    ghost_col = mix_rgb(host_rgb, ghost_fill_rgb, 0.45)
    for cp in copies:
        px_loops = [apply_mat_pts(cp["m"], lp, ox, oy, scale) for lp in loops]
        draw_evenodd_shape(arr, px_loops, ghost_col, ghost_stroke_rgb, ghost_w)

    placed = {0}
    dimmed: dict[int, float] = {}
    moving_draws = []

    if t_sec > seed_end:
        for ai, (t0, t_move_end, t_end) in enumerate(acts):
            st = item["steps"][ai]
            if t_sec >= t_end - 1e-9:
                for mv in st["moves"]:
                    placed.add(mv["to"])
            elif t_sec >= t0 - 1e-9:
                if t_sec >= t_move_end - 1e-9:
                    for mv in st["moves"]:
                        placed.add(mv["to"])
                else:
                    local = (t_sec - t0) / max(1e-6, t_move_end - t0)
                    e = ease5(local)
                    lift = math.sin(math.pi * local)
                    dim_w = 0.28 * (max(0.0, lift) ** 0.75)
                    for mv in st["moves"]:
                        if dim_w > dimmed.get(mv["from"], 0.0):
                            dimmed[mv["from"]] = dim_w
                        fm = mv.get("fromMat", copies[mv["from"]]["m"])
                        cur_m = m_mul(eval_move(mv, e), fm)
                        is_flip = mv["type"] in ("reflect", "glide")
                        col_u = ease5((e - 0.43) / 0.14) if is_flip else e
                        fc = mix_rgb(copy_rgbs[mv["from"]], copy_rgbs[mv["to"]], col_u)
                        abs_cp = abs(math.cos(math.pi * e)) if is_flip else 1.0
                        sw = max(1, int(round(seam_w * (1.0 + 0.30 * lift))))
                        sc = fc if (is_flip and abs_cp < 0.18) else border_rgb
                        alpha = (0.88 + 0.12 * abs_cp) if is_flip else 0.93
                        moving_draws.append((cur_m, fc, sc, sw, alpha))
                break

    for idx in sorted(placed):
        cp = copies[idx]
        px_loops = [apply_mat_pts(cp["m"], lp, ox, oy, scale) for lp in loops]
        w = dimmed.get(idx, 0.0)
        fc = mix_rgb(copy_rgbs[idx], bg_rgb, w) if w > 1e-3 else copy_rgbs[idx]
        draw_evenodd_shape(arr, px_loops, fc, ink_rgb, seam_w)

    for cur_m, fc, sc, sw, alpha in moving_draws:
        px_loops = [apply_mat_pts(cur_m, lp, ox, oy, scale) for lp in loops]
        draw_evenodd_shape(arr, px_loops, fc, sc, sw, alpha=alpha)

    draw_host_border()
    return arr


def main():
    raw = (ROOT / "gallery_data.js").read_text(encoding="utf-8")
    data = json.loads(raw[len("window.GALLERY_DATA = "):].rstrip(";\n"))
    by_id = {c["id"]: c for c in data["constructions"]}
    items = [by_id[i] for i in TARGET_IDS]
    loops_list = [parse_proto_loops(it["proto"]) for it in items]

    # Synchronized 4-act schedule across all 3 dodecagons
    intro_end = 0.80
    fade_end = 1.32
    seed_end = 1.72
    acts_spec = [
        (1.25, 0.32),  # Act 1: 1->2 / 1->3
        (1.25, 0.35),  # Act 2: 2->4 / 3->6
        (1.48, 0.55),  # Act 3: 4->8 / 6->12 (voids / Round 2)
        (1.55, 0.00),  # Act 4: 8->16 reflect / 12->18 translate
    ]
    t = seed_end
    acts = []
    for dur, hold in acts_spec:
        acts.append((t, t + dur, t + dur + hold))
        t += dur + hold
    total_sec = t + 1.55  # calm final hold before loop
    schedule = {
        "intro_end": intro_end,
        "fade_end": fade_end,
        "seed_end": seed_end,
        "acts": acts,
    }

    fps = 12
    n_frames = int(round(total_sec * fps))
    tile_ss = 560   # 2x supersampled per tile (outputs ~900px wide)
    pad_ss = 28
    gap_ss = 22
    w_ss = 2 * pad_ss + 3 * tile_ss + 2 * gap_ss
    h_ss = 2 * pad_ss + tile_ss
    out_w = w_ss // 2
    out_h = h_ss // 2
    bg_rgb = hex_to_rgb(BG_HEX)

    out_gif = ROOT / "figs" / "teaser.gif"

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        print(f"Rendering {n_frames} frames ({out_w}x{out_h} @ {fps} fps, {total_sec:.2f}s)...")
        for fi in range(n_frames):
            t_sec = fi / fps
            frame_arr = np.full((h_ss, w_ss, 3), bg_rgb, dtype=np.uint8)
            for ti, (it, lps) in enumerate(zip(items, loops_list)):
                tile = render_tile(it, lps, tile_ss, t_sec, schedule)
                x0 = pad_ss + ti * (tile_ss + gap_ss)
                frame_arr[pad_ss:pad_ss + tile_ss, x0:x0 + tile_ss] = tile
            out_img = Image.fromarray(frame_arr, mode="RGB").resize((out_w, out_h), Image.Resampling.LANCZOS)
            out_img.save(tmp / f"f_{fi:04d}.png")

        pal_path = tmp / "palette.png"
        subprocess.run([
            "ffmpeg", "-y", "-v", "warning",
            "-framerate", str(fps), "-i", str(tmp / "f_%04d.png"),
            "-vf", "palettegen=max_colors=128:stats_mode=diff",
            "-update", "1", "-frames:v", "1",
            str(pal_path),
        ], check=True)
        subprocess.run([
            "ffmpeg", "-y", "-v", "warning",
            "-framerate", str(fps), "-i", str(tmp / "f_%04d.png"),
            "-i", str(pal_path),
            "-lavfi", "paletteuse=dither=none:diff_mode=rectangle",
            "-loop", "0",
            str(out_gif),
        ], check=True)

    size_kb = out_gif.stat().st_size / 1024.0
    print(f"OK: wrote {out_gif.relative_to(ROOT)} ({size_kb:.1f} KiB)")


if __name__ == "__main__":
    main()
