#!/usr/bin/env python3
"""Generate Figure 3: mirror-pair arcs, boundary share and one-move near-misses.

All counts are parsed from the archived logs in ../inputs/ (the files
compute.py reads), so no count is pasted here.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.patches import Arc, Rectangle  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
LIGHT_NAVY = "#8CB4D2"
GOLD = "#C88A10"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
BAND = "#E8EFF5"

INPUTS = Path(__file__).resolve().parent.parent / "inputs"
LOCAL_MAX = 17  # compute.py replays every word through this length


def load_boundary() -> tuple[dict[int, int], dict[int, int]]:
    """Return ({L: P(L)}, {L: boundary count}) for odd L >= 13 from the set-solver logs."""
    p_counts, bdry = {}, {}
    pat = re.compile(r"^L=(\d+) odd: P=(\d+) .*boundary\(-1,1\)=(\d+)", re.M)
    for name in ("u4_setsolve_3_43.out", "u4_setsolve_45.out"):
        for m in pat.finditer((INPUTS / name).read_text()):
            L, P, b = map(int, m.groups())
            if b:
                p_counts[L], bdry[L] = P, b
    return p_counts, bdry


def load_near_misses() -> dict[int, int]:
    """Return {L: one-move near-miss count} from the archived C table."""
    out = {}
    for line in (INPUTS / "fig_census.out").read_text().splitlines():
        parts = line.split()
        if len(parts) == 9 and parts[0].isdigit():
            out[int(parts[0])] = int(parts[8])
    return out


def draw_mirror_strip(ax, w: str, y0: float, color_diff: str, tag: str):
    L, k = len(w), len(w) // 2
    for i, c in enumerate(w):
        fc = NAVY if c == "1" else "#E6EEF5"
        tc = "white" if c == "1" else INK
        ax.add_patch(Rectangle((i - 0.42, y0 - 0.36), 0.84, 0.72, facecolor=fc, edgecolor="none", zorder=2))
        ax.text(i, y0, c, ha="center", va="center", fontsize=8.0, family="DejaVu Sans Mono", color=tc, fontweight="bold", zorder=3)
    for i in range(k):
        j = L - 1 - i
        differ = w[i] != w[j]
        ax.add_patch(Arc(
            ((i + j) / 2, y0 + 0.40), j - i, 0.34 * (j - i),
            theta1=0, theta2=180,
            lw=1.35 if differ else 0.55,
            color=color_diff if differ else "#B8C9D8",
            zorder=2 if differ else 1,
        ))
        if differ:
            step = int(w[i]) - int(w[j])
            ax.text(i, y0 - 0.80, "+" if step > 0 else "−", ha="center", va="center", fontsize=9.0, color=color_diff, fontweight="bold")
    ax.text(-0.45, y0 + 2.68, tag, ha="left", va="bottom", fontsize=8.0, fontweight="bold", color=color_diff)


def main() -> int:
    ap = argparse.ArgumentParser(description="Build profiles_and_tightness.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "profiles_and_tightness.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.0,
        "axes.edgecolor": "#8AA0B0",
        "axes.linewidth": 0.7,
    })

    P_COUNTS, BOUNDARY = load_boundary()
    NEARMISS = load_near_misses()
    lmax = max(BOUNDARY)
    nm_max = max(NEARMISS)

    fig, axes = plt.subplots(
        1, 3,
        figsize=(7.0, 2.6),
        gridspec_kw={"width_ratios": [1.18, 1.05, 1.0], "wspace": 0.30},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: Mirror-pair arcs for both L=13 words ----
    ax = axes[0]
    draw_mirror_strip(ax, "0010100100001", y0=4.05, color_diff=NAVY, tag="Losing, d in [−1, +1]")
    draw_mirror_strip(ax, "0010010000011", y0=-0.35, color_diff=RED, tag="Winning, d₂ = −2")
    ax.set_xlim(-0.7, 12.7)
    ax.set_ylim(-1.45, 7.55)
    ax.axis("off")
    ax.set_title("A. Mirror pairs at $L = 13$", loc="left", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=4)

    # ---- Panel B: Boundary class (-1, +1) share for L = 13..39 ----
    ax = axes[1]
    Ls = sorted(BOUNDARY)
    shares = [100.0 * BOUNDARY[L] / P_COUNTS[L] for L in Ls]
    colors = [NAVY if L <= LOCAL_MAX else LIGHT_NAVY for L in Ls]
    ax.bar(Ls, shares, width=1.45, color=colors, edgecolor=DARK_NAVY, linewidth=0.45, zorder=2)
    ax.annotate(
        f"{shares[0]:.1f}%", xy=(Ls[0], shares[0] + 0.5), xytext=(Ls[0] + 1.5, 23.0),
        fontsize=8.0, ha="center", color=INK, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=MUTED, lw=0.7, shrinkA=1, shrinkB=2),
    )
    ax.annotate(f"{shares[-1]:.1f}%", xy=(lmax, shares[-1]), xytext=(lmax - 2.6, shares[-1] + 3.2), fontsize=8.0, ha="center", color=DARK_NAVY, fontweight="bold")
    ax.set_ylim(0, 50)
    ax.set_xlim(Ls[0] - 1.7, lmax + 1.7)
    ax.set_xticks([Ls[0], 21, 29, 37, lmax])
    ax.set_xticklabels([str(Ls[0]), "21", "29", "37", str(lmax)], fontsize=8)
    ax.set_yticks([0, 10, 20, 30, 40])
    ax.set_yticklabels(["0%", "10%", "20%", "30%", "40%"], fontsize=8)
    ax.set_xlabel("Odd length $L$", fontsize=8, color=INK)
    ax.set_ylabel("Share of $P(L)$", fontsize=8, color=INK)
    ax.set_title("B. Boundary class $(-1, +1)$", loc="left", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=4)
    # Compact legend distinguishing local vs external
    from matplotlib.patches import Patch
    ax.legend(
        handles=[
            Patch(facecolor=NAVY, edgecolor=DARK_NAVY, lw=0.4, label=f"Local (L ≤ {LOCAL_MAX})"),
            Patch(facecolor=LIGHT_NAVY, edgecolor=DARK_NAVY, lw=0.4, label=f"External (to {lmax})"),
        ],
        loc="upper left", frameon=False, fontsize=8, handlelength=1.1, borderpad=0.1, labelspacing=0.2,
    )
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel C: One-move near-misses L = 9..29 ----
    ax = axes[2]
    Ls_nm = sorted(NEARMISS)
    vals_nm = [NEARMISS[L] for L in Ls_nm]
    colors_nm = [GOLD if L <= LOCAL_MAX else "#EBD08A" for L in Ls_nm]
    ax.bar(Ls_nm, vals_nm, width=1.45, color=colors_nm, edgecolor="#8C5D05", linewidth=0.45, zorder=2)
    for L, v in zip(Ls_nm, vals_nm):
        if L in (Ls_nm[0], 13, 21, nm_max):
            ax.text(L, v + 2.0, str(v), fontsize=8, ha="center", color=INK, fontweight="bold" if L == nm_max else "normal")
    ax.set_ylim(0, 88)
    ax.set_xlim(Ls_nm[0] - 1.7, nm_max + 1.7)
    ax.set_xticks([Ls_nm[0], 15, 21, nm_max])
    ax.set_xticklabels([str(Ls_nm[0]), "15", "21", str(nm_max)], fontsize=8)
    ax.set_yticks([0, 20, 40, 60, 80])
    ax.set_yticklabels(["0", "20", "40", "60", "80"], fontsize=8)
    ax.set_xlabel("Odd length $L$", fontsize=8, color=INK)
    ax.set_ylabel("Count (unique win)", fontsize=8, color=INK)
    ax.set_title("C. One-move near-misses", loc="left", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=4)
    ax.legend(
        handles=[
            Patch(facecolor=GOLD, edgecolor="#8C5D05", lw=0.4, label=f"Local (L ≤ {LOCAL_MAX})"),
            Patch(facecolor="#EBD08A", edgecolor="#8C5D05", lw=0.4, label=f"External (to {nm_max})"),
        ],
        loc="upper left", frameon=False, fontsize=8, handlelength=1.1, borderpad=0.1, labelspacing=0.2,
    )
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.01, right=0.985, top=0.88, bottom=0.17, wspace=0.36)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.60 in @ 300 DPI); L{lmax} share={100*BOUNDARY[lmax]/P_COUNTS[lmax]:.2f}%, NM({nm_max})={NEARMISS[nm_max]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
