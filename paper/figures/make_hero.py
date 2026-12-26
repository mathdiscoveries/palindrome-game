#!/usr/bin/env python3
"""Generate the page-1 hero banner at 1:1 print scale (6.50 x 1.60 in, 300 DPI).

P(L) for odd L = 7..45 is parsed from the archived set-solver logs in
../inputs/ (the same files compute.py reads), so no count is pasted here.
"""

from __future__ import annotations

import argparse
import re
from math import comb
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
BAND = "#E8EFF5"

INPUTS = Path(__file__).resolve().parent.parent / "inputs"
LOCAL_MAX = 17  # compute.py replays every word through this length


def load_counts() -> dict[int, int]:
    """Return {L: P(L)} for odd L >= 7 from the archived set-solver logs."""
    out = {}
    for name in ("u4_setsolve_3_43.out", "u4_setsolve_45.out"):
        for m in re.finditer(r"^L=(\d+) odd: P=(\d+)", (INPUTS / name).read_text(), re.M):
            if int(m.group(1)) >= 7:
                out[int(m.group(1))] = int(m.group(2))
    return out


def profile(w: str) -> list[int]:
    d = [0]
    for j in range(1, len(w) // 2 + 1):
        d.append(d[-1] + int(w[j - 1]) - int(w[-j]))
    return d


def main() -> int:
    ap = argparse.ArgumentParser(description="Build hero_palindrome_game.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "hero_palindrome_game.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.5,
        "axes.edgecolor": "#8AA0B0",
        "axes.linewidth": 0.7,
    })

    w_lose = "0010100100001"
    w_win = "0010010000011"
    d_lose = profile(w_lose)
    d_win = profile(w_win)
    js = np.arange(len(d_lose))
    P_COUNTS = load_counts()
    lmax = max(P_COUNTS)

    fig, axes = plt.subplots(
        1, 3,
        figsize=(6.50, 1.60),
        gridspec_kw={"width_ratios": [1.0, 1.0, 1.32], "wspace": 0.30},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: Losing word inside [-1, 1] ----
    ax = axes[0]
    ax.axhspan(-1, 1, color=BAND, zorder=0)
    ax.axhline(0, color="#B8C9D8", lw=0.6, zorder=1)
    ax.axhline(1, color="#9EB5C8", lw=0.5, ls="--", zorder=1)
    ax.axhline(-1, color="#9EB5C8", lw=0.5, ls="--", zorder=1)
    ax.plot(js, d_lose, color=NAVY, lw=1.45, marker="o", ms=3.8, zorder=3)
    ax.set_ylim(-2.45, 1.85)
    ax.set_xlim(-0.3, 6.3)
    ax.set_yticks([-2, -1, 0, 1])
    ax.set_yticklabels(["−2", "−1", "0", "+1"], fontsize=8)
    ax.set_xticks([0, 2, 4, 6])
    ax.set_xticklabels(["0", "2", "4", "6"], fontsize=8)
    ax.set_xlabel("Mirror depth $j$", fontsize=8, labelpad=1.5, color=INK)
    ax.set_ylabel("Profile $d_j$", fontsize=8, labelpad=1.0, color=INK)
    ax.set_title("Losing: 0010100100001", fontsize=8.5, fontweight="bold", color=NAVY, loc="left", pad=3)
    ax.text(3.0, -2.05, r"stays in $[-1, +1]$", fontsize=8, color=NAVY, ha="center", va="center", fontweight="bold")
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel B: Winning word escaping to -2 ----
    ax = axes[1]
    ax.axhspan(-1, 1, color=BAND, zorder=0)
    ax.axhline(0, color="#B8C9D8", lw=0.6, zorder=1)
    ax.axhline(1, color="#9EB5C8", lw=0.5, ls="--", zorder=1)
    ax.axhline(-1, color="#9EB5C8", lw=0.5, ls="--", zorder=1)
    ax.plot(js, d_win, color=DARK_NAVY, lw=1.45, marker="o", ms=3.8, zorder=3)
    ax.scatter([2], [-2], s=55, facecolors="none", edgecolors=RED, lw=1.4, zorder=4)
    ax.scatter([2], [-2], s=18, color=RED, zorder=5)
    ax.set_ylim(-2.45, 1.85)
    ax.set_xlim(-0.3, 6.3)
    ax.set_yticks([-2, -1, 0, 1])
    ax.set_yticklabels(["−2", "−1", "0", "+1"], fontsize=8)
    ax.set_xticks([0, 2, 4, 6])
    ax.set_xticklabels(["0", "2", "4", "6"], fontsize=8)
    ax.set_xlabel("Mirror depth $j$", fontsize=8, labelpad=1.5, color=INK)
    ax.set_title("Winning: 0010010000011", fontsize=8.5, fontweight="bold", color=RED, loc="left", pad=3)
    ax.annotate(
        r"$d_2 = -2$ (wins)",
        xy=(2.18, -2.0),
        xytext=(2.62, -2.08),
        fontsize=7.2,
        color=RED,
        fontweight="bold",
        va="center",
        arrowprops=dict(arrowstyle="->", color=RED, lw=0.7, shrinkA=1, shrinkB=2),
    )
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel C: Losing count P(L) vs proved bounds ----
    ax = axes[2]
    Ls = sorted(P_COUNTS)
    low = [2 ** ((L - 1) // 2 - 1) for L in Ls]
    high = [2 * comb(L - 1, (L - 1) // 2) for L in Ls]
    pal = [2 ** ((L + 1) // 2) for L in Ls]
    own = [L for L in Ls if L <= LOCAL_MAX]
    ext = [L for L in Ls if L > LOCAL_MAX]

    ax.plot(Ls, high, color=MUTED, lw=0.85, ls=":", label=r"upper $2\binom{2k}{k}$")
    ax.plot(Ls, [P_COUNTS[L] for L in Ls], color=NAVY, lw=1.35, zorder=3)
    ax.scatter(own, [P_COUNTS[L] for L in own], s=14, color=NAVY, zorder=4, label=r"$P(L)$")
    ax.scatter(ext, [P_COUNTS[L] for L in ext], s=14, facecolors="white", edgecolors=NAVY, lw=0.9, zorder=4)
    ax.plot(Ls, pal, color=GOLD, lw=1.0, ls="-.", label=r"pals $2^{k+1}$")
    ax.plot(Ls, low, color=GREEN, lw=1.0, ls="--", label=r"lower $2^{k-1}$")
    ax.set_yscale("log")
    ax.set_ylim(2, 1e14)
    ax.set_xlim(5.5, lmax + 1.5)
    ax.set_xticks([7, 17, 31, lmax])
    ax.set_xticklabels(["7", "17", "31", str(lmax)], fontsize=8)
    ax.set_yticks([1e1, 1e5, 1e9, 1e13])
    ax.set_yticklabels([r"$10^1$", r"$10^5$", r"$10^9$", r"$10^{13}$"], fontsize=8)
    ax.set_xlabel("Odd length $L = 2k + 1$", fontsize=8, labelpad=1.5, color=INK)
    ax.set_title("Losing count $P(L)$ vs. bounds", fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)
    ax.legend(
        loc="upper left",
        frameon=False,
        fontsize=8,
        handlelength=1.25,
        labelspacing=0.10,
        borderpad=0.1,
        ncol=1,
    )
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.085, right=0.985, top=0.86, bottom=0.235, wspace=0.34)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (6.50x1.60 in @ 300 DPI); d_lose={d_lose}, d_win={d_win}, P({lmax})={P_COUNTS[lmax]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
