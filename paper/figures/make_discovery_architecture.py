#!/usr/bin/env python3
"""Generate the verification-architecture schematic (Figure 1)."""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch, Rectangle  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
MUTED = "#4A5568"
INK = "#1A1A1A"
DIVIDER_COLOR = "#A6BCCB"


def box(ax, x, y, w, h, title, lines, edge=NAVY, fill="white", title_color=NAVY):
    p = FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.010,rounding_size=0.022",
        linewidth=1.0, edgecolor=edge, facecolor=fill, zorder=2,
    )
    ax.add_patch(p)
    ax.text(x + 0.012, y + h - 0.036, title, fontsize=8.5, fontweight="bold",
            color=title_color, va="top", ha="left", zorder=3)
    body_y = y + h - 0.105
    for i, line in enumerate(lines):
        ax.text(x + 0.012, body_y - i * 0.068, line, fontsize=8.0,
                color=INK, va="top", ha="left", zorder=3)


def main() -> int:
    ap = argparse.ArgumentParser(description="Build discovery_architecture.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "discovery_architecture.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    })

    fig, ax = plt.subplots(figsize=(7.0, 2.70))
    fig.patch.set_facecolor("white")
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    # Column 1: the game and the mirror-prefix profile
    box(
        ax, 0.018, 0.25, 0.287, 0.71,
        "1. Game and profile",
        [
            "Delete one letter per move;",
            "leaving a palindrome wins",
            "",
            "Odd L = 2k + 1, 0 ≤ j ≤ k:",
            "d_j = #1s in the first j",
            "        − #1s in the last j",
            "L = 3, 5: no losing word",
            "L = 7: four cores (0010001, …)",
        ],
        edge=NAVY, fill=TINT, title_color=DARK_NAVY,
    )

    # Column 2: structural results (Theorems 1-3, Proposition 4)
    box(
        ax, 0.343, 0.25, 0.327, 0.71,
        "2. Structural laws (Lean, 4 of 5)",
        [
            "• Thm 1: odd d_k ≠ 0 wins;",
            "  even |d_k| ≥ 2 loses; shares → 0",
            "• Thm 2: a v a has the outcome of v;",
            "  P(L) = 2P(L − 2) + Q(L)",
            "• Thm 3: X c X^R loses, so",
            "  P(2k + 1) ≥ 2^(k−1) for k ≥ 3",
            "• Prop 4: band at 2k − 1 ⇒ even",
            "  words at ±3, or at +2 and −2, lose",
        ],
        edge=GREEN, fill=GREEN_BG, title_color=GREEN,
    )

    # Column 3: kernel exhaustion (Proposition 5) and the replay layers
    box(
        ax, 0.708, 0.25, 0.274, 0.71,
        "3. Kernel check (1 of 5)",
        [
            "Prop 5, pure kernel:",
            "• band for odd L ≤ 15",
            "• P(1..15), Q(7..15), 6 words",
            "",
            "Outside the trust boundary:",
            "• compute.py replay, L ≤ 17",
            "• C sweeps, every odd L ≤ 45",
            "• subgames to L = 63 and 127",
        ],
        edge=GREEN, fill=AMBER_BG, title_color=DARK_NAVY,
    )

    # Arrows between columns
    for x0, x1 in [(0.309, 0.339), (0.674, 0.704)]:
        ax.annotate(
            "", xy=(x1, 0.605), xytext=(x0, 0.605),
            arrowprops=dict(arrowstyle="-|>,head_width=0.26,head_length=0.38", color=MUTED, lw=1.1),
            zorder=4,
        )

    # Bottom flat borderless boundary strip
    strip = Rectangle((0.010, 0.020), 0.980, 0.180, facecolor=PANEL, edgecolor="none", zorder=1)
    ax.add_patch(strip)
    ax.plot([0.010, 0.990], [0.200, 0.200], color=DIVIDER_COLOR, lw=0.8, zorder=2)
    ax.text(
        0.025, 0.150,
        "Open (Conjecture 6): every odd losing word keeps |d_j(w)| ≤ 1 for all 0 ≤ j ≤ k.",
        fontsize=8.5, color=DARK_NAVY, va="center", ha="left", fontweight="bold", zorder=3,
    )
    ax.text(
        0.025, 0.070,
        "Lean 4 pure kernel: 5 of 5 main results, 183 audited declarations, 0 sorry, 0 native_decide.",
        fontsize=8.0, color=MUTED, va="center", ha="left", zorder=3,
    )

    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.70 in @ 300 DPI)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
