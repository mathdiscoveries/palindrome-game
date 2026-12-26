#!/usr/bin/env python3
"""Generate the 300 DPI move-and-reply figure for the losing core 0010001 (Figure 2)."""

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
RED = "#A62626"
RED_BG = "#FCEAEA"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
MUTED = "#4A5568"
INK = "#1A1A1A"
DIVIDER_COLOR = "#A6BCCB"


def is_pal(w: str) -> bool:
    return w == w[::-1]


def moves(w: str) -> dict[str, list[int]]:
    out: dict[str, list[int]] = {}
    for i in range(len(w)):
        out.setdefault(w[:i] + w[i + 1 :], []).append(i)
    return out


def draw_word_cells(ax, x0: float, y: float, w: str, highlight: set[int] = frozenset(),
                    hl_fill: str = "#D7E8F5", hl_edge: str = NAVY,
                    base_fill: str = "white", base_edge: str = "#C7D4DF",
                    cell_w: float = 0.62, cell_h: float = 0.54):
    for i, ch in enumerate(w):
        is_hl = i in highlight
        fc = hl_fill if is_hl else base_fill
        ec = hl_edge if is_hl else base_edge
        lw = 1.15 if is_hl else 0.55
        rect = FancyBboxPatch(
            (x0 + i * cell_w, y - cell_h / 2),
            cell_w - 0.06, cell_h,
            boxstyle="round,pad=0.0,rounding_size=0.06",
            facecolor=fc, edgecolor=ec, linewidth=lw, zorder=2,
        )
        ax.add_patch(rect)
        ax.text(
            x0 + i * cell_w + (cell_w - 0.06) / 2, y, ch,
            fontsize=8.5, family="DejaVu Sans Mono",
            fontweight="bold" if is_hl else "normal",
            color=DARK_NAVY if is_hl else INK,
            ha="center", va="center", zorder=3,
        )


def main() -> int:
    ap = argparse.ArgumentParser(description="Build move_tree_0010001.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "move_tree_0010001.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    w0 = "0010001"
    rows = []
    for u, pos in sorted(moves(w0).items(), key=lambda kv: kv[1]):
        pal_rep = [(v, q) for v, q in moves(u).items() if is_pal(v)][0]
        rows.append((pos, u, pal_rep[1], pal_rep[0]))
    assert len(rows) == 4

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    })

    fig, ax = plt.subplots(figsize=(7.0, 2.55))
    fig.patch.set_facecolor("white")
    ax.set_xlim(-0.3, 18.7)
    ax.set_ylim(-1.15, 4.75)
    ax.axis("off")

    # Column headers
    x_label = -0.1
    x_a = 2.35
    x_b = 8.05
    x_c = 13.75

    ax.text(x_a, 4.45, "Player A deletes (boxed)", fontsize=8.5, fontweight="bold", color=NAVY, ha="left", va="center")
    ax.text(x_b, 4.45, "Word left (B deletes)", fontsize=8.5, fontweight="bold", color=RED, ha="left", va="center")
    ax.text(x_c, 4.45, "Palindrome left (B wins)", fontsize=8.5, fontweight="bold", color=GREEN, ha="left", va="center")
    ax.plot([-0.15, 18.45], [4.12, 4.12], color=DIVIDER_COLOR, lw=0.8)

    y_positions = [3.45, 2.45, 1.45, 0.45]
    for idx, ((pos, u, q, v), y) in enumerate(zip(rows, y_positions)):
        pos_str = ",".join(str(i + 1) for i in pos)
        q_str = ",".join(str(i + 1) for i in q)
        ax.text(x_label, y + 0.13, f"Move {idx + 1}", fontsize=8.5, fontweight="bold", color=DARK_NAVY, ha="left", va="center")
        ax.text(x_label, y - 0.22, f"pos {{{pos_str}}}", fontsize=8.0, color=MUTED, ha="left", va="center")

        draw_word_cells(ax, x_a, y, w0, highlight=set(pos), hl_fill="#D7E8F5", hl_edge=NAVY)
        ax.annotate(
            "", xy=(x_b - 0.20, y), xytext=(x_a + len(w0) * 0.62 + 0.12, y),
            arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.30", color=MUTED, lw=1.0),
        )
        draw_word_cells(ax, x_b, y, u, highlight=set(q), hl_fill=RED_BG, hl_edge=RED)
        ax.annotate(
            "", xy=(x_c - 0.20, y), xytext=(x_b + len(u) * 0.62 + 0.12, y),
            arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.30", color=MUTED, lw=1.0),
        )
        ax.text((x_b + len(u) * 0.62 + x_c) / 2 - 0.04, y + 0.30, f"del {q_str}", fontsize=8.0, color=RED, ha="center", va="center")
        draw_word_cells(ax, x_c, y, v, highlight=set(), base_fill=GREEN_BG, base_edge=GREEN)
        ax.text(x_c + len(v) * 0.62 + 0.22, y, "pal", fontsize=8.0, fontweight="bold", color=GREEN, ha="left", va="center")

    # Footer summary strip
    strip = Rectangle((-0.15, -1.02), 18.60, 0.78, facecolor=PANEL, edgecolor="none", zorder=1)
    ax.add_patch(strip)
    ax.plot([-0.15, 18.45], [-0.24, -0.24], color=DIVIDER_COLOR, lw=0.7)
    ax.text(
        0.05, -0.63,
        "Core 0010001, profile (0, −1, −1, 0): after every first deletion, B leaves a palindrome in one move.",
        fontsize=8.0, color=DARK_NAVY, ha="left", va="center", zorder=3,
    )

    fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.55 in @ 300 DPI); 4 moves verified for {w0}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
