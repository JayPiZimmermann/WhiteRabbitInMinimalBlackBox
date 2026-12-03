#!/usr/bin/env python3
"""Deterministic schematic for finite value, gradient, and query-jet fibers.

This draws set inclusions only.  It intentionally does not approximate or
compute a complete parameter fiber.
"""

import os
from pathlib import Path

# Freeze renderer timestamps and generated SVG identifiers.
os.environ.setdefault("SOURCE_DATE_EPOCH", "0")

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch


OUT = Path(__file__).resolve().parent

INK = "#18212B"
MUTED = "#667281"
GRID = "#DCE3EA"
BLUE = "#2868AC"
BLUE_BG = "#EAF2FA"
TEAL = "#2A9D8F"
TEAL_BG = "#E7F5F2"
ORANGE = "#F08A24"
ORANGE_BG = "#FFF1E4"
RED = "#D94A5A"
RED_BG = "#FCECEF"
PURPLE = "#7654A7"
PURPLE_BG = "#F1ECF8"


mpl.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "dejavusans",
        "axes.unicode_minus": True,
        "svg.fonttype": "none",
        "svg.hashsalt": "max4-figure-06",
        "pdf.fonttype": 42,
        "savefig.facecolor": "white",
    }
)


def rounded_box(ax, xy, width, height, face, edge, linewidth=2.2, radius=0.025):
    box = FancyBboxPatch(
        xy,
        width,
        height,
        boxstyle=f"round,pad=0.012,rounding_size={radius}",
        facecolor=face,
        edgecolor=edge,
        linewidth=linewidth,
        transform=ax.transAxes,
    )
    ax.add_patch(box)
    return box


def arrow(ax, start, end, color=MUTED):
    patch = FancyArrowPatch(
        start,
        end,
        arrowstyle="-|>",
        mutation_scale=18,
        linewidth=2.0,
        color=color,
        shrinkA=7,
        shrinkB=7,
        transform=ax.transAxes,
    )
    ax.add_patch(patch)


def save_all(fig, stem):
    metadata = {"Creator": "Matplotlib", "Date": None}
    fig.savefig(OUT / f"{stem}.svg", bbox_inches="tight", metadata=metadata)
    fig.savefig(OUT / f"{stem}.pdf", bbox_inches="tight", metadata=metadata)
    fig.savefig(OUT / f"{stem}.png", dpi=200, bbox_inches="tight", metadata={"Software": "Matplotlib"})

    # Matplotlib can emit trailing spaces in SVG text lines.  Normalize them
    # without changing the mathematical content.
    svg = OUT / f"{stem}.svg"
    clean = "\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n"
    svg.write_text(clean)


def main():
    fig = plt.figure(figsize=(14.5, 9.0))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    fig.text(
        0.5,
        0.955,
        "Values, sample gradients, and one unseen query jet",
        ha="center",
        va="center",
        fontsize=26,
        fontweight="bold",
        color=INK,
    )
    fig.text(
        0.5,
        0.907,
        r"For a fixed architecture, adding observations can only shrink the admissible parameter set.",
        ha="center",
        va="center",
        fontsize=15,
        color=MUTED,
    )

    # Definitions above the constraint square.
    rounded_box(ax, (0.055, 0.77), 0.89, 0.095, "#F7F9FB", GRID, linewidth=1.5, radius=0.018)
    fig.text(
        0.18,
        0.827,
        r"$\mathcal{E}^0_S=\{\theta:F_\theta|_S=\mathrm{MAX}_4|_S\}$",
        fontsize=12.8,
        color=INK,
        va="center",
        ha="center",
    )
    fig.text(
        0.50,
        0.827,
        r"$\mathcal{E}^1_S=\{\theta\in\mathcal{E}^0_S:\nabla F_\theta(x)=e_{i(x)}\ \forall x\in S\}$",
        fontsize=12.0,
        color=INK,
        va="center",
        ha="center",
    )
    fig.text(
        0.82,
        0.827,
        r"$Q(z,o,g)=\{\theta:F_\theta(z)=o,\ \nabla F_\theta(z)=g\}$",
        fontsize=12.0,
        color=INK,
        va="center",
        ha="center",
    )
    fig.text(
        0.5,
        0.789,
        r"Here every $x\in S$ has a unique maximizing coordinate $i(x)$; gradients are genuine input derivatives.",
        fontsize=10.5,
        color=MUTED,
        va="center",
        ha="center",
    )

    # Four-set inclusion square.
    left_x, right_x = 0.145, 0.58
    top_y, bottom_y = 0.635, 0.45
    box_w, box_h = 0.275, 0.105

    rounded_box(ax, (left_x, top_y), box_w, box_h, BLUE_BG, BLUE)
    rounded_box(ax, (right_x, top_y), box_w, box_h, PURPLE_BG, PURPLE)
    rounded_box(ax, (left_x, bottom_y), box_w, box_h, TEAL_BG, TEAL)
    rounded_box(ax, (right_x, bottom_y), box_w, box_h, RED_BG, RED)

    fig.text(left_x + box_w / 2, top_y + 0.065, r"value fiber  $\mathcal{E}^0_S$", ha="center", fontsize=18, color=BLUE, fontweight="bold")
    fig.text(left_x + box_w / 2, top_y + 0.026, "fits all sampled values", ha="center", fontsize=12, color=INK)

    fig.text(right_x + box_w / 2, top_y + 0.065, r"$\mathcal{E}^0_S\cap Q(z,o,g)$", ha="center", fontsize=18, color=PURPLE, fontweight="bold")
    fig.text(right_x + box_w / 2, top_y + 0.026, "sampled values + query jet", ha="center", fontsize=12, color=INK)

    fig.text(left_x + box_w / 2, bottom_y + 0.065, r"sample-jet fiber  $\mathcal{E}^1_S$", ha="center", fontsize=18, color=TEAL, fontweight="bold")
    fig.text(left_x + box_w / 2, bottom_y + 0.026, "sampled values + correct gradients", ha="center", fontsize=12, color=INK)

    fig.text(right_x + box_w / 2, bottom_y + 0.065, r"$\mathcal{E}^1_S\cap Q(z,o,g)$", ha="center", fontsize=18, color=RED, fontweight="bold")
    fig.text(right_x + box_w / 2, bottom_y + 0.026, "sample jets + query jet", ha="center", fontsize=12, color=INK)

    arrow(ax, (left_x + box_w, top_y + box_h / 2), (right_x, top_y + box_h / 2))
    arrow(ax, (left_x + box_w, bottom_y + box_h / 2), (right_x, bottom_y + box_h / 2))
    arrow(ax, (left_x + box_w / 2, top_y), (left_x + box_w / 2, bottom_y + box_h))
    arrow(ax, (right_x + box_w / 2, top_y), (right_x + box_w / 2, bottom_y + box_h))

    fig.text(0.5, top_y + box_h / 2 + 0.026, r"intersect with $Q(z,o,g)$", ha="center", fontsize=12, color=MUTED)
    fig.text(0.5, bottom_y + box_h / 2 + 0.026, r"intersect with $Q(z,o,g)$", ha="center", fontsize=12, color=MUTED)
    fig.text(left_x + box_w / 2 - 0.012, 0.593, "require correct\nsample gradients", ha="right", va="center", fontsize=11, color=MUTED)
    fig.text(right_x + box_w / 2 - 0.012, 0.593, "require correct\nsample gradients", ha="right", va="center", fontsize=11, color=MUTED)

    # Checked architecture-specific instances.  These are cards, not regions
    # inside one common ambient parameter space.
    rounded_box(ax, (0.055, 0.165), 0.425, 0.205, ORANGE_BG, ORANGE, radius=0.022)
    rounded_box(ax, (0.52, 0.165), 0.425, 0.205, RED_BG, RED, radius=0.022)

    fig.text(0.078, 0.332, "CHECKED AT WIDTHS (4,2)", fontsize=13.5, color=ORANGE, fontweight="bold")
    fig.text(0.078, 0.292, r"$\mathcal{E}^1_S$ contains an embedded seven-parameter chart", fontsize=14, color=INK)
    fig.text(
        0.267,
        0.246,
        r"$(-\infty,B]\ \times\ (\mathbb{R}_{>0})^6$",
        fontsize=20,
        color=ORANGE,
        ha="center",
        fontweight="bold",
    )
    fig.text(0.267, 0.205, "one threshold changes the function; six rescalings preserve it", fontsize=11.2, color=INK, ha="center")
    fig.text(0.267, 0.181, "for every finite unique-winner MAX₄ sample", fontsize=10.7, color=MUTED, ha="center")

    fig.text(0.543, 0.332, "CHECKED AT WIDTHS (6,3)", fontsize=13.5, color=RED, fontweight="bold")
    fig.text(0.732, 0.286, r"$\mathcal{E}^1_S\cap Q(z,o,g)\ne\varnothing$", fontsize=22, color=RED, ha="center", fontweight="bold")
    fig.text(
        0.732,
        0.245,
        r"$z\notin S$, at most two maximizers at $z$, $o\ne\mathrm{MAX}_4(z)$, and arbitrary $g$",
        fontsize=10.7,
        color=INK,
        ha="center",
    )
    fig.text(0.732, 0.213, "the construction equals MAX₄ on a neighborhood of every sample", fontsize=10.7, color=INK, ha="center")
    fig.text(0.732, 0.181, r"with the query jet fixed, every Gaussian MSE $R>0$ is attainable", fontsize=10.7, color=RED, ha="center", fontweight="bold")

    # Honest scope note.
    rounded_box(ax, (0.055, 0.052), 0.89, 0.065, "#F7F9FB", GRID, linewidth=1.3, radius=0.015)
    fig.text(
        0.5,
        0.084,
        "Schematic inclusions only: box shape and area do not encode the full fibers' geometry, components, or quotient topology.  The seven-parameter chart statement is literal.",
        ha="center",
        va="center",
        fontsize=10.5,
        color=MUTED,
    )

    save_all(fig, "06_jet_fiber_hierarchy")
    plt.close(fig)


if __name__ == "__main__":
    main()
