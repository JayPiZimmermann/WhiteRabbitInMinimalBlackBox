#!/usr/bin/env python3
"""Deterministic geometric schematic of the checked tied-query `(6,3)` core.

No fitting, optimization, or numerical search is performed.  Panel A uses a
fixed illustrative finite set.  Panel B evaluates the exact checked capped-
ramp formulas at fixed scalar parameters.
"""

import os
from pathlib import Path

os.environ.setdefault("SOURCE_DATE_EPOCH", "0")

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Polygon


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
PURPLE = "#7654A7"


mpl.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "dejavusans",
        "axes.unicode_minus": True,
        "svg.fonttype": "none",
        "svg.hashsalt": "max4-figure-07",
        "pdf.fonttype": 42,
        "savefig.facecolor": "white",
    }
)


def relu(x):
    return np.maximum(x, 0.0)


def capped_ramp(length, value):
    return relu(value) - relu(value - length)


def rounded_box(fig, xy, width, height, face, edge, linewidth=1.5, radius=0.015):
    patch = FancyBboxPatch(
        xy,
        width,
        height,
        boxstyle=f"round,pad=0.008,rounding_size={radius}",
        facecolor=face,
        edgecolor=edge,
        linewidth=linewidth,
        transform=fig.transFigure,
        clip_on=False,
    )
    fig.patches.append(patch)
    return patch


def save_all(fig, stem):
    metadata = {"Creator": "Matplotlib", "Date": None}
    fig.savefig(OUT / f"{stem}.svg", bbox_inches="tight", metadata=metadata)
    fig.savefig(OUT / f"{stem}.pdf", bbox_inches="tight", metadata=metadata)
    fig.savefig(
        OUT / f"{stem}.png",
        dpi=200,
        bbox_inches="tight",
        metadata={"Software": "Matplotlib"},
    )

    svg = OUT / f"{stem}.svg"
    clean = "\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n"
    svg.write_text(clean)


def draw_geometry(ax):
    # Ordered boundary of a fixed polygon containing z=(0,0).
    sample = np.array(
        [
            [-2.0, -0.6],
            [-1.5, -1.2],
            [0.5, -1.8],
            [2.0, -0.5],
            [1.4, 1.4],
            [-1.0, 1.8],
        ]
    )
    # Normalize so the smallest displayed nonzero score has magnitude one.
    score = (0.6 * sample[:, 0] + sample[:, 1]) / 0.7
    positive = score > 0

    ax.add_patch(
        Polygon(
            sample,
            closed=True,
            facecolor="#F3F5F7",
            edgecolor="#AAB4C1",
            linewidth=1.8,
            linestyle="--",
            zorder=0,
        )
    )

    xx = np.linspace(-2.5, 2.5, 400)
    center = -0.6 * xx
    margin = 0.35
    ax.fill_between(
        xx,
        center - margin,
        center + margin,
        color=TEAL,
        alpha=0.16,
        zorder=1,
        label=r"empty slab $|p(x)|<0.5$",
    )
    ax.plot(xx, center, color=TEAL, linewidth=2.6, zorder=2)
    ax.plot(xx, center - margin, color=TEAL, linewidth=1.1, alpha=0.75)
    ax.plot(xx, center + margin, color=TEAL, linewidth=1.1, alpha=0.75)

    ax.scatter(
        sample[~positive, 0],
        sample[~positive, 1],
        s=95,
        facecolor=ORANGE,
        edgecolor="white",
        linewidth=1.5,
        zorder=4,
        label=r"samples with $p(s)<0$",
    )
    ax.scatter(
        sample[positive, 0],
        sample[positive, 1],
        s=95,
        facecolor=BLUE,
        edgecolor="white",
        linewidth=1.5,
        zorder=4,
        label=r"samples with $p(s)>0$",
    )
    ax.scatter(
        [0],
        [0],
        marker="*",
        s=250,
        facecolor=RED,
        edgecolor="white",
        linewidth=1.5,
        zorder=5,
    )

    ax.annotate(
        r"query $z$:  $p(z)=0$",
        xy=(0, 0),
        xytext=(0.45, -0.72),
        fontsize=12,
        color=RED,
        arrowprops=dict(arrowstyle="->", color=RED, linewidth=1.5),
    )
    ax.text(
        -2.2,
        2.15,
        r"$p(x)=(0.6x_1+x_2)/0.7$",
        fontsize=13,
        color=TEAL,
        fontweight="bold",
    )
    ax.text(
        0.15,
        2.15,
        r"$|p(s)|\geq1$ for every displayed sample",
        fontsize=10.7,
        color=MUTED,
    )
    ax.text(
        -2.22,
        -2.18,
        r"$z\in\operatorname{conv}(S)$, so samples lie on both sides",
        fontsize=10.8,
        color=INK,
    )
    ax.text(
        -2.22,
        -2.45,
        "No half-space separation is being claimed.",
        fontsize=10.8,
        color=MUTED,
    )

    ax.set_xlim(-2.5, 2.5)
    ax.set_ylim(-2.65, 2.4)
    ax.set_aspect("equal", adjustable="box")
    ax.set_xlabel(r"schematic coordinate $x_1$", fontsize=12)
    ax.set_ylabel(r"schematic coordinate $x_2$", fontsize=12)
    ax.grid(color=GRID, linewidth=0.8, alpha=0.75)
    ax.tick_params(colors=MUTED)
    ax.legend(loc="lower right", fontsize=9.4, frameon=True, framealpha=0.95)
    ax.set_title("A. An affine tie-breaker avoids a finite set", fontsize=16, pad=13)


def draw_ramps(ax, gate_ax):
    # Exact tied-query specialization of the checked symmetric normal form.
    a = 4.0
    b = 4.0
    h = 1.0
    u = np.linspace(-1.7, 6.0, 900)
    uv_sum = (a + b) / 2.0 + h
    v = uv_sum - u

    first = capped_ramp(b, u)
    second = capped_ramp(a, v)
    pair = first + second
    overflow = relu(u - b) + relu(v - a)
    correction_gate = relu(1.0 - overflow)

    left_safe = uv_sum - a - 1.0
    right_safe = b + 1.0
    query_left = max(0.0, uv_sum - a)
    query_right = min(b, uv_sum)

    for axis in (ax, gate_ax):
        axis.axvspan(u.min(), left_safe, color=ORANGE, alpha=0.11, zorder=0)
        axis.axvspan(query_left, query_right, color=TEAL, alpha=0.13, zorder=0)
        axis.axvspan(right_safe, u.max(), color=BLUE, alpha=0.11, zorder=0)
        axis.grid(color=GRID, linewidth=0.8, alpha=0.75)
        axis.tick_params(colors=MUTED)

    ax.plot(u, first, color=BLUE, linewidth=2.0)
    ax.plot(u, second, color=ORANGE, linewidth=2.0)
    ax.plot(u, pair, color=INK, linewidth=3.2)

    left_u = -1.0
    query_u = uv_sum / 2.0
    right_u = 5.4
    left_pair = np.interp(left_u, u, pair)
    query_pair = np.interp(query_u, u, pair)
    right_pair = np.interp(right_u, u, pair)

    ax.scatter([left_u], [left_pair], marker="o", s=90, color=ORANGE, edgecolor="white", linewidth=1.3, zorder=5)
    ax.scatter([query_u], [query_pair], marker="*", s=220, color=RED, edgecolor="white", linewidth=1.3, zorder=5)
    ax.scatter([right_u], [right_pair], marker="o", s=90, color=BLUE, edgecolor="white", linewidth=1.3, zorder=5)

    ax.annotate(
        r"$q>0$ sample snapshot: $P=a$",
        xy=(left_u, left_pair),
        xytext=(-1.52, 4.62),
        fontsize=10.5,
        color=ORANGE,
        arrowprops=dict(arrowstyle="->", color=ORANGE, linewidth=1.2),
    )
    ax.annotate(
        r"tied query: $u=v=2.5$, $P=5$",
        xy=(query_u, query_pair),
        xytext=(1.28, 5.50),
        fontsize=10.5,
        color=RED,
        arrowprops=dict(arrowstyle="->", color=RED, linewidth=1.2),
    )
    ax.annotate(
        r"$q<0$ sample snapshot: $P=b$",
        xy=(right_u, right_pair),
        xytext=(5.86, 4.42),
        fontsize=9.8,
        color=BLUE,
        ha="right",
        arrowprops=dict(arrowstyle="->", color=BLUE, linewidth=1.2),
    )

    ax.text(-0.95, 0.42, "0011\nsecond ramp saturated", color=ORANGE, fontsize=9.6, fontweight="bold", ha="center")
    ax.text(2.50, 0.42, "1010\ntwo ramp interiors", color=TEAL, fontsize=9.6, fontweight="bold", ha="center")
    ax.text(5.43, 0.42, "1100\nfirst ramp saturated", color=BLUE, fontsize=9.6, fontweight="bold", ha="center")
    ax.text(
        -1.52,
        0.08,
        r"selected snapshots in feature order $(\sigma(u),\sigma(u-b),\sigma(v),\sigma(v-a))$; transitions unused",
        color=MUTED,
        fontsize=8.3,
    )
    ax.set_xlim(u.min(), u.max())
    ax.text(2.72, 2.72, r"$R_b(u)$", color=BLUE, fontsize=10.4, fontweight="bold")
    ax.text(2.85, 2.05, r"$R_a(v)$", color=ORANGE, fontsize=10.4, fontweight="bold")
    ax.text(2.62, 5.10, r"$P$", color=INK, fontsize=11, fontweight="bold")
    ax.set_ylim(-0.08, 5.72)
    ax.set_ylabel("ramp output", fontsize=12)
    ax.set_xticklabels([])

    gate_ax.plot(u, correction_gate, color=PURPLE, linewidth=3.0)
    gate_ax.axhline(0, color=INK, linewidth=0.8)
    gate_ax.scatter([left_u, right_u], [0, 0], s=65, color=[ORANGE, BLUE], edgecolor="white", linewidth=1.2, zorder=5)
    gate_ax.scatter([query_u], [1], marker="*", s=150, color=RED, edgecolor="white", linewidth=1.2, zorder=5)
    gate_ax.text(-1.45, 0.18, r"samples: $G\geq1$, gate $=0$", fontsize=10.2, color=INK)
    gate_ax.text(0.43, 0.71, r"query: $G=0$, gate $=1$", fontsize=10.2, color=PURPLE, fontweight="bold")
    gate_ax.set_xlim(u.min(), u.max())
    gate_ax.set_ylim(-0.08, 1.18)
    gate_ax.set_yticks([0, 1])
    gate_ax.set_ylabel(r"$\sigma(1-G)$", fontsize=12)
    gate_ax.set_xlabel(r"route $u$  (with $u+v=5$ in this tied-query slice)", fontsize=11.5)


def main():
    fig = plt.figure(figsize=(15.4, 8.8))
    fig.text(
        0.5,
        0.955,
        "How a finite sample hides a different local rule",
        ha="center",
        va="center",
        fontsize=27,
        fontweight="bold",
        color=INK,
    )
    fig.text(
        0.5,
        0.913,
        "Geometry routes finitely many samples to safe outer modes while the unseen query remains in the central mode.",
        ha="center",
        va="center",
        fontsize=14.5,
        color=MUTED,
    )

    geometry_ax = fig.add_axes([0.055, 0.19, 0.405, 0.64])
    ramp_ax = fig.add_axes([0.535, 0.45, 0.42, 0.28])
    gate_ax = fig.add_axes([0.535, 0.23, 0.42, 0.13])
    draw_geometry(geometry_ax)
    draw_ramps(ramp_ax, gate_ax)

    fig.text(
        0.745,
        0.855,
        "B. The checked symmetric capped-ramp router",
        ha="center",
        va="center",
        fontsize=16,
        color=INK,
    )
    rounded_box(fig, (0.535, 0.748), 0.42, 0.077, "#F7F9FB", GRID, linewidth=1.4, radius=0.014)
    fig.text(
        0.745,
        0.808,
        r"$a=x_1-L$, $b=x_2-L$, $h=1+g\!\cdot\!(x-z)-((x_1+x_2)/2-\mathrm{MAX}_4(z))$",
        ha="center",
        va="center",
        fontsize=9.8,
        color=INK,
    )
    fig.text(
        0.745,
        0.786,
        r"$q=C(x_1-x_2)+p$, $Q=Mq$, $u=(b+h)/2-Q$, $v=(a+h)/2+Q$, $R_c(t)=\sigma(t)-\sigma(t-c)$",
        ha="center",
        va="center",
        fontsize=9.1,
        color=INK,
    )
    fig.text(
        0.745,
        0.764,
        r"$P=R_b(u)+R_a(v)$, $G=\sigma(u-b)+\sigma(v-a)$, gate $=\sigma(1-G)$",
        ha="center",
        va="center",
        fontsize=9.8,
        color=MUTED,
    )

    fig.text(
        0.745,
        0.135,
        r"At $z$, the $+1$ in $h$ gives a strict margin, so the second hidden layer passes the affine first-pair signal locally.",
        ha="center",
        va="center",
        fontsize=10.0,
        color=INK,
    )

    rounded_box(fig, (0.055, 0.035), 0.90, 0.050, "#F7F9FB", GRID, linewidth=1.2, radius=0.012)
    fig.text(
        0.505,
        0.060,
        "Scalar/2D schematic of the checked symmetric core — the shaded slab is not the whole activation cell, the complete 4D network, or a half-space separator.",
        ha="center",
        va="center",
        fontsize=10.5,
        color=MUTED,
    )

    save_all(fig, "07_capped_ramp_geometry")
    plt.close(fig)


if __name__ == "__main__":
    main()
