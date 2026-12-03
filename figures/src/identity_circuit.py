#!/usr/bin/env python3
"""Deterministic article figures for the finite-data MAX4 construction.

This script evaluates only the explicit formulas proved in the companion Lean
project.  It performs no fitting, sampling, or numerical search.
"""

from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Circle


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "figures"

BLUE = "#2563A6"
ORANGE = "#E68632"
GREEN = "#2A9D78"
INK = "#17212B"
MUTED = "#66717D"
PALE_BLUE = "#EAF2FA"
PALE_ORANGE = "#FCEFE3"


def configure() -> None:
    mpl.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10.5,
            "axes.titlesize": 12,
            "axes.labelsize": 10.5,
            "axes.edgecolor": MUTED,
            "axes.linewidth": 0.8,
            "xtick.color": MUTED,
            "ytick.color": MUTED,
            "text.color": INK,
            "axes.labelcolor": INK,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.facecolor": "white",
            "savefig.bbox": "tight",
        }
    )


def save_all(fig: mpl.figure.Figure, stem: str) -> None:
    for suffix in ("svg", "pdf", "png"):
        path = OUT / f"{stem}.{suffix}"
        fig.savefig(path, dpi=240, bbox_inches="tight")
        if suffix == "svg":
            # Matplotlib emits harmless trailing spaces in metadata comments.
            # Normalize them so repository whitespace checks stay clean.
            lines = path.read_text(encoding="utf-8").splitlines()
            path.write_text("\n".join(line.rstrip() for line in lines) + "\n", encoding="utf-8")


def max_identity() -> None:
    fig = plt.figure(figsize=(10.8, 4.25), constrained_layout=True)
    grid = fig.add_gridspec(1, 2, width_ratios=(1.03, 1))

    ax = fig.add_subplot(grid[0, 0])
    b = 0.65
    a = np.linspace(-1.5, 2.2, 500)
    hinge = np.maximum(0.0, a - b)
    roof = hinge + b

    ax.axvspan(a.min(), b, color=PALE_ORANGE, alpha=0.9, zorder=0)
    ax.axvspan(b, a.max(), color=PALE_BLUE, alpha=0.9, zorder=0)
    ax.plot(a, np.full_like(a, b), color=ORANGE, lw=2.1, ls=(0, (5, 3)), label=r"baseline $b$")
    ax.plot(a, hinge, color=BLUE, lw=2.1, label=r"hinge $\sigma(a-b)$")
    ax.plot(a, roof, color=INK, lw=3, label=r"sum $=\max(a,b)$")
    ax.axvline(b, color=MUTED, lw=1, ls=":")
    ax.scatter([b], [b], s=34, color=INK, zorder=5)
    ax.annotate(
        r"crease at $a=b$",
        xy=(b, b),
        xytext=(0.03, 1.55),
        arrowprops=dict(arrowstyle="->", color=MUTED, lw=1),
        color=MUTED,
    )
    ax.text(-1.28, 1.96, r"$a<b$: output stays at $b$", color=ORANGE)
    ax.text(0.83, 1.96, r"$a>b$: output follows $a$", color=BLUE)
    ax.set(xlabel=r"$a$ (with $b=0.65$ fixed)", ylabel="value", xlim=(a.min(), a.max()), ylim=(-0.12, 2.25))
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(loc="lower right", frameon=False, handlelength=2.7)
    ax.set_title(r"One ReLU turns a baseline into a maximum", loc="left", fontweight="bold")

    ax2 = fig.add_subplot(grid[0, 1])
    vals = np.linspace(-1.4, 1.4, 401)
    aa, bb = np.meshgrid(vals, vals)
    mm = np.maximum(aa, bb)
    levels = np.linspace(-1.4, 1.4, 17)
    contours = ax2.contourf(aa, bb, mm, levels=levels, cmap="Blues", alpha=0.9)
    ax2.contour(aa, bb, mm, levels=levels[::2], colors="white", linewidths=0.55, alpha=0.75)
    ax2.plot(vals, vals, color=INK, lw=2.4)
    text_box = dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.72)
    ax2.text(-1.08, 0.62, r"$b$ wins", color=ORANGE,
             fontsize=10.2, fontweight="bold", bbox=text_box)
    ax2.text(0.40, -0.78, r"$a$ wins", color=BLUE,
             fontsize=10.2, fontweight="bold", bbox=text_box)
    ax2.annotate(
        r"nondifferentiable ridge $a=b$",
        xy=(0.28, 0.28),
        xytext=(-1.23, 1.15),
        arrowprops=dict(arrowstyle="->", color=INK, lw=1),
        color=INK,
    )
    ax2.set_aspect("equal")
    ax2.set(xlabel=r"$a$", ylabel=r"$b$", xlim=(vals.min(), vals.max()), ylim=(vals.min(), vals.max()))
    ax2.set_title(r"Top view: contours of $b+\sigma(a-b)=\max(a,b)$",
                  loc="left", fontweight="bold", fontsize=11.2)
    cbar = fig.colorbar(contours, ax=ax2, shrink=0.83, pad=0.025)
    cbar.set_label("output")

    fig.suptitle("The pairwise-maximum identity", fontsize=14.5, fontweight="bold")
    save_all(fig, "01_max_identity")
    plt.close(fig)


def node(ax, x, y, label, face, edge, radius=0.092, fontsize=9.4):
    patch = Circle((x, y), radius, facecolor=face, edgecolor=edge, lw=1.6, zorder=3)
    ax.add_patch(patch)
    ax.text(x, y, label, ha="center", va="center", fontsize=fontsize, zorder=4)


def arrow(ax, start, end, color=MUTED, lw=1.15, rad=0.0, alpha=0.9):
    patch = FancyArrowPatch(
        start,
        end,
        arrowstyle="-|>",
        mutation_scale=8.5,
        connectionstyle=f"arc3,rad={rad}",
        color=color,
        lw=lw,
        alpha=alpha,
        zorder=1,
        shrinkA=9,
        shrinkB=9,
    )
    ax.add_patch(patch)


def threshold_circuit() -> None:
    fig, ax = plt.subplots(figsize=(12.2, 6.15), constrained_layout=True)
    ax.set_xlim(-0.02, 1.05)
    ax.set_ylim(-0.04, 1.04)
    ax.axis("off")

    x_in, x_h1, x_h2, x_out = 0.09, 0.37, 0.70, 0.94
    yin = [0.83, 0.61, 0.39, 0.17]
    yh1 = [0.86, 0.65, 0.36, 0.15]
    yh2 = [0.68, 0.31]

    ax.text(x_in, 0.985, "input", ha="center", color=MUTED, fontweight="bold")
    ax.text(x_h1, 0.985, "first hidden layer  (4 neurons)", ha="center", color=MUTED, fontweight="bold")
    ax.text(x_h2, 0.985, "second hidden layer  (2 neurons)", ha="center", color=MUTED, fontweight="bold")
    ax.text(x_out, 0.985, "affine output", ha="center", color=MUTED, fontweight="bold")

    for y, lab in zip(yin, [r"$x_1$", r"$x_2$", r"$x_3$", r"$x_4$"]):
        node(ax, x_in, y, lab, "white", MUTED, radius=0.048, fontsize=10)

    labels_h1 = [
        r"$u_1$" + "\n" + r"$\sigma(x_1-x_2)$",
        r"$u_2$" + "\n" + r"$\sigma(x_2-L)$",
        r"$u_3$" + "\n" + r"$\sigma(x_3-x_4)$",
        r"$u_4$" + "\n" + r"$\sigma(x_4-L)$",
    ]
    for k, (y, lab) in enumerate(zip(yh1, labels_h1)):
        color = PALE_BLUE if k < 2 else PALE_ORANGE
        edge = BLUE if k < 2 else ORANGE
        node(ax, x_h1, y, lab, color, edge, radius=0.096, fontsize=8.8)

    # Exact first-layer dependencies.
    for start_y, end_y in [(yin[0], yh1[0]), (yin[1], yh1[0]), (yin[1], yh1[1])]:
        arrow(ax, (x_in, start_y), (x_h1, end_y), BLUE, rad=0.05 if start_y != end_y else 0)
    for start_y, end_y in [(yin[2], yh1[2]), (yin[3], yh1[2]), (yin[3], yh1[3])]:
        arrow(ax, (x_in, start_y), (x_h1, end_y), ORANGE, rad=-0.05 if start_y != end_y else 0)

    labels_h2 = [
        r"$v_1=\sigma(u_1+u_2-u_3-u_4)$",
        r"$v_2=\sigma(u_3+u_4)$",
    ]
    node(ax, x_h2, yh2[0], labels_h2[0], "#EEF4F8", INK, radius=0.123, fontsize=8.2)
    node(ax, x_h2, yh2[1], labels_h2[1], PALE_ORANGE, ORANGE, radius=0.112, fontsize=8.5)

    # First pair makes A, second pair makes B. These are weighted sums, not nodes.
    for i, y in enumerate(yh1):
        edge = BLUE if i < 2 else ORANGE
        arrow(ax, (x_h1, y), (x_h2, yh2[0]), edge, rad=0.08 * (i - 1.5), alpha=0.8)
    for y in yh1[2:]:
        arrow(ax, (x_h1, y), (x_h2, yh2[1]), ORANGE, rad=0.07 if y > yh2[1] else -0.07)

    out_box = FancyBboxPatch(
        (x_out - 0.075, 0.43),
        0.15,
        0.16,
        boxstyle="round,pad=0.018,rounding_size=0.025",
        facecolor="#F5F6F7",
        edgecolor=INK,
        lw=1.6,
        zorder=3,
    )
    ax.add_patch(out_box)
    ax.text(x_out, 0.51, r"$F_L=v_1+v_2+L$", ha="center", va="center", fontsize=9.5, zorder=4)
    arrow(ax, (x_h2, yh2[0]), (x_out - 0.075, 0.54), INK)
    arrow(ax, (x_h2, yh2[1]), (x_out - 0.075, 0.48), INK)

    # Bias annotations.
    ax.annotate(
        r"bias $-L$",
        xy=(x_h1 - 0.02, yh1[1] - 0.07),
        xytext=(x_h1 - 0.16, yh1[1] - 0.13),
        color=ORANGE,
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=1),
        fontsize=9,
    )
    ax.annotate(
        r"bias $-L$",
        xy=(x_h1 - 0.02, yh1[3] - 0.07),
        xytext=(x_h1 - 0.16, yh1[3] - 0.10),
        color=ORANGE,
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=1),
        fontsize=9,
    )
    ax.annotate(
        r"bias $+L$",
        xy=(x_out, 0.43),
        xytext=(x_out, 0.30),
        ha="center",
        color=ORANGE,
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=1),
        fontsize=9,
    )

    # Pair labels make the hidden weighted sums explicit without inventing nodes.
    ax.text(0.525, 0.91, r"$A=u_1+u_2$", color=BLUE, ha="center", fontweight="bold")
    ax.text(0.525, 0.08, r"$B=u_3+u_4$", color=ORANGE, ha="center", fontweight="bold")
    ax.text(0.525, 0.035, "A and B are weighted sums, not extra neurons", color=MUTED, ha="center", fontsize=8.7)

    note = (
        r"If $x_2,x_4\geq L$:  $A=\max(x_1,x_2)-L$,  "
        r"$B=\max(x_3,x_4)-L\geq0$,  so $F_L=\max(x_1,x_2,x_3,x_4)$."
    )
    ax.text(0.52, -0.025, note, ha="center", va="top", fontsize=10.2, color=INK)
    fig.suptitle("The finite-data (4,2) MAX₄ circuit", fontsize=15, fontweight="bold")
    save_all(fig, "02_threshold_circuit")
    plt.close(fig)


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    configure()
    max_identity()
    threshold_circuit()


if __name__ == "__main__":
    main()
