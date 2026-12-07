#!/usr/bin/env python3
"""The false bottom: the maximum and the threshold network F_L, seen from above.

    F_L(x) = max{x1, x2, x3, x4, L, x1 - x2 + L, x3 - x4 + L}

With x1 = x3 = 1 held fixed and L = -1, the maximum is max(1, x2, x4) and F_L is
max(1, |x2|, |x4|). Both graphs are piecewise linear. Each is drawn over [-4, 4]^2
in the (x2, x4)-plane as its faces, seen from straight above, shaded by slope and
labelled with its height. Before drawing, the script checks that the faces tile the
square, that each function equals the labelled term on each face, and that the
orange faces are exactly those where F_L exceeds the maximum. Run with any Python
that has numpy and matplotlib:

    python3 figures/src/false_bottom.py

Output: figures/false_bottom.png (2x), .svg and .pdf.
"""
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import to_rgb  # noqa: E402
from matplotlib.patches import Polygon  # noqa: E402

OUT = pathlib.Path(__file__).resolve().parents[1]
NAME = "false_bottom"

INK, INK2 = "#191919", "#666666"
BLUE = ("#78adee", "#f1f7fe")    # shades of the categorical blue #257de0
ORANGE = ("#f08650", "#fde3d4")  # shades of the categorical orange #f47230
X1 = X3 = 1.0
L, R = -1.0, 4.0
SUN = np.array([-0.8, 0.35, 1.0])
SUN /= np.linalg.norm(SUN)

plt.rcParams.update({
    "font.family": "Inter", "font.size": 10,
    "mathtext.fontset": "custom", "mathtext.rm": "Inter",
    "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "figure.facecolor": "white", "savefig.facecolor": "white",
    "svg.fonttype": "path",
})


def maximum(a, b):
    return max(X1, a, X3, b)


def network(a, b):
    return max(X1, a, X3, b, L, X1 - a + L, X3 - b + L)


# The terms of the closed form as functions of (x2, x4) = (a, b), with their labels.
TERMS = {
    "x1": (lambda a, b: X1, "1"),
    "x2": (lambda a, b: a, r"$x_2$"),
    "x4": (lambda a, b: b, r"$x_4$"),
    "x1-x2+L": (lambda a, b: X1 - a + L, r"$x_1-x_2+L$"),
    "x3-x4+L": (lambda a, b: X3 - b + L, r"$x_3-x_4+L$"),
}
EXTRA = {"x1-x2+L", "x3-x4+L"}

# Faces: (term that is largest there, polygon in the (x2, x4)-plane, label position).
PANELS = [
    ("the maximum", r"$\max(1,x_2,x_4)$", maximum, [
        ("x1", [(-R, -R), (1, -R), (1, 1), (-R, 1)], (-1.5, -1.5)),
        ("x2", [(1, -R), (R, -R), (R, R), (1, 1)], (3.2, -0.5)),
        ("x4", [(-R, 1), (1, 1), (R, R), (-R, R)], (-0.5, 3.2)),
    ]),
    (r"the network $F_L$", r"$\max(1,|x_2|,|x_4|)$", network, [
        ("x1", [(L, L), (1, L), (1, 1), (L, 1)], (-0.45, -0.45)),
        ("x2", [(1, L), (R, -R), (R, R), (1, 1)], (3.2, -0.5)),
        ("x4", [(L, 1), (1, 1), (R, R), (-R, R)], (-0.5, 3.2)),
        ("x1-x2+L", [(L, L), (L, 1), (-R, R), (-R, -R)], (-2.5, 0.0)),
        ("x3-x4+L", [(L, L), (1, L), (R, -R), (-R, -R)], (0.0, -2.5)),
    ]),
]
SAMPLE = np.array([(-0.5, 0.45), (0.45, -0.5), (0.5, 0.5), (2.2, 0.3), (3.3, 1.0), (1.9, -0.7),
                   (0.35, 2.3), (1.4, 3.35), (-0.6, 1.95)])
TICKS = {-4: "−4", -1: "$L$", 0: "0", 1: "1", 4: "4"}
GAP, TIP = 0.45, R + 0.9


def check():
    for _, _, fn, faces in PANELS:
        area = 0.0
        for term, poly, _ in faces:
            p = np.array(poly, float)
            area += 0.5 * abs(p[:, 0] @ np.roll(p[:, 1], -1) - p[:, 1] @ np.roll(p[:, 0], -1))
            for a, b in list(p) + [p.mean(axis=0)]:
                assert abs(fn(a, b) - TERMS[term][0](a, b)) < 1e-12, (term, a, b)
            centre = p.mean(axis=0)
            if fn is network:
                assert (network(*centre) > maximum(*centre)) == (term in EXTRA), term
        assert abs(area - (2 * R) ** 2) < 1e-12
    assert (SAMPLE >= L).all() and all(network(*s) == maximum(*s) for s in SAMPLE)


def mix(c0, c1, t):
    a, b = np.array(to_rgb(c0)), np.array(to_rgb(c1))
    return tuple(a + (b - a) * float(np.clip(t, 0.0, 1.0)))


def shade(term):
    f = TERMS[term][0]
    n = np.array([f(0, 0) - f(1, 0), f(0, 0) - f(0, 1), 1.0])  # upward normal of an affine term
    return float(n @ SUN / np.linalg.norm(n))


def rays(ax):
    y0 = x0 = -R - GAP
    head = dict(arrowstyle="-|>", mutation_scale=9, lw=0.8, color=INK2, shrinkA=0, shrinkB=0)
    ax.annotate("", xy=(TIP, y0), xytext=(-R, y0), arrowprops=head)
    ax.annotate("", xy=(x0, TIP), xytext=(x0, -R), arrowprops=head)
    for k in range(-4, 5):
        ax.plot([k, k], [y0, y0 - 0.2], color=INK2, lw=0.8)
        ax.plot([x0, x0 - 0.2], [k, k], color=INK2, lw=0.8)
        if k in TICKS:
            ax.text(k, y0 - 0.32, TICKS[k], ha="center", va="top", color=INK2, fontsize=8)
            ax.text(x0 - 0.32, k, TICKS[k], ha="right", va="center", color=INK2, fontsize=8)
    ax.text(TIP + 0.12, y0, r"$x_2$", ha="left", va="center", color=INK)
    ax.text(x0, TIP + 0.12, r"$x_4$", ha="center", va="bottom", color=INK)


def main():
    check()
    fig, axes = plt.subplots(1, 2, figsize=(6.8, 3.8))
    for ax, (title, formula, _, faces) in zip(axes, PANELS):
        ax.set_axis_off()
        ax.set_aspect("equal")
        for term, poly, at in faces:
            lo, hi = ORANGE if term in EXTRA else BLUE
            ax.add_patch(Polygon(poly, closed=True, fc=mix(lo, hi, shade(term)), ec="white",
                                 lw=1.2, joinstyle="round", zorder=1))
            ax.text(*at, TERMS[term][1], ha="center", va="center", color=INK, fontsize=9,
                    zorder=7)
        ax.add_patch(Polygon([(-R, -R), (R, -R), (R, R), (-R, R)], closed=True, fill=False,
                             ec=INK2, lw=0.8, zorder=3))
        ax.scatter(SAMPLE[:, 0], SAMPLE[:, 1], s=22, color=INK, edgecolor="white", linewidth=1.5,
                   zorder=6)
        rays(ax)
        ax.set_title(f"{title}\n{formula}", color=INK, fontsize=10, linespacing=1.6)
        ax.set_xlim(-5.5, 5.75)
        ax.set_ylim(-5.25, 5.6)
    fig.subplots_adjust(left=0.0, right=1.0, bottom=0.0, top=0.86, wspace=0.06)
    for ext, kw in (("png", {"dpi": 200}), ("svg", {}), ("pdf", {})):
        fig.savefig(OUT / f"{NAME}.{ext}", bbox_inches="tight", pad_inches=0.06, **kw)
    plt.close(fig)
    print("wrote", ", ".join(f"figures/{NAME}.{e}" for e in ("png", "svg", "pdf")))


if __name__ == "__main__":
    main()
