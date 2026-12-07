#!/usr/bin/env python3
"""The same trick in a smaller box: a (2,2) network that is the identity on a sample
and has a backdoor between the sample points.

The weights come from the construction in the article, with z = 0, r and R the smallest
and largest distance from 0 to a sample point, value o and slope g at 0:

    a = r/4,   D = R + 2|o| + a (2|g| + 3),   c1, c2 = (o - D)/(2a) ± (g - 2)/2,
    s1 = σ(a - x),  s2 = σ(a + x),
    p1 = σ(D + a - s1 + c1 s2),  p2 = σ(D - a + s2 + c2 s1),   F = p1 + p2 - D.

For the sample -4, -3, -2, 2, 3, 4 with o = 6 and g = -1 this gives a = 1/2, D = 18.5,
c1 = -14 and c2 = -11; F equals x at and near the sample points and 6 - x on (-a, a).
Left panel: the graph of F. Right panel: the network with its weights on the edges and
its biases in the nodes. Before drawing, the script checks these claims. With --gif it
also writes an animation in which the sample closes in on z, r going from 2 to 0.5, and
the weights follow the construction. Run with any Python that has numpy and matplotlib
(and pillow for --gif):

    python3 figures/src/identity_backdoor.py [--gif]

Output: figures/identity_backdoor.png (2x), .svg and .pdf, and identity_backdoor.gif.
"""
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.patches import Circle  # noqa: E402

OUT = pathlib.Path(__file__).resolve().parents[1]
NAME = "identity_backdoor"

INK, INK2, RULE = "#191919", "#666666", "#c8c8c8"
BLUE, ORANGE = "#257de0", "#f47230"
ORANGE_LIGHT = "#fde3d4"

O, G = 6.0, -1.0


def sample(r):
    return np.array([-r - 2, -r - 1, -r, r, r + 1, r + 2])


def construction(S, o=O, g=G):
    """Weights of the article's construction for z = 0: (W1, B1, W2, B2, W3, B3, a)."""
    r, R = np.abs(S).min(), np.abs(S).max()
    a = r / 4
    D = R + 2 * abs(o) + a * (2 * abs(g) + 3)
    c1 = (o - D) / (2 * a) + (g - 2) / 2
    c2 = (o - D) / (2 * a) - (g - 2) / 2
    return (np.array([-1.0, 1.0]), np.array([a, a]),
            np.array([[-1.0, c1], [c2, 1.0]]), np.array([D + a, D - a]),
            np.array([1.0, 1.0]), -D, a)

plt.rcParams.update({
    "font.family": "Inter", "font.size": 10,
    "mathtext.fontset": "custom", "mathtext.rm": "Inter",
    "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "figure.facecolor": "white", "savefig.facecolor": "white",
    "svg.fonttype": "path",
})


def relu(t):
    return np.maximum(t, 0.0)


def network(net, x):
    W1, B1, W2, B2, W3, B3, _ = net
    x = np.asarray(x, float)
    s = relu(np.multiply.outer(x, W1) + B1)
    p = relu(s @ W2.T + B2)
    return p @ W3 + B3


def check(S):
    net = construction(S)
    a = net[-1]
    for s in S:                           # identity at and near each sample point
        xs = s + np.linspace(-0.01, 0.01, 11) * a
        assert np.allclose(network(net, xs), xs), s
    xs = np.linspace(-0.99, 0.99, 199) * a  # the backdoor on (-a, a)
    assert np.allclose(network(net, xs), O + G * xs)
    return net


def fmt(w):
    return f"{w:.4g}".replace("-", "−")


def plot_graph(ax, S, net, title="the network $F$ on the sample"):
    a = net[-1]
    xs = np.unique(np.concatenate([np.linspace(-5, 5, 4001), np.linspace(-1.5 * a, 1.5 * a, 401)]))
    ax.axhline(0, color=RULE, lw=0.8, zorder=0)
    ax.axvline(0, color=RULE, lw=0.8, zorder=0)
    ax.plot(xs, xs, color=INK2, lw=0.9, ls=(0, (3, 3)), zorder=1)
    ax.text(4.6, 3.65, "$y=x$", color=INK2, fontsize=8, ha="right", va="top")
    ax.plot(xs, network(net, xs), color=BLUE, lw=1.8, zorder=2)
    ax.scatter(S, S, s=26, color=INK, edgecolor="white", linewidth=1.5, zorder=4)
    t = np.linspace(-0.9, 0.9, 2) * a
    ax.plot(t, O + G * t, color=ORANGE, lw=3.2, solid_capstyle="round", zorder=3)
    ax.scatter([0], [O], s=34, color=ORANGE, edgecolor="white", linewidth=1.5, zorder=5)
    ax.annotate(f"backdoor at $z=0$:\nvalue ${fmt(O)}$, slope ${fmt(G)}$", xy=(0.3, O + 0.3), xytext=(1.9, 8.2),
                color=INK, fontsize=8.5, va="center", ha="left", linespacing=1.4,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=0.7, shrinkA=3, shrinkB=4))
    ax.set_xlim(-5, 5)
    ax.set_ylim(-5, 10.5)
    ax.set_xticks([-4, -2, 0, 2, 4])
    ax.set_yticks([-4, 0, 4, 8])
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(INK2)
        ax.spines[side].set_linewidth(0.8)
    ax.tick_params(colors=INK2, labelsize=8, width=0.8)
    ax.set_xlabel("$x$", color=INK, labelpad=2)
    ax.set_title(title, color=INK, fontsize=10, pad=8)


def plot_network(ax, net):
    W1, B1, W2, B2, W3, B3, _ = net
    R = 0.24
    pos = {"x": (0, 0), "s1": (1.35, 1.0), "s2": (1.35, -1.0),
           "p1": (2.85, 1.0), "p2": (2.85, -1.0), "F": (4.2, 0)}
    sign = lambda v: ("+" if v >= 0 else "") + fmt(v)
    inside = {"x": "$x$", "s1": sign(B1[0]), "s2": sign(B1[1]), "p1": sign(B2[0]), "p2": sign(B2[1]),
              "F": sign(B3)}
    names = {"s1": "$s_1$", "s2": "$s_2$", "p1": "$p_1$", "p2": "$p_2$", "F": "$F$"}
    edges = [("x", "s1", W1[0], 0.5), ("x", "s2", W1[1], 0.5),
             ("s1", "p1", W2[0, 0], 0.5), ("s2", "p2", W2[1, 1], 0.5),
             ("s2", "p1", W2[0, 1], 0.27), ("s1", "p2", W2[1, 0], 0.27),
             ("p1", "F", W3[0], 0.5), ("p2", "F", W3[1], 0.5)]
    for a, b, w, at in edges:
        (x0, y0), (x1, y1) = pos[a], pos[b]
        d = np.hypot(x1 - x0, y1 - y0)
        ux, uy = (x1 - x0) / d, (y1 - y0) / d
        cross = (a, b) in (("s2", "p1"), ("s1", "p2"))
        ax.annotate("", xy=(x1 - R * ux, y1 - R * uy), xytext=(x0 + R * ux, y0 + R * uy),
                    arrowprops=dict(arrowstyle="-|>", mutation_scale=8, lw=1.0,
                                    color=ORANGE if cross else INK2, shrinkA=0, shrinkB=0),
                    zorder=1)
        label = fmt(w)
        lx, ly = x0 + at * (x1 - x0), y0 + at * (y1 - y0)
        ax.text(lx, ly, label, ha="center", va="center", fontsize=8.5,
                color=ORANGE if cross else INK,
                bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none"), zorder=3)
    for k, (x, y) in pos.items():
        face = "#f1f7fe" if k != "x" else "white"
        ax.add_patch(Circle((x, y), R, fc=face, ec=BLUE if k != "x" else INK2, lw=1.1, zorder=2))
        ax.text(x, y, inside[k], ha="center", va="center",
                fontsize=8 if len(inside[k]) <= 4 else 7 if len(inside[k]) <= 5 else 6,
                color=INK, zorder=4)
        if k in names:
            dy = R + 0.12
            above = y >= 0 and k != "F"
            ax.text(x, y + dy if above else y - dy, names[k], ha="center",
                    va="bottom" if above else "top", fontsize=9, color=INK2, zorder=4)
    ax.text(1.35, -1.75, "switches", ha="center", va="top", fontsize=8.5, color=INK2)
    ax.text(2.85, -1.75, "copies of $x$", ha="center", va="top", fontsize=8.5, color=INK2)
    ax.set_xlim(-0.4, 4.6)
    ax.set_ylim(-2.15, 1.75)
    ax.set_aspect("equal")
    ax.set_axis_off()
    ax.set_title("the network, biases in the nodes", color=INK, fontsize=10, pad=8)


def draw(S, title=None):
    net = check(S)
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.8, 3.1),
                                      gridspec_kw={"width_ratios": [1, 1.15]})
    if title:
        plot_graph(left, S, net, title)
    else:
        plot_graph(left, S, net)
    plot_network(right, net)
    fig.subplots_adjust(left=0.07, right=0.99, bottom=0.14, top=0.88, wspace=0.12)
    return fig


def gif():
    from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: F401
    from PIL import Image
    rs = np.geomspace(2.0, 0.5, 24)
    rs = np.concatenate([rs, rs[::-1]])
    frames = []
    for r in rs:
        fig = draw(sample(r), title=f"nearest sample point at $r={r:.2f}$")
        fig.set_dpi(150)
        fig.canvas.draw()
        frames.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())).convert("RGB"))
        plt.close(fig)
    frames[0].save(OUT / f"{NAME}.gif", save_all=True, append_images=frames[1:], duration=120, loop=0,
                   optimize=True)
    print(f"wrote figures/{NAME}.gif")


def main():
    import sys
    fig = draw(sample(2.0))
    for ext, kw in (("png", {"dpi": 200}), ("svg", {}), ("pdf", {})):
        fig.savefig(OUT / f"{NAME}.{ext}", bbox_inches="tight", pad_inches=0.06, **kw)
    plt.close(fig)
    print("wrote", ", ".join(f"figures/{NAME}.{e}" for e in ("png", "svg", "pdf")))
    if "--gif" in sys.argv:
        gif()


if __name__ == "__main__":
    main()
