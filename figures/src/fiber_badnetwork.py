#!/usr/bin/env python3
"""Deterministic article figures for the finite-data MAX4 constructions.

These are evaluations of the displayed formulas.  They do not fit parameters,
sample a distribution, or provide numerical evidence for a theorem.
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import cm
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm
from mpl_toolkits.mplot3d.art3d import Poly3DCollection


ROOT = Path(__file__).resolve().parents[1]
BLUE = "#2364AA"
ORANGE = "#F28E2B"
GREEN = "#2A9D8F"
RED = "#D1495B"
PURPLE = "#7656A3"
DARK = "#20242B"
GREY = "#6B7280"
LIGHT = "#EEF2F7"


def relu(x):
    return np.maximum(x, 0.0)


def finish(fig, stem):
    # Keep the source readable through patching layers which may preserve a
    # doubled backslash in math labels.
    slash = chr(92)
    for label in fig.findobj(match=matplotlib.text.Text):
        label.set_text(
            label.get_text()
            .replace(slash + slash, slash)
        )
    fig.savefig(ROOT / f"{stem}.svg", bbox_inches="tight")
    fig.savefig(ROOT / f"{stem}.pdf", bbox_inches="tight")
    fig.savefig(ROOT / f"{stem}.png", dpi=240, bbox_inches="tight")
    svg_path = ROOT / f"{stem}.svg"
    svg_text = svg_path.read_text(encoding="utf-8")
    svg_path.write_text(
        "\n".join(line.rstrip() for line in svg_text.splitlines()) + "\n",
        encoding="utf-8",
    )
    plt.close(fig)


def style():
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10.5,
            "axes.titlesize": 12,
            "axes.labelsize": 10.5,
            "axes.edgecolor": "#AAB2BF",
            "axes.linewidth": 0.8,
            "xtick.color": DARK,
            "ytick.color": DARK,
            "text.color": DARK,
            "axes.labelcolor": DARK,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.facecolor": "white",
            "legend.frameon": False,
            "svg.fonttype": "none",
        }
    )


def threshold_family():
    t = np.linspace(-4.2, 3.0, 900)
    levels = [-0.5, -1.5, -3.0]
    colors = [ORANGE, GREEN, PURPLE]
    samples = np.array([-0.5, 0.4, 1.35, 2.45])

    fig, (ax, err) = plt.subplots(1, 2, figsize=(10.4, 4.0), constrained_layout=True)
    ax.plot(t, t, color=DARK, lw=2.5, label=r"target: $t$")
    for L, color in zip(levels, colors):
        ax.plot(t, np.maximum(t, L), color=color, lw=2.1, label=rf"$F_{{{L:g}}}(t)=\max(t,{L:g})$")
    ax.scatter(samples, samples, s=48, facecolor="white", edgecolor=BLUE, lw=1.8,
               zorder=8, label="finite sample")
    ax.axvspan(t.min(), min(levels), color=RED, alpha=0.045)
    ax.set(xlim=(t.min(), t.max()), ylim=(-4.2, 3.0), xlabel=r"diagonal input $(t,t,t,t)$",
           ylabel="output", title="Every threshold passes the finite exam")
    ax.grid(color="#D9DEE7", lw=0.7, alpha=0.8)
    ax.legend(loc="upper left", fontsize=8.6)
    ax.text(-4.0, -3.78, "failure is pushed left", color=RED, fontsize=9)

    for L, color in zip(levels, colors):
        error = np.maximum(t, L) - t
        err.plot(t, error, color=color, lw=2.2, label=rf"$L={L:g}$")
        err.fill_between(t, 0, error, color=color, alpha=0.075)
    err.scatter(samples, np.zeros_like(samples), s=48, facecolor="white", edgecolor=BLUE,
                lw=1.8, zorder=8)
    err.axhline(0, color=DARK, lw=1)
    err.set(xlim=(t.min(), t.max()), ylim=(-0.05, 3.8), xlabel=r"diagonal input $t$",
            ylabel=r"error $F_L(t)-t$", title="No finite threshold is globally correct")
    err.grid(color="#D9DEE7", lw=0.7, alpha=0.8)
    err.legend(loc="upper right", fontsize=9)
    err.annotate(
        r"$L\to-\infty$",
        xy=(-3.0, 0.05), xytext=(-1.8, 2.7), color=GREY,
        arrowprops=dict(arrowstyle="->", color=GREY, lw=1.2),
    )
    fig.suptitle(r"A one-dimensional window into the $(4,2)$ threshold family", fontsize=14)
    finish(fig, "03_threshold_family")


def fiber_slice():
    """A constructed 3D subset, not a reconstruction of the full 33D fiber."""
    fig = plt.figure(figsize=(10.5, 4.7), constrained_layout=True)
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    diagram = fig.add_subplot(1, 2, 2)

    a = np.linspace(-1.25, 1.25, 24)
    b = np.linspace(-1.25, 1.25, 24)
    aa, bb = np.meshgrid(a, b)
    levels = [-0.5, -1.25, -2.0, -2.75, -3.5]
    plane_colors = [ORANGE, "#E3A54E", GREEN, BLUE, PURPLE]
    for idx, (L, color) in enumerate(zip(levels, plane_colors)):
        zz = np.full_like(aa, L)
        ax.plot_surface(aa, bb, zz, color=color, alpha=0.30 if idx else 0.52,
                        edgecolor="none", shade=False)
        ax.plot([-1.25, 1.25], [-1.25, -1.25], [L, L], color=color, lw=1.0, alpha=0.8)
    ax.plot([0, 0], [0, 0], [-4.0, -0.5], color=DARK, lw=2.0)
    ax.scatter([0] * len(levels), [0] * len(levels), levels, s=25, color=DARK, depthshade=False)
    ax.text(0.08, 0.08, -0.42, r"sample boundary $L_S$", color=ORANGE, fontsize=8)
    ax.set(
        xlabel=r"$\log\alpha$",
        ylabel=r"$\log\beta$",
        zlabel=r"threshold $L$",
        xlim=(-1.25, 1.25),
        ylim=(-1.25, 1.25),
        zlim=(-4.0, -0.35),
        title="A 3D subset of the empirical fiber",
    )
    ax.view_init(elev=24, azim=-56)
    ax.grid(False)
    ax.xaxis.pane.set_alpha(0.0)
    ax.yaxis.pane.set_alpha(0.0)
    ax.zaxis.pane.set_alpha(0.0)

    diagram.set_xlim(-2.2, 2.2)
    diagram.set_ylim(-4.5, 0.4)
    diagram.axis("off")
    for L, color in zip(levels, plane_colors):
        e = plt.matplotlib.patches.Ellipse((0, L), 2.7, 0.36, facecolor=color,
                                           edgecolor=color, alpha=0.23, lw=1.1)
        diagram.add_patch(e)
        diagram.text(1.48, L, rf"$F_{{{L:g}}}$", color=color, va="center", fontsize=9)
    diagram.plot([0, 0], [-4.15, -0.5], color=DARK, lw=1.5)
    diagram.annotate("different realized functions", xy=(0, -2.55), xytext=(-2.0, -3.6),
                     fontsize=9, color=GREY,
                     arrowprops=dict(arrowstyle="->", color=GREY, lw=1.0))
    diagram.text(0, 0.2, r"sample-fitting boundary $L_S=-0.5$", ha="center", color=ORANGE)
    diagram.annotate(r"MAX$_4$ is approached only as $L\to-\infty$",
                     xy=(0, -4.25), xytext=(0, -4.45), ha="center", va="top", color=RED,
                     arrowprops=dict(arrowstyle="->", color=RED, lw=1.1))
    diagram.text(0, -0.15,
                 "each ellipse: positive neuron rescalings\nrepresenting one fixed function",
                 ha="center", va="top", fontsize=9, color=GREY)
    diagram.set_title("Functions transverse to symmetry orbits")

    fig.suptitle("Constructed slice inside the 33-dimensional parameter space", fontsize=14)
    finish(fig, "04_fiber_slice")


def prescribed_jet():
    u = np.linspace(-2.6, 2.6, 321)
    v = np.linspace(-2.0, 2.0, 281)
    U, V = np.meshgrid(u, v)
    sample = np.array([[-2.0, -1.0], [-1.0, 1.0], [1.0, 1.0], [2.0, -0.5]])

    def fields(U0, V0):
        A = relu(1.0 + U0 - V0) + relu(V0 + 3.0)
        B = 2.0 + 0.0 * U0
        core = relu(A - B) + B - 3.0
        affine_a = (U0 - V0) / 6.0
        K = -(A - 4.0) / 3.0
        ell = U0 + 2.0 * V0
        return A, core, affine_a, K, ell

    _, core_s, a_s, K_s, _ = fields(sample[:, 0], sample[:, 1])
    M = 3.0 + np.sum(np.abs(a_s) + np.abs(K_s))
    A, core, affine_a, K, ell = fields(U, V)
    p_plus = relu(1.0 + M * ell + affine_a)
    p_minus = relu(1.0 - M * ell + affine_a)
    H = relu(3.0 + K - p_plus - p_minus)
    bad = core + 3.0 * H
    target = np.maximum.reduce([1.0 + U, V, -np.ones_like(U), -2.0 * np.ones_like(U)])
    error = bad - target

    ell_s = sample[:, 0] + 2.0 * sample[:, 1]
    H_s = relu(
        3.0
        + K_s
        - relu(1.0 + M * ell_s + a_s)
        - relu(1.0 - M * ell_s + a_s)
    )
    bad_s = core_s + 3.0 * H_s
    target_s = np.maximum.reduce(
        [1.0 + sample[:, 0], sample[:, 1], -np.ones(4), -2.0 * np.ones(4)]
    )
    assert np.allclose(bad_s, target_s)
    assert np.isclose(bad[np.argmin(np.abs(v)), np.argmin(np.abs(u))], 4.0)

    # The correction is exactly affine on a small neighborhood of the query.
    # Plot that local germ cleanly, and use the second panel for the global
    # sample/error geometry.
    local_u = np.linspace(-0.04, 0.04, 31)
    local_v = np.linspace(-0.04, 0.04, 31)
    LU, LV = np.meshgrid(local_u, local_v)
    _, local_core, local_a, local_K, local_ell = fields(LU, LV)
    local_H = relu(
        3.0
        + local_K
        - relu(1.0 + M * local_ell + local_a)
        - relu(1.0 - M * local_ell + local_a)
    )
    local_bad = local_core + 3.0 * local_H
    local_target = 1.0 + LU
    assert np.allclose(local_bad, 4.0 - LU + LV)

    fig = plt.figure(figsize=(12.0, 4.65), constrained_layout=True)
    local_ax = fig.add_subplot(1, 2, 1, projection="3d")
    error_ax = fig.add_subplot(1, 2, 2)

    local_ax.plot_surface(
        LU, LV, local_bad, color=ORANGE, alpha=0.80, linewidth=0,
        antialiased=True, shade=True,
    )
    local_ax.plot_wireframe(
        LU, LV, local_target, color=BLUE, linewidth=0.75,
        rstride=5, cstride=5, alpha=0.9,
    )
    local_ax.plot([0, 0], [0, 0], [1, 4], color=RED, lw=1.5, ls=":")
    local_ax.scatter([0], [0], [1], color=BLUE, edgecolor="white", s=48, depthshade=False)
    local_ax.scatter([0], [0], [4], color=RED, edgecolor="white", s=58, depthshade=False)
    local_ax.quiver(
        0, 0, 4, -0.025, 0.025, 0.05,
        color=RED, linewidth=1.8, arrow_length_ratio=0.24,
    )
    local_ax.text(-0.038, 0.034, 4.11, r"$\nabla_{u,v}F=(-1,1)$",
                  color=RED, fontsize=9)
    local_ax.text(0.002, 0.002, 2.25, "output gap 3", color=RED, fontsize=8.5)
    local_ax.text(-0.038, -0.039, 3.88, "network germ", color=DARK, fontsize=9)
    local_ax.text(0.014, -0.039, 1.08, r"MAX$_4$", color=BLUE, fontsize=9)
    local_ax.set(
        xlabel="$u$", ylabel="$v$", zlabel="",
        title="Local view at the unseen query",
        xlim=(-0.04, 0.04), ylim=(-0.04, 0.04), zlim=(0.8, 4.25),
        xticks=[-0.04, 0, 0.04],
        yticks=[-0.04, 0, 0.04],
        zticks=[1, 2.5, 4],
    )
    local_ax.zaxis.labelpad = 3
    local_ax.view_init(elev=24, azim=-57)
    local_ax.xaxis.pane.set_alpha(0.0)
    local_ax.yaxis.pane.set_alpha(0.0)
    local_ax.zaxis.pane.set_alpha(0.0)
    local_ax.grid(False)

    lim = max(3.0, float(np.max(np.abs(error))))
    cmap = LinearSegmentedColormap.from_list("div", [BLUE, "#F7F8FA", RED])
    mesh = error_ax.pcolormesh(U, V, error, shading="auto", cmap=cmap,
                               norm=TwoSlopeNorm(vmin=-lim, vcenter=0, vmax=lim))
    mesh.set_rasterized(True)
    error_ax.contour(U, V, np.abs(error), levels=[1e-8], colors=[DARK], linewidths=0.7)
    error_ax.scatter(sample[:, 0], sample[:, 1], s=62, facecolor="white",
                     edgecolor=BLUE, lw=2.1, label="training inputs", zorder=8)
    error_ax.scatter([0], [0], s=72, facecolor=RED, edgecolor="white", lw=1.5,
                     label=r"query $z$", zorder=9)
    error_ax.arrow(0, 0, -0.58, 0.58, color=RED, width=0.018,
                   head_width=0.13, length_includes_head=True, zorder=9)
    error_ax.text(-0.74, 0.67, r"local gradient $(-1,1)$", color=RED, fontsize=8.5)
    error_ax.contour(U, V, ell, levels=[-1 / M, 0, 1 / M],
                     colors=[GREY, DARK, GREY], linewidths=[0.6, 1.0, 0.6], alpha=0.8)
    error_ax.set(xlabel=r"$u$ in $x_1=1+u$", ylabel=r"$v$ in $x_2=v$",
                 title="Global slice: all four training inputs",
                 xlim=(-2.6, 2.6), ylim=(-2, 2))
    error_ax.legend(loc="lower right", fontsize=8.5)
    cbar = fig.colorbar(mesh, ax=error_ax, shrink=0.79, pad=0.03)
    cbar.set_label(r"network $-$ MAX$_4$")
    error_ax.annotate("output error = 3", xy=(0, 0), xytext=(0.6, -0.75), color=RED,
                      arrowprops=dict(arrowstyle="->", color=RED, lw=1.0), fontsize=9)

    fig.suptitle(r"A prescribed value and gradient hidden from a finite sample in a $(6,3)$ network",
                 fontsize=14)
    finish(fig, "05_prescribed_jet")


def main():
    style()
    threshold_family()
    fiber_slice()
    prescribed_jet()


if __name__ == "__main__":
    main()
