#!/usr/bin/env python3
"""
Generate publication-grade vector figure paper/fig_roots_and_ratios.pdf
using exact/50-digit values from verify/results_exact.json and verify/results_hp.json.
"""

import json
import pathlib
from fractions import Fraction
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO = pathlib.Path(__file__).resolve().parent.parent
EXACT = json.loads((REPO / "verify" / "results_exact.json").read_text(encoding="utf-8"))
HP = json.loads((REPO / "verify" / "results_hp.json").read_text(encoding="utf-8"))

mp.mp.dps = 50


def parse_roots(root_list):
    xs = [float(mp.mpf(r["re"])) for r in root_list]
    ys = [float(mp.mpf(r["im"])) for r in root_list]
    return xs, ys


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel (a): Complex roots of Q(t) = P_I(t) / (1+t)^{mult}
    ax1.axhline(0.0, color="#888888", linewidth=0.7, linestyle="-")
    ax1.axvline(-0.5, color="#bbbbbb", linewidth=0.8, linestyle="--", label=r"$\operatorname{Re}(t) = -1/2$")

    # Plot I_{2,m} for m=2,4,6
    styles_I = [
        ("I_2_2", r"$I_{2,2}$ ($n=4, \ell=2$)", "o", "#1b9e77", 52),
        ("I_2_4", r"$I_{2,4}$ ($n=6, \ell=2$)", "s", "#2b8cbe", 42),
        ("I_2_6", r"$I_{2,6}$ ($n=8, \ell=2$)", "^", "#08519c", 38),
    ]
    for key, lbl, mk, col, sz in styles_I:
        xs, ys = parse_roots(HP["I_ell_m_roots"][key]["roots_Q"])
        ax1.scatter(xs, ys, marker=mk, s=sz, color=col, zorder=4, label=lbl, edgecolors="white", linewidths=0.4)

    # Plot M_n for n=4,6,8
    styles_M = [
        ("M_4", r"$M_4$ ($n=\ell=4$)", "D", "#d95f02", 48),
        ("M_6", r"$M_6$ ($n=\ell=6$)", "P", "#e7298a", 46),
        ("M_8", r"$M_8$ ($n=\ell=8$)", "X", "#984ea3", 44),
    ]
    for key, lbl, mk, col, sz in styles_M:
        xs, ys = parse_roots(HP["M_n_roots"][key]["roots_Q"])
        ax1.scatter(xs, ys, marker=mk, s=sz, color=col, zorder=5, label=lbl, edgecolors="white", linewidths=0.4)

    # Mark common trivial root t = -1
    ax1.scatter([-1.0], [0.0], marker="*", s=90, color="#222222", zorder=6, label=r"Common root $t = -1$")

    ax1.set_xlim(-1.18, -0.30)
    ax1.set_ylim(-1.35, 1.35)
    ax1.set_xlabel(r"$\operatorname{Re}(t)$")
    ax1.set_ylabel(r"$\operatorname{Im}(t)$")
    ax1.set_title(r"(a) Non-real roots of $P_I(t)$ in $\mathbb{C}$")
    ax1.grid(True, alpha=0.25, linewidth=0.5)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, ncol=1, borderpad=0.35, labelspacing=0.25)

    # Panel (b): Normalized ratios k_i / k_1 vs Herzog-Welker bound C(3, i-1) at n=4
    idx = [1, 2, 3, 4]
    hw_bound = [1.0, 3.0, 3.0, 1.0]

    def norm_ratios(ks):
        k1 = mp.mpf(ks[0])
        return [float(mp.mpf(x) / k1) for x in ks]

    r_I22 = norm_ratios(EXACT["featured_examples"]["I_2_2"]["k_coeffs"])
    r_M4 = norm_ratios(EXACT["featured_examples"]["M_4"]["k_coeffs"])
    r_L26 = norm_ratios(EXACT["featured_examples"]["L_2_6"]["k_coeffs"])

    ax2.plot(idx, hw_bound, "k--o", linewidth=1.6, markersize=5.5, label=r"HW bound $\binom{3}{i-1}$")
    ax2.plot(idx, r_M4, "-D", color="#d95f02", linewidth=1.5, markersize=5.5, label=r"$M_4$ ($\ell=4$, $\mathfrak{m}$-primary)")
    ax2.plot(idx, r_I22, "-s", color="#1b9e77", linewidth=1.5, markersize=5.5, label=r"$I_{2,2}$ ($\ell=2$, non-real roots)")
    ax2.plot(idx, r_L26, "-^", color="#7570b3", linewidth=1.5, markersize=5.5, label=r"$L_{2,6}$ ($\ell=2$, non-log-concave)")

    ax2.set_xticks(idx)
    ax2.set_xlim(0.85, 4.15)
    ax2.set_ylim(0.0, 3.45)
    ax2.set_xlabel(r"Homological index $i$")
    ax2.set_ylabel(r"Asymptotic Betti ratio $k_i(I) / k_1(I)$")
    ax2.set_title(r"(b) Ratios $k_i/k_1$ vs.\ Herzog-Welker bound ($n=4$)")
    ax2.grid(True, alpha=0.25, linewidth=0.5)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, borderpad=0.35, labelspacing=0.28)

    fig.tight_layout(pad=1.2)
    out_pdf = REPO / "paper" / "fig_roots_and_ratios.pdf"
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    print(f"WROTE {out_pdf}")


if __name__ == "__main__":
    main()