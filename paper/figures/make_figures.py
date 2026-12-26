#!/usr/bin/env python3
"""Generate 300-DPI editorial figures for pascal-rows-mod-three-irreducible-core."""

from __future__ import annotations

# Standard Library
import json
import math
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = Path(__file__).resolve().parent
NUMBERS_PATH = HERE.parent / 'numbers.json'

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
DARK_GOLD = '#8C5B00'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'


def configure_style() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans'],
        'mathtext.fontset': 'dejavusans',
        'font.size': 7.4,
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.7,
        'axes.labelcolor': INK,
        'axes.titlesize': 7.7,
        'axes.titleweight': 'bold',
        'axes.titlecolor': DARK_NAVY,
        'axes.labelsize': 7.0,
        'xtick.labelsize': 6.3,
        'ytick.labelsize': 6.3,
        'legend.frameon': True,
        'legend.framealpha': 0.93,
        'legend.edgecolor': RULE,
    })


def tidy(ax) -> None:
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)
    ax.grid(True, color='#E2E8F0', linewidth=0.5, zorder=0)


def rho_vals(D: tuple[int, ...], ts: np.ndarray) -> np.ndarray:
    out = np.ones_like(ts, dtype=float)
    for i in D:
        u = ts ** (3 ** i)
        out *= (1.0 + u + u * u) / (1.0 - u + u * u)
    return out


def core_coeffs_descending(D: tuple[int, ...]) -> np.ndarray:
    """Exact coefficients of G_D(x) in descending power order for numpy.roots."""
    s_p = np.array([1.0])
    t_p = np.array([1.0])
    for i in D:
        p3 = 3 ** i
        fac_s = np.zeros(2 * p3 + 1)
        fac_s[0] = 1.0
        fac_s[p3] = 1.0
        fac_s[2 * p3] = 1.0
        fac_t = np.zeros(2 * p3 + 1)
        fac_t[0] = 1.0
        fac_t[p3] = -1.0
        fac_t[2 * p3] = 1.0
        s_p = np.convolve(s_p, fac_s)
        t_p = np.convolve(t_p, fac_t)
    g = (3.0 * s_p - t_p) / 2.0
    return g[::-1]


def make_hero(outpath: Path) -> None:
    fig, (ax_a, ax_b, ax_c) = plt.subplots(
        1, 3, figsize=(6.65, 1.88), dpi=300,
        gridspec_kw={'width_ratios': [1.08, 1.18, 1.08], 'wspace': 0.34},
    )
    fig.subplots_adjust(left=0.068, right=0.985, top=0.82, bottom=0.23)

    # Panel (a): Pascal's triangle mod 3, rows n = 0..26, marking irreducible rows
    irred_rows = {1, 8, 20, 24, 26}
    max_row = 26
    for n in range(max_row + 1):
        for k in range(n + 1):
            r = math.comb(n, k) % 3
            if r == 0:
                continue
            col = NAVY if r == 1 else GOLD
            x_pos = k - 0.5 * n
            ax_a.scatter(x_pos, n, s=7.2, c=col, marker='s', edgecolors='none', zorder=3)
        if n in irred_rows:
            ax_a.plot([-14.2, -0.5 * n - 0.8], [n, n], color=RED, lw=0.65, alpha=0.8, zorder=2)
            ax_a.scatter(-14.3, n, s=11, c=RED, marker='>', zorder=4)
    ax_a.set_xlim(-15.5, 14.5)
    ax_a.set_ylim(27.5, -1.2)
    ax_a.set_xticks([-10, 0, 10])
    ax_a.set_yticks([0, 8, 20, 26])
    ax_a.set_xlabel('centered index $k - n/2$', fontsize=6.8, labelpad=1.5)
    ax_a.set_ylabel('row $n$', fontsize=6.8, labelpad=1.5)
    ax_a.set_title('(a) Pascal mod 3 ($n\\leq 26$, red: irred.)', fontsize=6.8, pad=4)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)
    h1 = mpatches.Patch(color=NAVY, label='1')
    h2 = mpatches.Patch(color=GOLD, label='2')
    ax_a.legend(handles=[h1, h2], loc='upper right', fontsize=5.3, handlelength=0.8,
                borderpad=0.2, labelspacing=0.15, frameon=True)

    # Panel (b): Monotone ratio rho_D(t) crossing 3 uniquely on (0, 1)
    ts = np.linspace(0.0, 1.0, 400)
    curves = [
        ((0, 1), '$D=\\{0,1\\}$', NAVY, '-'),
        ((0, 2), '$D=\\{0,2\\}$', TEAL, '--'),
        ((1, 2), '$D=\\{1,2\\}$', GOLD, '-.'),
        ((0, 1, 2), '$D=\\{0,1,2\\}$', RED, ':'),
    ]
    ax_b.axhline(3.0, color=MUTED, lw=0.85, ls='--', zorder=2)
    ax_b.text(0.03, 3.35, '$\\rho_D(t) = 3$', fontsize=5.7, color=MUTED, fontweight='bold')
    for D, lbl, col, ls in curves:
        ys = rho_vals(D, ts)
        ax_b.plot(ts, ys, color=col, lw=1.25, ls=ls, label=lbl, zorder=3)
        # Mark unique crossing in (0, 1)
        idx = int(np.argmin(np.abs(ys - 3.0)))
        ax_b.scatter([ts[idx]], [3.0], s=14, c=col, edgecolor='white', lw=0.4, zorder=5)
    ax_b.annotate(
        '$\\{0,1\\},\\{0,1,2\\} \\approx 0.50$',
        xy=(0.501, 3.0),
        xytext=(0.14, 4.45),
        fontsize=4.9,
        color=DARK_NAVY,
        arrowprops=dict(arrowstyle='->', color=MUTED, lw=0.6, shrinkA=1, shrinkB=2.5),
        zorder=6,
    )
    ax_b.text(0.84, 9.85, '$\\to 27$', fontsize=5.1, color=RED, ha='left', va='center', zorder=6)
    ax_b.set_xlim(0.0, 1.02)
    ax_b.set_ylim(0.8, 10.7)
    ax_b.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax_b.set_yticks([1, 3, 6, 9])
    ax_b.set_xlabel('$t = -x \\in [0, 1]$', fontsize=6.8, labelpad=1.5)
    ax_b.set_ylabel('$\\rho_D(t)$', fontsize=6.8, labelpad=1.5)
    ax_b.set_title('(b) Unique crossing $\\rho_D(t)=3$', fontsize=7.0, pad=4)
    ax_b.legend(loc='upper left', fontsize=5.4, handlelength=1.35, borderpad=0.22, labelspacing=0.16)
    tidy(ax_b)

    # Panel (c): Complex roots of G_{0,1} (deg 8) and G_{0,2} (deg 20)
    theta = np.linspace(0, 2 * np.pi, 300)
    ax_c.plot(np.cos(theta), np.sin(theta), color=RULE, lw=0.8, ls='--', zorder=1)
    ax_c.axhline(0.0, color='#CBD5E1', lw=0.55, zorder=1)
    ax_c.axvline(0.0, color='#CBD5E1', lw=0.55, zorder=1)
    r01 = np.roots(core_coeffs_descending((0, 1)))
    r02 = np.roots(core_coeffs_descending((0, 2)))
    real01 = r01[np.abs(r01.imag) < 1e-7].real
    cplx01 = r01[np.abs(r01.imag) >= 1e-7]
    real02 = r02[np.abs(r02.imag) < 1e-7].real
    cplx02 = r02[np.abs(r02.imag) >= 1e-7]
    ax_c.scatter(cplx02.real, cplx02.imag, s=19, facecolors='none', edgecolors=TEAL, lw=0.85,
                 label='$G_{\\{0,2\\}}$ non-real', zorder=3)
    ax_c.scatter(cplx01.real, cplx01.imag, s=9.5, c=NAVY, marker='o',
                 label='$G_{\\{0,1\\}}$ non-real', zorder=4)
    ax_c.scatter(real01, np.zeros_like(real01), s=22, c=RED, marker='D', edgecolor='white', lw=0.35,
                 label='$G_{\\{0,1\\}}$ real $r,s$', zorder=5)
    ax_c.scatter(real02, np.zeros_like(real02), s=15, c=GOLD, marker='^', edgecolor=DARK_GOLD, lw=0.35,
                 label='$G_{\\{0,2\\}}$ real $r,s$', zorder=5)
    ax_c.set_xlim(-2.45, 1.35)
    ax_c.set_ylim(-1.25, 2.22)
    ax_c.set_aspect('equal', adjustable='box')
    ax_c.set_xticks([-2, -1, 0, 1])
    ax_c.set_yticks([-1, 0, 1])
    ax_c.set_xlabel('$\\mathrm{Re}(z)$', fontsize=6.8, labelpad=1.5)
    ax_c.set_ylabel('$\\mathrm{Im}(z)$', fontsize=6.8, labelpad=1.5)
    ax_c.set_title('(c) Roots of $G_{\\{0,1\\}}, G_{\\{0,2\\}}$', fontsize=7.0, pad=4)
    ax_c.legend(
        loc='upper center',
        ncol=2,
        fontsize=5.4,
        handlelength=0.95,
        borderpad=0.22,
        labelspacing=0.18,
        columnspacing=0.6,
        handletextpad=0.28,
        framealpha=0.95,
    )
    tidy(ax_c)

    fig.savefig(outpath, dpi=300)
    plt.close(fig)


def make_architecture(outpath: Path, vals: dict[str, dict[str, str]]) -> None:
    fig = plt.figure(figsize=(6.90, 3.25), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 6.90)
    ax.set_ylim(0, 3.25)
    ax.axis('off')

    def card(x, y, w, h, title, lines, fc, ec, tc):
        ax.add_patch(mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle='round,pad=0,rounding_size=0.07',
            facecolor=fc, edgecolor=ec, linewidth=0.9, zorder=2))
        ax.text(x + 0.09, y + h - 0.09, title, fontsize=7.4, fontweight='bold',
                color=tc, va='top', ha='left', zorder=3)
        cy = y + h - 0.25
        for ln in lines:
            if '\\prod_{' in ln:
                cy -= 0.04
            ax.text(x + 0.09, cy, ln, fontsize=6.4, color=INK, va='top', ha='left', zorder=3)
            cy -= 0.265 if '\\prod_{' in ln else 0.175

    card(0.08, 1.72, 2.02, 1.44, '1. Ternary Factorization', [
        'Lucas mod 3 on $(B_n, \\widetilde{B}_n)$:',
        '  digit 0: $x \\mapsto x^3$; digit 1: $\\times (1+x)$',
        '  digit 2: coupled eigen-basis $(S_D, T_D)$',
        'Thm 1: $B_n = \\prod_{i\\in O}(1+x^{3^i})\\,G_D$',
        'Props 2–3: $|D|\\leq 1$ (Mathonet et al.)',
        'Lems 4–6: monic, $\\deg G_D, \\deg B_n = n$',
    ], GREEN_BG, GREEN, GREEN)

    card(0.08, 0.12, 2.02, 1.44, '2. Shifted Eisenstein Core', [
        'For $|D|\\geq 2$, integral lift $g_D \\in \\mathbb{Z}[x]$:',
        '  $2g_D = 3S_D - T_D$, $g_D \\equiv (1+x)^d\\;(\\mathrm{mod}\\;3)$',
        '  $2g_D(-1) = 3 - 3^{|D|} \\Rightarrow v_3(g_D(-1))=1$',
        'Thm 7: $G_D(x-1)$ Eisenstein at $3$',
        '  $\\Rightarrow G_D$ irreducible over $\\mathbb{Q}$ ($|D|\\geq 2$)',
        'Gauss lemma transfers $\\mathbb{Z}[x] \\to \\mathbb{Q}[x]$',
    ], TINT, NAVY, DARK_NAVY)

    card(2.30, 1.72, 2.28, 1.44, '3. Complete $\\mathbb{Q}[x]$ Split', [
        'Props 8–10 (classical):',
        '  $1+x^{3^i} = \\prod_{j=0}^{i} \\Phi_{2\\cdot 3^j}(x)$',
        '  pairwise distinct irreducibles over $\\mathbb{Q}$',
        'Thm 11: full cyclotomic $\\times$ core formula',
        'Thm 12: $B_n$ irreducible $\\Leftrightarrow$',
        '  $n=1$ or ($O = \\emptyset$ and $|D| \\geq 2$)',
    ], AMBER_BG, GOLD, DARK_GOLD)

    card(2.30, 0.12, 2.28, 1.44, '4. Exact Real-Root Pair', [
        'For $|D| \\geq 2$ and $x \\geq 0$: $G_D(x) > 0$',
        'For $x = -t$, $t \\in (0,1]$: $G_D(-t)=0 \\Leftrightarrow \\rho_D(t)=3$',
        'Strict monotonicity $\\rho_D: 1 \\nearrow 3^{|D|} \\geq 9$',
        'Palindromic: $G_D(x) = (\\prod y_i^2)\\,G_D(x^{-1})$',
        'Thm 13: roots in $\\mathbb{R}$ are $\\{r, s\\}$ with',
        '  $r < -1 < s < 0$, $rs = 1$, both simple',
    ], PANEL, MUTED, DARK_NAVY)

    rows_s = vals['rows_checked']['raw']
    cores_s = vals['cores_ge2_total']['raw']
    shift_s = vals['direct_shift_cores']['raw']
    sturm_s = vals['sturm_cores_checked']['raw']
    card(4.78, 1.72, 2.04, 1.44, '5. Pure-Kernel Lean 4', [
        'PascalRowsModThreeIrreducibleCore',
        '5/5 main + 8/8 supporting = 13/13',
        '13 compared in Challenge/Solution',
        '95 audited decls in Verify.lean',
        '10 tests in Sanity.lean',
        '0 sorry | 0 native_decide | std axioms',
    ], GREEN_BG, TEAL, DARK_NAVY)

    card(4.78, 0.12, 2.04, 1.44, '6. Exact Python Replay', [
        'Hermetic compute.py (zero floats):',
        f'  {rows_s} rows ($0\\leq n\\leq 728$) factored',
        f'  {cores_s} cores ($|D|\\geq 2$) mod-3 + $v_3=1$',
        f'  {shift_s} cores explicit $\\mathbb{{Z}}[z]$ shift',
        f'  {sturm_s} smallest cores exact Sturm',
        '  Chebyshev unit-circle root count',
    ], RED_BG, RED, RED)

    # Arrows connecting columns
    ax.annotate('', xy=(2.28, 2.44), xytext=(2.12, 2.44), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(2.28, 0.84), xytext=(2.12, 0.84), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(1.09, 1.58), xytext=(1.09, 1.70), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(2.28, 2.02), xytext=(2.12, 1.15), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(4.76, 2.44), xytext=(4.60, 2.44), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))
    ax.annotate('', xy=(4.76, 0.84), xytext=(4.60, 0.84), arrowprops=dict(arrowstyle='-|>', color=MUTED, lw=0.85))

    fig.savefig(outpath, dpi=300)
    plt.close(fig)


def main() -> int:
    assert NUMBERS_PATH.exists(), f'missing {NUMBERS_PATH}'
    data = json.loads(NUMBERS_PATH.read_text(encoding='utf-8'))
    assert data['values']['rows_checked']['raw'] == '729'
    configure_style()
    make_hero(HERE / 'hero_graphic.png')
    make_architecture(HERE / 'architecture.png', data['values'])
    print('GENERATED 2 PASCAL-MOD3-CORE FIGURES OK')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
