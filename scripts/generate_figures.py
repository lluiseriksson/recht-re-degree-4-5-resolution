#!/usr/bin/env python3
"""
Generate 2 publication-grade vector PDF figures for:
  "Complete Resolution of the Degree-4 Recht-Re Noncommutative AM-GM Conjecture,
   Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Constants"
"""
import pathlib
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.optimize import minimize_scalar

plt.rcParams.update({
    'font.family': 'serif',
    'font.size': 10,
    'axes.labelsize': 10.5,
    'axes.titlesize': 11,
    'legend.fontsize': 8.5,
    'xtick.labelsize': 9,
    'ytick.labelsize': 9,
    'figure.dpi': 300,
    'text.usetex': False,
})

OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / 'paper'
OUT_DIR.mkdir(parents=True, exist_ok=True)


def c4_star(n):
    return (n**3 * (3.0 * n - 4.0)**3) / (108.0 * (n - 1.0)**4 * (n - 2.0)**2)


def c5_sym(n):
    R = 2.0 * (n - 1.0) / (n - 2.0)
    def f5(s):
        return (1.0 - s)**2 * (1.0 - (2.0 * R - R**2) * s - R**3 * s * (1.0 - s))
    res = minimize_scalar(f5, bounds=(0.0, 1.0), method='bounded')
    return -float(res.fun)


def c3_sym(n):
    # Exact min of f3(c, s) = c*(c^2 - 2*c*s - s*(n/(n-2) - 2*(n-1)/(n-2)*s))
    # For given c in [0, 1], optimal s = (2*c + n/(n-2)) / (4*(n-1)/(n-2))
    def f3_c(c):
        s = (2.0 * c + n / (n - 2.0)) / (4.0 * (n - 1.0) / (n - 2.0))
        s = min(max(s, 0.0), 1.0)
        t = (n - 2.0 * (n - 1.0) * s) / (n - 2.0)
        return c * (c**2 - 2.0 * c * s - s * t)
    res = minimize_scalar(f3_c, bounds=(0.0, 1.0), method='bounded')
    return -float(res.fun)


# ==================== FIGURE 1: Sharp lower constants & (m, n) phase diagram ====================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={'width_ratios': [1.25, 1.0]})

ns3 = np.arange(3, 21)
ns4 = np.arange(4, 21)
ns5 = np.arange(5, 21)

y3 = [c3_sym(float(n)) for n in ns3]
y4 = [c4_star(float(n)) for n in ns4]
y5 = [c5_sym(float(n)) for n in ns5]

ax1.axhline(1.0, color='#b91c1c', lw=1.4, ls='--', label='Recht-Re threshold $c = 1$')
ax1.plot(ns5, y5, 'o-', color='#dc2626', lw=1.8, ms=4.8, label=r'$m = 5$: $c_5^{\mathrm{sym}}(n)$ (fails only at $n=5$)')
ax1.plot(ns4, y4, 's-', color='#1d4ed8', lw=1.8, ms=4.8, label=r'$m = 4$: exact $c_4^*(n) = \frac{n^3(3n-4)^3}{108(n-1)^4(n-2)^2}$')
ax1.plot(ns3, y3, '^-', color='#047857', lw=1.6, ms=4.6, label=r'$m = 3$: $c_3^{\mathrm{sym}}(n)$')

# Asymptotes
c3_inf = (17.0 + 7.0 * np.sqrt(7.0)) / 216.0
c4_inf = 0.25
c5_inf = (11.0 + 5.0 * np.sqrt(5.0)) / 64.0
ax1.axhline(c5_inf, color='#dc2626', lw=0.9, ls=':', alpha=0.75)
ax1.axhline(c4_inf, color='#1d4ed8', lw=0.9, ls=':', alpha=0.75)
ax1.axhline(c3_inf, color='#047857', lw=0.9, ls=':', alpha=0.75)
ax1.text(20.2, c5_inf + 0.015, r'$(11+5\sqrt{5})/64$', color='#dc2626', fontsize=7.8, ha='right')
ax1.text(20.2, c4_inf + 0.015, r'$1/4$', color='#1d4ed8', fontsize=8.2, ha='right')
ax1.text(20.2, c3_inf - 0.055, r'$(17+7\sqrt{7})/216$', color='#047857', fontsize=7.8, ha='right')

# Annotate key points
ax1.annotate(r'$(5,5)$: $1.2054 > 1$', xy=(5, y5[0]), xytext=(6.6, 1.18),
             arrowprops=dict(arrowstyle='->', color='#dc2626', lw=0.9), fontsize=8.2, color='#dc2626', fontweight='bold')
ax1.annotate(r'$(5,6)$: $0.9350 < 1$', xy=(6, y5[1]), xytext=(8.0, 0.91),
             arrowprops=dict(arrowstyle='->', color='#b45309', lw=0.9), fontsize=8.2, color='#b45309')
ax1.annotate(r'$(4,4)$: $2048/2187$', xy=(4, y4[0]), xytext=(4.8, 0.78),
             arrowprops=dict(arrowstyle='->', color='#1d4ed8', lw=0.9), fontsize=8.2, color='#1d4ed8')

ax1.set_xlabel('Number of matrices $n$')
ax1.set_ylabel(r'Lower constant ($c_4^*$, $c_3^{\mathrm{sym}}$, $c_5^{\mathrm{sym}}$)')
ax1.set_title(r'(a) Sharp $c_4^*(n)$ & Krylov Bounds ($m = 3, 5$)')
ax1.set_xlim(2.5, 20.6)
ax1.set_ylim(0.05, 1.32)
ax1.grid(True, alpha=0.25, ls='--')
ax1.legend(loc='upper right', frameon=True, framealpha=0.92, fontsize=7.6)

# Panel (b): Complete (m, n) classification grid for m = 2..5, n = 2..12
ms_grid = [2, 3, 4, 5]
ns_grid = list(range(2, 13))
for mi, m_v in enumerate(ms_grid):
    for ni, n_v in enumerate(ns_grid):
        if n_v < m_v:
            continue
        if m_v == 5 and n_v == 5:
            ax2.scatter([n_v], [m_v], s=145, marker='X', color='#dc2626', edgecolors='#7f1d1d', zorder=4)
        elif (m_v == 4 and n_v in (4, 5, 6)) or (m_v == 5 and n_v in (6, 7, 8, 9, 10)):
            ax2.scatter([n_v], [m_v], s=135, marker='s', color='#2563eb', edgecolors='#1e3a8a', zorder=4)
        else:
            ax2.scatter([n_v], [m_v], s=110, marker='o', color='#10b981', edgecolors='#065f46', zorder=3)

# Custom legend handles for Panel (b)
ax2.scatter([], [], s=110, marker='o', color='#10b981', edgecolors='#065f46', label='Previously known TRUE')
ax2.scatter([], [], s=135, marker='s', color='#2563eb', edgecolors='#1e3a8a', label='Newly proved TRUE (this paper)')
ax2.scatter([], [], s=145, marker='X', color='#dc2626', edgecolors='#7f1d1d', label='Unique failure $(5,5)$ for $m \\leq 5$')

# Draw previous Boolean-harmonic barrier line n = csc^2(pi/(2m))
m_cont = np.linspace(2.0, 5.2, 200)
n_bh = 1.0 / (np.sin(np.pi / (2.0 * m_cont))**2)
ax2.plot(n_bh, m_cont, '--', color='#6b7280', lw=1.3, label=r'Boolean-harmonic $n = \csc^2(\pi/2m)$')

ax2.set_xlabel('Number of matrices $n$')
ax2.set_ylabel('Product degree $m$')
ax2.set_title(r'(b) Complete Classification for $m \leq 5$')
ax2.set_xticks(ns_grid)
ax2.set_yticks(ms_grid)
ax2.set_xlim(1.4, 12.6)
ax2.set_ylim(1.5, 5.55)
ax2.grid(True, alpha=0.25, ls='--')
ax2.legend(loc='lower right', frameon=True, framealpha=0.92, fontsize=7.6)

plt.tight_layout()
fig.savefig(OUT_DIR / 'fig1_exact_phase_diagram_m345.pdf', bbox_inches='tight')
plt.close(fig)

# ==================== FIGURE 2: Extremal Krylov curves f_{4,n}(s) and f_{5,n}(s) ====================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.0))

s_grid = np.linspace(0.0, 1.0, 500)
for nv, col, ls in [(4, '#1d4ed8', '-'), (5, '#2563eb', '--'), (6, '#0284c7', '-.'), (1000, '#0f172a', ':')]:
    K = 4.0 * (nv - 1.0)**2 / (nv - 2.0)**2
    vals = (1.0 - s_grid)**2 * (1.0 - K * s_grid)
    lbl = r'$n \to \infty$ (min $-1/4$)' if nv == 1000 else f'$n = {nv}$ (min $-{c4_star(nv):.4f}$)'
    ax1.plot(s_grid, vals, color=col, ls=ls, lw=1.8, label=lbl)

ax1.axhline(-1.0, color='#b91c1c', lw=1.2, ls='--', label='Recht-Re bound $-1$')
ax1.axhline(0.0, color='#9ca3af', lw=0.7)
ax1.set_xlabel(r'Extremal parameter $s = e / (n - 1) \in [0, 1]$')
ax1.set_ylabel(r'Eigenvalue $(M^4)_{1,1} = (1-s)^2(1 - K_n s)$')
ax1.set_title(r'(a) Degree-4 Krylov Curve $f_{4,n}(s) \geq -c_4^*(n) > -1$')
ax1.set_xlim(0.0, 1.0)
ax1.set_ylim(-1.12, 1.05)
ax1.grid(True, alpha=0.25, ls='--')
ax1.legend(loc='upper right', frameon=True, framealpha=0.92, fontsize=8)

for nv, col, ls in [(5, '#dc2626', '-'), (6, '#d97706', '--'), (7, '#059669', '-.'), (1000, '#0f172a', ':')]:
    R = 2.0 * (nv - 1.0) / (nv - 2.0)
    vals = (1.0 - s_grid)**2 * (1.0 - (2.0 * R - R**2) * s_grid - R**3 * s_grid * (1.0 - s_grid))
    lbl = r'$n \to \infty$ (min $-0.3466$)' if nv == 1000 else f'$n = {nv}$ (min $-{c5_sym(nv):.4f}$)'
    ax2.plot(s_grid, vals, color=col, ls=ls, lw=1.8, label=lbl)

ax2.axhline(-1.0, color='#b91c1c', lw=1.2, ls='--', label='Recht-Re bound $-1$')
ax2.axhline(0.0, color='#9ca3af', lw=0.7)
ax2.scatter([7.0 / 25.0], [-470844.0 / 390625.0], s=55, color='#dc2626', zorder=5)
ax2.annotate('Exact $(5,5)$ counterexample\n$s = 7/25,\\; \\lambda = -470844/390625$',
             xy=(7.0 / 25.0, -470844.0 / 390625.0), xytext=(0.40, -1.24),
             arrowprops=dict(arrowstyle='->', color='#dc2626', lw=0.9), fontsize=7.8, color='#dc2626')
ax2.set_xlabel(r'Extremal parameter $s = e / (n - 1) \in [0, 1]$')
ax2.set_ylabel(r'Eigenvalue $(M^5)_{1,1} = f_{5,n}(s)$')
ax2.set_title(r'(b) Degree-5 Krylov Curve: Unique Violation at $n = 5$')
ax2.set_xlim(0.0, 1.0)
ax2.set_ylim(-1.32, 1.05)
ax2.grid(True, alpha=0.25, ls='--')
ax2.legend(loc='upper right', frameon=True, framealpha=0.92, fontsize=8)

plt.tight_layout()
fig.savefig(OUT_DIR / 'fig2_extremal_curves_and_margins.pdf', bbox_inches='tight')
plt.close(fig)
print("Generated fig1_exact_phase_diagram_m345.pdf and fig2_extremal_curves_and_margins.pdf")
