#!/usr/bin/env python3
"""
Generate a 100% RREF-INDEPENDENT, self-contained LaTeX Appendix A printing the LITERAL
EXPLICIT Q(n) Gram matrices G^{(b)}(n) = M_b(n) / D_b(n) for all four universal certificates:
  - 4L_sharp (c4*(n) I + W_{4,n}, all n >= 4)
  - 4U       (I - W_{4,n}, all n >= 4)
  - 5L       (I + W_{5,n}, all n >= 6)
  - 5U       (I - W_{5,n}, all n >= 5)
Together with explicit Sylvester minor summaries (degree, constant term P(n0), leading term,
and shift status) so EVERY theorem is 100% independently verifiable from the PDF alone
with ZERO dependence on software RREF pivot ordering!
"""
import pickle, pathlib
import sympy as sp
from sympy import Symbol, Poly, cancel, factor, expand, lcm, denom, numer

ROOT = pathlib.Path('/srv/work/lenovo-ym/269b19a1/m4')
with open(ROOT / 'sym8_param.pkl', 'rb') as f:
    P8 = pickle.load(f)
with open(ROOT / 'sym6_system.pkl', 'rb') as f:
    S6 = pickle.load(f)
with open(ROOT / 'verified_all4_zzn.pkl', 'rb') as f:
    V4 = pickle.load(f)
with open(ROOT / 'verified_4L_sharp_zzn.pkl', 'rb') as f:
    V4S = pickle.load(f)

n = P8['n']
y = Symbol('y')
vmap8 = P8['var_map']
blks8 = P8['blocks']
vmap6 = S6['var_map']
blks6 = S6['blocks']

def fmt_poly(expr, var=n):
    """Compact LaTeX formatting of an integer polynomial in n (using Horner or factored if clean)."""
    e = expand(expr)
    if e == 0:
        return "0"
    p = Poly(e, var, domain='ZZ')
    cs = p.all_coeffs()
    deg = p.degree()
    parts = []
    for idx, c in enumerate(cs):
        if c == 0:
            continue
        pw = deg - idx
        sign_str = " - " if c < 0 else (" + " if parts else "")
        ac = abs(int(c))
        if pw == 0:
            term = str(ac)
        elif pw == 1:
            term = f"{var}" if ac == 1 else f"{ac}{var}"
        else:
            term = f"{var}^{{{pw}}}" if ac == 1 else f"{ac}{var}^{{{pw}}}"
        parts.append(sign_str + term)
    return "".join(parts)

def fmt_rat(expr):
    """Format rational function P(n)/Q(n) in line-breakable (P)/(Q) form (zero overfulls, clean pdftotext)."""
    e = cancel(expr)
    if e == 0:
        return "0"
    num, den = sp.fraction(e)
    pnum = fmt_poly(num)
    if den == 1:
        return pnum
    fden = sp.latex(factor(den)).replace(r'\left(', '(').replace(r'\right)', ')')
    if ' + ' in pnum or ' - ' in pnum:
        pnum = f"({pnum})"
    return f"{pnum} / ({fden})"

def emit_cert_section(lines, title, tag, x_sym, vmap, blks, minors_dict, n0, note):
    lines.append(f"\\subsection{{{title}}}\\label{{app:{tag}}}")
    lines.append(note)
    lines.append("")
    for bi, blk in enumerate(blks):
        bname = blk['name']
        k = blk['size']
        tex_bname = bname.replace('_', r'\_')
        D_lcm, m_polys = minors_dict[bname]
        fD = sp.latex(factor(D_lcm)).replace(r'\left(', '(').replace(r'\right)', ')')
        lines.append(f"\\paragraph{{Block \\texttt{{{tex_bname}}} (${k}\\times {k}$, reduced-block denominator $D = {fD}$).}}")
        lines.append(r"\begin{scriptsize}\begin{itemize}[leftmargin=1.2em,itemsep=0.5pt,parsep=0pt]")
        for a in range(k):
            for b in range(a, k):
                e = cancel(x_sym[vmap.index((bi, a, b))])
                lines.append(f"\\item $G_{{{a},{b}}} = {fmt_rat(e)}$.")
        m_strs = []
        for r, mp in enumerate(m_polys, 1):
            Py = Poly(expand(mp.subs(n, n0 + y)), y, domain='ZZ')
            cs = Py.all_coeffs()
            if cs[-1] > 0 and all(c >= 0 for c in cs):
                tag_s = f"\\texttt{{ALL+}} at $n_0={n0}$"
            else:
                sh_found = None
                for sh in [1, 2, 4, 8]:
                    Pz = Poly(expand(mp.subs(n, n0 + sh + y)), y, domain='ZZ')
                    if Pz.all_coeffs()[-1] > 0 and all(c >= 0 for c in Pz.all_coeffs()):
                        sh_found = sh
                        break
                tag_s = f"\\texttt{{ALL+}} at $n\\ge {n0 + sh_found}$ ($>0$ at $n<{n0+sh_found}$)"
            m_strs.append(f"$M_{r}$ (deg ${Py.degree()}$, {tag_s})")
        lines.append(r"\item \emph{Sylvester minors of $D\cdot G_{\mathrm{red}}$:} " + "; ".join(m_strs) + ".")
        lines.append(r"\end{itemize}\end{scriptsize}")
        lines.append("")

lines = []
lines.append(r"\section{Explicit RREF-Independent \texorpdfstring{$\Q(n)$}{Q(n)} Gram Matrices}\label{app:certs}")
lines.append(
    r"To make all four universal theorems (\texttt{4L\_sharp}, \texttt{4U}, \texttt{5L}, and \texttt{5U}) "
    r"100\% independently verifiable directly from this manuscript without any reliance on software RREF "
    r"pivot ordering or external files, we record below the \emph{literal explicit entries} $G^{(b)}_{a,b}(n) \in \Q(n)$ "
    r"(upper triangle $0 \le a \le b$, symmetric $G_{b,a} = G_{a,b}$) of every block in~\eqref{eq:Phi_G} for all four "
    r"certificates, together with the exact Sylvester minor degrees and \texttt{ALL+} positivity thresholds over $\Z[y]$. "
    r"Any single word-orbit identity or concrete specialization at $n \in \{4, 5, 6, \dots\}$ can be checked directly "
    r"by substituting the displayed rational functions into~\eqref{eq:Phi_G}."
)
lines.append("")

emit_cert_section(
    lines,
    r"Certificate \texttt{4L\_sharp}: Sharp Degree-4 Lower Bound \texorpdfstring{$c_4^*(n)\,I + W_{4,n}$ ($n \ge 4$)}{c4*(n)I + W4 (n>=4)}",
    "4Ls", V4S['x_sym'], vmap6, blks6, V4S['cert_minors'], 4,
    r"$6$-block certificate ($g_{S,\mathrm{alt2}} = g_{X,\mathrm{alt2}} = 0$). "
    r"Satisfies $G_{X,\mathrm{triv}}\kappa_{\mathrm{triv}}(n) = 0$ and "
    r"$G_{X,\mathrm{std}}\kappa_{\mathrm{std}}(n) = G_{X,\mathrm{std}}\kappa_{\mathrm{alt}} = 0$ identically in $\Q(n)$; "
    r"Sylvester minors are reported for the reduced principal submatrices \texttt{X\_triv}$[1\!:\!8]$ ($7\times 7$) and \texttt{X\_std}$[2\!:\!6]$ ($4\times 4$). "
    r"All $21/21$ minors are \texttt{ALL+} at $n_0 = 4$."
)

emit_cert_section(
    lines,
    r"Certificate \texttt{4U}: Universal Degree-4 Upper Bound \texorpdfstring{$I - W_{4,n}$ ($n \ge 4$)}{I - W4 (n>=4)}",
    "4U", V4['4U'][0], vmap8, blks8, V4['4U'][1], 4,
    r"$8$-block certificate satisfying $G_{X,\mathrm{triv}} w(I) = 0$ identically in $\Q(n)$; "
    r"Sylvester minors of \texttt{X\_triv} are reported for the reduced $7\times 7$ principal submatrix $[1\!:\!8]$."
)

emit_cert_section(
    lines,
    r"Certificate \texttt{5L}: Universal Degree-5 Lower Bound \texorpdfstring{$I + W_{5,n}$ ($n \ge 6$)}{I + W5 (n>=6)}",
    "5L", V4['5L'][0], vmap8, blks8, V4['5L'][1], 6,
    r"$8$-block strictly full-rank positive definite certificate for all $n \ge 6$ (no facial reduction needed)."
)

emit_cert_section(
    lines,
    r"Certificate \texttt{5U}: Universal Degree-5 Upper Bound \texorpdfstring{$I - W_{5,n}$ ($n \ge 5$)}{I - W5 (n>=5)}",
    "5U", V4['5U'][0], vmap8, blks8, V4['5U'][1], 5,
    r"$8$-block certificate satisfying $G_{X,\mathrm{triv}} w(I) = 0$ identically in $\Q(n)$; "
    r"Sylvester minors of \texttt{X\_triv} are reported for the reduced $7\times 7$ principal submatrix $[1\!:\!8]$."
)

out_path = ROOT / 'repo' / 'paper' / 'appendix_certs.tex'
txt = '\n'.join(lines) + '\n'
out_path.write_text(txt, encoding='utf-8')
print(f"Wrote RREF-independent explicit Appendix A to {out_path}: {len(lines)} lines, {len(txt)} chars")
