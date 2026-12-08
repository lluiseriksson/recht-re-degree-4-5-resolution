# Complete Resolution of the Degree-4 Recht–Ré Noncommutative AM–GM Conjecture & Exact Phase Transition $n_*(5) = 6$

Standalone exact verification repository (Lean 4.36.0 + AST-audited zero-float exact-$\mathbb{Q}$ verifier + compact $\mathbb{Z}[n]$ certificates) for:

> **Lluís Eriksson (2026)**, *Complete Resolution of the Degree-4 Recht–Ré Noncommutative Arithmetic–Geometric Mean Conjecture, Exact Phase Transition $n_*(5) = 6$, and Globally Sharp Lower Constants*.

## Main Results Verified

1. **Globally Sharp Degree-4 Theorem (all $n \ge 4$):** For every $n \ge 4$ and all Hermitian PSD $A_1, \dots, A_n \succeq 0$ with $\sum_{i=1}^n A_i \preceq n I$,
   $$-\frac{n^3(3n-4)^3}{108\,(n-1)^4(n-2)^2}\, I \;\preceq\; W_{4,n}(A_1,\dots,A_n) \;\preceq\; I,$$
   with both constants globally sharp for every $n \ge 4$ ($c_4^*(4) = \frac{2048}{2187} < 1$, $\lim_{n\to\infty} c_4^*(n) = \frac{1}{4}$). Resolves Lai & Lim (ICML 2020, Section 6 Open Problem 1) unconditionally.
2. **Complete Classification of Degree 5 and All $m \le 5$:**
   - $W_{5,n} \preceq I$ holds unconditionally for **all $n \ge 5$** (including $n = 5$).
   - $-I \preceq W_{5,n}$ fails at $(5, 5)$ (explicit rational counterexample $-\frac{470844}{390625} < -1$) and holds unconditionally for **all $n \ge 6$** ($n_*(5) = 6$).
   - Across all $1 \le m \le 5$ and $n \ge m$, the Recht–Ré conjecture holds **if and only if** $(m, n) \ne (5, 5)$.
3. **Even-Degree Positivstellensatz Cancellation Barrier:** For every even $m = 2d \ge 2$ and $n \ge m$, $\lambda I \pm W_{2d,n} \notin \Sigma_{(d,d-1,d-1)}(L)$.

## Reproducibility

```bash
# 1. Standalone Init-only Lean 4.36.0 verification (0 warnings, 0 sorryAx, 0 ofReduceBool)
lean -DwarningAsError=true lean/RechtReComplete45.lean

# 2. AST-audited zero-float exact-Q verification (204 Q(n) orbit eqs, 97 ZZ[n] minors, 13 exact-Q 3x3 matrix checks)
pytest -v tests/test_verification.py

# 3. Generate vector figures
python scripts/generate_figures.py
```

## License

- Code and Lean 4 formalization: MIT (`LICENSE`)
- Manuscript and certificate tables: CC-BY-4.0
