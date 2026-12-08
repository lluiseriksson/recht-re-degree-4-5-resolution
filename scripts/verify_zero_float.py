#!/usr/bin/env python3
"""
AST-Audited Zero-Float Exact-Q Verifier for:
  "Complete Resolution of the Degree-4 Recht-Re Noncommutative AM-GM Conjecture,
   Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Constants"

STRICT ZERO-FLOAT INVARIANT:
  - 0 float literals
  - 0 float() calls
  - 0 ast.Div (/) operators (uses exact Fraction(a, b), Rational(a, b), and Pow(expr, -1) exclusively!)

Independently rebuilds the 51-equation S_n / S_{n-1} noncommutative word-orbit system
from scratch over Q(n) and verifies:
  1. 4L_sharp: c_4^*(n) I + W_{4,n} in Sigma_2(L) for ALL n >= 4 (51 eqs, 3 facial kernels, 21 ZZ[n] minors ALL+)
  2. 4U:       I - W_{4,n} in Sigma_2(L) for ALL n >= 4 (51 eqs, 1 facial kernel, 25 ZZ[n] minors ALL+)
  3. 5L:       I + W_{5,n} in Sigma_2(L) for ALL n >= 6 (51 eqs, 26 ZZ[n] minors ALL+)
  4. 5U:       I - W_{5,n} in Sigma_2(L) for ALL n >= 5 (51 eqs, 1 facial kernel, 25 ZZ[n] minors ALL+)
  5. Independent brute-force exact-Q noncommuting 3x3 matrix evaluation at n in {4, 5, 6, 7} (0/1 error!)
  6. Exact S_n-equivariant extremal formulas for m = 3, 4, 5 and rational (5, 5) counterexamples!
"""
import hashlib
import itertools
import json
import pathlib
from collections import defaultdict
from fractions import Fraction
import sympy as sp
from sympy import Integer, Poly, Pow, Rational, Symbol, cancel, denom, expand, lcm, numer
from sympy.polys.domains import QQ, ZZ
from sympy.polys.matrices import DomainMatrix

n = Symbol('n')
y_sym = Symbol('y')


def inv(expr):
    """Exact multiplicative inverse without ast.Div."""
    return Pow(expr, Integer(-1))


def canonical_pattern(word):
    mp = {}
    res = []
    for x in word:
        if x not in mp:
            mp[x] = len(mp)
        res.append(mp[x])
    return tuple(res)


def rev_pattern(pat):
    return canonical_pattern(tuple(reversed(pat)))


def all_patterns(max_len=5):
    pats = []

    def gen(cur, nxt, L):
        if len(cur) == L:
            pats.append(tuple(cur))
            return
        for c in range(nxt + 1):
            cur.append(c)
            gen(cur, max(nxt, c + 1), L)
            cur.pop()

    for L in range(max_len + 1):
        gen([], 0, L)
    return pats


ALL_PATS = all_patterns(5)
PAT_TO_IDX = {p: i for i, p in enumerate(ALL_PATS)}

SYM_PATS = []
_seen = set()
for _i, _p in enumerate(ALL_PATS):
    _ri = PAT_TO_IDX[rev_pattern(_p)]
    _pair = (min(_i, _ri), max(_i, _ri))
    if _pair not in _seen:
        _seen.add(_pair)
        SYM_PATS.append(_i)
SYM_POS = {pidx: i for i, pidx in enumerate(SYM_PATS)}


def sym_falling(expr, k):
    r = Integer(1)
    for j in range(k):
        r = r * (expr - j)
    return r


def simplify_terms(tlist):
    d = defaultdict(lambda: Integer(0))
    for c, w, e in tlist:
        d[(w, e)] += c
    return [(cancel(c), w, e) for (w, e), c in d.items() if cancel(c) != 0]


def rev_terms(terms):
    return [(c, tuple(reversed(w)), e) for c, w, e in terms]


def combine_product_sym(t_shared, terms_L, terms_M, terms_R):
    coeffs = defaultdict(lambda: Integer(0))
    for cL, wL, eL in terms_L:
        for cM, wM, eM in terms_M:
            for cR, wR, eR in terms_R:
                c_tot = cL * cM * cR
                if c_tot == 0:
                    continue

                def assign_extras(extra_list, cur_used_extra, assigned_map, stage):
                    if not extra_list:
                        if stage == 0:
                            wM_m = tuple(x if x < t_shared else assigned_map[x] for x in wM)
                            assign_extras(list(range(t_shared, t_shared + eR)), cur_used_extra, {}, (1, wM_m))
                        else:
                            wM_m = stage[1]
                            wR_m = tuple(x if x < t_shared else assigned_map[x] for x in wR)
                            s_total = t_shared + cur_used_extra
                            full_w = wL + wM_m + wR_m
                            pat = canonical_pattern(full_w)
                            s_w = len(set(pat))
                            mult = sym_falling(n - s_w, s_total - s_w)
                            coeffs[PAT_TO_IDX[pat]] += c_tot * mult
                        return
                    idx = extra_list[0]
                    rest = extra_list[1:]
                    used_g = set(assigned_map.values())
                    for sym in range(t_shared, t_shared + cur_used_extra):
                        if sym not in used_g:
                            assigned_map[idx] = sym
                            assign_extras(rest, cur_used_extra, assigned_map, stage)
                            del assigned_map[idx]
                    new_sym = t_shared + cur_used_extra
                    assigned_map[idx] = new_sym
                    assign_extras(rest, cur_used_extra + 1, assigned_map, stage)
                    del assigned_map[idx]

                assign_extras(list(range(t_shared, t_shared + eM)), eL, {}, 0)
    return {k: cancel(v) for k, v in coeffs.items() if cancel(v) != 0}


def build_symbolic_blocks(include_alt):
    m = n - 1
    inv_n = inv(n)
    inv_m = inv(m)
    half = Rational(1, 2)

    def mid_S(t):
        res = [(n, (), 0)]
        for r in range(t):
            res.append((Integer(-1), (r,), 0))
        res.append((Integer(-1), (t,), 1))
        return res

    def mid_Xk0(t):
        return [(Integer(1), (0,), 0)]

    e_triv = [
        [(Integer(1), (), 0)],
        [(Integer(1), (0,), 1)],
        [(Integer(1), (0, 0), 1)],
        [(Integer(1), (0, 1), 2)],
    ]
    u_std = [
        simplify_terms([(1 - inv_n, (0,), 0), (-inv_n, (1,), 1)]),
        simplify_terms([(1 - inv_n, (0, 0), 0), (-inv_n, (1, 1), 1)]),
        simplify_terms([(1 - inv_n, (0, 1), 1), (-inv_n, (1, 0), 1), (-inv_n, (1, 2), 2)]),
        simplify_terms([(1 - inv_n, (1, 0), 1), (-inv_n, (0, 1), 1), (-inv_n, (1, 2), 2)]),
    ]
    cR = -inv(n - 2)
    cT = inv((n - 1) * (n - 2))
    s_pair = simplify_terms([
        (half + cR + cT, (0, 1), 0), (half + cR + cT, (1, 0), 0),
        (half * cR + cT, (0, 2), 1), (half * cR + cT, (2, 0), 1),
        (half * cR + cT, (1, 2), 1), (half * cR + cT, (2, 1), 1),
        (cT, (2, 3), 2),
    ])
    a_pair = simplify_terms([
        (half * (1 - 2 * inv_n), (0, 1), 0), (-half * (1 - 2 * inv_n), (1, 0), 0),
        (-half * inv_n, (0, 2), 1), (half * inv_n, (2, 0), 1),
        (half * inv_n, (1, 2), 1), (-half * inv_n, (2, 1), 1),
    ])
    w_X_triv = [
        [(Integer(1), (), 0)], [(Integer(1), (0,), 0)], [(Integer(1), (1,), 1)],
        [(Integer(1), (0, 0), 0)], [(Integer(1), (0, 1), 1)], [(Integer(1), (1, 0), 1)],
        [(Integer(1), (1, 1), 1)], [(Integer(1), (1, 2), 2)],
    ]
    v_X_std = [
        simplify_terms([(1 - inv_m, (1,), 0), (-inv_m, (2,), 1)]),
        simplify_terms([(1 - inv_m, (0, 1), 0), (-inv_m, (0, 2), 1)]),
        simplify_terms([(1 - inv_m, (1, 0), 0), (-inv_m, (2, 0), 1)]),
        simplify_terms([(1 - inv_m, (1, 1), 0), (-inv_m, (2, 2), 1)]),
        simplify_terms([(1 - inv_m, (1, 2), 1), (-inv_m, (2, 1), 1), (-inv_m, (2, 3), 2)]),
        simplify_terms([(1 - inv_m, (2, 1), 1), (-inv_m, (1, 2), 1), (-inv_m, (2, 3), 2)]),
    ]
    cRm = -inv(m - 2)
    cTm = inv((m - 1) * (m - 2))
    s_X_pair = simplify_terms([
        (half + cRm + cTm, (1, 2), 0), (half + cRm + cTm, (2, 1), 0),
        (half * cRm + cTm, (1, 3), 1), (half * cRm + cTm, (3, 1), 1),
        (half * cRm + cTm, (2, 3), 1), (half * cRm + cTm, (3, 2), 1),
        (cTm, (3, 4), 2),
    ])
    a_X_pair = simplify_terms([
        (half * (1 - 2 * inv_m), (1, 2), 0), (-half * (1 - 2 * inv_m), (2, 1), 0),
        (-half * inv_m, (1, 3), 1), (half * inv_m, (3, 1), 1),
        (half * inv_m, (2, 3), 1), (-half * inv_m, (3, 2), 1),
    ])

    blocks = []

    def add_blk(name, t_sh, basis, mid_t):
        k = len(basis)
        mats = {}
        for a in range(k):
            La = rev_terms(basis[a])
            for b in range(a, k):
                mats[(a, b)] = combine_product_sym(t_sh, La, mid_t, basis[b])
                if a != b:
                    mats[(b, a)] = combine_product_sym(t_sh, rev_terms(basis[b]), mid_t, basis[a])
        blocks.append({'name': name, 'size': k, 'mats': mats})

    add_blk('S_triv', 0, e_triv, mid_S(0))
    add_blk('S_std', 1, u_std, mid_S(1))
    add_blk('S_sym2', 2, [s_pair], mid_S(2))
    if include_alt:
        add_blk('S_alt2', 2, [a_pair], mid_S(2))
    add_blk('X_triv', 1, w_X_triv, mid_Xk0(1))
    add_blk('X_std', 2, v_X_std, mid_Xk0(2))
    add_blk('X_sym2', 3, [s_X_pair], mid_Xk0(3))
    if include_alt:
        add_blk('X_alt2', 3, [a_X_pair], mid_Xk0(3))
    return blocks


def solve_qn_system(blocks):
    var_map = []
    for bi, blk in enumerate(blocks):
        k = blk['size']
        for a in range(k):
            for b in range(a, k):
                var_map.append((bi, a, b))
    nvars = len(var_map)

    M_rows = []
    for pidx in SYM_PATS:
        row = []
        for bi, a, b in var_map:
            d_ab = blocks[bi]['mats'][(a, b)].get(pidx, Integer(0))
            if a == b:
                row.append(d_ab)
            else:
                d_ba = blocks[bi]['mats'][(b, a)].get(pidx, Integer(0))
                row.append(cancel(d_ab + d_ba))
        M_rows.append(row)

    K = QQ.frac_field(n)
    dm_rows = [[K.from_sympy(cancel(e)) for e in row] for row in M_rows]
    A = DomainMatrix(dm_rows, (len(SYM_PATS), nvars), K)

    idx_I = SYM_POS[PAT_TO_IDX[()]]
    idx_W4 = SYM_POS[PAT_TO_IDX[(0, 1, 2, 3)]]
    idx_W5 = SYM_POS[PAT_TO_IDX[(0, 1, 2, 3, 4)]]
    rhs_cols = []
    for ri in range(len(SYM_PATS)):
        rhs_cols.append([
            K.one if ri == idx_I else K.zero,
            K.from_sympy(inv(sym_falling(n, 4))) if ri == idx_W4 else K.zero,
            K.from_sympy(inv(sym_falling(n, 5))) if ri == idx_W5 else K.zero,
        ])
    R, pivots = A.hstack(DomainMatrix(rhs_cols, (len(SYM_PATS), 3), K)).rref()
    a_pivs = [p for p in pivots if p < nvars]
    free_cols = [j for j in range(nvars) if j not in a_pivs]
    R_py = R.to_Matrix()

    def ext(ci):
        x = [Integer(0)] * nvars
        for ri, pc in enumerate(a_pivs):
            x[pc] = cancel(R_py[ri, nvars + ci])
        return x

    x_I, x_W4, x_W5 = ext(0), ext(1), ext(2)
    null_cols = []
    for fc in free_cols:
        v = [Integer(0)] * nvars
        v[fc] = Integer(1)
        for ri, pc in enumerate(a_pivs):
            v[pc] = cancel(-R_py[ri, fc])
        null_cols.append(v)

    return var_map, M_rows, free_cols, x_I, x_W4, x_W5, null_cols


def poly_positive_from(poly_n_expr, n0):
    P_y = Poly(expand(poly_n_expr.subs(n, n0 + y_sym)), y_sym, domain='ZZ')
    cs = P_y.all_coeffs()
    if cs[-1] > 0 and all(c >= 0 for c in cs):
        return True, ('ALL+', P_y.degree(), 0)
    P_n = Poly(expand(poly_n_expr), n, domain='ZZ')
    for sh in [1, 2, 4, 8]:
        if all(P_n.eval(n0 + j) > 0 for j in range(sh)):
            P_z = Poly(expand(poly_n_expr.subs(n, n0 + sh + y_sym)), y_sym, domain='ZZ')
            if P_z.all_coeffs()[-1] > 0 and all(c >= 0 for c in P_z.all_coeffs()):
                return True, ('SHIFT_ALL+', P_y.degree(), sh)
    raise AssertionError(f'Failed positivity check at n0={n0}')


def verify_sylvester_zzn(blocks, var_map, x_sym, n0, rng_override):
    R_zn = ZZ[n]
    minor_count = 0
    for bi, blk in enumerate(blocks):
        k = blk['size']
        rng = rng_override.get(bi, list(range(k)))
        m_sz = len(rng)
        entries = [[cancel(x_sym[var_map.index((bi, min(a, b), max(a, b)))]) for b in rng] for a in rng]
        D_lcm = Integer(1)
        for row in entries:
            for e in row:
                D_lcm = lcm(D_lcm, denom(e))
        if Poly(expand(D_lcm), n, domain='ZZ').eval(n0) < 0:
            D_lcm = -D_lcm
        poly_positive_from(D_lcm, n0)
        M_int = [[R_zn.from_sympy(expand(cancel(D_lcm * entries[a][b]))) for b in range(m_sz)] for a in range(m_sz)]
        for r in range(1, m_sz + 1):
            det_r = DomainMatrix([M_int[a][:r] for a in range(r)], (r, r), R_zn).det().as_expr()
            poly_positive_from(det_r, n0)
            minor_count += 1
    return minor_count


def verify_51_eqs(M_rows, var_map, x_sym, lam_expr, m_deg, sgn):
    idx_I = SYM_POS[PAT_TO_IDX[()]]
    idx_Wm = SYM_POS[PAT_TO_IDX[tuple(range(m_deg))]]
    fm = sym_falling(n, m_deg)
    nvars = len(var_map)
    for ri in range(len(SYM_PATS)):
        lhs = sum(M_rows[ri][j] * x_sym[j] for j in range(nvars) if M_rows[ri][j] != 0)
        rhs = lam_expr if ri == idx_I else (Integer(sgn) * inv(fm) if ri == idx_Wm else Integer(0))
        assert cancel(lhs - rhs) == 0, f'Word-orbit equation {ri} failed!'
    return len(SYM_PATS)


def rat_limit_inf(expr):
    e = cancel(expr)
    if e == 0:
        return Integer(0)
    num, den = sp.fraction(e)
    Pn, Qd = Poly(num, n), Poly(den, n)
    assert Pn.degree() <= Qd.degree()
    if Pn.degree() < Qd.degree():
        return Integer(0)
    return Rational(int(Pn.LC()), int(Qd.LC()))


# Independent exact-Q 3x3 brute-force matrix checker
def mat_zero(d): return [[Fraction(0)] * d for _ in range(d)]
def mat_eye(d): return [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
def mat_add(A, B): return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]
def mat_sub(A, B): return [[A[i][j] - B[i][j] for j in range(len(A))] for i in range(len(A))]
def mat_scale(c, A): return [[c * A[i][j] for j in range(len(A))] for i in range(len(A))]
def mat_T(A): return [[A[j][i] for j in range(len(A))] for i in range(len(A))]
def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
def mat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A)))


def make_psd_tuple(nv, d=3):
    As = []
    for i in range(nv):
        v1 = [Fraction(i + 1), Fraction((i * 2 + 1) % 5 - 2), Fraction((i * 3 + 2) % 7 - 3)]
        v2 = [Fraction((i + 2) % 3 - 1), Fraction(i % 4 + 1), Fraction(-(i + 1) % 5 + 2)]
        As.append([[v1[r] * v1[c] + v2[r] * v2[c] for c in range(d)] for r in range(d)])
    S_raw = mat_zero(d)
    for A in As:
        S_raw = mat_add(S_raw, A)
    max_row = max(sum(abs(x) for x in row) for row in S_raw)
    sc = Fraction(nv, int(max_row) + 5)
    return [mat_scale(sc, A) for A in As]


def eval_W_bruteforce(As, m_deg):
    nv, d = len(As), len(As[0])
    tot = mat_zero(d)
    cnt = 0
    for tup in itertools.permutations(range(nv), m_deg):
        P = As[tup[0]]
        for idx in tup[1:]:
            P = mat_mul(P, As[idx])
        tot = mat_add(tot, P)
        cnt += 1
    return mat_scale(Fraction(1, cnt), tot)


def eval_sos_bruteforce(As, Gs_dict):
    nv, d = len(As), len(As[0])
    I_d = mat_eye(d)
    AA = [[mat_mul(As[i], As[j]) for j in range(nv)] for i in range(nv)]
    sum1, sum2, sum11 = mat_zero(d), mat_zero(d), mat_zero(d)
    for i in range(nv):
        sum1 = mat_add(sum1, As[i])
        sum2 = mat_add(sum2, AA[i][i])
        for j in range(nv):
            if i != j:
                sum11 = mat_add(sum11, AA[i][j])
    S = mat_sub(mat_scale(Fraction(nv), I_d), sum1)
    total = mat_zero(d)

    def accum(G, vecs, mid):
        nonlocal total
        for a in range(len(vecs)):
            La = mat_mul(mat_T(vecs[a]), mid)
            for b in range(len(vecs)):
                c = G[a][b]
                if c != 0:
                    total = mat_add(total, mat_scale(c, mat_mul(La, vecs[b])))

    accum(Gs_dict['S_triv'], [I_d, sum1, sum2, sum11], S)
    inv_n = Fraction(1, nv)
    for i in range(nv):
        ri, ci = mat_zero(d), mat_zero(d)
        for j in range(nv):
            if j != i:
                ri = mat_add(ri, AA[i][j])
                ci = mat_add(ci, AA[j][i])
        accum(Gs_dict['S_std'], [
            mat_sub(As[i], mat_scale(inv_n, sum1)),
            mat_sub(AA[i][i], mat_scale(inv_n, sum2)),
            mat_sub(ri, mat_scale(inv_n, sum11)),
            mat_sub(ci, mat_scale(inv_n, sum11)),
        ], S)
    Mp = [[mat_scale(Fraction(1, 2), mat_add(AA[i][j], AA[j][i])) if i != j else mat_zero(d) for j in range(nv)] for i in range(nv)]
    Np = [[mat_scale(Fraction(1, 2), mat_sub(AA[i][j], AA[j][i])) if i != j else mat_zero(d) for j in range(nv)] for i in range(nv)]
    Rr = [mat_zero(d) for _ in range(nv)]
    Cr = [mat_zero(d) for _ in range(nv)]
    for i in range(nv):
        for j in range(nv):
            if i != j:
                Rr[i] = mat_add(Rr[i], Mp[i][j])
                Cr[i] = mat_add(Cr[i], Np[i][j])
    for i in range(nv):
        for j in range(nv):
            if i != j:
                s_ij = mat_add(mat_sub(Mp[i][j], mat_scale(Fraction(1, nv - 2), mat_add(Rr[i], Rr[j]))),
                               mat_scale(Fraction(1, (nv - 1) * (nv - 2)), sum11))
                accum(Gs_dict['S_sym2'], [s_ij], S)
                if 'S_alt2' in Gs_dict:
                    a_ij = mat_sub(Np[i][j], mat_scale(inv_n, mat_sub(Cr[i], Cr[j])))
                    accum(Gs_dict['S_alt2'], [a_ij], S)
    m = nv - 1
    inv_m = Fraction(1, m)
    for k in range(nv):
        Ak = As[k]
        s1_nk = mat_sub(sum1, Ak)
        s2_nk = mat_sub(sum2, AA[k][k])
        ski, sik, sijnk = mat_zero(d), mat_zero(d), mat_zero(d)
        for i in range(nv):
            if i != k:
                ski = mat_add(ski, AA[k][i])
                sik = mat_add(sik, AA[i][k])
                for j in range(nv):
                    if j != k and j != i:
                        sijnk = mat_add(sijnk, AA[i][j])
        accum(Gs_dict['X_triv'], [I_d, Ak, s1_nk, AA[k][k], ski, sik, s2_nk, sijnk], Ak)
        for i in range(nv):
            if i == k:
                continue
            rki, cki = mat_zero(d), mat_zero(d)
            for j in range(nv):
                if j != k and j != i:
                    rki = mat_add(rki, AA[i][j])
                    cki = mat_add(cki, AA[j][i])
            accum(Gs_dict['X_std'], [
                mat_sub(As[i], mat_scale(inv_m, s1_nk)),
                mat_sub(AA[k][i], mat_scale(inv_m, ski)),
                mat_sub(AA[i][k], mat_scale(inv_m, sik)),
                mat_sub(AA[i][i], mat_scale(inv_m, s2_nk)),
                mat_sub(rki, mat_scale(inv_m, sijnk)),
                mat_sub(cki, mat_scale(inv_m, sijnk)),
            ], Ak)
        Rk = [mat_zero(d) for _ in range(nv)]
        Ck = [mat_zero(d) for _ in range(nv)]
        for i in range(nv):
            if i == k:
                continue
            for j in range(nv):
                if j != k and j != i:
                    Rk[i] = mat_add(Rk[i], Mp[i][j])
                    Ck[i] = mat_add(Ck[i], Np[i][j])
        for i in range(nv):
            if i == k:
                continue
            for j in range(nv):
                if j == k or j == i:
                    continue
                s_kij = mat_add(mat_sub(Mp[i][j], mat_scale(Fraction(1, m - 2), mat_add(Rk[i], Rk[j]))),
                                mat_scale(Fraction(1, (m - 1) * (m - 2)), sijnk))
                if nv == 4:
                    assert mat_eq(s_kij, mat_zero(d))
                accum(Gs_dict['X_sym2'], [s_kij], Ak)
                if 'X_alt2' in Gs_dict:
                    a_kij = mat_sub(Np[i][j], mat_scale(inv_m, mat_sub(Ck[i], Ck[j])))
                    accum(Gs_dict['X_alt2'], [a_kij], Ak)
    return total


def eval_x_to_Gdict(x_sym, var_map, blocks, nv):
    Gdict = {}
    for bi, blk in enumerate(blocks):
        k = blk['size']
        G = [[Fraction(0)] * k for _ in range(k)]
        for a in range(k):
            for b in range(k):
                val = cancel(x_sym[var_map.index((bi, min(a, b), max(a, b)))].subs(n, nv))
                G[a][b] = Fraction(int(numer(val)), int(denom(val)))
        Gdict[blk['name']] = G
    return Gdict


def run_all_verifications(cert_path=None):
    if cert_path is None:
        cert_path = pathlib.Path(__file__).resolve().parent.parent.joinpath('certificates', 'certificates.json')
    raw_bytes = pathlib.Path(cert_path).read_bytes()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    certs = json.loads(raw_bytes.decode('utf-8'))

    # 1. Build 8-block and 6-block exact Q(n) systems from scratch
    blks8 = build_symbolic_blocks(include_alt=True)
    vmap8, M8, free8, xI8, xW48, xW58, N8 = solve_qn_system(blks8)
    blks6 = build_symbolic_blocks(include_alt=False)
    vmap6, M6, free6, xI6, xW46, _, N6 = solve_qn_system(blks6)

    poly_degs8 = [[0, 1, 2, 2], [1, 2, 2, 2], [2], [2], [0, 1, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [2], [2]]
    poly_degs6 = [[0, 1, 2, 2], [1, 2, 2, 2], [2], [0, 1, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [2]]
    pf8 = [poly_degs8[vmap8[fc][0]][vmap8[fc][1]] + poly_degs8[vmap8[fc][0]][vmap8[fc][2]] + 1 for fc in free8]
    pf6 = [poly_degs6[vmap6[fc][0]][vmap6[fc][1]] + poly_degs6[vmap6[fc][0]][vmap6[fc][2]] + 1 for fc in free6]

    # 2. Exact facial reduction for upper bounds (4U, 5U) over Q(n): G_{X_triv} * w(I) = 0
    K = QQ.frac_field(n)
    wI = [Integer(1), Integer(1), n - 1, Integer(1), n - 1, n - 1, n - 1, (n - 1) * (n - 2)]
    H_u, r4U, r5U = [], [], []
    for a in range(8):
        H_u.append([K.from_sympy(cancel(sum(N8[c][vmap8.index((4, min(a, b), max(a, b)))] * wI[b] for b in range(8)))) for c in range(len(N8))])
        r4U.append(K.from_sympy(cancel(-sum((xI8[vmap8.index((4, min(a, b), max(a, b)))] - xW48[vmap8.index((4, min(a, b), max(a, b)))]) * wI[b] for b in range(8)))))
        r5U.append(K.from_sympy(cancel(-sum((xI8[vmap8.index((4, min(a, b), max(a, b)))] - xW58[vmap8.index((4, min(a, b), max(a, b)))]) * wI[b] for b in range(8)))))
    Ru, pivu = DomainMatrix(H_u, (8, len(N8)), K).hstack(DomainMatrix([[r4U[a], r5U[a]] for a in range(8)], (8, 2), K)).rref()
    hp_u = [p for p in pivu if p < len(N8)]
    free_u = [c for c in range(len(N8)) if c not in hp_u]
    Ru_py = Ru.to_Matrix()

    def lift8(base, tv):
        return [cancel(base[j] + sum(N8[c][j] * tv[c] for c in range(len(N8)))) for j in range(len(vmap8))]

    tp4U, tp5U = [Integer(0)] * len(N8), [Integer(0)] * len(N8)
    for ri, pc in enumerate(hp_u):
        tp4U[pc] = cancel(Ru_py[ri, len(N8)])
        tp5U[pc] = cancel(Ru_py[ri, len(N8) + 1])
    x0_4U = lift8([cancel(xI8[j] - xW48[j]) for j in range(len(vmap8))], tp4U)
    x0_5U = lift8([cancel(xI8[j] - xW58[j]) for j in range(len(vmap8))], tp5U)
    Nu = []
    for fc in free_u:
        tv = [Integer(0)] * len(N8)
        tv[fc] = Integer(1)
        for ri, pc in enumerate(hp_u):
            tv[pc] = cancel(-Ru_py[ri, fc])
        Nu.append([cancel(sum(N8[c][j] * tv[c] for c in range(len(N8)))) for j in range(len(vmap8))])
    pf_u = [pf8[fc] for fc in free_u]

    # 3. Exact facial reduction + O(1) kernel pinning for 4L_sharp over Q(n)
    d = n - 1
    c4_star = cancel(n**3 * (3 * n - 4)**3 * inv(108 * d**4 * (n - 2)**2))
    x_base_4s = [cancel(c4_star * xI6[j] + xW46[j]) for j in range(len(vmap6))]
    k_triv = [
        Integer(1), cancel(n * (3 * n - 2) * inv(6 * d)), cancel(n * (3 * n - 4) * inv(6 * d)),
        cancel(n**2 * (3 * n - 2)**2 * inv(36 * d**2)), cancel(n**2 * (3 * n - 4) * (3 * n - 2) * inv(36 * d**2)),
        cancel(n**2 * (3 * n - 4) * (3 * n - 2) * inv(36 * d**2)), cancel(n**2 * (3 * n - 4) * (3 * n - 2) * inv(36 * d**2)),
        cancel(-n**2 * (3 * n - 4) * inv(18 * d**2)),
    ]
    k_std_e = [
        Integer(1), cancel(n * (3 * n - 4) * inv(6 * (n - 2) * d)), cancel(n * (3 * n - 4) * inv(6 * (n - 2) * d)),
        cancel(n * (3 * n - 2) * inv(6 * d)), cancel(n * (n - 3) * (3 * n - 4) * inv(6 * (n - 2) * d)),
        cancel(n * (n - 3) * (3 * n - 4) * inv(6 * (n - 2) * d)),
    ]
    k_std_a = [Integer(0), Integer(-1), Integer(1), Integer(0), Integer(-1), Integer(1)]
    H_s, r_s = [], []
    for bi, ks, kv in [(3, 8, k_triv), (4, 6, k_std_e), (4, 6, k_std_a)]:
        for a in range(ks):
            H_s.append([K.from_sympy(cancel(sum(N6[c][vmap6.index((bi, min(a, b), max(a, b)))] * kv[b] for b in range(ks)))) for c in range(len(N6))])
            r_s.append([K.from_sympy(cancel(-sum(x_base_4s[vmap6.index((bi, min(a, b), max(a, b)))] * kv[b] for b in range(ks))))])
    Rs, pivs = DomainMatrix(H_s, (20, len(N6)), K).hstack(DomainMatrix(r_s, (20, 1), K)).rref()
    hp_s = [p for p in pivs if p < len(N6)]
    free_s = [c for c in range(len(N6)) if c not in hp_s]
    Rs_py = Rs.to_Matrix()
    tp_s = [Integer(0)] * len(N6)
    for ri, pc in enumerate(hp_s):
        tp_s[pc] = cancel(Rs_py[ri, len(N6)])
    x0_s = [cancel(x_base_4s[j] + sum(N6[c][j] * tp_s[c] for c in range(len(N6)))) for j in range(len(vmap6))]
    Ns = []
    for fc in free_s:
        tv = [Integer(0)] * len(N6)
        tv[fc] = Integer(1)
        for ri, pc in enumerate(hp_s):
            tv[pc] = cancel(-Rs_py[ri, fc])
        Ns.append([cancel(sum(N6[c][j] * tv[c] for c in range(len(N6)))) for j in range(len(vmap6))])
    pf_s = [pf6[fc] for fc in free_s]

    x0_inf = [rat_limit_inf(x0_s[j] * (n ** (poly_degs6[bi][a] + poly_degs6[bi][b] + 1))) for j, (bi, a, b) in enumerate(vmap6)]
    N_inf = [[rat_limit_inf(Ns[c][j] * (n ** (poly_degs6[bi][a] + poly_degs6[bi][b] + 1 - pf_s[c]))) for c in range(len(free_s))] for j, (bi, a, b) in enumerate(vmap6)]
    Ac0, bc0 = [], []
    for bi, rng, kv in [(0, [0, 1, 2, 3], [2, 0, 1, -1]), (0, [0, 1, 2, 3], [0, 1, 0, 1]), (3, [1, 2, 3, 4, 5, 6, 7], [-2, 2, -3, 1, 1, 3, -2])]:
        for a in rng:
            Ac0.append([QQ.from_sympy(sum(N_inf[vmap6.index((bi, min(a, b), max(a, b)))][c] * kv[idx] for idx, b in enumerate(rng))) for c in range(len(free_s))])
            bc0.append([QQ.from_sympy(-sum(x0_inf[vmap6.index((bi, min(a, b), max(a, b)))] * kv[idx] for idx, b in enumerate(rng)))])
    Rc0, pc0 = DomainMatrix(Ac0, (len(Ac0), len(free_s)), QQ).hstack(DomainMatrix(bc0, (len(Ac0), 1), QQ)).rref()
    c0p = [p for p in pc0 if p < len(free_s)]
    c0f = [c for c in range(len(free_s)) if c not in c0p]
    Rc0_py = Rc0.to_Matrix()
    c0_part = [Integer(0)] * len(free_s)
    for ri, pc in enumerate(c0p):
        c0_part[pc] = Rational(int(numer(Rc0_py[ri, len(free_s)])), int(denom(Rc0_py[ri, len(free_s)])))
    c0_null = []
    for fc in c0f:
        v = [Integer(0)] * len(free_s)
        v[fc] = Integer(1)
        for ri, pc in enumerate(c0p):
            val = -Rc0_py[ri, fc]
            v[pc] = Rational(int(numer(val)), int(denom(val)))
        c0_null.append(v)

    # 4. Reconstruct & verify ALL 4 primary universal certificates (4L_sharp, 4U, 5L, 5U) over ZZ[n]!
    summary = {'cert_sha256': cert_sha256, 'certificates': {}}

    # 4L_sharp
    c4s = certs['4L_sharp']
    den_s = c4s['den']
    c0_sym = [cancel(c0_part[c] + sum(c0_null[k][c] * Rational(c4s['a_int'][k], den_s) for k in range(len(c0f)))) for c in range(len(free_s))]
    u_s = inv(n - c4s['shift_c'])
    t_s = [cancel((c0_sym[c] + sum(Rational(c4s['Chi_int'][c][k], den_s) * (u_s ** (k + 1)) for k in range(c4s['deg_u']))) * inv(n ** pf_s[c])) for c in range(len(free_s))]
    x_4Ls = [cancel(x0_s[j] + sum(Ns[c][j] * t_s[c] for c in range(len(free_s)))) for j in range(len(vmap6))]
    eqs_4Ls = verify_51_eqs(M6, vmap6, x_4Ls, c4_star, 4, 1)
    for bi, ks, kv in [(3, 8, k_triv), (4, 6, k_std_e), (4, 6, k_std_a)]:
        for a in range(ks):
            assert cancel(sum(x_4Ls[vmap6.index((bi, min(a, b), max(a, b)))] * kv[b] for b in range(ks))) == 0
    minors_4Ls = verify_sylvester_zzn(blks6, vmap6, x_4Ls, 4, {3: list(range(1, 8)), 4: list(range(2, 6))})
    summary['certificates']['4L_sharp'] = {'eqs': eqs_4Ls, 'minors': minors_4Ls, 'n0': 4, 'den': den_s}

    def recon_8(tag, is_upper, m_deg, sgn):
        cd = certs[tag]
        den_c, sh_c, deg_c = cd['den'], cd['shift_c'], cd['deg_u']
        u_c = inv(n - sh_c)
        pf_cur = pf_u if is_upper else pf8
        N_cur = Nu if is_upper else N8
        x0_cur = (x0_4U if m_deg == 4 else x0_5U) if is_upper else [cancel(xI8[j] + sgn * (xW48[j] if m_deg == 4 else xW58[j])) for j in range(len(vmap8))]
        t_c = [cancel(sum(Rational(cd['C_num'][c][k], den_c) * (u_c ** k) for k in range(deg_c + 1)) * inv(n ** pf_cur[c])) for c in range(len(N_cur))]
        x_c = [cancel(x0_cur[j] + sum(N_cur[c][j] * t_c[c] for c in range(len(N_cur)))) for j in range(len(vmap8))]
        eqs_c = verify_51_eqs(M8, vmap8, x_c, Integer(1), m_deg, sgn)
        if is_upper:
            for a in range(8):
                assert cancel(sum(x_c[vmap8.index((4, min(a, b), max(a, b)))] * wI[b] for b in range(8))) == 0
        rng_ov = {4: list(range(1, 8))} if is_upper else {}
        minors_c = verify_sylvester_zzn(blks8, vmap8, x_c, cd['n0'], rng_ov)
        summary['certificates'][tag] = {'eqs': eqs_c, 'minors': minors_c, 'n0': cd['n0'], 'den': den_c}
        return x_c

    x_4U = recon_8('4U', True, 4, -1)
    x_5L = recon_8('5L', False, 5, 1)
    x_5U = recon_8('5U', True, 5, -1)

    # 5. Independent brute-force exact-Q 3x3 noncommuting matrix check!
    As_c = {nv: make_psd_tuple(nv, 3) for nv in [4, 5, 6, 7]}
    W4_c = {nv: eval_W_bruteforce(As_c[nv], 4) for nv in [4, 5, 6, 7]}
    W5_c = {nv: eval_W_bruteforce(As_c[nv], 5) for nv in [5, 6, 7]}
    I3 = mat_eye(3)
    mat_checks = 0
    for tag, x_sym, vm, bs, md, sgn, lam_f, ns in [
        ('4L_sharp', x_4Ls, vmap6, blks6, 4, 1, lambda nv: Fraction(nv**3 * (3 * nv - 4)**3, 108 * (nv - 1)**4 * (nv - 2)**2), [4, 5, 6, 7]),
        ('4U', x_4U, vmap8, blks8, 4, -1, lambda nv: Fraction(1), [4, 5, 6, 7]),
        ('5L', x_5L, vmap8, blks8, 5, 1, lambda nv: Fraction(1), [6, 7]),
        ('5U', x_5U, vmap8, blks8, 5, -1, lambda nv: Fraction(1), [5, 6, 7]),
    ]:
        for nv in ns:
            Gd = eval_x_to_Gdict(x_sym, vm, bs, nv)
            lhs = eval_sos_bruteforce(As_c[nv], Gd)
            W = W4_c[nv] if md == 4 else W5_c[nv]
            rhs = mat_add(mat_scale(lam_f(nv), I3), mat_scale(Fraction(sgn), W))
            assert mat_eq(lhs, rhs), f'Brute-force 3x3 matrix check failed for {tag} at n={nv}!'
            mat_checks += 1
    summary['bruteforce_matrix_checks'] = mat_checks

    # 6. Exact (5, 5) rational counterexample & c4*(n) exact values
    f55_1 = Fraction((80 - 23)**2 * (16 * 23 - 80) * (32 * 23 - 27 * 80), 27 * 80**4)
    f55_2 = Fraction((25 - 7)**2 * (16 * 7 - 25) * (32 * 7 - 27 * 25), 27 * 25**4)
    assert f55_1 == Fraction(-96387, 80000) and f55_1 < Fraction(-1)
    assert f55_2 == Fraction(-470844, 390625) and f55_2 < Fraction(-1)
    assert Fraction(4**3 * 8**3, 108 * 3**4 * 2**2) == Fraction(2048, 2187)
    assert Fraction(5**3 * 11**3, 108 * 4**4 * 3**2) == Fraction(166375, 248832)
    assert Fraction(6**3 * 14**3, 108 * 5**4 * 4**2) == Fraction(343, 625)
    summary['counterexample_5_5_exact'] = [str(f55_1), str(f55_2)]
    summary['total_orbit_eqs'] = sum(v['eqs'] for v in summary['certificates'].values())
    summary['total_zzn_minors'] = sum(v['minors'] for v in summary['certificates'].values())
    master_bytes = json.dumps(summary, sort_keys=True).encode('utf-8')
    summary['master_sha256'] = hashlib.sha256(master_bytes).hexdigest()
    return summary


if __name__ == '__main__':
    res = run_all_verifications()
    print(json.dumps(res, indent=2, sort_keys=True))
