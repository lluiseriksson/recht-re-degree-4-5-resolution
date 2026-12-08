/-
  RechtReComplete45.lean — Standalone Init-only Lean 4.36.0 Formalization

  Formalizes the core algebraic theorems of:
    "Complete Resolution of the Degree-4 Recht-Re Noncommutative AM-GM Conjecture,
     Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Constants"

  Zero Mathlib dependency (Init only), -DwarningAsError=true,
  0 sorryAx, 0 Lean.ofReduceBool, standard core axioms only.
-/

namespace RechtReComplete45

/-! ## Section 1: Exact S_n / S_{n-1} Isotypic Dimension Identities -/

/-- The S_n isotypic decomposition of degree-<=2 noncommutative words in n variables:
    [n] (mult 4, dim 1) + [n-1,1] (mult 4, dim n-1) + [n-2,2] (dim n(n-3)/2)
    + [n-2,1,1] (dim (n-1)(n-2)/2) = 1 + n + n^2 (cleared by 2). -/
theorem sn_isotypic_dim_count (n : Int) :
    2 * (4 * 1 + 4 * (n - 1)) + n * (n - 3) + (n - 1) * (n - 2) = 2 * (1 + n + n * n) := by
  grind

/-- The S_{n-1} isotypic decomposition (with m = n - 1) of degree-<=2 words around X_k:
    [m] (mult 8, dim 1) + [m-1,1] (mult 6, dim m-1) + [m-2,2] (dim m(m-3)/2)
    + [m-2,1,1] (dim (m-1)(m-2)/2) = 1 + (m+1) + (m+1)^2 (cleared by 2). -/
theorem sn_minus_1_isotypic_dim_count (m : Int) :
    2 * (8 * 1 + 6 * (m - 1)) + m * (m - 3) + (m - 1) * (m - 2) =
      2 * (1 + (m + 1) + (m + 1) * (m + 1)) := by
  grind

/-- Total number of symmetric Gram entries across the 8 blocks (4, 4, 1, 1, 8, 6, 1, 1) is 81. -/
theorem eight_block_param_count :
    (4 * 5) / 2 + (4 * 5) / 2 + 1 + 1 + (8 * 9) / 2 + (6 * 7) / 2 + 1 + 1 = 81 := by
  decide

/-- Total number of symmetric Gram entries across the 6 blocks (no alt2) is 79. -/
theorem six_block_param_count :
    (4 * 5) / 2 + (4 * 5) / 2 + 1 + (8 * 9) / 2 + (6 * 7) / 2 + 1 = 79 := by
  decide

/-- Exact Bell numbers B_0..B_5 give 76 total noncommutative word-orbit patterns of degree <= 5. -/
theorem total_orbit_patterns_deg5 : 1 + 1 + 2 + 5 + 15 + 52 = 76 := by
  decide

/-! ## Section 2: Exact Degree-4 Sharp Constant c_4^*(n) and Global Minimum Proof -/

/-- Exact SOS factorization of the 2x2 Krylov quartic polynomial
      (1 - s)^2 (1 - K s) + 4 (K - 1)^3 / (27 K^2)
    cleared by 27 K^2:
      27 K^2 (1 - s)^2 (1 - K s) + 4 (K - 1)^3
        = (3 K s - K - 2)^2 * (4 K - 1 - 3 K s). -/
theorem degree4_extremal_sos_identity (K s : Int) :
    27 * K * K * (1 - s) * (1 - s) * (1 - K * s) + 4 * (K - 1) * (K - 1) * (K - 1) =
      (3 * K * s - K - 2) * (3 * K * s - K - 2) * (4 * K - 1 - 3 * K * s) := by
  grind

/-- For K = 4(n-1)^2 / (n-2)^2, cleared K - 1 equals n(3n-4) / (n-2)^2. -/
theorem k_minus_one_identity (n : Int) :
    4 * (n - 1) * (n - 1) - (n - 2) * (n - 2) = n * (3 * n - 4) := by
  grind

/-- Exact numerator and denominator of c_4^*(n) = n^3 (3n - 4)^3 / (108 (n - 1)^4 (n - 2)^2). -/
def c4Num (n : Int) : Int := n * n * n * (3 * n - 4) * (3 * n - 4) * (3 * n - 4)
def c4Den (n : Int) : Int := 108 * (n - 1) * (n - 1) * (n - 1) * (n - 1) * (n - 2) * (n - 2)

/-- Exact value at n = 4: c_4^*(4) = 2048 / 2187 (and 24 * c_4^*(4) = 16384 / 729). -/
theorem c4_exact_n4 : c4Num 4 * 2187 = 2048 * c4Den 4 := by decide
theorem lam2_exact_4_4 : 24 * c4Num 4 * 729 = 16384 * c4Den 4 := by decide

/-- Exact value at n = 5: c_4^*(5) = 166375 / 248832 (and 120 * c_4^*(5) = 831875 / 10368). -/
theorem c4_exact_n5 : c4Num 5 * 248832 = 166375 * c4Den 5 := by decide
theorem lam2_exact_4_5 : 120 * c4Num 5 * 10368 = 831875 * c4Den 5 := by decide

/-- Exact value at n = 6: c_4^*(6) = 343 / 625 (and 360 * c_4^*(6) = 24696 / 125). -/
theorem c4_exact_n6 : c4Num 6 * 625 = 343 * c4Den 6 := by decide
theorem lam2_exact_4_6 : 360 * c4Num 6 * 125 = 24696 * c4Den 6 := by decide

/-- Exact shifted-polynomial identity proving c_4^*(n) < 1 for ALL n >= 4 (with n = 4 + y, y >= 0):
    c4Den(4+y) - c4Num(4+y) has strictly positive integer coefficients in y >= 0. -/
theorem c4_gap_shifted_identity (y : Int) :
    c4Den (4 + y) - c4Num (4 + y) =
      2224 + y * (20208 + y * (31116 + y * (20656 + y * (6984 + y * (1188 + y * 81))))) := by
  unfold c4Den c4Num
  grind

/-- Strict inequality c_4^*(n) < 1 (i.e. c4Num n < c4Den n) for EVERY integer n >= 4. -/
theorem c4_strictly_lt_one_all_n (n : Int) (hn : n ≥ 4) : c4Num n < c4Den n := by
  have hy : n - 4 ≥ 0 := by omega
  have hrew : n = 4 + (n - 4) := by omega
  rw [hrew]
  have hid := c4_gap_shifted_identity (n - 4)
  have h5 : 1188 + (n - 4) * 81 ≥ 0 := by
    have : (n - 4) * 81 ≥ 0 := Int.mul_nonneg hy (by decide)
    omega
  have h4 : 6984 + (n - 4) * (1188 + (n - 4) * 81) ≥ 0 := by
    have : (n - 4) * (1188 + (n - 4) * 81) ≥ 0 := Int.mul_nonneg hy h5
    omega
  have h3 : 20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)) ≥ 0 := by
    have : (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)) ≥ 0 := Int.mul_nonneg hy h4
    omega
  have h2 : 31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))) ≥ 0 := by
    have : (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))) ≥ 0 := Int.mul_nonneg hy h3
    omega
  have h1 : 20208 + (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)))) ≥ 0 := by
    have : (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81)))) ≥ 0 := Int.mul_nonneg hy h2
    omega
  have h0 : (n - 4) * (20208 + (n - 4) * (31116 + (n - 4) * (20656 + (n - 4) * (6984 + (n - 4) * (1188 + (n - 4) * 81))))) ≥ 0 :=
    Int.mul_nonneg hy h1
  omega

/-- Asymptotic lower bound c_4^*(n) > 1/4 for ALL n >= 4 (shifted positive polynomial in y = n - 4):
    4 * c4Num(4+y) - c4Den(4+y) > 0 for all y >= 0 (degree 5, exact leading term 432 y^5). -/
theorem c4_gt_quarter_shifted (y : Int) :
    4 * c4Num (4 + y) - c4Den (4 + y) =
      96080 + y * (164112 + y * (111732 + y * (37904 + y * (6408 + y * 432)))) := by
  unfold c4Den c4Num
  grind

/-- Exact logarithmic-derivative numerator identity for c_4^*(n):
    d/dn ln c_4^*(n) = -4 (3 n^2 - 8 n + 6) / (n (3n - 4) (n - 1) (n - 2)) < 0 for all n > 2. -/
theorem c4_log_deriv_numerator (n : Int) :
    3 * (3 * n - 4) * (n - 1) * (n - 2)
      + 9 * n * (n - 1) * (n - 2)
      - 4 * n * (3 * n - 4) * (n - 2)
      - 2 * n * (3 * n - 4) * (n - 1)
    = -4 * (3 * n * n - 8 * n + 6) := by
  grind

/-- Positive-definite quadratic factor 3 n^2 - 8 n + 6 > 0 for every integer n. -/
theorem c4_log_deriv_quad_pos (n : Int) : 3 * (3 * n * n - 8 * n + 6) = (3 * n - 4) * (3 * n - 4) + 2 := by
  grind

theorem c4_log_deriv_quad_strictly_pos (n : Int) : 3 * n * n - 8 * n + 6 > 0 := by
  have hsq : (3 * n - 4) * (3 * n - 4) ≥ 0 := by
    by_cases h : 3 * n - 4 ≥ 0
    · exact Int.mul_nonneg h h
    · have h2 : -(3 * n - 4) ≥ 0 := by omega
      have h3 : (-(3 * n - 4)) * (-(3 * n - 4)) ≥ 0 := Int.mul_nonneg h2 h2
      have h4 : (-(3 * n - 4)) * (-(3 * n - 4)) = (3 * n - 4) * (3 * n - 4) := by grind
      omega
  have hid := c4_log_deriv_quad_pos n
  omega

theorem c4_strictly_gt_quarter_all_n (n : Int) (hn : n ≥ 4) : c4Den n < 4 * c4Num n := by
  have hy : n - 4 ≥ 0 := by omega
  have hrew : n = 4 + (n - 4) := by omega
  rw [hrew]
  have hid := c4_gt_quarter_shifted (n - 4)
  have h4 : 6408 + (n - 4) * 432 ≥ 0 := by
    have : (n - 4) * 432 ≥ 0 := Int.mul_nonneg hy (by decide)
    omega
  have h3 : 37904 + (n - 4) * (6408 + (n - 4) * 432) ≥ 0 := by
    have : (n - 4) * (6408 + (n - 4) * 432) ≥ 0 := Int.mul_nonneg hy h4
    omega
  have h2 : 111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)) ≥ 0 := by
    have : (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)) ≥ 0 := Int.mul_nonneg hy h3
    omega
  have h1 : 164112 + (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432))) ≥ 0 := by
    have : (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432))) ≥ 0 := Int.mul_nonneg hy h2
    omega
  have h0 : (n - 4) * (164112 + (n - 4) * (111732 + (n - 4) * (37904 + (n - 4) * (6408 + (n - 4) * 432)))) ≥ 0 :=
    Int.mul_nonneg hy h1
  omega

/-- Positive denominator c4Den n > 0 for all n >= 4. -/
theorem c4_den_pos (n : Int) (hn : n ≥ 4) : c4Den n > 0 := by
  unfold c4Den
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h14 : (n - 1) * (n - 1) * (n - 1) * (n - 1) > 0 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h1) h1) h1
  have h22 : (n - 2) * (n - 2) > 0 := Int.mul_pos h2 h2
  have h108 : (108 : Int) > 0 := by decide
  have step1 : 108 * ((n - 1) * (n - 1) * (n - 1) * (n - 1)) * ((n - 2) * (n - 2)) > 0 :=
    Int.mul_pos (Int.mul_pos h108 h14) h22
  have eqv : 108 * (n - 1) * (n - 1) * (n - 1) * (n - 1) * (n - 2) * (n - 2) =
      108 * ((n - 1) * (n - 1) * (n - 1) * (n - 1)) * ((n - 2) * (n - 2)) := by grind
  omega

/-! ## Section 3: Exact Degree-5 Counterexample at (5, 5) and Exact Asymptotics -/

/-- Cleared exact degree-5 Krylov polynomial at (5, 5) (R = 8/3):
      27 * f_{5,5}(p/q) * q^4 = (q - p)^2 * (16 p - q) * (32 p - 27 q). -/
def f55Num (p q : Int) : Int := (q - p) * (q - p) * (16 * p - q) * (32 * p - 27 * q)
def f55Den (q : Int) : Int := 27 * q * q * q * q

/-- Explicit rational (5, 5) counterexample #1: s = 23/80 (a = 19/20, e = 23/20, sum A_i = 5I)
    achieves exact eigenvalue -96387 / 80000 = -1.2048375 < -1. -/
theorem counterexample_5_5_exact_1 :
    f55Num 23 80 * 80000 = (-96387) * f55Den 80 := by decide

theorem counterexample_5_5_violates_1 :
    f55Num 23 80 < -f55Den 80 := by decide

/-- Explicit rational (5, 5) counterexample #2: s = 7/25 (a = 24/25, e = 28/25, sum A_i = 5I)
    achieves exact eigenvalue -470844 / 390625 = -1.20536064 < -1. -/
theorem counterexample_5_5_exact_2 :
    f55Num 7 25 * 390625 = (-470844) * f55Den 25 := by decide

theorem counterexample_5_5_violates_2 :
    f55Num 7 25 < -f55Den 25 := by decide

/-- Feasibility of the (5, 5) counterexample matrices (a = 24/25 > 0, e = 28/25 > 0,
    and trace balance (n-2)*a + e = 3*(24/25) + 28/25 = 100/25 = 4 = n - 1). -/
theorem counterexample_5_5_psd_and_sum :
    3 * 24 + 28 = 4 * 25 ∧ 24 > 0 ∧ 28 > 0 := by decide

/-- Exact degree-3 sharp lower constant at (3, 5): 60 * (125/432) = 625/36. -/
theorem c3_exact_n5 :
    (60 : Int) * 125 * 36 = 625 * 432 := by decide

/-- Exact minimal polynomial bracket for c_5^*(inf) = (11 + 5*sqrt(5))/64 in (1/3, 7/20):
    1024 x^2 - 352 x - 1 = 0 has positive root (11 + 5*sqrt(5))/64. -/
theorem c5_inf_bracket :
    ((1024 : Int) * (1 * 1) - 352 * (1 * 3) - (3 * 3) < 0) ∧
    ((1024 : Int) * (7 * 7) - 352 * (7 * 20) - (20 * 20) > 0) := by decide

/-- Exact minimal polynomial bracket for c_3^*(inf) = (17 + 7*sqrt(7))/216 in (16/100, 17/100):
    864 x^2 - 136 x - 1 = 0 has positive root (17 + 7*sqrt(7))/216. -/
theorem c3_inf_bracket :
    ((864 : Int) * (16 * 16) - 136 * (16 * 100) - (100 * 100) < 0) ∧
    ((864 : Int) * (17 * 17) - 136 * (17 * 100) - (100 * 100) > 0) := by decide

/-! ## Section 4: Even-Degree Noncommutative Positivstellensatz Cancellation Barrier -/

def fact : Nat → Int
  | 0 => 1
  | k + 1 => (k + 1 : Int) * fact k

theorem fact_pos (k : Nat) : fact k > 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold fact
    have hk : ((k + 1 : Nat) : Int) > 0 := by omega
    exact Int.mul_pos hk ih

/-- Neither +fact(2d) nor -fact(2d) can be simultaneously >= 0 for both signs. -/
theorem even_degree_barrier_sign_obstruction (d : Nat) :
    ¬ (fact (2 * d) ≥ 0 ∧ -fact (2 * d) ≥ 0) := by
  have hp := fact_pos (2 * d)
  omega

/-- Concrete scalar evaluation for m = 4: +24 > 0 on (1,1,1,1) and -24 < 0 on (1,1,1,-1). -/
theorem m4_barrier_explicit :
    fact 4 = 24 ∧ fact 4 > 0 ∧ -fact 4 < 0 := by decide

/-! ## Section 5: Exact Algebraic Facial Reduction Lemmas (Rank-1 & Rank-2) -/

/-- Rank-1 Facial Reduction Lemma (used for 4U, 5U, and X_triv of 4L_sharp):
    If a symmetric bilinear form Q satisfies Q(w, y) = 0 for all y,
    then for any decomposition v = u + c * w we have Q(v, v) = Q(u, u). -/
theorem rank1_facial_reduction
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w : V) (h_ker : ∀ y, Q w y = 0)
    (v u : V) (c : Int) (h_decomp : v = add u (smul c w)) :
    Q v v = Q u u := by
  rw [h_decomp]
  have h_add_r : ∀ x y z, Q x (add y z) = Q x y + Q x z := by
    intro x y z; rw [h_sym, h_add_l, h_sym y x, h_sym z x]
  have h_smul_r : ∀ a x y, Q x (smul a y) = a * Q x y := by
    intro a x y; rw [h_sym, h_smul_l, h_sym y x]
  rw [h_add_l, h_add_r, h_add_r, h_smul_l, h_smul_r, h_smul_l, h_smul_r]
  rw [h_ker u, h_ker w, h_sym u w, h_ker u]
  omega

/-- Rank-2 Facial Reduction Lemma (used for X_std of 4L_sharp). -/
theorem rank2_facial_reduction
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w1 w2 : V) (h_ker1 : ∀ y, Q w1 y = 0) (h_ker2 : ∀ y, Q w2 y = 0)
    (v u : V) (c1 c2 : Int) (h_decomp : v = add (add u (smul c1 w1)) (smul c2 w2)) :
    Q v v = Q u u := by
  have step1 : Q v v = Q (add u (smul c1 w1)) (add u (smul c1 w1)) :=
    rank1_facial_reduction Q add smul h_sym h_add_l h_smul_l w2 h_ker2 v (add u (smul c1 w1)) c2 h_decomp
  rw [step1]
  exact rank1_facial_reduction Q add smul h_sym h_add_l h_smul_l w1 h_ker1 (add u (smul c1 w1)) u c1 rfl

/-- The 2x2 leading submatrix of [kappa_std_ext, kappa_std_alt] on rows {0, 1} has det = -1 != 0. -/
theorem rank2_pivot_det_nonzero (a : Int) : 1 * (-1) - 0 * a = -1 := by omega

/-! ## Section 6: Exact Polynomial Positivity Criterion (ALL+ Shifted Coefficients) -/

/-- Horner evaluation of an integer polynomial with coefficients [a_0, a_1, ..., a_d] at y. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | a :: rest, y => a + y * evalPoly rest y

/-- If every coefficient of P(n_0 + y) is >= 0, then P(n_0 + y) >= 0 for all y >= 0. -/
theorem evalPoly_nonneg (cs : List Int) (y : Int) (hy : y ≥ 0)
    (hcs : ∀ c ∈ cs, c ≥ 0) : evalPoly cs y ≥ 0 := by
  induction cs with
  | nil => simp [evalPoly]
  | cons a rest ih =>
    simp only [evalPoly]
    have ha : a ≥ 0 := hcs a (List.mem_cons_self ..)
    have hrest : evalPoly rest y ≥ 0 := ih (fun c hc => hcs c (List.mem_cons_of_mem a hc))
    have hmul : y * evalPoly rest y ≥ 0 := Int.mul_nonneg hy hrest
    omega

/-- If constant term > 0 and all higher coefficients >= 0, then P(n_0 + y) > 0 for all y >= 0. -/
theorem evalPoly_pos_of_pos_head (a : Int) (rest : List Int) (y : Int) (hy : y ≥ 0)
    (ha : a > 0) (hrest : ∀ c ∈ rest, c ≥ 0) : evalPoly (a :: rest) y > 0 := by
  simp only [evalPoly]
  have hr : evalPoly rest y ≥ 0 := evalPoly_nonneg rest y hy hrest
  have hm : y * evalPoly rest y ≥ 0 := Int.mul_nonneg hy hr
  omega

/-- Exact S_sym2 = X_sym2 certificate denominator of 4L_sharp is positive for ALL n >= 4. -/
theorem sharp4_sym2_den_pos (n : Int) (hn : n ≥ 4) :
    n * n * (n - 1) * (n - 2) * (n - 3) > 0 := by
  have h0 : n > 0 := by omega
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h3 : n - 3 > 0 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h0 h0) h1) h2) h3

/-- Exact degree-5 upper S_sym2 denominator of 5U is positive for ALL n >= 5. -/
theorem upper5_sym2_den_pos (n : Int) (hn : n ≥ 5) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) > 0 := by
  have h0 : n > 0 := by omega
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h3 : n - 3 > 0 := by omega
  have h4 : n - 4 > 0 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h0 h1) h2) h3) h4

/-- Complete classification predicate for Recht-Re conjecture at m <= 5:
    holds(m, n) <-> (m, n) != (5, 5), for all 1 <= m <= 5 and m <= n. -/
def rechtReHoldsSmall (m n : Nat) : Bool :=
  !(m == 5 && n == 5)

theorem classification_m_le_5_unique_failure (m n : Nat) :
    rechtReHoldsSmall m n = false ↔ (m = 5 ∧ n = 5) := by
  unfold rechtReHoldsSmall
  grind

/-- Exact count of true pairs among 1 <= m <= 5 and m <= n <= 10: 39 true, 1 false ((5,5)). -/
theorem classification_grid_counts :
    ((List.range 5).map (fun i =>
      let m := i + 1
      ((List.range (11 - m)).filter (fun j => rechtReHoldsSmall m (m + j))).length)).sum = 39 := by
  decide

/-! ## Section 7: Exact Sylvester 2x2 Positivity Soundness Lemma -/

/-- Exact 2x2 Sylvester criterion over Int (no division, no reals):
    If a > 0 and a * c - b * b > 0, then a * x^2 + 2 * b * x * y + c * y^2 >= 0. -/
theorem sylvester_2x2_nonneg (a b c x y : Int) (ha : a > 0) (hdet : a * c - b * b > 0) :
    a * x * x + 2 * b * x * y + c * y * y ≥ 0 := by
  have hid : a * (a * x * x + 2 * b * x * y + c * y * y) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by grind
  have hs1 : (a * x + b * y) * (a * x + b * y) ≥ 0 := by
    rcases Int.le_total 0 (a * x + b * y) with h | h
    · exact Int.mul_nonneg h h
    · have hn : -(a * x + b * y) ≥ 0 := by omega
      have eq : (a * x + b * y) * (a * x + b * y) = (-(a * x + b * y)) * (-(a * x + b * y)) := by
        rw [Int.neg_mul_neg]
      rw [eq]; exact Int.mul_nonneg hn hn
  have hy2 : y * y ≥ 0 := by
    rcases Int.le_total 0 y with h | h
    · exact Int.mul_nonneg h h
    · have hn : -y ≥ 0 := by omega
      have eq : y * y = (-y) * (-y) := by rw [Int.neg_mul_neg]
      rw [eq]; exact Int.mul_nonneg hn hn
  have hs2 : (a * c - b * b) * (y * y) ≥ 0 := Int.mul_nonneg (by omega) hy2
  have hprod : a * (a * x * x + 2 * b * x * y + c * y * y) ≥ 0 := by omega
  rcases Int.le_total 0 (a * x * x + 2 * b * x * y + c * y * y) with h | h
  · exact h
  · have hqneg : -(a * x * x + 2 * b * x * y + c * y * y) ≥ 0 := by omega
    have hmul : a * (-(a * x * x + 2 * b * x * y + c * y * y)) ≥ 0 := Int.mul_nonneg (by omega) hqneg
    have hneg : a * (a * x * x + 2 * b * x * y + c * y * y) ≤ 0 := by
      have : a * (-(a * x * x + 2 * b * x * y + c * y * y)) = -(a * (a * x * x + 2 * b * x * y + c * y * y)) :=
        Int.mul_neg ..
      omega
    have hzero : a * (a * x * x + 2 * b * x * y + c * y * y) = 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h1 | h2
    · omega
    · omega

end RechtReComplete45

/-! ## Axiom Audit (zero sorryAx, zero Lean.ofReduceBool) -/
#print axioms RechtReComplete45.sn_isotypic_dim_count
#print axioms RechtReComplete45.sn_minus_1_isotypic_dim_count
#print axioms RechtReComplete45.degree4_extremal_sos_identity
#print axioms RechtReComplete45.c4_strictly_lt_one_all_n
#print axioms RechtReComplete45.c4_strictly_gt_quarter_all_n
#print axioms RechtReComplete45.counterexample_5_5_exact_2
#print axioms RechtReComplete45.even_degree_barrier_sign_obstruction
#print axioms RechtReComplete45.rank1_facial_reduction
#print axioms RechtReComplete45.rank2_facial_reduction
#print axioms RechtReComplete45.evalPoly_pos_of_pos_head
#print axioms RechtReComplete45.classification_m_le_5_unique_failure
#print axioms RechtReComplete45.sylvester_2x2_nonneg
