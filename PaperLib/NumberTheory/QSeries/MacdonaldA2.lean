module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.Determinant
public import PaperLib.NumberTheory.QSeries.A2Determinant

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Macdonald's $\mathrm{A}_2^{(1)}$ Theta Identity and Rank-Three Cylindric Limit

This module proves Macdonald's affine root system $\mathrm{A}_2^{(1)}$ denominator / theta identity
(Macdonald, *Invent. Math.* 15 (1972), 91--143) over any complete normed field in both its
character-weighted bilateral lattice form and its $3 \times 3$ Weyl--Kac determinant form, and
applies dominated convergence to evaluate the $N \to \infty$ analytic limit of the rank-$3$ bounded
cylindric partition generating function `PaperLib.CylindricPartition.gkBounded`
(Gessel--Krattenthaler, *Trans. Amer. Math. Soc.* 349 (1997), 429--479; Warnaar,
*Trans. Amer. Math. Soc. Ser. B* 10 (2023), 715--765).

## Main declarations

* `QSeries.macdonaldA2Chi`, `QSeries.macdonaldA2Exp`, `QSeries.macdonaldA2Term`: the modulo-$3$
  alternating weight $\chi_3$, quadratic exponent $(a^2 - a b + b^2 - a - b) / 3$, and bilateral
  summand of the $\mathrm{A}_2^{(1)}$ theta series.
* `QSeries.a2LatticeQuad`, `QSeries.macdonaldA2WeylMat`: the $\mathrm{A}_2$ root-lattice quadratic
  form $3(l_0^2 + l_0 l_1 + l_1^2) + 2 l_0 + l_1$ and the $3 \times 3$ Weyl--Kac alternant matrix.
* `QSeries.qTheta_div_eq_qTheta`, `QSeries.summable_norm_macdonaldA2Term`,
  `QSeries.summable_macdonaldA2Term`, `QSeries.tsum_macdonaldA2_chi`,
  `QSeries.tsum_macdonaldA2_chi_div`: absolute convergence and bilateral lattice form of
  Macdonald's $\mathrm{A}_2^{(1)}$ theta identity over any complete normed field.
* `QSeries.summable_norm_macdonaldA2_det`, `QSeries.tsum_macdonaldA2_det`,
  `QSeries.tsum_macdonaldA2_det_div`: the $3 \times 3$ Weyl--Kac determinant sum form of
  Macdonald's $\mathrm{A}_2^{(1)}$ theta identity.
* `QSeries.gkRank3LimMat`, `QSeries.tsum_gkRank3LimMat_det`, `QSeries.tendsto_gkBounded_rank3`,
  `QSeries.tendsto_gkBounded_rank3_zeros`: infinite-limit rank-$3$ Gessel--Krattenthaler matrix,
  evaluation of its lattice determinant sum, and the $N \to \infty$ limit of
  `PaperLib.CylindricPartition.gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q`.

## References

* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).
-/

public section

namespace QSeries

/-! ### Part 1: Lattice Definitions and Algebraic Identities -/

section LatticeDefs

/-- The modulo-$3$ alternating weight $\chi_3(n) \in \{1, -1, 0\}$ equal to $1$ when
$n \equiv 0 \pmod 3$, $-1$ when $n \equiv 1 \pmod 3$, and $0$ when $n \equiv 2 \pmod 3$. -/
@[expose]
def macdonaldA2Chi (n : ℤ) : ℤ :=
  if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

/-- Explicit unfolding of `QSeries.macdonaldA2Chi`. -/
theorem macdonaldA2Chi_def (n : ℤ) :
    macdonaldA2Chi n = if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0 := rfl

@[simp, grind =] theorem macdonaldA2Chi_zero : macdonaldA2Chi 0 = 1 := rfl

@[simp, grind =] theorem macdonaldA2Chi_one : macdonaldA2Chi 1 = -1 := rfl

@[simp, grind =] theorem macdonaldA2Chi_two : macdonaldA2Chi 2 = 0 := rfl

/-- Evaluation of `macdonaldA2Chi n` when `n % 3 = 0`. -/
theorem macdonaldA2Chi_of_emod_eq_zero {n : ℤ} (h : n % 3 = 0) : macdonaldA2Chi n = 1 := by
  simp [macdonaldA2Chi_def, h]

/-- Evaluation of `macdonaldA2Chi n` when `n % 3 = 1`. -/
theorem macdonaldA2Chi_of_emod_eq_one {n : ℤ} (h : n % 3 = 1) : macdonaldA2Chi n = -1 := by
  simp [macdonaldA2Chi_def, h]

/-- Evaluation of `macdonaldA2Chi n` when `n % 3 = 2`. -/
theorem macdonaldA2Chi_of_emod_eq_two {n : ℤ} (h : n % 3 = 2) : macdonaldA2Chi n = 0 := by
  simp [macdonaldA2Chi_def, h]

/-- Periodicity of `macdonaldA2Chi` with period $3$. -/
@[simp, grind =]
theorem macdonaldA2Chi_add_mul_three (n k : ℤ) :
    macdonaldA2Chi (n + 3 * k) = macdonaldA2Chi n := by
  simp [macdonaldA2Chi_def, Int.add_mul_emod_self_left]

/-- Quadratic exponent $(a^2 - a b + b^2 - a - b) / 3$ in the bilateral $\mathrm{A}_2^{(1)}$
Macdonald theta series. -/
@[expose]
def macdonaldA2Exp (a b : ℤ) : ℤ :=
  (a ^ 2 - a * b + b ^ 2 - a - b) / 3

/-- Explicit unfolding of `QSeries.macdonaldA2Exp`. -/
theorem macdonaldA2Exp_def (a b : ℤ) :
    macdonaldA2Exp a b = (a ^ 2 - a * b + b ^ 2 - a - b) / 3 := rfl

@[simp, grind =]
theorem macdonaldA2Exp_zero_zero : macdonaldA2Exp 0 0 = 0 := rfl

/-- Symmetry `macdonaldA2Exp a b = macdonaldA2Exp b a`. -/
theorem macdonaldA2Exp_symm (a b : ℤ) : macdonaldA2Exp a b = macdonaldA2Exp b a := by
  rw [macdonaldA2Exp_def, macdonaldA2Exp_def]
  congr 1
  ring

/-- Whenever `(a + b) % 3 ≠ 2`, $3$ divides $a^2 - a b + b^2 - a - b$ exactly. -/
theorem three_mul_macdonaldA2Exp {a b : ℤ} (h : (a + b) % 3 ≠ 2) :
    3 * macdonaldA2Exp a b = a ^ 2 - a * b + b ^ 2 - a - b := by
  rw [macdonaldA2Exp_def]
  apply Int.mul_ediv_cancel'
  let k : ℤ := (a + b) / 3
  have hmod : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 := by omega
  rcases hmod with h0 | h1
  · have hb : b = 3 * k - a := by omega
    refine ⟨a ^ 2 - 3 * a * k + 3 * k ^ 2 - k, ?_⟩
    rw [hb]; ring
  · have hb : b = 3 * k + 1 - a := by omega
    refine ⟨a ^ 2 - 3 * a * k - a + 3 * k ^ 2 + k, ?_⟩
    rw [hb]; ring

/-- Whenever `(a + b) % 3 ≠ 2`, `macdonaldA2Exp a b` is nonnegative. -/
theorem macdonaldA2Exp_nonneg_of_emod_ne_two {a b : ℤ} (h : (a + b) % 3 ≠ 2) :
    0 ≤ macdonaldA2Exp a b := by
  have h3 := three_mul_macdonaldA2Exp h
  have h6 : 6 * macdonaldA2Exp a b = (a - b) ^ 2 + (a - 1) ^ 2 + (b - 1) ^ 2 - 2 := by
    linear_combination 2 * h3
  have hne : a ≠ 1 ∨ b ≠ 1 := by
    by_contra hab
    push Not at hab
    rcases hab with ⟨rfl, rfl⟩
    exact h (by decide)
  have hsq : 2 ≤ (a - b) ^ 2 + (a - 1) ^ 2 + (b - 1) ^ 2 := by
    by_cases heq : a = b
    · subst heq
      have ha1 : a ≤ 0 ∨ 2 ≤ a := by rcases hne with ha | ha <;> omega
      rcases ha1 with hd | hd <;> nlinarith
    · have hab_sq : 1 ≤ (a - b) ^ 2 := by
        have hd : a - b ≤ -1 ∨ 1 ≤ a - b := by omega
        rcases hd with hd | hd <;> nlinarith
      rcases hne with ha | hb
      · have ha_sq : 1 ≤ (a - 1) ^ 2 := by
          have hd : a - 1 ≤ -1 ∨ 1 ≤ a - 1 := by omega
          rcases hd with hd | hd <;> nlinarith
        nlinarith [sq_nonneg (b - 1)]
      · have hb_sq : 1 ≤ (b - 1) ^ 2 := by
          have hd : b - 1 ≤ -1 ∨ 1 ≤ b - 1 := by omega
          rcases hd with hd | hd <;> nlinarith
        nlinarith [sq_nonneg (a - 1)]
  omega

/-- Bilateral summand $\chi_3(a + b) \, Q^{(a^2 - a b + b^2 - a - b)/3} x^a y^b$ of Macdonald's
$\mathrm{A}_2^{(1)}$ theta series. -/
@[expose]
def macdonaldA2Term {R : Type*} [DivisionRing R] (Q x y : R) (p : ℤ × ℤ) : R :=
  (macdonaldA2Chi (p.1 + p.2) : R) * Q ^ macdonaldA2Exp p.1 p.2 * x ^ p.1 * y ^ p.2

/-- Explicit unfolding of `QSeries.macdonaldA2Term`. -/
theorem macdonaldA2Term_def {R : Type*} [DivisionRing R] (Q x y : R) (p : ℤ × ℤ) :
    macdonaldA2Term Q x y p =
      (macdonaldA2Chi (p.1 + p.2) : R) * Q ^ macdonaldA2Exp p.1 p.2 * x ^ p.1 * y ^ p.2 := rfl

@[simp, grind =]
theorem macdonaldA2Term_mk {R : Type*} [DivisionRing R] (Q x y : R) (a b : ℤ) :
    macdonaldA2Term Q x y (a, b) =
      (macdonaldA2Chi (a + b) : R) * Q ^ macdonaldA2Exp a b * x ^ a * y ^ b := rfl

/-- Vanishing of `macdonaldA2Term Q x y p` on the unpaired residue class `(p.1 + p.2) % 3 = 2`. -/
theorem macdonaldA2Term_of_emod_eq_two {R : Type*} [DivisionRing R] (Q x y : R) {p : ℤ × ℤ}
    (h : (p.1 + p.2) % 3 = 2) : macdonaldA2Term Q x y p = 0 := by
  simp [macdonaldA2Term_def, macdonaldA2Chi_of_emod_eq_two h]

/-- The $\mathrm{A}_2$ root-lattice quadratic form $3(l_0^2 + l_0 l_1 + l_1^2) + 2 l_0 + l_1$. -/
@[expose]
def a2LatticeQuad (l₀ l₁ : ℤ) : ℤ :=
  3 * (l₀ ^ 2 + l₀ * l₁ + l₁ ^ 2) + 2 * l₀ + l₁

/-- Explicit unfolding of `QSeries.a2LatticeQuad`. -/
theorem a2LatticeQuad_def (l₀ l₁ : ℤ) :
    a2LatticeQuad l₀ l₁ = 3 * (l₀ ^ 2 + l₀ * l₁ + l₁ ^ 2) + 2 * l₀ + l₁ := rfl

@[simp, grind =]
theorem a2LatticeQuad_zero_zero : a2LatticeQuad 0 0 = 0 := rfl

/-- Nonnegativity of `a2LatticeQuad l₀ l₁` for all integers `l₀, l₁`. -/
theorem a2LatticeQuad_nonneg (l₀ l₁ : ℤ) : 0 ≤ a2LatticeQuad l₀ l₁ := by
  have h6 : 6 * a2LatticeQuad l₀ l₁ =
      (-1 - 3 * l₀) ^ 2 + (-3 * l₁) ^ 2 + (1 + 3 * l₀ + 3 * l₁) ^ 2 - 2 := by
    rw [a2LatticeQuad_def]; ring
  by_cases h0 : l₀ = 0 ∧ l₁ = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · have hge : 2 ≤ (-1 - 3 * l₀) ^ 2 + (-3 * l₁) ^ 2 + (1 + 3 * l₀ + 3 * l₁) ^ 2 := by
      by_cases hl1 : l₁ = 0
      · subst hl1
        have hl0 : l₀ ≤ -1 ∨ 1 ≤ l₀ := by omega
        rcases hl0 with h | h <;> nlinarith
      · have hl1' : l₁ ≤ -1 ∨ 1 ≤ l₁ := by omega
        have hsq1 : 9 ≤ (-3 * l₁) ^ 2 := by rcases hl1' with h | h <;> nlinarith
        nlinarith [sq_nonneg (-1 - 3 * l₀), sq_nonneg (1 + 3 * l₀ + 3 * l₁)]
    omega

private lemma two_mul_ediv_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

/-- Exact decomposition of `A2Rational.prefExp d ρ (A2Rational.lVec l₀ l₁)` into
`(d + 3) * a2LatticeQuad l₀ l₁` minus the linear weight term `3 * (ρ 0 * l₀ + ρ 1 * l₁)`. -/
theorem prefExp_eq_a2LatticeQuad (d : ℤ) (ρ : Fin 3 → ℤ) (l₀ l₁ : ℤ) :
    A2Rational.prefExp d ρ (A2Rational.lVec l₀ l₁) =
      (d + 3) * a2LatticeQuad l₀ l₁ - 3 * (ρ 0 * l₀ + ρ 1 * l₁) := by
  rw [A2Rational.prefExp_def, a2LatticeQuad_def]
  simp only [Fin.sum_univ_three, A2Rational.lVec_zero, A2Rational.lVec_one, A2Rational.lVec_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h0 := two_mul_ediv_two l₀
  have h1 := two_mul_ediv_two l₁
  have h2 := two_mul_ediv_two (-(l₀ + l₁))
  have hquad :
      3 * (l₀ * (l₀ - 1) / 2) - (0 + 1) * l₀ +
        (3 * (l₁ * (l₁ - 1) / 2) - (1 + 1) * l₁) +
        (3 * (-(l₀ + l₁) * (-(l₀ + l₁) - 1) / 2) - (2 + 1) * -(l₀ + l₁)) =
      3 * (l₀ ^ 2 + l₀ * l₁ + l₁ ^ 2) + 2 * l₀ + l₁ := by
    linarith
  rw [hquad]

/-- The $3 \times 3$ Weyl--Kac alternant matrix with $(i, j)$ entry
$(![x, 1, y^{-1}]_j)^{(i - 1) - 3 l_i}$. -/
@[expose]
def macdonaldA2WeylMat {R : Type*} [DivisionRing R] (x y : R) (l : Fin 3 → ℤ) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ (![x, 1, y⁻¹] j) ^ ((i.val : ℤ) - 1 - 3 * l i)

/-- Explicit unfolding of `QSeries.macdonaldA2WeylMat`. -/
theorem macdonaldA2WeylMat_def {R : Type*} [DivisionRing R] (x y : R) (l : Fin 3 → ℤ) :
    macdonaldA2WeylMat x y l =
      Matrix.of fun i j ↦ (![x, 1, y⁻¹] j) ^ ((i.val : ℤ) - 1 - 3 * l i) := rfl

@[simp, grind =]
theorem macdonaldA2WeylMat_apply {R : Type*} [DivisionRing R] (x y : R) (l : Fin 3 → ℤ)
    (i j : Fin 3) :
    macdonaldA2WeylMat x y l i j = (![x, 1, y⁻¹] j) ^ ((i.val : ℤ) - 1 - 3 * l i) := rfl

end LatticeDefs

/-! ### Part 2: Macdonald's $\mathrm{A}_2^{(1)}$ Theta Identity (Bilateral Character Form) -/

section MacdonaldChi

private lemma tri_ediv_two_nonneg (n : ℤ) : 0 ≤ n * (n - 1) / 2 := by
  have h : 0 ≤ n * (n - 1) := by
    have : n ≤ 0 ∨ 1 ≤ n := by omega
    rcases this with hn | hn <;> nlinarith
  omega

private lemma pent_ediv_two_nonneg (j : ℤ) : 0 ≤ j * (3 * j - 1) / 2 := by
  have h : 0 ≤ j * (3 * j - 1) := by
    have : j ≤ 0 ∨ 1 ≤ j := by omega
    rcases this with hj | hj <;> nlinarith
  omega

private lemma two_mul_pent_ediv_two (j : ℤ) : 2 * (j * (3 * j - 1) / 2) = j * (3 * j - 1) := by
  apply Int.mul_ediv_cancel'
  rcases Int.emod_two_eq_zero_or_one j with hj | hj
  · have h : j = 2 * (j / 2) := by omega
    exact ⟨(j / 2) * (3 * j - 1), by linear_combination (3 * j - 1) * h⟩
  · have h : 3 * j - 1 = 2 * ((3 * j - 1) / 2) := by omega
    exact ⟨j * ((3 * j - 1) / 2), by linear_combination j * h⟩

private lemma zpow_add_of_nonneg' {R : Type*} [DivisionRing R] (Q : R) {e₁ e₂ : ℤ}
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) :
    Q ^ (e₁ + e₂) = Q ^ e₁ * Q ^ e₂ := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h₁
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h₂
  rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]

private lemma neg_one_zpow_two_mul_add {R : Type*} [DivisionRing R] (k j : ℤ) :
    (-1 : R) ^ (2 * k + j) = (-1 : R) ^ j := by
  have h1 : (-1 : R) ≠ 0 := by norm_num
  rw [zpow_add₀ h1, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]

private lemma neg_one_zpow_two_mul_add_one_sub {R : Type*} [DivisionRing R] (k j : ℤ) :
    (-1 : R) ^ (2 * k + 1 - j) = -((-1 : R) ^ j) := by
  have h1 : (-1 : R) ≠ 0 := by norm_num
  have hinv : ((-1 : R) ^ j)⁻¹ = (-1 : R) ^ j := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [show 2 * k + 1 - j = 2 * k + (1 + -j) by ring, neg_one_zpow_two_mul_add,
    zpow_add₀ h1, zpow_one, zpow_neg, hinv, neg_one_mul]

private def natBoolEquivInt : ℕ × Bool ≃ ℤ where
  toFun p := if p.2 then (p.1 : ℤ) else Int.negSucc p.1
  invFun z := match z with
    | Int.ofNat n => (n, true)
    | Int.negSucc n => (n, false)
  left_inv := by rintro ⟨n, (_ | _)⟩ <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private def jtpSummand {R : Type*} [DivisionRing R] (Q w : R) (n : ℤ) : R :=
  (-1 : R) ^ n * Q ^ (n * (n - 1) / 2) * w ^ n

private def a2TripleReindex : (ℤ × ℤ) × ℤ ≃ (ℤ × ℤ) × ℤ where
  toFun p := ((p.1.1 - p.2, p.1.2 - p.2), p.2)
  invFun p := ((p.1.1 + p.2, p.1.2 + p.2), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma jtpSummand_triple_reindex {R : Type*} [Field R] (Q : R) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (a b c : ℤ) :
    jtpSummand Q x (a - c) * jtpSummand Q y (b - c) * jtpSummand Q (x * y) c =
      (-1 : R) ^ (a + b - c) *
        Q ^ ((a - c) * (a - c - 1) / 2 + (b - c) * (b - c - 1) / 2 + c * (c - 1) / 2) *
        x ^ a * y ^ b := by
  simp only [jtpSummand]
  have h1 : (-1 : R) ≠ 0 := by norm_num
  have hsign : (-1 : R) ^ (a - c) * (-1 : R) ^ (b - c) * (-1 : R) ^ c = (-1 : R) ^ (a + b - c) := by
    rw [← zpow_add₀ h1, ← zpow_add₀ h1]; congr 1; ring
  have hQpow :
      Q ^ ((a - c) * (a - c - 1) / 2) * Q ^ ((b - c) * (b - c - 1) / 2) * Q ^ (c * (c - 1) / 2) =
        Q ^ ((a - c) * (a - c - 1) / 2 + (b - c) * (b - c - 1) / 2 + c * (c - 1) / 2) := by
    rw [← zpow_add_of_nonneg' Q (tri_ediv_two_nonneg _) (tri_ediv_two_nonneg _),
      ← zpow_add_of_nonneg' Q (add_nonneg (tri_ediv_two_nonneg _) (tri_ediv_two_nonneg _))
        (tri_ediv_two_nonneg _)]
  have hxy : x ^ (a - c) * y ^ (b - c) * (x * y) ^ c = x ^ a * y ^ b := by
    rw [mul_zpow, zpow_sub₀ hx, zpow_sub₀ hy]
    field_simp [zpow_ne_zero c hx, zpow_ne_zero c hy]
  calc
    ((-1 : R) ^ (a - c) * Q ^ ((a - c) * (a - c - 1) / 2) * x ^ (a - c)) *
        ((-1 : R) ^ (b - c) * Q ^ ((b - c) * (b - c - 1) / 2) * y ^ (b - c)) *
        ((-1 : R) ^ c * Q ^ (c * (c - 1) / 2) * (x * y) ^ c)
      = ((-1 : R) ^ (a - c) * (-1 : R) ^ (b - c) * (-1 : R) ^ c) *
          (Q ^ ((a - c) * (a - c - 1) / 2) * Q ^ ((b - c) * (b - c - 1) / 2) *
            Q ^ (c * (c - 1) / 2)) *
          (x ^ (a - c) * y ^ (b - c) * (x * y) ^ c) := by ring
    _ = _ := by rw [hsign, hQpow, hxy]; ring

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Reflection symmetry $\theta_Q(Q / w) = \theta_Q(w)$ of `TauCeti.qTheta` for
$\lVert Q \rVert < 1$, $Q \ne 0$, and $w \ne 0$. -/
theorem qTheta_div_eq_qTheta {Q w : 𝕜} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hw : w ≠ 0) :
    TauCeti.qTheta Q (Q / w) = TauCeti.qTheta Q w := by
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hQ (Q / w),
    TauCeti.qTheta_eq_qPochhammerInf_mul hQ w,
    show Q * (Q / w)⁻¹ = w by field_simp [hQ0, hw], ← div_eq_mul_inv, mul_comm]

private lemma jtp_mul_qTheta {Q w : 𝕜} (hQ : ‖Q‖ < 1) (hw : w ≠ 0) :
    (∑' n : ℤ, jtpSummand Q w n) = TauCeti.qPochhammerInf Q Q * TauCeti.qTheta Q w := by
  dsimp only [jtpSummand]
  rw [QCalculus.tsum_jacobi_triple_product hQ hw, TauCeti.qTheta_eq_qPochhammerInf_mul hQ w,
    ← div_eq_mul_inv, mul_assoc]

private lemma summable_mul_norm_prod {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β ↦ f p.1 * g p.2 :=
  summable_mul_of_summable_norm
    (hf.congr fun a ↦ (Real.norm_of_nonneg (hf0 a)).symm)
    (hg.congr fun b ↦ (Real.norm_of_nonneg (hg0 b)).symm)

private lemma summable_norm_triple_reindex {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Summable fun p : (ℤ × ℤ) × ℤ ↦
      ‖jtpSummand Q x (p.1.1 - p.2) * jtpSummand Q y (p.1.2 - p.2) *
        jtpSummand Q (x * y) p.2‖ := by
  have hsx : Summable fun a : ℤ ↦ ‖jtpSummand Q x a‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ hx
  have hsy : Summable fun b : ℤ ↦ ‖jtpSummand Q y b‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ hy
  have hsxy : Summable fun c : ℤ ↦ ‖jtpSummand Q (x * y) c‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ (mul_ne_zero hx hy)
  have hxy : Summable fun q : ℤ × ℤ ↦ ‖jtpSummand Q x q.1 * jtpSummand Q y q.2‖ :=
    (summable_mul_norm_prod hsx hsy (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun q ↦ (norm_mul _ _).symm
  have hxyz : Summable fun p : (ℤ × ℤ) × ℤ ↦
      ‖jtpSummand Q x p.1.1 * jtpSummand Q y p.1.2 * jtpSummand Q (x * y) p.2‖ :=
    (summable_mul_norm_prod hxy hsxy (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  exact a2TripleReindex.summable_iff.mpr hxyz

private lemma inner_tsum_macdonaldA2 {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (a b : ℤ)
    (hsum : Summable fun c : ℤ ↦
      jtpSummand Q x (a - c) * jtpSummand Q y (b - c) * jtpSummand Q (x * y) c) :
    (∑' c : ℤ, jtpSummand Q x (a - c) * jtpSummand Q y (b - c) * jtpSummand Q (x * y) c) =
      TauCeti.qPochhammerInf Q Q * macdonaldA2Term Q x y (a, b) := by
  have hmod : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  let k : ℤ := (a + b) / 3
  rcases hmod with h0 | h1 | h2
  · have hb : b = 3 * k - a := by omega
    have hne2 : (a + b) % 3 ≠ 2 := by omega
    rw [← (Equiv.subLeft k).tsum_eq]
    have hterm :
        (fun j : ℤ ↦
          jtpSummand Q x (a - (Equiv.subLeft k j)) * jtpSummand Q y (b - (Equiv.subLeft k j)) *
            jtpSummand Q (x * y) (Equiv.subLeft k j)) =
        fun j : ℤ ↦
          (Q ^ macdonaldA2Exp a b * x ^ a * y ^ b) *
            ((-1 : 𝕜) ^ j * Q ^ (j * (3 * j - 1) / 2)) := by
      ext j
      change jtpSummand Q x (a - (k - j)) * jtpSummand Q y (b - (k - j)) *
          jtpSummand Q (x * y) (k - j) = _
      rw [jtpSummand_triple_reindex Q hx hy a b (k - j)]
      have hs : a + b - (k - j) = 2 * k + j := by omega
      have hexp :
          (a - (k - j)) * (a - (k - j) - 1) / 2 +
            (b - (k - j)) * (b - (k - j) - 1) / 2 +
            (k - j) * (k - j - 1) / 2 =
          macdonaldA2Exp a b + j * (3 * j - 1) / 2 := by
        have ht1 := two_mul_ediv_two (a - (k - j))
        have ht2 := two_mul_ediv_two (b - (k - j))
        have ht3 := two_mul_ediv_two (k - j)
        have hp := two_mul_pent_ediv_two j
        have hm := three_mul_macdonaldA2Exp hne2
        have h6 :
            6 * ((a - (k - j)) * (a - (k - j) - 1) / 2 +
              (b - (k - j)) * (b - (k - j) - 1) / 2 +
              (k - j) * (k - j - 1) / 2) =
            6 * (macdonaldA2Exp a b + j * (3 * j - 1) / 2) := by
          rw [hb] at ht2 hm ⊢
          linear_combination 3 * ht1 + 3 * ht2 + 3 * ht3 - 3 * hp - 2 * hm
        omega
      rw [hs, neg_one_zpow_two_mul_add, hexp,
        zpow_add_of_nonneg' Q (macdonaldA2Exp_nonneg_of_emod_ne_two hne2) (pent_ediv_two_nonneg j)]
      ring
    rw [hterm, tsum_mul_left, QCalculus.tsum_pentagonal_eq_qPochhammerInf hQ,
      macdonaldA2Term_mk, macdonaldA2Chi_of_emod_eq_zero h0, Int.cast_one, one_mul]
    ring
  · have hb : b = 3 * k + 1 - a := by omega
    have hne2 : (a + b) % 3 ≠ 2 := by omega
    rw [← (Equiv.addLeft k).tsum_eq]
    have hterm :
        (fun j : ℤ ↦
          jtpSummand Q x (a - (Equiv.addLeft k j)) * jtpSummand Q y (b - (Equiv.addLeft k j)) *
            jtpSummand Q (x * y) (Equiv.addLeft k j)) =
        fun j : ℤ ↦
          (-(Q ^ macdonaldA2Exp a b * x ^ a * y ^ b)) *
            ((-1 : 𝕜) ^ j * Q ^ (j * (3 * j - 1) / 2)) := by
      ext j
      change jtpSummand Q x (a - (k + j)) * jtpSummand Q y (b - (k + j)) *
          jtpSummand Q (x * y) (k + j) = _
      rw [jtpSummand_triple_reindex Q hx hy a b (k + j)]
      have hs : a + b - (k + j) = 2 * k + 1 - j := by omega
      have hexp :
          (a - (k + j)) * (a - (k + j) - 1) / 2 +
            (b - (k + j)) * (b - (k + j) - 1) / 2 +
            (k + j) * (k + j - 1) / 2 =
          macdonaldA2Exp a b + j * (3 * j - 1) / 2 := by
        have ht1 := two_mul_ediv_two (a - (k + j))
        have ht2 := two_mul_ediv_two (b - (k + j))
        have ht3 := two_mul_ediv_two (k + j)
        have hp := two_mul_pent_ediv_two j
        have hm := three_mul_macdonaldA2Exp hne2
        have h6 :
            6 * ((a - (k + j)) * (a - (k + j) - 1) / 2 +
              (b - (k + j)) * (b - (k + j) - 1) / 2 +
              (k + j) * (k + j - 1) / 2) =
            6 * (macdonaldA2Exp a b + j * (3 * j - 1) / 2) := by
          rw [hb] at ht2 hm ⊢
          linear_combination 3 * ht1 + 3 * ht2 + 3 * ht3 - 3 * hp - 2 * hm
        omega
      rw [hs, neg_one_zpow_two_mul_add_one_sub, hexp,
        zpow_add_of_nonneg' Q (macdonaldA2Exp_nonneg_of_emod_ne_two hne2) (pent_ediv_two_nonneg j)]
      ring
    rw [hterm, tsum_mul_left, QCalculus.tsum_pentagonal_eq_qPochhammerInf hQ,
      macdonaldA2Term_mk, macdonaldA2Chi_of_emod_eq_one h1, Int.cast_neg, Int.cast_one]
    ring
  · have hb : b = 3 * k + 2 - a := by omega
    rw [macdonaldA2Term_of_emod_eq_two Q x y (p := (a, b)) h2, mul_zero]
    let F : ℤ → 𝕜 := fun c ↦
      jtpSummand Q x (a - c) * jtpSummand Q y (b - c) * jtpSummand Q (x * y) c
    have hF_shift : Summable (fun d : ℤ ↦ F ((k + 1) + d)) :=
      hsum.comp_injective (add_right_injective (k + 1))
    have hanti : ∀ d : ℤ, F ((k + 1) + (-1 - d)) = -F ((k + 1) + d) := fun d ↦ by
      dsimp only [F]
      rw [jtpSummand_triple_reindex Q hx hy a b ((k + 1) + (-1 - d)),
        jtpSummand_triple_reindex Q hx hy a b ((k + 1) + d)]
      have hexp :
          (a - ((k + 1) + (-1 - d))) * (a - ((k + 1) + (-1 - d)) - 1) / 2 +
            (b - ((k + 1) + (-1 - d))) * (b - ((k + 1) + (-1 - d)) - 1) / 2 +
            ((k + 1) + (-1 - d)) * (((k + 1) + (-1 - d)) - 1) / 2 =
          (a - ((k + 1) + d)) * (a - ((k + 1) + d) - 1) / 2 +
            (b - ((k + 1) + d)) * (b - ((k + 1) + d) - 1) / 2 +
            ((k + 1) + d) * (((k + 1) + d) - 1) / 2 := by
        have ht1 := two_mul_ediv_two (a - ((k + 1) + (-1 - d)))
        have ht2 := two_mul_ediv_two (b - ((k + 1) + (-1 - d)))
        have ht3 := two_mul_ediv_two ((k + 1) + (-1 - d))
        have ht4 := two_mul_ediv_two (a - ((k + 1) + d))
        have ht5 := two_mul_ediv_two (b - ((k + 1) + d))
        have ht6 := two_mul_ediv_two ((k + 1) + d)
        have h2' :
            2 * ((a - ((k + 1) + (-1 - d))) * (a - ((k + 1) + (-1 - d)) - 1) / 2 +
              (b - ((k + 1) + (-1 - d))) * (b - ((k + 1) + (-1 - d)) - 1) / 2 +
              ((k + 1) + (-1 - d)) * (((k + 1) + (-1 - d)) - 1) / 2) =
            2 * ((a - ((k + 1) + d)) * (a - ((k + 1) + d) - 1) / 2 +
              (b - ((k + 1) + d)) * (b - ((k + 1) + d) - 1) / 2 +
              ((k + 1) + d) * (((k + 1) + d) - 1) / 2) := by
          rw [hb] at ht2 ht5 ⊢
          linear_combination ht1 + ht2 + ht3 - ht4 - ht5 - ht6
        omega
      have hsign :
          (-1 : 𝕜) ^ (a + b - ((k + 1) + (-1 - d))) =
            -((-1 : 𝕜) ^ (a + b - ((k + 1) + d))) := by
        have hs1 : a + b - ((k + 1) + (-1 - d)) = 2 * (k + 1) + d := by omega
        have hs2 : a + b - ((k + 1) + d) = 2 * k + 1 - d := by omega
        rw [hs1, hs2, neg_one_zpow_two_mul_add, neg_one_zpow_two_mul_add_one_sub, neg_neg]
      rw [hexp, hsign]
      ring
    let shiftEquiv : ℤ ≃ ℤ :=
      { toFun := fun d ↦ (k + 1) + d
        invFun := fun c ↦ c - (k + 1)
        left_inv := fun d ↦ by dsimp; omega
        right_inv := fun c ↦ by dsimp; omega }
    have hpair : Summable (fun p : ℕ × Bool ↦ F ((k + 1) + natBoolEquivInt p)) :=
      natBoolEquivInt.summable_iff.mpr hF_shift
    calc
      (∑' c : ℤ, F c) = ∑' d : ℤ, F ((k + 1) + d) := (shiftEquiv.tsum_eq F).symm
      _ = ∑' p : ℕ × Bool, F ((k + 1) + natBoolEquivInt p) :=
          (natBoolEquivInt.tsum_eq (fun d ↦ F ((k + 1) + d))).symm
      _ = ∑' n : ℕ, ∑' b : Bool, F ((k + 1) + natBoolEquivInt (n, b)) :=
          hpair.tsum_prod' fun _ ↦ .of_finite
      _ = ∑' _n : ℕ, (0 : 𝕜) := tsum_congr fun n ↦ by
          rw [tsum_fintype, Fintype.sum_bool]
          change F ((k + 1) + (n : ℤ)) + F ((k + 1) + Int.negSucc n) = 0
          rw [show Int.negSucc n = -1 - (n : ℤ) by omega, hanti (n : ℤ), add_neg_cancel]
      _ = 0 := tsum_zero

/-- Absolute summability of the bilateral $\mathrm{A}_2^{(1)}$ Macdonald theta series over
$\mathbb{Z} \times \mathbb{Z}$ for $\lVert Q \rVert < 1$, $x \ne 0$, and $y \ne 0$. -/
theorem summable_norm_macdonaldA2Term {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Summable fun p : ℤ × ℤ ↦ ‖macdonaldA2Term Q x y p‖ := by
  have hnorm_triple := summable_norm_triple_reindex hQ hx hy
  have hprod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_triple
  have hPne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hPpos : 0 < ‖TauCeti.qPochhammerInf Q Q‖ := norm_pos_iff.mpr hPne
  refine (hprod.2.mul_left ‖TauCeti.qPochhammerInf Q Q‖⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hinner_sum : Summable fun c : ℤ ↦
      jtpSummand Q x (p.1 - c) * jtpSummand Q y (p.2 - c) * jtpSummand Q (x * y) c :=
    (hprod.1 p).of_norm
  have heq := inner_tsum_macdonaldA2 hQ hx hy p.1 p.2 hinner_sum
  have hle : ‖TauCeti.qPochhammerInf Q Q‖ * ‖macdonaldA2Term Q x y p‖ ≤
      ∑' c : ℤ,
        ‖jtpSummand Q x (p.1 - c) * jtpSummand Q y (p.2 - c) * jtpSummand Q (x * y) c‖ := by
    rw [← norm_mul, ← heq]
    exact norm_tsum_le_tsum_norm (hprod.1 p)
  calc
    ‖macdonaldA2Term Q x y p‖
      = ‖TauCeti.qPochhammerInf Q Q‖⁻¹ *
          (‖TauCeti.qPochhammerInf Q Q‖ * ‖macdonaldA2Term Q x y p‖) := by
        rw [inv_mul_cancel_left₀ hPpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hPpos.le)

/-- Summability of `macdonaldA2Term Q x y` for $\lVert Q \rVert < 1$, $x \ne 0$, and $y \ne 0$. -/
theorem summable_macdonaldA2Term {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Summable (macdonaldA2Term Q x y) :=
  (summable_norm_macdonaldA2Term hQ hx hy).of_norm

/-- Macdonald's $\mathrm{A}_2^{(1)}$ theta identity in bilateral character-weighted lattice form
over any complete normed field `𝕜` (valid for all $\lVert Q \rVert < 1$ including $Q = 0$, and
nonzero $x, y$):
$\sum_{(a, b) \in \mathbb{Z}^2} \chi_3(a + b) Q^{(a^2 - a b + b^2 - a - b)/3} x^a y^b
= (Q; Q)_\infty^2 \theta_Q(x) \theta_Q(y) \theta_Q(x y)$. -/
theorem tsum_macdonaldA2_chi {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑' p : ℤ × ℤ, macdonaldA2Term Q x y p) =
      (TauCeti.qPochhammerInf Q Q) ^ 2 * TauCeti.qTheta Q x * TauCeti.qTheta Q y *
        TauCeti.qTheta Q (x * y) := by
  have hsx : Summable fun a : ℤ ↦ ‖jtpSummand Q x a‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ hx
  have hsy : Summable fun b : ℤ ↦ ‖jtpSummand Q y b‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ hy
  have hsxy : Summable fun c : ℤ ↦ ‖jtpSummand Q (x * y) c‖ :=
    QCalculus.summable_norm_jacobi_triple_product hQ (mul_ne_zero hx hy)
  have hxy_norm : Summable fun q : ℤ × ℤ ↦ ‖jtpSummand Q x q.1 * jtpSummand Q y q.2‖ :=
    (summable_mul_norm_prod hsx hsy (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun q ↦ (norm_mul _ _).symm
  have hre_norm := summable_norm_triple_reindex hQ hx hy
  have hre_prod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hre_norm
  have hprod_eq :
      (TauCeti.qPochhammerInf Q Q * TauCeti.qTheta Q x) *
        (TauCeti.qPochhammerInf Q Q * TauCeti.qTheta Q y) *
        (TauCeti.qPochhammerInf Q Q * TauCeti.qTheta Q (x * y)) =
      ∑' p : ℤ × ℤ, TauCeti.qPochhammerInf Q Q * macdonaldA2Term Q x y p := by
    rw [← jtp_mul_qTheta hQ hx, ← jtp_mul_qTheta hQ hy, ← jtp_mul_qTheta hQ (mul_ne_zero hx hy),
      tsum_mul_tsum_of_summable_norm hsx hsy, tsum_mul_tsum_of_summable_norm hxy_norm hsxy,
      ← a2TripleReindex.tsum_eq]
    exact hre_norm.of_norm.tsum_prod.trans
      (tsum_congr fun p ↦ inner_tsum_macdonaldA2 hQ hx hy p.1 p.2 (hre_prod.1 p).of_norm)
  rw [tsum_mul_left] at hprod_eq
  have hPne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  apply mul_left_cancel₀ hPne
  linear_combination -hprod_eq

/-- Symmetric three-factor $\theta_Q(Q / (x y))$ form of Macdonald's $\mathrm{A}_2^{(1)}$ bilateral
character identity for $\lVert Q \rVert < 1$, $Q \ne 0$, $x \ne 0$, and $y \ne 0$. -/
theorem tsum_macdonaldA2_chi_div {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (∑' p : ℤ × ℤ, macdonaldA2Term Q x y p) =
      (TauCeti.qPochhammerInf Q Q) ^ 2 * TauCeti.qTheta Q x * TauCeti.qTheta Q y *
        TauCeti.qTheta Q (Q / (x * y)) := by
  rw [qTheta_div_eq_qTheta hQ hQ0 (mul_ne_zero hx hy), tsum_macdonaldA2_chi hQ hx hy]

end MacdonaldChi

/-! ### Part 3: Macdonald's $\mathrm{A}_2^{(1)}$ Theta Identity (Weyl--Kac Determinant Form) -/

section MacdonaldDet

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ; decide

private def wVec (l₀ l₁ : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then -1 - 3 * l₀ else if i = 1 then -3 * l₁ else 1 + 3 * (l₀ + l₁)

@[simp] private lemma wVec_zero (l₀ l₁ : ℤ) : wVec l₀ l₁ 0 = -1 - 3 * l₀ := rfl

@[simp] private lemma wVec_one (l₀ l₁ : ℤ) : wVec l₀ l₁ 1 = -3 * l₁ := rfl

@[simp] private lemma wVec_two (l₀ l₁ : ℤ) : wVec l₀ l₁ 2 = 1 + 3 * (l₀ + l₁) := rfl

private lemma wVec_eq_sub_lVec (l₀ l₁ : ℤ) (i : Fin 3) :
    (i.val : ℤ) - 1 - 3 * A2Rational.lVec l₀ l₁ i = wVec l₀ l₁ i := by
  fin_cases i
  · simp
  · simp
  · simp; ring

private lemma weylBase_zero {R : Type*} [DivisionRing R] (x y : R) :
    (![x, 1, y⁻¹] : Fin 3 → R) 0 = x := rfl

private lemma weylBase_one {R : Type*} [DivisionRing R] (x y : R) :
    (![x, 1, y⁻¹] : Fin 3 → R) 1 = 1 := rfl

private lemma weylBase_two {R : Type*} [DivisionRing R] (x y : R) :
    (![x, 1, y⁻¹] : Fin 3 → R) 2 = y⁻¹ := rfl

private def orbitPair (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (wVec p.1 p.2 (σ.symm 0) + 1, 1 - wVec p.1 p.2 (σ.symm 2))

private lemma perm3_eval :
    (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧
    (1 : Equiv.Perm (Fin 3)) 2 = 2 ∧
    (1 : Equiv.Perm (Fin 3)).symm 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)).symm 2 = 2 ∧
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 ∧
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).symm 0 = 1 ∧
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).symm 2 = 2 ∧
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 ∧
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)).symm 0 = 0 ∧
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)).symm 2 = 1 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)).symm 0 = 2 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)).symm 2 = 0 ∧
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 ∧
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 ∧
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)).symm 0 = 2 ∧
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)).symm 2 = 1 ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)).symm 0 = 1 ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)).symm 2 = 0 := by decide

private lemma orbitPair_emod_ne_two (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) :
    ((orbitPair σ p).1 + (orbitPair σ p).2) % 3 ≠ 2 := by
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, wVec_two]; omega)

private def permOfMod (rA rB : ℤ) : Equiv.Perm (Fin 3) :=
  if rA = 0 ∧ rB = 0 then 1
  else if rA = 1 ∧ rB = 0 then Equiv.swap 0 1
  else if rA = 0 ∧ rB = 1 then Equiv.swap 1 2
  else if rA = 2 ∧ rB = 2 then Equiv.swap 0 2
  else if rA = 2 ∧ rB = 1 then Equiv.swap 0 1 * Equiv.swap 1 2
  else Equiv.swap 1 2 * Equiv.swap 0 1

private def nCoord (a b : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then a - 1 else if i = 1 then b - a else 1 - b

@[simp] private lemma nCoord_zero (a b : ℤ) : nCoord a b 0 = a - 1 := rfl

@[simp] private lemma nCoord_one (a b : ℤ) : nCoord a b 1 = b - a := rfl

@[simp] private lemma nCoord_two (a b : ℤ) : nCoord a b 2 = 1 - b := rfl

private def macdonaldOrbitEquiv :
    Equiv.Perm (Fin 3) × (ℤ × ℤ) ≃ {p : ℤ × ℤ // (p.1 + p.2) % 3 ≠ 2} where
  toFun q := ⟨orbitPair q.1 q.2, orbitPair_emod_ne_two q.1 q.2⟩
  invFun p :=
    let a := p.val.1
    let b := p.val.2
    let σ := permOfMod (a % 3) (b % 3)
    (σ, ((-1 - nCoord a b (σ 0)) / 3, (-nCoord a b (σ 1)) / 3))
  left_inv := by
    rintro ⟨σ, ⟨l₀, l₁⟩⟩
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have hA : (orbitPair 1 (l₀, l₁)).1 % 3 = 0 := by
        simp only [orbitPair, perm3_eval, wVec_zero]; omega
      have hB : (orbitPair 1 (l₀, l₁)).2 % 3 = 0 := by
        simp only [orbitPair, perm3_eval, wVec_two]; omega
      dsimp only
      rw [hA, hB, show permOfMod 0 0 = 1 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_two, nCoord_zero, nCoord_one]; omega)
    · have hA : (orbitPair (Equiv.swap 0 1) (l₀, l₁)).1 % 3 = 1 := by
        simp only [orbitPair, perm3_eval, wVec_one]; omega
      have hB : (orbitPair (Equiv.swap 0 1) (l₀, l₁)).2 % 3 = 0 := by
        simp only [orbitPair, perm3_eval, wVec_two]; omega
      dsimp only
      rw [hA, hB, show permOfMod 1 0 = Equiv.swap 0 1 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_one, wVec_two, nCoord_zero, nCoord_one]; omega)
    · have hA : (orbitPair (Equiv.swap 1 2) (l₀, l₁)).1 % 3 = 0 := by
        simp only [orbitPair, perm3_eval, wVec_zero]; omega
      have hB : (orbitPair (Equiv.swap 1 2) (l₀, l₁)).2 % 3 = 1 := by
        simp only [orbitPair, perm3_eval, wVec_one]; omega
      dsimp only
      rw [hA, hB, show permOfMod 0 1 = Equiv.swap 1 2 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, nCoord_zero, nCoord_two]; omega)
    · have hA : (orbitPair (Equiv.swap 0 2) (l₀, l₁)).1 % 3 = 2 := by
        simp only [orbitPair, perm3_eval, wVec_two]; omega
      have hB : (orbitPair (Equiv.swap 0 2) (l₀, l₁)).2 % 3 = 2 := by
        simp only [orbitPair, perm3_eval, wVec_zero]; omega
      dsimp only
      rw [hA, hB, show permOfMod 2 2 = Equiv.swap 0 2 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_two, nCoord_one, nCoord_two]; omega)
    · have hA : (orbitPair (Equiv.swap 0 1 * Equiv.swap 1 2) (l₀, l₁)).1 % 3 = 2 := by
        simp only [orbitPair, perm3_eval, wVec_two]; omega
      have hB : (orbitPair (Equiv.swap 0 1 * Equiv.swap 1 2) (l₀, l₁)).2 % 3 = 1 := by
        simp only [orbitPair, perm3_eval, wVec_one]; omega
      dsimp only
      rw [hA, hB, show permOfMod 2 1 = Equiv.swap 0 1 * Equiv.swap 1 2 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_one, wVec_two, nCoord_one, nCoord_two]; omega)
    · have hA : (orbitPair (Equiv.swap 1 2 * Equiv.swap 0 1) (l₀, l₁)).1 % 3 = 1 := by
        simp only [orbitPair, perm3_eval, wVec_one]; omega
      have hB : (orbitPair (Equiv.swap 1 2 * Equiv.swap 0 1) (l₀, l₁)).2 % 3 = 2 := by
        simp only [orbitPair, perm3_eval, wVec_zero]; omega
      dsimp only
      rw [hA, hB, show permOfMod 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 by rfl]
      ext1; · rfl
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, nCoord_zero, nCoord_two]; omega)
  right_inv := by
    rintro ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    have hcases :
        (a % 3 = 0 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 0) ∨
        (a % 3 = 0 ∧ b % 3 = 1) ∨ (a % 3 = 2 ∧ b % 3 = 2) ∨
        (a % 3 = 2 ∧ b % 3 = 1) ∨ (a % 3 = 1 ∧ b % 3 = 2) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · dsimp only; rw [ha, hb, show permOfMod 0 0 = 1 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_two, nCoord_zero, nCoord_one]; omega)
    · dsimp only; rw [ha, hb, show permOfMod 1 0 = Equiv.swap 0 1 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_one, wVec_two, nCoord_zero, nCoord_one]; omega)
    · dsimp only; rw [ha, hb, show permOfMod 0 1 = Equiv.swap 1 2 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, nCoord_zero, nCoord_two]; omega)
    · dsimp only; rw [ha, hb, show permOfMod 2 2 = Equiv.swap 0 2 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_two, nCoord_one, nCoord_two]; omega)
    · dsimp only; rw [ha, hb, show permOfMod 2 1 = Equiv.swap 0 1 * Equiv.swap 1 2 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_one, wVec_two, nCoord_one, nCoord_two]; omega)
    · dsimp only; rw [ha, hb, show permOfMod 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 by rfl]
      ext <;>
        (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, nCoord_zero, nCoord_two]; omega)

private lemma orbitPair_injective (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (orbitPair σ) := fun p₁ p₂ h ↦ by
  have heq : macdonaldOrbitEquiv (σ, p₁) = macdonaldOrbitEquiv (σ, p₂) := Subtype.ext h
  exact (Prod.mk.inj (macdonaldOrbitEquiv.injective heq)).2

private lemma perm3_sign :
    ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) = 1) ∧
    ((Equiv.Perm.sign (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : ℤ) = -1) ∧
    ((Equiv.Perm.sign (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : ℤ) = -1) ∧
    ((Equiv.Perm.sign (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : ℤ) = -1) ∧
    ((Equiv.Perm.sign (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : ℤ) = 1) ∧
    ((Equiv.Perm.sign (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : ℤ) = 1) := by decide

private lemma macdonaldA2Chi_orbitPair (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) :
    macdonaldA2Chi ((orbitPair σ p).1 + (orbitPair σ p).2) = (Equiv.Perm.sign σ : ℤ) := by
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [perm3_sign.1]; refine macdonaldA2Chi_of_emod_eq_zero ?_
    simp only [orbitPair, perm3_eval, wVec_zero, wVec_two]; omega
  · rw [perm3_sign.2.1]; refine macdonaldA2Chi_of_emod_eq_one ?_
    simp only [orbitPair, perm3_eval, wVec_one, wVec_two]; omega
  · rw [perm3_sign.2.2.1]; refine macdonaldA2Chi_of_emod_eq_one ?_
    simp only [orbitPair, perm3_eval, wVec_zero, wVec_one]; omega
  · rw [perm3_sign.2.2.2.1]; refine macdonaldA2Chi_of_emod_eq_one ?_
    simp only [orbitPair, perm3_eval, wVec_zero, wVec_two]; omega
  · rw [perm3_sign.2.2.2.2.1]; refine macdonaldA2Chi_of_emod_eq_zero ?_
    simp only [orbitPair, perm3_eval, wVec_one, wVec_two]; omega
  · rw [perm3_sign.2.2.2.2.2]; refine macdonaldA2Chi_of_emod_eq_zero ?_
    simp only [orbitPair, perm3_eval, wVec_zero, wVec_one]; omega

private lemma macdonaldA2Exp_orbitPair (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) :
    macdonaldA2Exp (orbitPair σ p).1 (orbitPair σ p).2 = a2LatticeQuad p.1 p.2 := by
  have h3 := three_mul_macdonaldA2Exp (orbitPair_emod_ne_two σ p)
  have hdiff :
      3 * macdonaldA2Exp (orbitPair σ p).1 (orbitPair σ p).2 =
        3 * a2LatticeQuad p.1 p.2 := by
    rw [h3, a2LatticeQuad_def]
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [orbitPair, perm3_eval, wVec_zero, wVec_one, wVec_two]; ring)
  omega

private lemma macdonaldA2Term_orbitPair {R : Type*} [Field R] (Q : R) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) :
    macdonaldA2Term Q x y (orbitPair σ p) =
      Q ^ a2LatticeQuad p.1 p.2 * x * y *
        (((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ i : Fin 3, macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2) i (σ i)) := by
  rw [macdonaldA2Term_def, macdonaldA2Chi_orbitPair, macdonaldA2Exp_orbitPair]
  have hxy :
      x ^ (orbitPair σ p).1 * y ^ (orbitPair σ p).2 =
        x * y * ∏ i : Fin 3, macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2) i (σ i) := by
    simp_rw [macdonaldA2WeylMat_apply, wVec_eq_sub_lVec]
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [orbitPair, Fin.prod_univ_three, perm3_eval, wVec_zero, wVec_one, wVec_two,
        weylBase_zero, weylBase_one, weylBase_two, one_zpow, inv_zpow]
      rw [zpow_add₀ hx, zpow_one, zpow_sub₀ hy, zpow_one]
      field_simp [zpow_ne_zero _ hx, zpow_ne_zero _ hy]
  calc
    ((Equiv.Perm.sign σ : ℤ) : R) * Q ^ a2LatticeQuad p.1 p.2 *
        x ^ (orbitPair σ p).1 * y ^ (orbitPair σ p).2
      = ((Equiv.Perm.sign σ : ℤ) : R) * Q ^ a2LatticeQuad p.1 p.2 *
          (x ^ (orbitPair σ p).1 * y ^ (orbitPair σ p).2) := by ring
    _ = _ := by rw [hxy]; ring

private lemma sum_orbitPair_eq_weylMat_det {R : Type*} [Field R] (Q : R) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : ℤ × ℤ) :
    (∑ σ : Equiv.Perm (Fin 3), macdonaldA2Term Q x y (orbitPair σ p)) =
      Q ^ a2LatticeQuad p.1 p.2 * x * y *
        (macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [macdonaldA2Term_orbitPair Q hx hy σ p]
  simp only [Matrix.transpose_apply]

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the $3 \times 3$ Weyl--Kac determinant lattice series for
$\lVert Q \rVert < 1$, $x \ne 0$, and $y \ne 0$. -/
theorem summable_norm_macdonaldA2_det {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    Summable fun p : ℤ × ℤ ↦
      ‖Q ^ a2LatticeQuad p.1 p.2 * x * y *
        (macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2)).det‖ := by
  have hsum_σ : ∀ σ : Equiv.Perm (Fin 3),
      Summable fun p : ℤ × ℤ ↦ ‖macdonaldA2Term Q x y (orbitPair σ p)‖ := fun σ ↦
    (summable_norm_macdonaldA2Term hQ hx hy).comp_injective (orbitPair_injective σ)
  refine (summable_sum fun σ (_ : σ ∈ Finset.univ) ↦ hsum_σ σ).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [← sum_orbitPair_eq_weylMat_det Q hx hy p]
  exact norm_sum_le _ _

/-- Macdonald's $\mathrm{A}_2^{(1)}$ theta identity in $3 \times 3$ Weyl--Kac determinant form over
any complete normed field `𝕜` (valid for all $\lVert Q \rVert < 1$ including $Q = 0$, and nonzero
$x, y$). -/
theorem tsum_macdonaldA2_det {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑' p : ℤ × ℤ,
        Q ^ a2LatticeQuad p.1 p.2 * x * y *
          (macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2)).det) =
      (TauCeti.qPochhammerInf Q Q) ^ 2 * TauCeti.qTheta Q x * TauCeti.qTheta Q y *
        TauCeti.qTheta Q (x * y) := by
  rw [← tsum_macdonaldA2_chi hQ hx hy]
  have hsupp : Function.support (macdonaldA2Term Q x y) ⊆ {p : ℤ × ℤ | (p.1 + p.2) % 3 ≠ 2} := by
    intro p hp h2
    exact hp (macdonaldA2Term_of_emod_eq_two Q x y h2)
  have hsub_norm : Summable fun q : {p : ℤ × ℤ // (p.1 + p.2) % 3 ≠ 2} ↦
      ‖macdonaldA2Term Q x y q.val‖ :=
    (summable_norm_macdonaldA2Term hQ hx hy).subtype _
  have horb_norm : Summable fun r : (ℤ × ℤ) × Equiv.Perm (Fin 3) ↦
      ‖macdonaldA2Term Q x y (orbitPair r.2 r.1)‖ := by
    have h1 : Summable fun r : Equiv.Perm (Fin 3) × (ℤ × ℤ) ↦
        ‖macdonaldA2Term Q x y (orbitPair r.1 r.2)‖ :=
      macdonaldOrbitEquiv.summable_iff.mpr hsub_norm
    exact (Equiv.prodComm (ℤ × ℤ) (Equiv.Perm (Fin 3))).summable_iff.mpr h1
  calc
    (∑' p : ℤ × ℤ,
        Q ^ a2LatticeQuad p.1 p.2 * x * y *
          (macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2)).det)
      = ∑' p : ℤ × ℤ, ∑ σ : Equiv.Perm (Fin 3), macdonaldA2Term Q x y (orbitPair σ p) :=
        tsum_congr fun p ↦ (sum_orbitPair_eq_weylMat_det Q hx hy p).symm
    _ = ∑' p : ℤ × ℤ, ∑' σ : Equiv.Perm (Fin 3), macdonaldA2Term Q x y (orbitPair σ p) :=
        tsum_congr fun _ ↦ (tsum_fintype _).symm
    _ = ∑' r : (ℤ × ℤ) × Equiv.Perm (Fin 3), macdonaldA2Term Q x y (orbitPair r.2 r.1) :=
        (horb_norm.of_norm.tsum_prod' fun _ ↦ .of_finite).symm
    _ = ∑' r : Equiv.Perm (Fin 3) × (ℤ × ℤ), macdonaldA2Term Q x y (orbitPair r.1 r.2) :=
        (Equiv.prodComm (ℤ × ℤ) (Equiv.Perm (Fin 3))).tsum_eq
          (fun r : Equiv.Perm (Fin 3) × (ℤ × ℤ) ↦
            macdonaldA2Term Q x y (orbitPair r.1 r.2))
    _ = ∑' q : {p : ℤ × ℤ // (p.1 + p.2) % 3 ≠ 2}, macdonaldA2Term Q x y q.val :=
        macdonaldOrbitEquiv.tsum_eq (fun q ↦ macdonaldA2Term Q x y q.val)
    _ = ∑' p : ℤ × ℤ, macdonaldA2Term Q x y p :=
        tsum_subtype_eq_of_support_subset hsupp

/-- Symmetric $\theta_Q(Q / (x y))$ form of the $3 \times 3$ Weyl--Kac determinant
$\mathrm{A}_2^{(1)}$ Macdonald identity for $\lVert Q \rVert < 1$, $Q \ne 0$, $x \ne 0$, and
$y \ne 0$. -/
theorem tsum_macdonaldA2_det_div {Q x y : 𝕜} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (∑' p : ℤ × ℤ,
        Q ^ a2LatticeQuad p.1 p.2 * x * y *
          (macdonaldA2WeylMat x y (A2Rational.lVec p.1 p.2)).det) =
      (TauCeti.qPochhammerInf Q Q) ^ 2 * TauCeti.qTheta Q x * TauCeti.qTheta Q y *
        TauCeti.qTheta Q (Q / (x * y)) := by
  rw [qTheta_div_eq_qTheta hQ hQ0 (mul_ne_zero hx hy), tsum_macdonaldA2_det hQ hx hy]

end MacdonaldDet

/-! ### Part 4: Rank-Three Gessel--Krattenthaler $N \to \infty$ Limit -/

section RankThreeLimit

/-- Infinite-limit $3 \times 3$ matrix of the rank-$3$ Gessel--Krattenthaler determinant formula,
with $(i, j)$ entry $q^{(\rho_i - \rho_j)(3 l_i - (i + 1))}$. -/
@[expose]
def gkRank3LimMat {K : Type*} [Field K] (q : K) (ρ l : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1)))

/-- Explicit unfolding of `QSeries.gkRank3LimMat`. -/
theorem gkRank3LimMat_def {K : Type*} [Field K] (q : K) (ρ l : Fin 3 → ℤ) :
    gkRank3LimMat q ρ l =
      Matrix.of fun i j ↦ q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1))) := rfl

@[simp, grind =]
theorem gkRank3LimMat_apply {K : Type*} [Field K] (q : K) (ρ l : Fin 3 → ℤ) (i j : Fin 3) :
    gkRank3LimMat q ρ l i j = q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1))) := rfl

private lemma gkRank3LimMat_prod_eq_weylMat {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (c₀ c₁ c₂ : ℕ) (σ : Equiv.Perm (Fin 3)) (p : ℤ × ℤ) :
    q ^ A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ) (A2Rational.profileRho c₁ c₂)
          (A2Rational.lVec p.1 p.2) *
        (∏ i : Fin 3,
          gkRank3LimMat q (A2Rational.profileRho c₁ c₂) (A2Rational.lVec p.1 p.2) i (σ i)) =
      (q ^ (c₀ + c₁ + c₂ + 3)) ^ a2LatticeQuad p.1 p.2 * q ^ (c₁ + 1) * q ^ (c₂ + 1) *
        ∏ i : Fin 3,
          macdonaldA2WeylMat (q ^ (c₁ + 1)) (q ^ (c₂ + 1)) (A2Rational.lVec p.1 p.2) i (σ i) := by
  rw [prefExp_eq_a2LatticeQuad]
  simp_rw [gkRank3LimMat_apply, macdonaldA2WeylMat_apply, wVec_eq_sub_lVec,
    ← zpow_natCast q (c₀ + c₁ + c₂ + 3), ← zpow_natCast q (c₁ + 1), ← zpow_natCast q (c₂ + 1)]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Fin.prod_univ_three, perm3_eval, A2Rational.lVec_zero, A2Rational.lVec_one,
      A2Rational.lVec_two, A2Rational.profileRho_zero, A2Rational.profileRho_one,
      A2Rational.profileRho_two, wVec_zero, wVec_one, wVec_two, Fin.val_zero, Fin.val_one,
      Fin.val_two, weylBase_zero, weylBase_one, weylBase_two]
    simp only [one_zpow, mul_one, one_mul, ← zpow_neg, ← zpow_mul, ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring

private lemma gkRank3LimMat_det_eq_weylMat_det {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (c₀ c₁ c₂ : ℕ) (p : ℤ × ℤ) :
    q ^ A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ) (A2Rational.profileRho c₁ c₂)
          (A2Rational.lVec p.1 p.2) *
        (gkRank3LimMat q (A2Rational.profileRho c₁ c₂) (A2Rational.lVec p.1 p.2)).det =
      (q ^ (c₀ + c₁ + c₂ + 3)) ^ a2LatticeQuad p.1 p.2 * q ^ (c₁ + 1) * q ^ (c₂ + 1) *
        (macdonaldA2WeylMat (q ^ (c₁ + 1)) (q ^ (c₂ + 1)) (A2Rational.lVec p.1 p.2)).det := by
  rw [← Matrix.det_transpose (gkRank3LimMat _ _ _), Matrix.det_apply',
    ← Matrix.det_transpose (macdonaldA2WeylMat _ _ _), Matrix.det_apply',
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply]
  change q ^ _ * (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin 3, _) =
    _ * (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin 3, _)
  have h := gkRank3LimMat_prod_eq_weylMat hq0 c₀ c₁ c₂ σ p
  linear_combination ((Equiv.Perm.sign σ : ℤ) : K) * h

/-- Exact evaluation of the infinite rank-$3$ determinant lattice sum via Macdonald's
$\mathrm{A}_2^{(1)}$ theta identity for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem tsum_gkRank3LimMat_det {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c₀ c₁ c₂ : ℕ) :
    (∑' p : ℤ × ℤ,
        q ^ A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ) (A2Rational.profileRho c₁ c₂)
              (A2Rational.lVec p.1 p.2) *
          (gkRank3LimMat q (A2Rational.profileRho c₁ c₂) (A2Rational.lVec p.1 p.2)).det) =
      (TauCeti.qPochhammerInf (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₀ + c₁ + c₂ + 3))) ^ 2 *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₀ + 1)) *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₁ + 1)) *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₂ + 1)) := by
  have hQ : ‖q ^ (c₀ + c₁ + c₂ + 3)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
  have hQ0 : q ^ (c₀ + c₁ + c₂ + 3) ≠ 0 := pow_ne_zero _ hq0
  have hx : q ^ (c₁ + 1) ≠ 0 := pow_ne_zero _ hq0
  have hy : q ^ (c₂ + 1) ≠ 0 := pow_ne_zero _ hq0
  have hdiv : q ^ (c₀ + c₁ + c₂ + 3) / (q ^ (c₁ + 1) * q ^ (c₂ + 1)) = q ^ (c₀ + 1) := by
    rw [← pow_add, show c₀ + c₁ + c₂ + 3 = (c₀ + 1) + (c₁ + 1 + (c₂ + 1)) by omega, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq0)
  calc
    (∑' p : ℤ × ℤ,
        q ^ A2Rational.prefExp ((c₀ + c₁ + c₂ : ℕ) : ℤ) (A2Rational.profileRho c₁ c₂)
              (A2Rational.lVec p.1 p.2) *
          (gkRank3LimMat q (A2Rational.profileRho c₁ c₂) (A2Rational.lVec p.1 p.2)).det)
      = ∑' p : ℤ × ℤ,
          (q ^ (c₀ + c₁ + c₂ + 3)) ^ a2LatticeQuad p.1 p.2 * q ^ (c₁ + 1) * q ^ (c₂ + 1) *
            (macdonaldA2WeylMat (q ^ (c₁ + 1)) (q ^ (c₂ + 1)) (A2Rational.lVec p.1 p.2)).det :=
        tsum_congr (gkRank3LimMat_det_eq_weylMat_det hq0 c₀ c₁ c₂)
    _ = (TauCeti.qPochhammerInf (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₀ + c₁ + c₂ + 3))) ^ 2 *
          TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₁ + 1)) *
          TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₂ + 1)) *
          TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3))
            (q ^ (c₀ + c₁ + c₂ + 3) / (q ^ (c₁ + 1) * q ^ (c₂ + 1))) :=
        tsum_macdonaldA2_det_div hQ hQ0 hx hy
    _ = _ := by rw [hdiv]; ring

private lemma gkRank3InfMat_det_eq_zero_of_outside (q : ℂ) (ρ : Fin 3 → ℤ) (N : ℕ)
    {p : ℤ × ℤ}
    (hout : p ∉ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2) ×ˢ
      Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2)) :
    (PaperLib.CylindricPartition.gkRank3InfMat q ρ N (A2Rational.lVec p.1 p.2)).det = 0 := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hout
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  set l := A2Rational.lVec p.1 p.2
  have hl_sum : l 0 + l 1 + l 2 = 0 := A2Rational.lVec_sum p.1 p.2
  have ⟨i, hi⟩ : ∃ i : Fin 3, (N : ℤ) - 3 * l i + (i.val : ℤ) - ((σ i).val : ℤ) < 0 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have s0 := (σ 0).isLt; have s1 := (σ 1).isLt; have s2 := (σ 2).isLt
    have hl0 : l 0 = p.1 := rfl
    have hl1 : l 1 = p.2 := rfl
    exact hout ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hzero : (PaperLib.CylindricPartition.gkRank3InfMat q ρ N l).transpose (σ i) i = 0 := by
    simp only [Matrix.transpose_apply, PaperLib.CylindricPartition.gkRank3InfMat_apply,
      A2Bailey.invQPoch_of_neg q hi, mul_zero]
  rw [Finset.prod_eq_zero (f := fun j ↦
      (PaperLib.CylindricPartition.gkRank3InfMat q ρ N l).transpose (σ j) j)
    (Finset.mem_univ i) hzero]
  simp

private lemma gkBounded_zero_base {r : ℕ} [NeZero r] (c : Fin r → ℕ) (N : ℕ) :
    PaperLib.CylindricPartition.gkBounded c N 0 = 1 := by
  rw [PaperLib.CylindricPartition.gkBounded_def, tsum_eq_single 0]
  · rw [pow_zero, mul_one, PaperLib.CylindricPartition.gkBoundedCount_eq_sum_gkCount,
      Finset.sum_eq_single 0]
    · simp [PaperLib.CylindricPartition.gkCount_zero_maxPart]
    · intro m _ hm
      simp [PaperLib.CylindricPartition.gkCount_eq_zero_of_size_lt_maxPart c
        (Nat.pos_of_ne_zero hm)]
    · simp
  · intro n hn
    rw [zero_pow hn, mul_zero]

private lemma tendsto_finset_sum_complex {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_prod_complex {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s hi ih =>
    simp_rw [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- Analytic $N \to \infty$ limit of the rank-$3$ bounded cylindric partition generating function
`PaperLib.CylindricPartition.gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q` on the open complex unit
disk $\lVert q \rVert < 1$: converges to
$\frac{(q^{c_0+c_1+c_2+3}; q^{c_0+c_1+c_2+3})_\infty^2}{(q; q)_\infty^3}
\theta_{q^{c_0+c_1+c_2+3}}(q^{c_0+1}) \theta_{q^{c_0+c_1+c_2+3}}(q^{c_1+1})
\theta_{q^{c_0+c_1+c_2+3}}(q^{c_2+1})$. -/
theorem tendsto_gkBounded_rank3 {q : ℂ} (hq : ‖q‖ < 1) (c₀ c₁ c₂ : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ PaperLib.CylindricPartition.gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₀ + c₁ + c₂ + 3))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 3 *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₀ + 1)) *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₁ + 1)) *
        TauCeti.qTheta (q ^ (c₀ + c₁ + c₂ + 3)) (q ^ (c₂ + 1)))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hθ0 : TauCeti.qTheta (0 : ℂ) 0 = 1 := by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul (by norm_num : ‖(0 : ℂ)‖ < 1) 0, zero_mul,
        TauCeti.qPochhammerInf_zero_left, mul_one]
    simp_rw [gkBounded_zero_base]
    rw [zero_pow (by positivity), zero_pow (by positivity), zero_pow (by positivity),
      zero_pow (by positivity), TauCeti.qPochhammerInf_zero_left, hθ0]
    norm_num
  · have hne_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hne_inf3 : (TauCeti.qPochhammerInf q q) ^ 3 ≠ 0 := pow_ne_zero 3 hne_inf
    set d : ℤ := ((c₀ + c₁ + c₂ : ℕ) : ℤ)
    set ρ : Fin 3 → ℤ := A2Rational.profileRho c₁ c₂
    let Q : ℂ := q ^ (c₀ + c₁ + c₂ + 3)
    let x : ℂ := q ^ (c₁ + 1)
    let y : ℂ := q ^ (c₂ + 1)
    have hQ : ‖Q‖ < 1 := by
      dsimp only [Q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
    have hx : x ≠ 0 := pow_ne_zero _ hq0
    have hy : y ≠ 0 := pow_ne_zero _ hq0
    obtain ⟨C, _, hCpos, _, hC_inv, _⟩ := WarnaarSums.exists_qPoch_qBinom_bounds hq
    have hinv_bound : ∀ z : ℤ, ‖A2Bailey.invQPoch q z‖ ≤ C := fun z ↦ by
      by_cases hz : 0 ≤ z
      · rw [A2Bailey.invQPoch_of_nonneg q hz]; exact hC_inv z.toNat
      · rw [A2Bailey.invQPoch_of_neg q (not_le.mp hz), norm_zero]; exact hCpos.le
    have hinv_shift : ∀ s : ℤ,
        Filter.Tendsto (fun N : ℕ ↦ A2Bailey.invQPoch q ((N : ℤ) + s))
          Filter.atTop (nhds (TauCeti.qPochhammerInf q q)⁻¹) := fun s ↦ by
      let m₀ : ℕ := s.natAbs
      have hshift := (TauCeti.tendsto_qPochhammer hq q).comp
        (Filter.tendsto_add_atTop_nat (s + (m₀ : ℤ)).toNat)
      have hsub := (hshift.comp (Filter.tendsto_sub_atTop_nat m₀)).inv₀ hne_inf
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop m₀] with N hN
      dsimp only [Function.comp_def]
      rw [A2Bailey.invQPoch_of_nonneg q (by omega)]
      congr 2; omega
    let F : ℕ → ℤ × ℤ → ℂ := fun N p ↦
      (TauCeti.qPochhammerInf q q) ^ 3 *
        (q ^ A2Rational.prefExp d ρ (A2Rational.lVec p.1 p.2) *
          (PaperLib.CylindricPartition.gkRank3InfMat q ρ N (A2Rational.lVec p.1 p.2)).det)
    let G : ℤ × ℤ → ℂ := fun p ↦
      q ^ A2Rational.prefExp d ρ (A2Rational.lVec p.1 p.2) *
        (gkRank3LimMat q ρ (A2Rational.lVec p.1 p.2)).det
    let bound : ℤ × ℤ → ℝ := fun p ↦
      ‖TauCeti.qPochhammerInf q q‖ ^ 3 * C ^ 3 *
        ∑ σ : Equiv.Perm (Fin 3), ‖macdonaldA2Term Q x y (orbitPair σ p)‖
    have hbound_sum : Summable bound := by
      refine (summable_sum fun σ (_ : σ ∈ Finset.univ) ↦
        (summable_norm_macdonaldA2Term hQ hx hy).comp_injective (orbitPair_injective σ)).mul_left _
    have hF_lim : ∀ p : ℤ × ℤ, Filter.Tendsto (fun N ↦ F N p) Filter.atTop (nhds (G p)) := by
      intro p
      set l := A2Rational.lVec p.1 p.2
      have hdet :
          Filter.Tendsto
            (fun N : ℕ ↦
              (TauCeti.qPochhammerInf q q) ^ 3 *
                (PaperLib.CylindricPartition.gkRank3InfMat q ρ N l).det)
            Filter.atTop (nhds (gkRank3LimMat q ρ l).det) := by
        simp_rw [← Matrix.det_transpose (PaperLib.CylindricPartition.gkRank3InfMat q ρ _ l),
          ← Matrix.det_transpose (gkRank3LimMat q ρ l), Matrix.det_apply', Finset.mul_sum]
        refine tendsto_finset_sum_complex _ fun σ _ ↦ ?_
        simp only [Matrix.transpose_apply]
        change Filter.Tendsto
          (fun N : ℕ ↦ (TauCeti.qPochhammerInf q q) ^ 3 *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ i : Fin 3, PaperLib.CylindricPartition.gkRank3InfMat q ρ N l i (σ i)))
          Filter.atTop
          (nhds (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 3, gkRank3LimMat q ρ l i (σ i)))
        have hprod :
            Filter.Tendsto
              (fun N : ℕ ↦ ∏ i : Fin 3, PaperLib.CylindricPartition.gkRank3InfMat q ρ N l i (σ i))
              Filter.atTop
              (nhds (((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 *
                ∏ i : Fin 3, gkRank3LimMat q ρ l i (σ i))) := by
          have hp := tendsto_finset_prod_complex
            (f := fun i N ↦ PaperLib.CylindricPartition.gkRank3InfMat q ρ N l i (σ i))
            Finset.univ fun i _ ↦ by
              simp only [PaperLib.CylindricPartition.gkRank3InfMat_apply]
              exact ((hinv_shift (-3 * l i + (i.val : ℤ) - ((σ i).val : ℤ))).const_mul
                (q ^ ((ρ i - ρ (σ i)) * (3 * l i - ((i.val : ℤ) + 1))))).congr
                fun N ↦ by congr 2; omega
          refine hp.trans (le_of_eq (congrArg nhds ?_))
          simp only [gkRank3LimMat_apply, Fin.prod_univ_three]
          ring
        have hsmul := (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).const_mul
          ((TauCeti.qPochhammerInf q q) ^ 3)
        have hcancel :
            (TauCeti.qPochhammerInf q q) ^ 3 * ((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hne_inf, one_pow]
        have heq_lim :
            (TauCeti.qPochhammerInf q q) ^ 3 *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                (((TauCeti.qPochhammerInf q q)⁻¹) ^ 3 *
                  ∏ i : Fin 3, gkRank3LimMat q ρ l i (σ i))) =
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 3, gkRank3LimMat q ρ l i (σ i) := by
          linear_combination
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 3, gkRank3LimMat q ρ l i (σ i)) * hcancel
        rw [heq_lim] at hsmul
        exact hsmul
      exact (hdet.const_mul (q ^ A2Rational.prefExp d ρ l)).congr fun N ↦ by dsimp [F]; ring
    have hF_le : ∀ᶠ N in Filter.atTop, ∀ p : ℤ × ℤ, ‖F N p‖ ≤ bound p := by
      refine Filter.Eventually.of_forall fun N p ↦ ?_
      dsimp only [F, bound]
      rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simp only [Matrix.transpose_apply, PaperLib.CylindricPartition.gkRank3InfMat_apply,
        Finset.prod_mul_distrib]
      have hterm_eq :
          q ^ A2Rational.prefExp d ρ (A2Rational.lVec p.1 p.2) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ i : Fin 3,
                q ^ ((ρ i - ρ (σ i)) * (3 * A2Rational.lVec p.1 p.2 i - ((i.val : ℤ) + 1)))) =
          macdonaldA2Term Q x y (orbitPair σ p) := by
        rw [macdonaldA2Term_orbitPair Q hx hy σ p]
        dsimp only [Q, x, y, d, ρ]
        have hlim := gkRank3LimMat_prod_eq_weylMat hq0 c₀ c₁ c₂ σ p
        simp only [gkRank3LimMat_apply] at hlim
        linear_combination ((Equiv.Perm.sign σ : ℤ) : ℂ) * hlim
      change ‖(TauCeti.qPochhammerInf q q) ^ 3 *
          (q ^ A2Rational.prefExp d ρ (A2Rational.lVec p.1 p.2) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((∏ i : Fin 3,
                  q ^ ((ρ i - ρ (σ i)) * (3 * A2Rational.lVec p.1 p.2 i - ((i.val : ℤ) + 1)))) *
                ∏ i : Fin 3,
                  A2Bailey.invQPoch q
                    ((N : ℤ) - 3 * A2Rational.lVec p.1 p.2 i + (i.val : ℤ) -
                      ((σ i).val : ℤ)))))‖ ≤ _
      have hrew :
          (TauCeti.qPochhammerInf q q) ^ 3 *
            (q ^ A2Rational.prefExp d ρ (A2Rational.lVec p.1 p.2) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ((∏ i : Fin 3,
                    q ^ ((ρ i - ρ (σ i)) * (3 * A2Rational.lVec p.1 p.2 i - ((i.val : ℤ) + 1)))) *
                  ∏ i : Fin 3,
                    A2Bailey.invQPoch q
                      ((N : ℤ) - 3 * A2Rational.lVec p.1 p.2 i + (i.val : ℤ) -
                        ((σ i).val : ℤ))))) =
          (TauCeti.qPochhammerInf q q) ^ 3 *
            (∏ i : Fin 3,
              A2Bailey.invQPoch q
                ((N : ℤ) - 3 * A2Rational.lVec p.1 p.2 i + (i.val : ℤ) - ((σ i).val : ℤ))) *
            macdonaldA2Term Q x y (orbitPair σ p) := by
        rw [← hterm_eq]; ring
      rw [hrew, norm_mul, norm_mul, norm_pow]
      have hprod_le :
          ‖∏ i : Fin 3,
              A2Bailey.invQPoch q
                ((N : ℤ) - 3 * A2Rational.lVec p.1 p.2 i + (i.val : ℤ) - ((σ i).val : ℤ))‖ ≤
            C ^ 3 := by
        rw [Fin.prod_univ_three, norm_mul, norm_mul, show C ^ 3 = C * C * C by ring]
        exact mul_le_mul
          (mul_le_mul (hinv_bound _) (hinv_bound _) (norm_nonneg _) hCpos.le)
          (hinv_bound _) (norm_nonneg _) (mul_nonneg hCpos.le hCpos.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (norm_nonneg _) 3))
        (norm_nonneg _)
    have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hF_lim hF_le
    have hF_tsum : ∀ N : ℕ,
        (∑' p : ℤ × ℤ, F N p) =
          (TauCeti.qPochhammerInf q q) ^ 3 *
            PaperLib.CylindricPartition.gkBounded (![c₀, c₁, c₂] : Fin 3 → ℕ) N q := fun N ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2) ×ˢ
          Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2))]
      · rw [Finset.sum_product,
        PaperLib.CylindricPartition.gkBounded_rank3_eq_det hq0 hq c₀ c₁ c₂ N,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun l₀ _ ↦ by rw [Finset.mul_sum]
      · intro p hp
        dsimp only [F]
        rw [gkRank3InfMat_det_eq_zero_of_outside q ρ N hp, mul_zero, mul_zero]
    simp_rw [hF_tsum] at htannery
    rw [show (∑' p : ℤ × ℤ, G p) = _ from tsum_gkRank3LimMat_det hq0 hq c₀ c₁ c₂] at htannery
    have hdiv := htannery.const_mul ((TauCeti.qPochhammerInf q q) ^ 3)⁻¹
    refine (hdiv.congr fun N ↦ inv_mul_cancel_left₀ hne_inf3 _).trans
      (le_of_eq (congrArg nhds ?_))
    field_simp [hne_inf3]

/-- Specialization of `tendsto_gkBounded_rank3` to the zero profile `c = (0, 0, 0)`: since every
cylindric partition of profile `(0, 0, 0)` has three identical rows, the $N \to \infty$ limit
simplifies via cubic $q$-Pochhammer splitting to $(q^3; q^3)_\infty^{-1}$. -/
theorem tendsto_gkBounded_rank3_zeros {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ PaperLib.CylindricPartition.gkBounded (![0, 0, 0] : Fin 3 → ℕ) N q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))⁻¹)) := by
  have ht := tendsto_gkBounded_rank3 hq 0 0 0
  simp only [zero_add, pow_one] at ht
  refine ht.trans (le_of_eq (congrArg nhds ?_))
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne_q3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  by_cases hq0 : q = 0
  · subst hq0
    have hθ0 : TauCeti.qTheta (0 : ℂ) 0 = 1 := by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul (by norm_num : ‖(0 : ℂ)‖ < 1) 0, zero_mul,
        TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [zero_pow (by norm_num), TauCeti.qPochhammerInf_zero_left, hθ0]
    norm_num
  · have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
    have hθ : TauCeti.qTheta (q ^ 3) q =
        TauCeti.qPochhammerInf q (q ^ 3) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 3) := by
      rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq3 q,
        show q ^ 3 * q⁻¹ = q ^ 2 by field_simp [hq0]]
    have hrel : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qTheta (q ^ 3) q := by
      rw [hcube, hθ, show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring]
      ring
    rw [hrel]
    have hθne : TauCeti.qTheta (q ^ 3) q ≠ 0 := right_ne_zero_of_mul (hrel ▸ hne_q)
    field_simp [hne_q3, hθne]

end RankThreeLimit

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for Macdonald's $\mathrm{A}_2^{(1)}$ bilateral theta identity on
$\mathbb{C}$ at $(Q, x, y) = (1 / 8, 1 / 2, 1 / 2)$, together with nonvanishing of its sum. -/
theorem tsum_macdonaldA2_chi_witness :
    (∑' p : ℤ × ℤ, macdonaldA2Term (1 / 8 : ℂ) (1 / 2) (1 / 2) p) =
      (TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 8)) ^ 2 *
        TauCeti.qTheta (1 / 8 : ℂ) (1 / 2) *
        TauCeti.qTheta (1 / 8 : ℂ) (1 / 2) *
        TauCeti.qTheta (1 / 8 : ℂ) (1 / 4) ∧
    (∑' p : ℤ × ℤ, macdonaldA2Term (1 / 8 : ℂ) (1 / 2) (1 / 2) p) ≠ 0 := by
  have hQ : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have hx : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have heq := tsum_macdonaldA2_chi hQ hx hx
  rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num] at heq
  refine ⟨heq, heq ▸ ?_⟩
  have h1 : TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hθ2 : TauCeti.qTheta (1 / 8 : ℂ) (1 / 2) ≠ 0 := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hQ (1 / 2 : ℂ),
      show (1 / 8 : ℂ) * (1 / 2)⁻¹ = 1 / 4 by norm_num]
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (by norm_num))
  have hθ4 : TauCeti.qTheta (1 / 8 : ℂ) (1 / 4) ≠ 0 := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hQ (1 / 4 : ℂ),
      show (1 / 8 : ℂ) * (1 / 4)⁻¹ = 1 / 2 by norm_num]
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (by norm_num))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) hθ2) hθ2) hθ4

/-- Concrete non-vacuity witness for `tendsto_gkBounded_rank3` at profile $c = (0, 0, 0)$ and
$q = 1 / 4 \in \mathbb{C}$, converging to the nonzero value
$(1 / 64; 1 / 64)_\infty^{-1} \ne 0$. -/
theorem tendsto_gkBounded_rank3_zeros_quarter :
    Filter.Tendsto
      (fun N : ℕ ↦ PaperLib.CylindricPartition.gkBounded (![0, 0, 0] : Fin 3 → ℕ) N (1 / 4 : ℂ))
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (1 / 64 : ℂ) (1 / 64))⁻¹)) ∧
    (TauCeti.qPochhammerInf (1 / 64 : ℂ) (1 / 64))⁻¹ ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hq3 : ‖(1 / 64 : ℂ)‖ < 1 := by norm_num
  have ht := tendsto_gkBounded_rank3_zeros hq
  rw [show (1 / 4 : ℂ) ^ 3 = 1 / 64 by norm_num] at ht
  exact ⟨ht, inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3)⟩

end Witnesses

end QSeries
