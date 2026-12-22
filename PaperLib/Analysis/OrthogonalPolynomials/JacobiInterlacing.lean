module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized Jacobi Polynomials, Zero Interlacing, and Extreme-Zero Asymptotics

Defines the endpoint-normalized classical Jacobi polynomials `Polynomial.normJacobiPoly`
normalized by `(jacobiPoly K a b n).eval 1 = 1` and develops their endpoint evaluations,
reflection symmetries, symmetric Gegenbauer and Laplace integral bridges, product factorization
over `jacobiZero`, general between-root sign alternation, strict zero interlacing between
consecutive degrees, strict monotonicity and quantitative `O(1 / n)` boundary-distance bound
for the largest zero `jacobiLargestZero`, convergence `jacobiLargestZero a b n → 1`, and
concrete benchmark and sharpness witnesses.

## Main declarations

* `Polynomial.normJacobiPoly`, `Polynomial.normJacobiPoly_def`,
  `Polynomial.normJacobiPoly_zero`, `Polynomial.eval_normJacobiPoly_eq`,
  `Polynomial.eval_one_normJacobiPoly`, `Polynomial.eval_neg_one_normJacobiPoly`,
  `Polynomial.eval_neg_one_normJacobiPoly_symm`, `Polynomial.normJacobiPoly_comp_neg_X`,
  `Polynomial.normJacobiPoly_symm_comp_neg_X`, `Polynomial.eval_neg_normJacobiPoly`,
  `Polynomial.eval_neg_normJacobiPoly_symm`, `Polynomial.natDegree_normJacobiPoly`,
  `Polynomial.leadingCoeff_normJacobiPoly_pos`, `Polynomial.normJacobiPoly_ne_zero`,
  `Polynomial.eval_jacobiZero_normJacobiPoly`, `Polynomial.eval_jacobiLargestZero_normJacobiPoly`.
* `Polynomial.normJacobiPoly_symm_eq_gegenbauerPoly`,
  `Polynomial.eval_normJacobiPoly_symm_eq_gegenbauerPoly`,
  `Polynomial.eval_normJacobiPoly_symm_eq_laplace_integral`.
* `Polynomial.eval_normJacobiPoly_eq_prod_jacobiZero`,
  `Polynomial.neg_one_pow_sub_mul_eval_normJacobiPoly_pos`,
  `Polynomial.eval_normJacobiPoly_pos_of_gt_jacobiLargestZero`,
  `Polynomial.eval_normJacobiPoly_nonneg_of_ge_jacobiLargestZero`,
  `Polynomial.eval_normJacobiPoly_neg_of_lt_jacobiLargestZero_one`,
  `Polynomial.eval_normJacobiPoly_neg_of_between_top_two_zeros`.
* `Polynomial.jacobiZero_interlace`, `Polynomial.jacobiLargestZero_strictMono`,
  `Polynomial.jacobiLargestZero_lt_of_lt`,
  `Polynomial.eval_normJacobiPoly_nonpos_of_Icc_jacobiLargestZero`,
  `Polynomial.eval_normJacobiPoly_neg_of_Ico_jacobiLargestZero`,
  `Polynomial.one_sub_jacobiLargestZero_le`, `Polynomial.tendsto_jacobiLargestZero_one`.
* `Polynomial.normJacobiPoly_legendre_two_witness`,
  `Polynomial.one_sub_jacobiLargestZero_le_sharpness`.

## References

* K. Castillo, S. Sadigova, *The lower envelope of ultraspherical polynomials*, arXiv:2609.15473
  (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

section NormalizedJacobi

private lemma ring_choose_add_pos_local {a : ℝ} (ha : -1 < a) (n : ℕ) :
    0 < Ring.choose (a + n) n := by
  simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos ha a n

/-- The endpoint-normalized classical Jacobi polynomial
`P_n^{(a, b)}(X) / P_n^{(a, b)}(1) ∈ K[X]` over a characteristic-zero field `K`,
normalized to take the value `1` at `X = 1`. -/
noncomputable def normJacobiPoly (K : Type*) [Field K] [CharZero K] (a b : K) (n : ℕ) : K[X] :=
  C ((jacobiPoly K a b n).eval 1)⁻¹ * jacobiPoly K a b n

/-- Definitional expansion of `Polynomial.normJacobiPoly`. -/
theorem normJacobiPoly_def (K : Type*) [Field K] [CharZero K] (a b : K) (n : ℕ) :
    normJacobiPoly K a b n = C ((jacobiPoly K a b n).eval 1)⁻¹ * jacobiPoly K a b n :=
  (rfl)

/-- Degree-zero normalized Jacobi polynomial `normJacobiPoly K a b 0 = 1`. -/
@[simp, grind =]
theorem normJacobiPoly_zero (K : Type*) [Field K] [CharZero K] (a b : K) :
    normJacobiPoly K a b 0 = 1 := by
  simp [normJacobiPoly_def]

/-- Pointwise evaluation `(normJacobiPoly K a b n).eval x = P_n^{(a, b)}(x) / P_n^{(a, b)}(1)`.
-/
theorem eval_normJacobiPoly_eq (K : Type*) [Field K] [CharZero K] (a b : K) (n : ℕ) (x : K) :
    (normJacobiPoly K a b n).eval x =
      (jacobiPoly K a b n).eval x / (jacobiPoly K a b n).eval 1 := by
  rw [normJacobiPoly_def, eval_mul, eval_C, inv_mul_eq_div]

/-- Normalization at the right endpoint: `(normJacobiPoly ℝ a b n).eval 1 = 1` for `-1 < a`. -/
@[simp, grind =]
theorem eval_one_normJacobiPoly {a b : ℝ} (ha : -1 < a) (n : ℕ) :
    (normJacobiPoly ℝ a b n).eval 1 = 1 := by
  rw [eval_normJacobiPoly_eq, div_self (eval_one_jacobiPoly_pos ha b n).ne']

/-- Value at the left endpoint:
`(normJacobiPoly ℝ a b n).eval (-1) = (-1)^n * C(b + n, n) / C(a + n, n)`
for `-1 < a` and `-1 < b`. -/
@[simp, grind =]
theorem eval_neg_one_normJacobiPoly {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    (normJacobiPoly ℝ a b n).eval (-1) =
      (-1 : ℝ) ^ n * Ring.choose (b + n) n / Ring.choose (a + n) n := by
  have ha_ne : Ring.choose (a + n) n ≠ 0 := (ring_choose_add_pos_local ha n).ne'
  have hb_ne : Ring.choose (b + n) n ≠ 0 := (ring_choose_add_pos_local hb n).ne'
  rw [eval_normJacobiPoly_eq, eval_neg_one_jacobiPoly, eval_one_jacobiPoly,
    ← mul_div_cancel_right₀ ((-1 : ℝ) ^ n * Ring.choose (b + n) n / Ring.choose (a + n) n) hb_ne,
    mul_div_cancel_right₀ _ hb_ne,
    ← mul_div_cancel_right₀ ((-1 : ℝ) ^ n * Ring.choose (b + n) n / Ring.choose (a + n) n) ha_ne,
    mul_div_cancel_right₀ _ ha_ne]

/-- Symmetric value at the left endpoint: `(normJacobiPoly ℝ a a n).eval (-1) = (-1)^n`
for `-1 < a`. -/
theorem eval_neg_one_normJacobiPoly_symm {a : ℝ} (ha : -1 < a) (n : ℕ) :
    (normJacobiPoly ℝ a a n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [eval_neg_one_normJacobiPoly ha ha n]
  exact mul_div_cancel_right₀ _ (ring_choose_add_pos_local ha n).ne'

/-- Polynomial reflection identity:
`(normJacobiPoly ℝ a b n).comp (-X)` equals
`C ((normJacobiPoly ℝ a b n).eval (-1)) * normJacobiPoly ℝ b a n`
for `-1 < a` and `-1 < b`. -/
theorem normJacobiPoly_comp_neg_X {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    (normJacobiPoly ℝ a b n).comp (-X) =
      C ((normJacobiPoly ℝ a b n).eval (-1)) * normJacobiPoly ℝ b a n := by
  have h1 : (jacobiPoly ℝ a b n).eval 1 ≠ 0 := (eval_one_jacobiPoly_pos ha b n).ne'
  have hb_ne : Ring.choose (b + n) n ≠ 0 := (ring_choose_add_pos_local hb n).ne'
  have hev : (normJacobiPoly ℝ a b n).eval (-1) =
      (-1 : ℝ) ^ n * Ring.choose (b + n) n / Ring.choose (a + n) n :=
    eval_neg_one_normJacobiPoly ha hb n
  rw [hev, normJacobiPoly_def, normJacobiPoly_def, mul_comp, C_comp, jacobiPoly_comp_neg_X,
    ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  congr 2
  rw [eval_one_jacobiPoly, eval_one_jacobiPoly]
  field_simp [h1, hb_ne]

/-- Symmetric polynomial reflection identity
`(normJacobiPoly ℝ a a n).comp (-X) = C ((-1 : ℝ) ^ n) * normJacobiPoly ℝ a a n`
for `-1 < a`. -/
theorem normJacobiPoly_symm_comp_neg_X {a : ℝ} (ha : -1 < a) (n : ℕ) :
    (normJacobiPoly ℝ a a n).comp (-X) = C ((-1 : ℝ) ^ n) * normJacobiPoly ℝ a a n := by
  rw [normJacobiPoly_comp_neg_X ha ha n, eval_neg_one_normJacobiPoly_symm ha n]

/-- Pointwise reflection identity:
`(normJacobiPoly ℝ a b n).eval (-x)` equals
`(normJacobiPoly ℝ a b n).eval (-1) * (normJacobiPoly ℝ b a n).eval x`
for `-1 < a` and `-1 < b`. -/
theorem eval_neg_normJacobiPoly {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) (x : ℝ) :
    (normJacobiPoly ℝ a b n).eval (-x) =
      (normJacobiPoly ℝ a b n).eval (-1) * (normJacobiPoly ℝ b a n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (normJacobiPoly_comp_neg_X ha hb n)

/-- Symmetric pointwise reflection identity
`(normJacobiPoly ℝ a a n).eval (-x) = (-1 : ℝ) ^ n * (normJacobiPoly ℝ a a n).eval x`
for `-1 < a`. -/
theorem eval_neg_normJacobiPoly_symm {a : ℝ} (ha : -1 < a) (n : ℕ) (x : ℝ) :
    (normJacobiPoly ℝ a a n).eval (-x) = (-1 : ℝ) ^ n * (normJacobiPoly ℝ a a n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (normJacobiPoly_symm_comp_neg_X ha n)

/-- Exact natural degree `natDegree (normJacobiPoly ℝ a b n) = n` for `-1 < a`, `-1 < b`. -/
theorem natDegree_normJacobiPoly {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    (normJacobiPoly ℝ a b n).natDegree = n := by
  rw [normJacobiPoly_def, natDegree_C_mul (inv_ne_zero (eval_one_jacobiPoly_pos ha b n).ne'),
    natDegree_jacobiPoly_of_gt_neg_one ha hb n]

/-- Strict positivity of `(normJacobiPoly ℝ a b n).leadingCoeff` for `-1 < a` and `-1 < b`. -/
theorem leadingCoeff_normJacobiPoly_pos {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    0 < (normJacobiPoly ℝ a b n).leadingCoeff := by
  rw [leadingCoeff, natDegree_normJacobiPoly ha hb n, normJacobiPoly_def, coeff_C_mul]
  have h1 : 0 < ((jacobiPoly ℝ a b n).eval 1)⁻¹ :=
    inv_pos.mpr (eval_one_jacobiPoly_pos ha b n)
  have h2 : 0 < (jacobiPoly ℝ a b n).coeff n := by
    have hnd : (jacobiPoly ℝ a b n).natDegree = n := natDegree_jacobiPoly_of_gt_neg_one ha hb n
    have hne : (jacobiPoly ℝ a b n).coeff n ≠ 0 := by
      nth_rw 2 [← hnd]
      exact leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one ha b n)
    have h_or := leadingCoeff_orthonormalJacobiPoly_pos ha hb n
    rw [leadingCoeff_orthonormalJacobiPoly_eq ha hb n] at h_or
    exact pos_of_mul_pos_right h_or
      (inv_nonneg.mpr (Real.sqrt_nonneg (jacobiNormSq a b n)))
  exact mul_pos h1 h2

/-- Nonvanishing of `normJacobiPoly ℝ a b n` for `-1 < a` and `-1 < b`. -/
theorem normJacobiPoly_ne_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    normJacobiPoly ℝ a b n ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_normJacobiPoly_pos ha hb n).ne'

/-- Every `jacobiZero a b n k` is a root of `normJacobiPoly ℝ a b n` for `-1 < a`, `-1 < b`. -/
@[simp]
theorem eval_jacobiZero_normJacobiPoly {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ)
    (k : Fin n) :
    (normJacobiPoly ℝ a b n).eval (jacobiZero a b n k) = 0 := by
  rw [eval_normJacobiPoly_eq, eval_jacobiZero ha hb n k, zero_div]

/-- `jacobiLargestZero a b n` is a root of `normJacobiPoly ℝ a b n` for `-1 < a`, `-1 < b`,
and `1 ≤ n`. -/
@[simp]
theorem eval_jacobiLargestZero_normJacobiPoly {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    (normJacobiPoly ℝ a b n).eval (jacobiLargestZero a b n) = 0 := by
  rw [eval_normJacobiPoly_eq, eval_jacobiLargestZero ha hb hn, zero_div]

/-- Bridge between symmetric normalized Jacobi polynomials and normalized Gegenbauer polynomials
for `0 < lam`: `normJacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n` equals
`C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n`. -/
theorem normJacobiPoly_symm_eq_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    normJacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n =
      C ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ * gegenbauerPoly ℝ lam n := by
  have hbr := gegenbauerPoly_eq_C_mul_jacobiPoly hlam n
  rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num] at hbr
  set c : ℝ :=
    Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 2⁻¹) n
  have hg1 : (gegenbauerPoly ℝ lam n).eval 1 =
      c * (jacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n).eval 1 := by
    rw [hbr, eval_mul, eval_C]
  have hg1_ne : (gegenbauerPoly ℝ lam n).eval 1 ≠ 0 :=
    (eval_one_gegenbauerPoly_pos hlam n).ne'
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul (hg1 ▸ hg1_ne)
  rw [hg1, hbr, normJacobiPoly_def, ← mul_assoc, ← C_mul]
  congr 2
  field_simp [hc_ne]

/-- Pointwise bridge between symmetric normalized Jacobi polynomials and normalized Gegenbauer
polynomials for `0 < lam`. -/
theorem eval_normJacobiPoly_symm_eq_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (x : ℝ) :
    (normJacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n).eval x =
      (gegenbauerPoly ℝ lam n).eval x / (gegenbauerPoly ℝ lam n).eval 1 := by
  rw [normJacobiPoly_symm_eq_gegenbauerPoly hlam n, eval_mul, eval_C, inv_mul_eq_div]

/-- **Laplace integral representation** of symmetric normalized Jacobi polynomials
`normJacobiPoly ℝ a a n` on `[-1, 1]` for `-1 / 2 < a`. -/
theorem eval_normJacobiPoly_symm_eq_laplace_integral {a : ℝ} (ha : -1 / 2 < a) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((normJacobiPoly ℝ a a n).eval x : ℝ) : ℂ) =
      ((Real.Gamma (a + 1) / (Real.sqrt Real.pi * Real.Gamma (a + 1 / 2)) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n *
            (((1 - s ^ 2) ^ (a - 1 / 2) : ℝ) : ℂ) := by
  have hlam : 0 < a + 1 / 2 := by linarith
  have ha_eq : a + 1 / 2 - 2⁻¹ = a := by norm_num
  have h1 : a + 1 / 2 + 1 / 2 = a + 1 := by ring
  have h2 : a + 1 / 2 - 1 = a - 1 / 2 := by ring
  conv_lhs =>
    rw [← ha_eq, eval_normJacobiPoly_symm_eq_gegenbauerPoly hlam n x,
      eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam n hx]
  rw [h1, h2]

end NormalizedJacobi

section ProductAndBetweenRootSigns

private lemma normJacobiPoly_eq_C_leadingCoeff_mul_prod {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) :
    normJacobiPoly ℝ a b n =
      C (normJacobiPoly ℝ a b n).leadingCoeff *
        ∏ j : Fin n, (X - C (jacobiZero a b n j)) := by
  classical
  have hc_ne : ((jacobiPoly ℝ a b n).eval 1)⁻¹ ≠ 0 :=
    inv_ne_zero (eval_one_jacobiPoly_pos ha b n).ne'
  have hPsplits : (normJacobiPoly ℝ a b n).Splits := by
    rw [splits_iff_card_roots, natDegree_normJacobiPoly ha hb n, normJacobiPoly_def,
      roots_C_mul _ hc_ne, card_roots_jacobiPoly ha hb n]
  have hroots : (normJacobiPoly ℝ a b n).roots =
      (Finset.univ.image (jacobiZero a b n)).val := by
    rw [normJacobiPoly_def, roots_C_mul _ hc_ne]
    refine (Multiset.Nodup.ext (nodup_roots_jacobiPoly ha hb n) (Finset.nodup _)).mpr fun r ↦ ?_
    rw [mem_roots_jacobiPoly_iff_exists_jacobiZero ha hb]
    simp
  have hprod_map : ((normJacobiPoly ℝ a b n).roots.map fun r ↦ X - C r).prod =
      ∏ j : Fin n, (X - C (jacobiZero a b n j)) := by
    rw [hroots, ← Finset.prod_eq_multiset_prod,
      Finset.prod_image fun i _ j _ hij ↦ (strictMono_jacobiZero ha hb n).injective hij]
  conv_lhs => rw [hPsplits.eq_prod_roots, hprod_map]

/-- Product factorization of `normJacobiPoly ℝ a b n` over its `n` simple real zeros
`jacobiZero a b n`. -/
theorem eval_normJacobiPoly_eq_prod_jacobiZero {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) (x : ℝ) :
    (normJacobiPoly ℝ a b n).eval x =
      (normJacobiPoly ℝ a b n).leadingCoeff * ∏ j : Fin n, (x - jacobiZero a b n j) := by
  have h := congrArg (eval x) (normJacobiPoly_eq_C_leadingCoeff_mul_prod ha hb n)
  simpa [eval_mul, eval_C, eval_prod, eval_sub, eval_X] using h

/-- Between-root sign alternation for `normJacobiPoly ℝ a b n`: if `x` lies strictly between
`jacobiZero a b n ⟨k - 1, _⟩` (when `0 < k`) and `jacobiZero a b n ⟨k, _⟩` (when `k < n`), then
`0 < (-1) ^ (n - k) * (normJacobiPoly ℝ a b n).eval x`. -/
theorem neg_one_pow_sub_mul_eval_normJacobiPoly_pos {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (n k : ℕ) (hk : k ≤ n) {x : ℝ}
    (hlo : ∀ h : 0 < k, jacobiZero a b n ⟨k - 1, by omega⟩ < x)
    (hhi : ∀ h : k < n, x < jacobiZero a b n ⟨k, h⟩) :
    0 < (-1 : ℝ) ^ (n - k) * (normJacobiPoly ℝ a b n).eval x := by
  classical
  rw [eval_normJacobiPoly_eq_prod_jacobiZero ha hb n x]
  let S₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k
  have hpart : (∏ j : Fin n, (x - jacobiZero a b n j)) =
      (∏ j ∈ S₁, (x - jacobiZero a b n j)) * (∏ j ∈ S₂, (x - jacobiZero a b n j)) := by
    simpa [S₁, S₂] using (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin n ↦ j.val < k) (fun j : Fin n ↦ x - jacobiZero a b n j)).symm
  have hcardS₂ : S₂.card = n - k := by
    have hbij : S₂ = (Finset.Ico k n).attach.map
        ⟨fun i ↦ ⟨i.val, (Finset.mem_Ico.mp i.property).2⟩,
          fun i j hij ↦ Subtype.ext (Fin.mk.inj hij)⟩ := by
      ext j
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_map,
        Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun hjk ↦ ⟨j.val, ⟨hjk, j.isLt⟩, rfl⟩, fun ⟨_, ⟨hka, _⟩, ha⟩ ↦ ha ▸ hka⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  have hS₂_eq : (∏ j ∈ S₂, (x - jacobiZero a b n j)) =
      (-1 : ℝ) ^ (n - k) * (∏ j ∈ S₂, (jacobiZero a b n j - x)) := by
    have hneg : ∀ j : Fin n, x - jacobiZero a b n j = (-1 : ℝ) * (jacobiZero a b n j - x) :=
      fun j ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcardS₂]
  have hsign2 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod1 : 0 < ∏ j ∈ S₁, (x - jacobiZero a b n j) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j.val < k := (Finset.mem_filter.mp hj).2
    have hk0 : 0 < k := by omega
    have hle : jacobiZero a b n j ≤ jacobiZero a b n ⟨k - 1, by omega⟩ :=
      (strictMono_jacobiZero ha hb n).monotone (by change j.val ≤ k - 1; omega)
    linarith [hlo hk0]
  have hprod2 : 0 < ∏ j ∈ S₂, (jacobiZero a b n j - x) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hkj : k ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
    have hkn : k < n := by omega
    have hle : jacobiZero a b n ⟨k, hkn⟩ ≤ jacobiZero a b n j :=
      (strictMono_jacobiZero ha hb n).monotone (by change k ≤ j.val; exact hkj)
    linarith [hhi hkn]
  rw [hpart, hS₂_eq]
  calc (-1 : ℝ) ^ (n - k) * ((normJacobiPoly ℝ a b n).leadingCoeff *
          ((∏ j ∈ S₁, (x - jacobiZero a b n j)) *
            ((-1 : ℝ) ^ (n - k) * (∏ j ∈ S₂, (jacobiZero a b n j - x)))))
      = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k)) *
          ((normJacobiPoly ℝ a b n).leadingCoeff *
            ((∏ j ∈ S₁, (x - jacobiZero a b n j)) *
              (∏ j ∈ S₂, (jacobiZero a b n j - x)))) := by ring
    _ = (normJacobiPoly ℝ a b n).leadingCoeff *
          ((∏ j ∈ S₁, (x - jacobiZero a b n j)) *
            (∏ j ∈ S₂, (jacobiZero a b n j - x))) := by rw [hsign2, one_mul]
    _ > 0 := mul_pos (leadingCoeff_normJacobiPoly_pos ha hb n) (mul_pos hprod1 hprod2)

/-- Strict positivity of `(normJacobiPoly ℝ a b n).eval x` strictly to the right of the
largest zero `jacobiLargestZero a b n` for `1 ≤ n`. -/
theorem eval_normJacobiPoly_pos_of_gt_jacobiLargestZero {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : jacobiLargestZero a b n < x) :
    0 < (normJacobiPoly ℝ a b n).eval x := by
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have h := neg_one_pow_sub_mul_eval_normJacobiPoly_pos ha hb n n le_rfl
    (fun _ ↦ by simpa [jacobiLargestZero_def, hpos] using hx)
    (fun hlt ↦ absurd hlt (lt_irrefl n))
  simpa using h

/-- Nonnegativity of `(normJacobiPoly ℝ a b n).eval x` to the right of `jacobiLargestZero a b n`
for all `n : ℕ`. -/
theorem eval_normJacobiPoly_nonneg_of_ge_jacobiLargestZero {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) (n : ℕ) {x : ℝ} (hx : ∀ _h : 1 ≤ n, jacobiLargestZero a b n ≤ x) :
    0 ≤ (normJacobiPoly ℝ a b n).eval x := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · rcases eq_or_lt_of_le (hx hn) with rfl | hlt
    · rw [eval_jacobiLargestZero_normJacobiPoly ha hb hn]
    · exact (eval_normJacobiPoly_pos_of_gt_jacobiLargestZero ha hb hn hlt).le

/-- Strict negativity of `(normJacobiPoly ℝ a b 1).eval x` strictly to the left of
`jacobiLargestZero a b 1`. -/
theorem eval_normJacobiPoly_neg_of_lt_jacobiLargestZero_one {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) {x : ℝ} (hx : x < jacobiLargestZero a b 1) :
    (normJacobiPoly ℝ a b 1).eval x < 0 := by
  have h := neg_one_pow_sub_mul_eval_normJacobiPoly_pos ha hb 1 0 (Nat.zero_le 1)
    (fun h0 ↦ absurd h0 (lt_irrefl 0))
    (fun _ ↦ by simpa [jacobiLargestZero_def] using hx)
  simp only [Nat.sub_zero, pow_one, neg_one_mul] at h
  linarith

/-- Strict negativity of `(normJacobiPoly ℝ a b n).eval x` between the two largest zeros
`jacobiZero a b n ⟨n - 2, _⟩` and `jacobiLargestZero a b n` for `2 ≤ n`. -/
theorem eval_normJacobiPoly_neg_of_between_top_two_zeros {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx1 : jacobiZero a b n ⟨n - 2, by omega⟩ < x)
    (hx2 : x < jacobiLargestZero a b n) :
    (normJacobiPoly ℝ a b n).eval x < 0 := by
  have h := neg_one_pow_sub_mul_eval_normJacobiPoly_pos ha hb n (n - 1) (by omega)
    (fun _ ↦ hx1)
    (fun _ ↦ by
      have hmax : jacobiZero a b n ⟨n - 1, by omega⟩ = jacobiLargestZero a b n := by
        simp [jacobiLargestZero_def, show 0 < n by omega]
      rwa [hmax])
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub, pow_one, neg_one_mul] at h
  linarith

end ProductAndBetweenRootSigns

section InterlacingAndAsymptotics

private lemma orthonormalJacobiPoly_eval_eq_mul_norm {a b : ℝ} (ha : -1 < a) (m : ℕ) (x : ℝ) :
    (orthonormalJacobiPoly a b m).eval x =
      ((Real.sqrt (jacobiNormSq a b m))⁻¹ * (jacobiPoly ℝ a b m).eval 1) *
        (normJacobiPoly ℝ a b m).eval x := by
  have h1 : (jacobiPoly ℝ a b m).eval 1 ≠ 0 := (eval_one_jacobiPoly_pos ha b m).ne'
  rw [orthonormalJacobiPoly_def, eval_mul, eval_C, eval_normJacobiPoly_eq]
  field_simp [h1]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ[X]) :
    (∏ j ∈ s, f j).derivative =
      ∑ k ∈ s, (∏ j ∈ s.erase k, f j) * (f k).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (f a).derivative]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := ne_of_mem_of_not_mem hk ha
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma jacobiZero_congr_deg {a b : ℝ} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {k₁ : ℕ} (hk₁ : k₁ < m₁) {k₂ : ℕ} (hk₂ : k₂ < m₂) (hk : k₁ = k₂) :
    jacobiZero a b m₁ ⟨k₁, hk₁⟩ = jacobiZero a b m₂ ⟨k₂, hk₂⟩ := by
  subst hm hk
  rfl

/-- **Strict interlacing of consecutive Jacobi zeros**: for `-1 < a`, `-1 < b`, `1 ≤ n`, and
`k < n`, the `k`-th zero of `P_n^{(a, b)}` lies strictly between the `k`-th and `(k + 1)`-st
zeros of `P_{n + 1}^{(a, b)}`. -/
theorem jacobiZero_interlace {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (hk : k < n) :
    jacobiZero a b (n + 1) ⟨k, by omega⟩ < jacobiZero a b n ⟨k, hk⟩ ∧
      jacobiZero a b n ⟨k, hk⟩ < jacobiZero a b (n + 1) ⟨k + 1, by omega⟩ := by
  have hind : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, ∀ hj : j < m,
      jacobiZero a b (m + 1) ⟨j, by omega⟩ < jacobiZero a b m ⟨j, hj⟩ ∧
        jacobiZero a b m ⟨j, hj⟩ < jacobiZero a b (m + 1) ⟨j + 1, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let x : Fin m → ℝ := jacobiZero a b m
      have hx_sign_prev : ∀ j : Fin m,
          0 < (-1 : ℝ) ^ (m - 1 - j.val) * (normJacobiPoly ℝ a b (m - 1)).eval (x j) := by
        intro j
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · have hm1 : 1 ≤ m - 1 := by omega
          have hih := ih (m - 1) (by omega) hm1
          refine neg_one_pow_sub_mul_eval_normJacobiPoly_pos ha hb (m - 1) j.val
            (by omega) ?_ ?_
          · intro hj0
            have hstep := (hih (j.val - 1) (by omega)).2
            rwa [jacobiZero_congr_deg (by omega : m - 1 + 1 = m) _ j.isLt (by omega)] at hstep
          · intro hjm
            have hstep := (hih j.val hjm).1
            rwa [jacobiZero_congr_deg (by omega : m - 1 + 1 = m) _ j.isLt rfl] at hstep
      have hx_sign_succ : ∀ j : Fin m,
          0 < (-1 : ℝ) ^ (m - j.val) * (normJacobiPoly ℝ a b (m + 1)).eval (x j) := by
        intro j
        have hrec := congrArg (eval (x j)) (X_mul_orthonormalJacobiPoly ha hb m)
        have hmn0 : m ≠ 0 := by omega
        have hp_zero : (orthonormalJacobiPoly a b m).eval (x j) = 0 := by
          rw [orthonormalJacobiPoly_eval_eq_mul_norm ha m (x j),
            eval_jacobiZero_normJacobiPoly ha hb m j, mul_zero]
        simp only [eval_mul, eval_X, eval_add, eval_C, ite_eq_right hmn0, hp_zero, mul_zero,
          add_zero] at hrec
        have ha_succ : 0 < orthonormalJacobiRecA a b (m + 1) :=
          orthonormalJacobiRecA_pos ha hb (by omega : 1 ≤ m + 1)
        have ha_curr : 0 < orthonormalJacobiRecA a b m :=
          orthonormalJacobiRecA_pos ha hb hm
        have hc_succ : 0 < (Real.sqrt (jacobiNormSq a b (m + 1)))⁻¹ *
            (jacobiPoly ℝ a b (m + 1)).eval 1 :=
          mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos ha hb (m + 1))))
            (eval_one_jacobiPoly_pos ha b (m + 1))
        have hc_prev : 0 < (Real.sqrt (jacobiNormSq a b (m - 1)))⁻¹ *
            (jacobiPoly ℝ a b (m - 1)).eval 1 :=
          mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos ha hb (m - 1))))
            (eval_one_jacobiPoly_pos ha b (m - 1))
        rw [orthonormalJacobiPoly_eval_eq_mul_norm ha (m + 1) (x j),
          orthonormalJacobiPoly_eval_eq_mul_norm ha (m - 1) (x j)] at hrec
        have hpow : (-1 : ℝ) ^ (m - j.val) = -((-1 : ℝ) ^ (m - 1 - j.val)) := by
          have hexp : m - j.val = (m - 1 - j.val) + 1 := by omega
          rw [hexp, pow_succ]; ring
        have hrel : (orthonormalJacobiRecA a b (m + 1) *
            ((Real.sqrt (jacobiNormSq a b (m + 1)))⁻¹ * (jacobiPoly ℝ a b (m + 1)).eval 1)) *
            ((-1 : ℝ) ^ (m - j.val) * (normJacobiPoly ℝ a b (m + 1)).eval (x j)) =
            (orthonormalJacobiRecA a b m *
            ((Real.sqrt (jacobiNormSq a b (m - 1)))⁻¹ * (jacobiPoly ℝ a b (m - 1)).eval 1)) *
            ((-1 : ℝ) ^ (m - 1 - j.val) * (normJacobiPoly ℝ a b (m - 1)).eval (x j)) := by
          rw [hpow]
          linear_combination ((-1 : ℝ) ^ (m - 1 - j.val)) * hrec
        have hpos_rhs : 0 < (orthonormalJacobiRecA a b m *
            ((Real.sqrt (jacobiNormSq a b (m - 1)))⁻¹ * (jacobiPoly ℝ a b (m - 1)).eval 1)) *
            ((-1 : ℝ) ^ (m - 1 - j.val) * (normJacobiPoly ℝ a b (m - 1)).eval (x j)) :=
          mul_pos (mul_pos ha_curr hc_prev) (hx_sign_prev j)
        exact pos_of_mul_pos_right (hrel.symm ▸ hpos_rhs) (mul_pos ha_succ hc_succ).le
      let t : Fin (m + 2) → ℝ := fun i ↦
        if h0 : i.val = 0 then -1
        else if hlast : i.val = m + 1 then 1
        else x ⟨i.val - 1, by omega⟩
      have ht_apply : ∀ (idx : ℕ) (hidx : idx < m + 2), t ⟨idx, hidx⟩ =
          if h0 : idx = 0 then -1
          else if hlast : idx = m + 1 then 1
          else x ⟨idx - 1, by omega⟩ := fun _ _ ↦ rfl
      have ht_zero_nat : ∀ h : 0 < m + 2, t ⟨0, h⟩ = -1 := fun _ ↦ rfl
      have ht_last_nat : ∀ h : m + 1 < m + 2, t ⟨m + 1, h⟩ = 1 := fun _ ↦ by simp [t]
      have ht_mid_nat : ∀ (idx : ℕ) (h1 : 0 < idx) (h2 : idx ≤ m),
          t ⟨idx, by omega⟩ = x ⟨idx - 1, by omega⟩ := by
        intro idx h1 h2
        rw [ht_apply]
        split_ifs <;> first | omega | rfl
      have ht_mid : ∀ j : Fin m, t ⟨j.val + 1, by omega⟩ = x j := by
        intro j
        rw [ht_mid_nat (j.val + 1) (by omega) j.isLt]
        congr 1
      have ht_mono : StrictMono t := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        have hcs : t i.castSucc = t ⟨i.val, by omega⟩ := rfl
        have hsc : t i.succ = t ⟨i.val + 1, by omega⟩ := rfl
        rw [hcs, hsc]
        rcases eq_or_ne i.val 0 with hi0 | hi0
        · have h1 : t ⟨i.val, by omega⟩ = -1 := by
            rw [show (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ from Fin.ext hi0,
              ht_zero_nat]
          have h2 : t ⟨i.val + 1, by omega⟩ = x ⟨0, hm⟩ := by
            rw [show (⟨i.val + 1, by omega⟩ : Fin (m + 2)) = ⟨1, by omega⟩ from
              Fin.ext (by simp [hi0]), ht_mid_nat 1 (by omega) hm]
          rw [h1, h2]
          exact (jacobiZero_mem_Ioo ha hb m ⟨0, hm⟩).1
        · rcases eq_or_lt_of_le (show i.val ≤ m by omega) with him | him
          · have h1 : t ⟨i.val, by omega⟩ = x ⟨m - 1, by omega⟩ := by
              rw [show (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ from Fin.ext him,
                ht_mid_nat m hm le_rfl]
            have h2 : t ⟨i.val + 1, by omega⟩ = 1 := by
              rw [show (⟨i.val + 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ from
                Fin.ext (by simp [him]), ht_last_nat]
            rw [h1, h2]
            exact (jacobiZero_mem_Ioo ha hb m ⟨m - 1, by omega⟩).2
          · rw [ht_mid_nat i.val (by omega) (by omega),
              ht_mid_nat (i.val + 1) (by omega) (by omega)]
            exact strictMono_jacobiZero ha hb m (by change i.val - 1 < i.val + 1 - 1; omega)
      have ht_sign : ∀ i : Fin (m + 2),
          0 < (-1 : ℝ) ^ (m + 1 - i.val) * (normJacobiPoly ℝ a b (m + 1)).eval (t i) := by
        intro i
        rcases eq_or_ne i.val 0 with hi0 | hi0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, ht_zero_nat, Nat.sub_zero, eval_neg_one_normJacobiPoly ha hb (m + 1)]
          have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [mul_div_assoc', ← mul_assoc, hpow, one_mul]
          exact div_pos (ring_choose_add_pos_local hb (m + 1))
            (ring_choose_add_pos_local ha (m + 1))
        · rcases eq_or_lt_of_le (show i.val ≤ m + 1 by omega) with him | him
          · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him
            rw [hi_eq, ht_last_nat, Nat.sub_self, pow_zero, one_mul,
              eval_one_normJacobiPoly ha (m + 1)]
            exact zero_lt_one
          · have hti : t i = x ⟨i.val - 1, by omega⟩ := by
              rw [← ht_mid_nat i.val (by omega) (by omega)]
            rw [hti]
            simpa [show m + 1 - i.val = m - (i.val - 1) by omega] using
              hx_sign_succ ⟨i.val - 1, by omega⟩
      have hy_ex : ∀ i : Fin (m + 1), ∃ y ∈ Set.Ioo (t ⟨i.val, by omega⟩)
          (t ⟨i.val + 1, by omega⟩), (normJacobiPoly ℝ a b (m + 1)).eval y = 0 := by
        intro i
        set P := normJacobiPoly ℝ a b (m + 1)
        have hlt : t ⟨i.val, by omega⟩ < t ⟨i.val + 1, by omega⟩ :=
          ht_mono (by change i.val < i.val + 1; omega)
        have hs1 := ht_sign ⟨i.val, by omega⟩
        have hs2 := ht_sign ⟨i.val + 1, by omega⟩
        have hexp : m + 1 - i.val = (m + 1 - (i.val + 1)) + 1 := by omega
        rw [hexp, pow_succ] at hs1
        have hmul_neg : P.eval (t ⟨i.val, by omega⟩) * P.eval (t ⟨i.val + 1, by omega⟩) < 0 := by
          have hpos : 0 < (((-1 : ℝ) ^ (m + 1 - (i.val + 1)) * (-1 : ℝ)) *
              P.eval (t ⟨i.val, by omega⟩)) *
              ((-1 : ℝ) ^ (m + 1 - (i.val + 1)) * P.eval (t ⟨i.val + 1, by omega⟩)) :=
            mul_pos hs1 hs2
          have hsq : (-1 : ℝ) ^ (m + 1 - (i.val + 1)) * (-1 : ℝ) ^ (m + 1 - (i.val + 1)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          have hid : (((-1 : ℝ) ^ (m + 1 - (i.val + 1)) * (-1 : ℝ)) *
              P.eval (t ⟨i.val, by omega⟩)) *
              ((-1 : ℝ) ^ (m + 1 - (i.val + 1)) * P.eval (t ⟨i.val + 1, by omega⟩)) =
              -(P.eval (t ⟨i.val, by omega⟩) * P.eval (t ⟨i.val + 1, by omega⟩)) := by
            calc _ = -(((-1 : ℝ) ^ (m + 1 - (i.val + 1)) * (-1 : ℝ) ^ (m + 1 - (i.val + 1))) *
                  (P.eval (t ⟨i.val, by omega⟩) * P.eval (t ⟨i.val + 1, by omega⟩))) := by ring
              _ = _ := by rw [hsq, one_mul]
          linarith
        rcases mul_neg_iff.mp hmul_neg with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
        · exact intermediate_value_Ioo' hlt.le P.continuous.continuousOn ⟨hfb, hfa⟩
        · exact intermediate_value_Ioo hlt.le P.continuous.continuousOn ⟨hfa, hfb⟩
      choose y hy_mem hy_eval using hy_ex
      have hy_roots : ∀ i : Fin (m + 1),
          y i ∈ (jacobiPoly ℝ a b (m + 1)).roots.toFinset := by
        intro i
        rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one ha b (m + 1)),
          IsRoot.def]
        have hev := hy_eval i
        rw [eval_normJacobiPoly_eq, div_eq_zero_iff] at hev
        exact hev.resolve_right (eval_one_jacobiPoly_pos ha b (m + 1)).ne'
      have hy_mono : StrictMono y := by
        intro i₁ i₂ hi
        have hle : t ⟨i₁.val + 1, by omega⟩ ≤ t ⟨i₂.val, by omega⟩ :=
          ht_mono.monotone (by change i₁.val + 1 ≤ i₂.val; omega)
        exact lt_trans (hy_mem i₁).2 (lt_of_le_of_lt hle (hy_mem i₂).1)
      have huniq := Finset.orderEmbOfFin_unique
        (card_roots_toFinset_jacobiPoly ha hb (m + 1)) hy_roots hy_mono
      have hy_eq : ∀ i : Fin (m + 1), jacobiZero a b (m + 1) i = y i := by
        intro i
        have hk' := congrFun huniq i
        rw [jacobiZero_def]
        simp only [card_roots_toFinset_jacobiPoly ha hb (m + 1), ↓reduceDIte]
        exact hk'.symm
      intro j hj
      refine ⟨?_, ?_⟩
      · rw [hy_eq ⟨j, by omega⟩]
        simpa [ht_mid ⟨j, hj⟩] using (hy_mem ⟨j, by omega⟩).2
      · rw [hy_eq ⟨j + 1, by omega⟩]
        simpa [ht_mid ⟨j, hj⟩] using (hy_mem ⟨j + 1, by omega⟩).1
  exact hind n hn k hk

/-- Strict monotonicity of the largest Jacobi zero `n ↦ jacobiLargestZero a b (n + 1)`
for `-1 < a` and `-1 < b`. -/
theorem jacobiLargestZero_strictMono {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    StrictMono (fun n : ℕ ↦ jacobiLargestZero a b (n + 1)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hint := (jacobiZero_interlace ha hb (by omega : 1 ≤ n + 1) n (Nat.lt_succ_self n)).2
  simpa [jacobiLargestZero_def] using hint

/-- Strict monotonicity `jacobiLargestZero a b m < jacobiLargestZero a b n` whenever `1 ≤ m < n`
for `-1 < a` and `-1 < b`. -/
theorem jacobiLargestZero_lt_of_lt {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    jacobiLargestZero a b m < jacobiLargestZero a b n := by
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  rw [← hm1, ← hn1]
  exact jacobiLargestZero_strictMono ha hb (by omega : m - 1 < n - 1)

/-- Strict negativity of `(normJacobiPoly ℝ a b k).eval x` on
`[jacobiLargestZero a b (k - 1), jacobiLargestZero a b k)` (with no lower bound at `k = 1`). -/
theorem eval_normJacobiPoly_neg_of_Ico_jacobiLargestZero {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hlo : ∀ _h : 2 ≤ k, jacobiLargestZero a b (k - 1) ≤ x)
    (hhi : x < jacobiLargestZero a b k) :
    (normJacobiPoly ℝ a b k).eval x < 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact eval_normJacobiPoly_neg_of_lt_jacobiLargestZero_one ha hb hhi
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hint := (jacobiZero_interlace ha hb hm1 (m - 1) (by omega)).1
    have hprev : jacobiZero a b m ⟨m - 1, by omega⟩ = jacobiLargestZero a b m := by
      simp [jacobiLargestZero_def, show 0 < m by omega]
    rw [hprev] at hint
    have hlo' : jacobiLargestZero a b m ≤ x := by simpa using hlo hk2
    exact eval_normJacobiPoly_neg_of_between_top_two_zeros ha hb hk2
      (lt_of_lt_of_le hint hlo') hhi

/-- Nonpositivity of `(normJacobiPoly ℝ a b k).eval x` on
`[jacobiLargestZero a b (k - 1), jacobiLargestZero a b k]` (with no lower bound at `k = 1`). -/
theorem eval_normJacobiPoly_nonpos_of_Icc_jacobiLargestZero {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hlo : ∀ _h : 2 ≤ k, jacobiLargestZero a b (k - 1) ≤ x)
    (hhi : x ≤ jacobiLargestZero a b k) :
    (normJacobiPoly ℝ a b k).eval x ≤ 0 := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [eval_jacobiLargestZero_normJacobiPoly ha hb hk]
  · exact (eval_normJacobiPoly_neg_of_Ico_jacobiLargestZero ha hb hk hlo hlt).le

/-- Quantitative boundary-distance bound for the largest Jacobi zero:
`1 - jacobiLargestZero a b n ≤ 2 * (a + 1) / (a + b + 2 * n)`
for all `-1 < a`, `-1 < b`, and `1 ≤ n`. -/
theorem one_sub_jacobiLargestZero_le {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ}
    (hn : 1 ≤ n) :
    1 - jacobiLargestZero a b n ≤ 2 * (a + 1) / (a + b + 2 * (n : ℝ)) := by
  classical
  set ξ : ℝ := jacobiLargestZero a b n
  have hξ_Ioo : ξ ∈ Set.Ioo (-1 : ℝ) 1 := jacobiLargestZero_mem_Ioo ha hb hn
  let P := normJacobiPoly ℝ a b n
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hξ_eq : jacobiZero a b n i₀ = ξ := by
    simp [ξ, jacobiLargestZero_def, show 0 < n by omega, i₀]
  let S : Finset (Fin n) := Finset.univ.erase i₀
  let R : ℝ[X] := ∏ j ∈ S, (X - C (jacobiZero a b n j))
  have hPfac : P = C P.leadingCoeff * ((X - C ξ) * R) := by
    dsimp only [P]
    nth_rw 1 [normJacobiPoly_eq_C_leadingCoeff_mul_prod ha hb n]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ X - C (jacobiZero a b n j))
      (Finset.mem_univ i₀), hξ_eq]
  have hXd : (X - C ξ).derivative = 1 := by simp
  have hd1 : ((X - C ξ) * R).derivative = R + (X - C ξ) * R.derivative := by
    rw [derivative_mul, hXd, one_mul]
  have hd2 : ((X - C ξ) * R).derivative.derivative =
      2 * R.derivative + (X - C ξ) * R.derivative.derivative := by
    rw [hd1, derivative_add, derivative_mul, hXd, one_mul]
    ring
  have hPd1 : P.derivative.eval ξ = P.leadingCoeff * R.eval ξ := by
    conv_lhs => rw [hPfac]
    rw [derivative_C_mul, hd1, eval_mul, eval_C, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero]
  have hPd2 : P.derivative.derivative.eval ξ = 2 * P.leadingCoeff * R.derivative.eval ξ := by
    conv_lhs => rw [hPfac]
    rw [derivative_C_mul, derivative_C_mul, hd2, eval_mul, eval_C, eval_add, eval_mul,
      eval_ofNat, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    ring
  have hR_eval : R.eval ξ = ∏ j ∈ S, (ξ - jacobiZero a b n j) := by
    simp [R, eval_prod]
  have hR_pos : 0 < R.eval ξ := by
    rw [hR_eval]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hjlt : j < i₀ := lt_of_le_of_ne (by change j.val ≤ n - 1; omega) hjne
    rw [← hξ_eq]
    exact sub_pos.mpr (strictMono_jacobiZero ha hb n hjlt)
  have hPd1_pos : 0 < P.derivative.eval ξ := by
    rw [hPd1]
    exact mul_pos (leadingCoeff_normJacobiPoly_pos ha hb n) hR_pos
  have hRd_eval : R.derivative.eval ξ =
      ∑ k ∈ S, ∏ j ∈ S.erase k, (ξ - jacobiZero a b n j) := by
    have hdp : R.derivative = ∑ k ∈ S, (∏ j ∈ S.erase k, (X - C (jacobiZero a b n j))) *
        (X - C (jacobiZero a b n k)).derivative :=
      derivative_finset_prod S fun j ↦ X - C (jacobiZero a b n j)
    simp_rw [derivative_X_sub_C, mul_one] at hdp
    rw [hdp, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [eval_prod]
  have hlog_ineq : ((n : ℝ) - 1) * R.eval ξ ≤ (1 + ξ) * R.derivative.eval ξ := by
    rw [hRd_eval, Finset.mul_sum]
    have hterm : ∀ k ∈ S, R.eval ξ ≤ (1 + ξ) * ∏ j ∈ S.erase k, (ξ - jacobiZero a b n j) := by
      intro k hk
      have hsplit : R.eval ξ = (ξ - jacobiZero a b n k) *
          ∏ j ∈ S.erase k, (ξ - jacobiZero a b n j) := by
        rw [hR_eval, ← Finset.mul_prod_erase S (fun j : Fin n ↦ ξ - jacobiZero a b n j) hk]
      have hprod_pos : 0 < ∏ j ∈ S.erase k, (ξ - jacobiZero a b n j) := by
        refine Finset.prod_pos fun j hj ↦ ?_
        have hjne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjlt : j < i₀ := lt_of_le_of_ne (by change j.val ≤ n - 1; omega) hjne
        rw [← hξ_eq]
        exact sub_pos.mpr (strictMono_jacobiZero ha hb n hjlt)
      have hle : ξ - jacobiZero a b n k ≤ 1 + ξ := by
        linarith [(jacobiZero_mem_Ioo ha hb n k).1]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hle hprod_pos.le
    have hsum_le : ∑ _k ∈ S, R.eval ξ ≤
        ∑ k ∈ S, (1 + ξ) * ∏ j ∈ S.erase k, (ξ - jacobiZero a b n j) :=
      Finset.sum_le_sum hterm
    have hcard : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at hsum_le
    exact hsum_le
  have hode_P : (1 - X ^ 2) * P.derivative.derivative +
      (C (b - a) - C (a + b + 2) * X) * P.derivative +
      C ((n : ℝ) * ((n : ℝ) + a + b + 1)) * P = 0 := by
    have h := congrArg (C ((jacobiPoly ℝ a b n).eval 1)⁻¹ * ·) (jacobiPoly_ode ℝ a b n)
    simp only [mul_zero] at h
    dsimp only [P]
    rw [normJacobiPoly_def, derivative_C_mul, derivative_C_mul]
    linear_combination h
  have hode_ξ : (1 - ξ ^ 2) * P.derivative.derivative.eval ξ =
      ((a + b + 2) * ξ - (b - a)) * P.derivative.eval ξ := by
    have hev := congrArg (eval ξ) hode_P
    have hP0 : P.eval ξ = 0 := eval_jacobiLargestZero_normJacobiPoly ha hb hn
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero,
      hP0, mul_zero, add_zero] at hev
    linear_combination hev
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ_Ioo.2
  have hmul_ineq : 2 * ((n : ℝ) - 1) * (1 - ξ) * P.derivative.eval ξ ≤
      (1 - ξ ^ 2) * P.derivative.derivative.eval ξ := by
    have h1 : 2 * ((n : ℝ) - 1) * (1 - ξ) * P.derivative.eval ξ =
        (2 * (1 - ξ) * P.leadingCoeff) * (((n : ℝ) - 1) * R.eval ξ) := by
      rw [hPd1]; ring
    have h2 : (1 - ξ ^ 2) * P.derivative.derivative.eval ξ =
        (2 * (1 - ξ) * P.leadingCoeff) * ((1 + ξ) * R.derivative.eval ξ) := by
      rw [hPd2]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hlog_ineq
      (mul_nonneg (mul_nonneg two_pos.le h1ξ.le) (leadingCoeff_normJacobiPoly_pos ha hb n).le)
  rw [hode_ξ] at hmul_ineq
  have hlin : 2 * ((n : ℝ) - 1) * (1 - ξ) ≤ (a + b + 2) * ξ - (b - a) :=
    le_of_mul_le_mul_right hmul_ineq hPd1_pos
  have hden_pos : 0 < a + b + 2 * (n : ℝ) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (le_div_iff₀ hden_pos).mpr ?_
  linarith

/-- Convergence of the largest Jacobi zero to the right endpoint `1`:
`Filter.Tendsto (fun n : ℕ ↦ jacobiLargestZero a b n) Filter.atTop (nhds 1)`
for all `-1 < a` and `-1 < b`. -/
theorem tendsto_jacobiLargestZero_one {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun n : ℕ ↦ jacobiLargestZero a b n) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ 2 * (a + 1) / (a + b + 2 * (n : ℝ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 * (a + 1) / (n : ℝ)) / ((a + b) / (n : ℝ) + 2))
        atTop (𝓝 (0 / (0 + 2))) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (a + 1))).div
        ((tendsto_const_div_atTop_nhds_zero_nat (a + b)).add tendsto_const_nhds) (by norm_num)
    rw [show (0 : ℝ) / (0 + 2) = 0 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [hn0, (by linarith : a + b + 2 * (n : ℝ) ≠ 0)]
  have hsub : Tendsto (fun n : ℕ ↦ 1 - jacobiLargestZero a b n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact sub_nonneg.mpr (jacobiLargestZero_mem_Ioo ha hb hn).2.le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact one_sub_jacobiLargestZero_le ha hb hn
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - jacobiLargestZero a b n)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hsub
  simpa using h1

end InterlacingAndAsymptotics

section Witnesses

/-- Concrete benchmark witness: for the Legendre parameters `(0, 0)` at degree `n = 2`,
`normJacobiPoly ℝ 0 0 2` evaluates to `1` at `±1` and `-(1 / 2)` at `0`, and
`1 - jacobiLargestZero 0 0 2 ≤ 1 / 2`. -/
theorem normJacobiPoly_legendre_two_witness :
    (normJacobiPoly ℝ 0 0 2).eval 1 = 1 ∧
      (normJacobiPoly ℝ 0 0 2).eval (-1) = 1 ∧
      (normJacobiPoly ℝ 0 0 2).eval 0 = -(1 / 2) ∧
      1 - jacobiLargestZero 0 0 2 ≤ 1 / 2 := by
  have h1 : (normJacobiPoly ℝ 0 0 2).eval 1 = 1 :=
    eval_one_normJacobiPoly (by norm_num) 2
  have hm1 : (normJacobiPoly ℝ 0 0 2).eval (-1) = 1 := by
    rw [eval_neg_one_normJacobiPoly_symm (by norm_num) 2]
    norm_num
  have h0 : (normJacobiPoly ℝ 0 0 2).eval 0 = -(1 / 2) := by
    conv_lhs =>
      arg 2
      rw [show (0 : ℝ) = 1 / 2 - 2⁻¹ by norm_num]
    rw [eval_normJacobiPoly_symm_eq_gegenbauerPoly (lam := 1 / 2) (by norm_num) 2 0]
    have hP : (gegenbauerPoly ℝ (1 / 2) 2).eval 0 = -(1 / 2) := by
      rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]
      simp
    have hP1 : (gegenbauerPoly ℝ (1 / 2) 2).eval 1 = 1 := by
      rw [eval_one_gegenbauerPoly,
        show ((2 : ℕ) : ℝ) + 2 * (1 / 2) - 1 = ((2 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast]
      norm_num
    rw [hP, hP1, div_one]
  have hbd : 1 - jacobiLargestZero 0 0 2 ≤ 1 / 2 := by
    have h := one_sub_jacobiLargestZero_le (a := 0) (b := 0) (by norm_num) (by norm_num)
      (by omega : 1 ≤ 2)
    linarith
  exact ⟨h1, hm1, h0, hbd⟩

/-- Sharpness witness for `one_sub_jacobiLargestZero_le`: at `a = 1`, `b = 0`, `n = 1`,
`jacobiLargestZero 1 0 1 = -(1 / 3)` and equality holds in the upper bound
`1 - jacobiLargestZero 1 0 1 = 4 / 3 = 2 * (1 + 1) / (1 + 0 + 2 * 1)`. -/
theorem one_sub_jacobiLargestZero_le_sharpness :
    jacobiLargestZero 1 0 1 = -(1 / 3) ∧
      1 - jacobiLargestZero 1 0 1 = 2 * ((1 : ℝ) + 1) / ((1 : ℝ) + 0 + 2 * (1 : ℝ)) := by
  have hz : jacobiLargestZero 1 0 1 = -(1 / 3) := by
    rw [jacobiLargestZero_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hz, ?_⟩
  rw [hz]
  norm_num

end Witnesses

end Polynomial
