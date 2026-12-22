/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cauchy's Comparison Polynomial and Root Radius

For a polynomial `p` over a normed division ring `K` of degree `n = p.natDegree`, Cauchy's
comparison polynomial is `Q_p(X) = ‖p.leadingCoeff‖ X^n - ∑_{j < n} ‖p.coeff j‖ X^j ∈ ℝ[X]`.
When `1 ≤ n` and some coefficient below `n` is nonzero, `Q_p` has a unique positive root; when all
lower coefficients vanish, `0` is its unique nonnegative root. We define
`Polynomial.cauchyRootRadius p` as the greatest nonnegative root of `Q_p` when `1 ≤ n` (and `0`
otherwise), and show `‖z‖ ≤ cauchyRootRadius p < p.cauchyBound` for every root `z : K` of `p`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Polynomial.cauchyComparisonPoly`: Cauchy's real comparison polynomial `Q_p ∈ ℝ[X]`.
* `Polynomial.cauchyRootRadius`: Cauchy's root radius of `p : K[X]`, defined as the greatest
  nonnegative real root of `cauchyComparisonPoly p` when `1 ≤ p.natDegree`, and `0` otherwise.

## Main results

* `Polynomial.cauchyComparisonPoly_eval`, `Polynomial.cauchyComparisonPoly_eval_monic`,
  `Polynomial.cauchyComparisonPoly_eval_zero`, `Polynomial.cauchyComparisonPoly_eval_norm_nonpos`:
  evaluation formulas and root nonpositivity for `cauchyComparisonPoly p`.
* `Polynomial.existsUnique_pos_isRoot_cauchyComparisonPoly`,
  `Polynomial.existsUnique_nonneg_isRoot_cauchyComparisonPoly`,
  `Polynomial.existsUnique_nonneg_isRoot_cauchyComparisonPoly_iff`,
  `Polynomial.existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly`: existence and
  uniqueness of positive and greatest nonnegative roots of `cauchyComparisonPoly p`.
* `Polynomial.cauchyRootRadius_nonneg`, `Polynomial.cauchyRootRadius_isRoot`,
  `Polynomial.cauchyRootRadius_pos`, `Polynomial.cauchyRootRadius_eq_of_isRoot`,
  `Polynomial.cauchyComparisonPoly_eval_pos_of_lt`,
  `Polynomial.cauchyComparisonPoly_eval_neg_of_lt`: root radius API and sign behavior.
* `Polynomial.norm_le_cauchyRootRadius_of_isRoot`,
  `Polynomial.norm_le_of_isRoot_cauchyComparisonPoly`,
  `Polynomial.norm_le_of_nonneg_isRoot_cauchyComparisonPoly`,
  `Polynomial.cauchyRootRadius_lt_cauchyBound`: Cauchy's root radius bound and strict comparison
  with `Polynomial.cauchyBound`.
* `Polynomial.cauchyRootRadius_quadratic_witness`,
  `Polynomial.cauchyRootRadius_monomial_sharpness`,
  `Polynomial.cauchyComparisonPoly_zero_coeff_sharpness`: quadratic golden-ratio witness and
  sharpness examples.

## References

* M. Marden, *Geometry of Polynomials*, Math. Surveys No. 3, Amer. Math. Soc., Providence, RI,
  1966, p. 122, doi:10.1090/surv/003.
* N. A. Rather, Suhail Gulzar, *On annulus containing all the zeros of a polynomial*,
  arXiv:1312.0135 (2013) (source licensed under CC-PDDC).

## Tags

polynomial, Cauchy comparison polynomial, Cauchy root radius, root bound
-/

public section

namespace Polynomial

section CauchyComparison

variable {K : Type*} [NormedDivisionRing K]

/-- Cauchy's real comparison polynomial associated to `p : K[X]`, given by
`‖p.leadingCoeff‖ * X ^ p.natDegree - ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * X ^ j`. -/
noncomputable def cauchyComparisonPoly (p : K[X]) : ℝ[X] :=
  C ‖p.leadingCoeff‖ * X ^ p.natDegree - ∑ j ∈ Finset.range p.natDegree, C ‖p.coeff j‖ * X ^ j

/-- Definitional formula for `Polynomial.cauchyComparisonPoly`. -/
theorem cauchyComparisonPoly_def (p : K[X]) :
    cauchyComparisonPoly p =
      C ‖p.leadingCoeff‖ * X ^ p.natDegree -
        ∑ j ∈ Finset.range p.natDegree, C ‖p.coeff j‖ * X ^ j := by
  rfl

/-- Evaluation of `Polynomial.cauchyComparisonPoly` at a real scalar. -/
@[simp]
theorem cauchyComparisonPoly_eval (p : K[X]) (x : ℝ) :
    (cauchyComparisonPoly p).eval x =
      ‖p.leadingCoeff‖ * x ^ p.natDegree -
        ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * x ^ j := by
  simp [cauchyComparisonPoly_def, eval_finsetSum]

/-- Evaluation of `Polynomial.cauchyComparisonPoly` for a monic polynomial. -/
theorem cauchyComparisonPoly_eval_monic {p : K[X]} (hp : p.Monic) (x : ℝ) :
    (cauchyComparisonPoly p).eval x =
      x ^ p.natDegree - ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * x ^ j := by
  rw [cauchyComparisonPoly_eval, hp.leadingCoeff, norm_one, one_mul]

/-- When all coefficients of `p` of degree strictly less than `p.natDegree` vanish, its Cauchy
comparison polynomial reduces to `C ‖p.leadingCoeff‖ * X ^ p.natDegree`. -/
theorem cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero {p : K[X]}
    (h0 : ∀ j < p.natDegree, p.coeff j = 0) :
    cauchyComparisonPoly p = C ‖p.leadingCoeff‖ * X ^ p.natDegree := by
  rw [cauchyComparisonPoly_def, Finset.sum_eq_zero fun j hj ↦ ?_, sub_zero]
  rw [h0 j (Finset.mem_range.mp hj), norm_zero, map_zero, zero_mul]

/-- For a nonconstant polynomial `p`, evaluating `cauchyComparisonPoly p` at `0` yields
`-‖p.coeff 0‖`. -/
theorem cauchyComparisonPoly_eval_zero {p : K[X]} (hp : 1 ≤ p.natDegree) :
    (cauchyComparisonPoly p).eval 0 = -‖p.coeff 0‖ := by
  rw [cauchyComparisonPoly_eval, zero_pow (by omega), mul_zero, zero_sub]
  rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by rw [zero_pow hj0, mul_zero])
    (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hp))), pow_zero, mul_one]

/-- At the norm of any root `z` of `p`, the Cauchy comparison polynomial is nonpositive. -/
theorem cauchyComparisonPoly_eval_norm_nonpos (p : K[X]) {z : K} (hz : p.IsRoot z) :
    (cauchyComparisonPoly p).eval ‖z‖ ≤ 0 := by
  have heval : p.eval z = 0 := hz.eq_zero
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at heval
  have hlead :
      p.leadingCoeff * z ^ p.natDegree = -∑ j ∈ Finset.range p.natDegree, p.coeff j * z ^ j :=
    eq_neg_of_add_eq_zero_right heval
  have hnorm :
      ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree ≤
        ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * ‖z‖ ^ j := by
    calc
      ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree
          = ‖∑ j ∈ Finset.range p.natDegree, p.coeff j * z ^ j‖ := by
        rw [← norm_pow, ← norm_mul, hlead, norm_neg]
      _ ≤ ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * ‖z‖ ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow]
  rw [cauchyComparisonPoly_eval]
  exact sub_nonpos.mpr hnorm

/-! ### Auxiliary Normalized Function on `(0, ∞)` -/

private noncomputable def cauchyRatioEval (p : K[X]) (x : ℝ) : ℝ :=
  ‖p.leadingCoeff‖ - ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ / x ^ (p.natDegree - j)

private lemma pow_mul_cauchyRatioEval (p : K[X]) {x : ℝ} (hx : x ≠ 0) :
    x ^ p.natDegree * cauchyRatioEval p x = (cauchyComparisonPoly p).eval x := by
  rw [cauchyRatioEval, cauchyComparisonPoly_eval, mul_sub, mul_comm (x ^ p.natDegree),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow : x ^ p.natDegree = x ^ (p.natDegree - j) * x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
  calc
    x ^ p.natDegree * (‖p.coeff j‖ / x ^ (p.natDegree - j))
        = x ^ j * ‖p.coeff j‖ * x ^ (p.natDegree - j) / x ^ (p.natDegree - j) := by
      rw [hpow]; ring
    _ = ‖p.coeff j‖ * x ^ j := by rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hx), mul_comm]

private lemma cauchyRatioEval_lt_of_lt {p : K[X]} (hj : ∃ j < p.natDegree, p.coeff j ≠ 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    cauchyRatioEval p x < cauchyRatioEval p y := by
  rcases hj with ⟨j₀, hj₀, hc₀⟩
  rw [cauchyRatioEval, cauchyRatioEval]
  refine sub_lt_sub_left (Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_range.mpr hj₀, ?_⟩) _
  · intro j hj'
    have hpow := pow_lt_pow_left₀ hxy hx.le (Nat.sub_pos_of_lt (Finset.mem_range.mp hj')).ne'
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hx _) hpow.le
  · have hpow := pow_lt_pow_left₀ hxy hx.le (Nat.sub_pos_of_lt hj₀).ne'
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr hc₀) (pow_pos hx _) hpow

private lemma cauchyRatioEval_pos_large {p : K[X]} (hp : 1 ≤ p.natDegree) :
    ∃ b : ℝ, 1 ≤ b ∧ 0 < cauchyRatioEval p b := by
  have hlead : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  set S : ℝ := ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set b : ℝ := 1 + S / ‖p.leadingCoeff‖
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (div_nonneg hS hlead.le)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hmul : S < ‖p.leadingCoeff‖ * b := by
    calc
      S = ‖p.leadingCoeff‖ * (S / ‖p.leadingCoeff‖) := (mul_div_cancel₀ _ hlead.ne').symm
      _ < ‖p.leadingCoeff‖ * b := mul_lt_mul_of_pos_left (lt_one_add _) hlead
  have hSb : S / b < ‖p.leadingCoeff‖ := (div_lt_iff₀ hb_pos).mpr hmul
  have hsum :
      ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ / b ^ (p.natDegree - j) ≤ S / b := by
    calc
      ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ / b ^ (p.natDegree - j)
          ≤ ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ / b :=
        Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (norm_nonneg _) hb_pos
          (le_self_pow₀ hb1 (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne')
      _ = S / b := by simp only [S, div_eq_mul_inv, Finset.sum_mul]
  exact ⟨b, hb1, by rw [cauchyRatioEval]; linarith [hSb, hsum]⟩

private lemma cauchyRatioEval_neg_small {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hj : ∃ j < p.natDegree, p.coeff j ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ cauchyRatioEval p a < 0 := by
  rcases hj with ⟨j₀, hj₀, hc₀⟩
  have hlead : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have hc : 0 < ‖p.coeff j₀‖ := norm_pos_iff.mpr hc₀
  set a : ℝ := ‖p.coeff j₀‖ / (2 * ‖p.leadingCoeff‖ + ‖p.coeff j₀‖)
  have hden : 0 < 2 * ‖p.leadingCoeff‖ + ‖p.coeff j₀‖ := by positivity
  have ha0 : 0 < a := div_pos hc hden
  have ha1 : a < 1 := (div_lt_one hden).mpr (by linarith)
  have hpow : a ^ (p.natDegree - j₀) ≤ a := by
    simpa using pow_le_pow_of_le_one ha0.le ha1.le (Nat.sub_pos_of_lt hj₀)
  have hterm : ‖p.coeff j₀‖ / a ≤ ‖p.coeff j₀‖ / a ^ (p.natDegree - j₀) :=
    div_le_div_of_nonneg_left hc.le (pow_pos ha0 _) hpow
  have hsingle :
      ‖p.coeff j₀‖ / a ^ (p.natDegree - j₀) ≤
        ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ / a ^ (p.natDegree - j) :=
    Finset.single_le_sum (fun j _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg ha0.le _))
      (Finset.mem_range.mpr hj₀)
  have hca : ‖p.coeff j₀‖ / a = 2 * ‖p.leadingCoeff‖ + ‖p.coeff j₀‖ := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne']
  exact ⟨a, ha0, ha1, by rw [cauchyRatioEval]; linarith [hterm, hsingle, hca, hlead]⟩

private lemma cauchyComparisonPoly_isRoot_iff_zero_of_coeff_zero {p : K[X]}
    (hp : 1 ≤ p.natDegree) (h0 : ∀ j < p.natDegree, p.coeff j = 0) (x : ℝ) :
    (cauchyComparisonPoly p).IsRoot x ↔ x = 0 := by
  have hlead : ‖p.leadingCoeff‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  rw [IsRoot, cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero h0, eval_mul, eval_C, eval_pow,
    eval_X, mul_eq_zero, or_iff_right hlead, pow_eq_zero_iff (by omega)]

private lemma cauchyRatioEval_eq_zero_of_isRoot {p : K[X]} {x : ℝ} (hx : x ≠ 0)
    (hroot : (cauchyComparisonPoly p).IsRoot x) : cauchyRatioEval p x = 0 :=
  (mul_eq_zero.mp (by rw [pow_mul_cauchyRatioEval p hx, hroot.eq_zero])).resolve_left
    (pow_ne_zero _ hx)

/-! ### Existence and Uniqueness of Comparison Roots -/

/-- When `1 ≤ p.natDegree` and at least one coefficient of degree strictly below `p.natDegree`
is nonzero, `cauchyComparisonPoly p` has a unique strictly positive real root. -/
theorem existsUnique_pos_isRoot_cauchyComparisonPoly {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hj : ∃ j < p.natDegree, p.coeff j ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ (cauchyComparisonPoly p).IsRoot r := by
  obtain ⟨a, ha0, ha1, ha_neg⟩ := cauchyRatioEval_neg_small hp hj
  obtain ⟨b, hb1, hb_pos⟩ := cauchyRatioEval_pos_large hp
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hea : (cauchyComparisonPoly p).eval a < 0 :=
    pow_mul_cauchyRatioEval p ha0.ne' ▸ mul_neg_of_pos_of_neg (pow_pos ha0 _) ha_neg
  have heb : 0 < (cauchyComparisonPoly p).eval b :=
    pow_mul_cauchyRatioEval p hb0.ne' ▸ mul_pos (pow_pos hb0 _) hb_pos
  obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_Icc (ha1.le.trans hb1)
    (cauchyComparisonPoly p).continuous.continuousOn ⟨hea.le, heb.le⟩
  dsimp only at hr_eval
  have hr0 : 0 < r := lt_of_lt_of_le ha0 hr_mem.1
  refine ⟨r, ⟨hr0, hr_eval⟩, fun x ⟨hx0, hx_root⟩ ↦ ?_⟩
  have hrx : cauchyRatioEval p r = 0 := cauchyRatioEval_eq_zero_of_isRoot hr0.ne' hr_eval
  have hxx : cauchyRatioEval p x = 0 := cauchyRatioEval_eq_zero_of_isRoot hx0.ne' hx_root
  rcases lt_trichotomy x r with hlt | heq | hgt
  · exact False.elim ((cauchyRatioEval_lt_of_lt hj hx0 hlt).ne (hxx.trans hrx.symm))
  · exact heq
  · exact False.elim ((cauchyRatioEval_lt_of_lt hj hr0 hgt).ne (hrx.trans hxx.symm))

/-- When `1 ≤ p.natDegree`, `cauchyComparisonPoly p` has a unique greatest nonnegative real root
(equal to its unique positive root if some lower coefficient is nonzero, and `0` otherwise). -/
theorem existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly {p : K[X]}
    (hp : 1 ≤ p.natDegree) :
    ∃! r : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧ (cauchyComparisonPoly p).IsRoot x} r := by
  classical
  by_cases hj : ∃ j < p.natDegree, p.coeff j ≠ 0
  · obtain ⟨r, ⟨hr0, hr⟩, huniq⟩ := existsUnique_pos_isRoot_cauchyComparisonPoly hp hj
    refine ⟨r, ⟨⟨hr0.le, hr⟩, fun x hx ↦ ?_⟩, fun r' hr' ↦ ?_⟩
    · rcases eq_or_lt_of_le hx.1 with h0 | hx_pos
      · rw [← h0]; exact hr0.le
      · exact (huniq x ⟨hx_pos, hx.2⟩).le
    · rcases eq_or_lt_of_le hr'.1.1 with h0 | hr'_pos
      · rw [← h0] at hr'; exact False.elim (hr0.not_ge (hr'.2 ⟨hr0.le, hr⟩))
      · exact huniq r' ⟨hr'_pos, hr'.1.2⟩
  · push Not at hj
    have hiff := cauchyComparisonPoly_isRoot_iff_zero_of_coeff_zero hp hj
    exact ⟨0, ⟨⟨le_rfl, (hiff 0).mpr rfl⟩, fun x hx ↦ ((hiff x).mp hx.2).le⟩,
      fun r' hr' ↦ (hiff r').mp hr'.1.2⟩

/-- Exact characterization of when `cauchyComparisonPoly p` has a unique nonnegative real root:
for `1 ≤ p.natDegree`, uniqueness holds iff `p.coeff 0 ≠ 0` or all lower coefficients vanish. -/
theorem existsUnique_nonneg_isRoot_cauchyComparisonPoly_iff {p : K[X]} (hp : 1 ≤ p.natDegree) :
    (∃! r : ℝ, 0 ≤ r ∧ (cauchyComparisonPoly p).IsRoot r) ↔
      p.coeff 0 ≠ 0 ∨ ∀ j < p.natDegree, p.coeff j = 0 := by
  constructor
  · rintro ⟨_, _, huniq⟩
    by_cases h0 : p.coeff 0 = 0
    · right
      by_contra hne
      push Not at hne
      obtain ⟨rpos, ⟨hrpos, hr_root⟩, _⟩ := existsUnique_pos_isRoot_cauchyComparisonPoly hp hne
      have hroot0 : (cauchyComparisonPoly p).IsRoot 0 := by
        rw [IsRoot, cauchyComparisonPoly_eval_zero hp, h0, norm_zero, neg_zero]
      linarith [huniq 0 ⟨le_rfl, hroot0⟩, huniq rpos ⟨hrpos.le, hr_root⟩]
    · exact Or.inl h0
  · rintro (h0 | hall)
    · obtain ⟨r, ⟨hr0, hr⟩, huniq⟩ :=
        existsUnique_pos_isRoot_cauchyComparisonPoly hp ⟨0, hp, h0⟩
      refine ⟨r, ⟨hr0.le, hr⟩, fun x ⟨hx0, hx⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · have hneg : (cauchyComparisonPoly p).eval 0 < 0 := by
          rw [cauchyComparisonPoly_eval_zero hp]
          exact neg_lt_zero.mpr (norm_pos_iff.mpr h0)
        exact False.elim (hneg.ne hx.eq_zero)
      · exact huniq x ⟨hx_pos, hx⟩
    · have hiff := cauchyComparisonPoly_isRoot_iff_zero_of_coeff_zero hp hall
      exact ⟨0, ⟨le_rfl, (hiff 0).mpr rfl⟩, fun x ⟨_, hx⟩ ↦ (hiff x).mp hx⟩

/-- When `1 ≤ p.natDegree` and either `p.coeff 0 ≠ 0` or every coefficient below `p.natDegree`
vanishes, `cauchyComparisonPoly p` has a unique nonnegative real root. -/
theorem existsUnique_nonneg_isRoot_cauchyComparisonPoly {p : K[X]} (hp : 1 ≤ p.natDegree)
    (h0 : p.coeff 0 ≠ 0 ∨ ∀ j < p.natDegree, p.coeff j = 0) :
    ∃! r : ℝ, 0 ≤ r ∧ (cauchyComparisonPoly p).IsRoot r :=
  (existsUnique_nonneg_isRoot_cauchyComparisonPoly_iff hp).mpr h0

/-! ### Cauchy's Root Radius and Sign Properties -/

/-- Cauchy's root radius of a polynomial `p : K[X]`, defined as the greatest nonnegative real root
of `cauchyComparisonPoly p` when `1 ≤ p.natDegree`, and `0` otherwise. -/
noncomputable def cauchyRootRadius (p : K[X]) : ℝ :=
  if hp : 1 ≤ p.natDegree then
    Classical.choose (existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly hp).exists
  else 0

private lemma cauchyRootRadius_isGreatest {p : K[X]} (hp : 1 ≤ p.natDegree) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ (cauchyComparisonPoly p).IsRoot x} (cauchyRootRadius p) := by
  simp only [cauchyRootRadius, hp, ↓reduceDIte]
  exact Classical.choose_spec
    (existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly hp).exists

/-- Cauchy's root radius is always nonnegative. -/
theorem cauchyRootRadius_nonneg (p : K[X]) : 0 ≤ cauchyRootRadius p := by
  by_cases hp : 1 ≤ p.natDegree
  · exact (cauchyRootRadius_isGreatest hp).1.1
  · simp only [cauchyRootRadius, hp, ↓reduceDIte, le_rfl]

/-- For every nonconstant polynomial `p`, `cauchyRootRadius p` is a root of
`cauchyComparisonPoly p`. -/
theorem cauchyRootRadius_isRoot {p : K[X]} (hp : 1 ≤ p.natDegree) :
    (cauchyComparisonPoly p).IsRoot (cauchyRootRadius p) :=
  (cauchyRootRadius_isGreatest hp).1.2

/-- Every nonnegative root of `cauchyComparisonPoly p` is bounded above by
`cauchyRootRadius p`. -/
theorem le_cauchyRootRadius_of_nonneg_isRoot {p : K[X]} (hp : 1 ≤ p.natDegree) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (cauchyComparisonPoly p).IsRoot r) :
    r ≤ cauchyRootRadius p :=
  (cauchyRootRadius_isGreatest hp).2 ⟨hr0, hr⟩

/-- When `1 ≤ p.natDegree` and at least one lower-order coefficient of `p` is nonzero,
`cauchyRootRadius p` is strictly positive. -/
theorem cauchyRootRadius_pos {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hj : ∃ j < p.natDegree, p.coeff j ≠ 0) :
    0 < cauchyRootRadius p := by
  obtain ⟨r, ⟨hr0, hr⟩, _⟩ := existsUnique_pos_isRoot_cauchyComparisonPoly hp hj
  exact lt_of_lt_of_le hr0 (le_cauchyRootRadius_of_nonneg_isRoot hp hr0.le hr)

/-- When all coefficients of `p` below `p.natDegree` vanish, `cauchyRootRadius p = 0`. -/
theorem cauchyRootRadius_eq_zero_of_forall_coeff_zero {p : K[X]}
    (h0 : ∀ j < p.natDegree, p.coeff j = 0) :
    cauchyRootRadius p = 0 := by
  by_cases hp : 1 ≤ p.natDegree
  · exact (cauchyComparisonPoly_isRoot_iff_zero_of_coeff_zero hp h0 _).mp
      (cauchyRootRadius_isRoot hp)
  · simp only [cauchyRootRadius, hp, ↓reduceDIte]

private lemma exists_coeff_ne_zero_of_pos_cauchyRootRadius {p : K[X]}
    (hpos : 0 < cauchyRootRadius p) :
    ∃ j < p.natDegree, p.coeff j ≠ 0 := by
  by_contra hno
  push Not at hno
  linarith [cauchyRootRadius_eq_zero_of_forall_coeff_zero hno]

/-- Any strictly positive root of `cauchyComparisonPoly p` coincides with `cauchyRootRadius p`. -/
theorem cauchyRootRadius_eq_of_isRoot {p : K[X]} (hp : 1 ≤ p.natDegree) {r : ℝ} (hr0 : 0 < r)
    (hr : (cauchyComparisonPoly p).IsRoot r) :
    cauchyRootRadius p = r := by
  have hcr_pos : 0 < cauchyRootRadius p :=
    lt_of_lt_of_le hr0 (le_cauchyRootRadius_of_nonneg_isRoot hp hr0.le hr)
  have hj := exists_coeff_ne_zero_of_pos_cauchyRootRadius hcr_pos
  obtain ⟨_, _, huniq⟩ := existsUnique_pos_isRoot_cauchyComparisonPoly hp hj
  exact (huniq (cauchyRootRadius p) ⟨hcr_pos, cauchyRootRadius_isRoot hp⟩).trans
    (huniq r ⟨hr0, hr⟩).symm

/-- When uniqueness of nonnegative roots holds (`p.coeff 0 ≠ 0` or all lower coefficients vanish),
any nonnegative root of `cauchyComparisonPoly p` coincides with `cauchyRootRadius p`. -/
theorem cauchyRootRadius_eq_of_nonneg_isRoot {p : K[X]} (hp : 1 ≤ p.natDegree)
    (h0 : p.coeff 0 ≠ 0 ∨ ∀ j < p.natDegree, p.coeff j = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (cauchyComparisonPoly p).IsRoot r) :
    cauchyRootRadius p = r := by
  obtain ⟨_, _, huniq⟩ := existsUnique_nonneg_isRoot_cauchyComparisonPoly hp h0
  exact (huniq (cauchyRootRadius p) ⟨cauchyRootRadius_nonneg p, cauchyRootRadius_isRoot hp⟩).trans
    (huniq r ⟨hr0, hr⟩).symm

/-- Strictly to the right of `cauchyRootRadius p`, `cauchyComparisonPoly p` takes strictly
positive values. -/
theorem cauchyComparisonPoly_eval_pos_of_lt {p : K[X]} (hp : 1 ≤ p.natDegree) {x : ℝ}
    (hx : cauchyRootRadius p < x) :
    0 < (cauchyComparisonPoly p).eval x := by
  have hx0 : 0 < x := lt_of_le_of_lt (cauchyRootRadius_nonneg p) hx
  by_cases hj : ∃ j < p.natDegree, p.coeff j ≠ 0
  · have hcr_pos : 0 < cauchyRootRadius p := cauchyRootRadius_pos hp hj
    have hx_ratio : 0 < cauchyRatioEval p x := by
      rw [← cauchyRatioEval_eq_zero_of_isRoot hcr_pos.ne' (cauchyRootRadius_isRoot hp)]
      exact cauchyRatioEval_lt_of_lt hj hcr_pos hx
    rw [← pow_mul_cauchyRatioEval p hx0.ne']
    exact mul_pos (pow_pos hx0 _) hx_ratio
  · push Not at hj
    have hlead : 0 < ‖p.leadingCoeff‖ :=
      norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
    rw [cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero hj, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_pos hlead (pow_pos hx0 _)

/-- On `(0, cauchyRootRadius p)`, `cauchyComparisonPoly p` takes strictly negative values. -/
theorem cauchyComparisonPoly_eval_neg_of_lt {p : K[X]} (hp : 1 ≤ p.natDegree) {x : ℝ}
    (hx0 : 0 < x) (hx : x < cauchyRootRadius p) :
    (cauchyComparisonPoly p).eval x < 0 := by
  have hcr_pos : 0 < cauchyRootRadius p := lt_trans hx0 hx
  have hj := exists_coeff_ne_zero_of_pos_cauchyRootRadius hcr_pos
  have hx_ratio : cauchyRatioEval p x < 0 := by
    rw [← cauchyRatioEval_eq_zero_of_isRoot hcr_pos.ne' (cauchyRootRadius_isRoot hp)]
    exact cauchyRatioEval_lt_of_lt hj hx0 hx
  rw [← pow_mul_cauchyRatioEval p hx0.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hx0 _) hx_ratio

/-! ### Cauchy's Root Bound Theorems and Comparison with `Polynomial.cauchyBound` -/

/-- **Cauchy's Root Radius Theorem**: every root `z` of a nonconstant polynomial `p` over a normed
division ring satisfies `‖z‖ ≤ cauchyRootRadius p`. -/
theorem norm_le_cauchyRootRadius_of_isRoot {p : K[X]} (hp : 1 ≤ p.natDegree) {z : K}
    (hz : p.IsRoot z) :
    ‖z‖ ≤ cauchyRootRadius p := by
  by_contra! hlt
  linarith [cauchyComparisonPoly_eval_pos_of_lt hp hlt,
    cauchyComparisonPoly_eval_norm_nonpos p hz]

/-- Every root `z` of a nonconstant polynomial `p` satisfies `‖z‖ ≤ r` for any strictly positive
root `r` of `cauchyComparisonPoly p`. -/
theorem norm_le_of_isRoot_cauchyComparisonPoly {p : K[X]} (hp : 1 ≤ p.natDegree) {r : ℝ}
    (hr0 : 0 < r) (hr : (cauchyComparisonPoly p).IsRoot r) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ r := by
  rw [← cauchyRootRadius_eq_of_isRoot hp hr0 hr]
  exact norm_le_cauchyRootRadius_of_isRoot hp hz

/-- When `p.coeff 0 ≠ 0` or every lower-order coefficient vanishes, every root `z` of `p`
satisfies `‖z‖ ≤ r` for any nonnegative root `r` of `cauchyComparisonPoly p`. -/
theorem norm_le_of_nonneg_isRoot_cauchyComparisonPoly {p : K[X]} (hp : 1 ≤ p.natDegree)
    (h0 : p.coeff 0 ≠ 0 ∨ ∀ j < p.natDegree, p.coeff j = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (cauchyComparisonPoly p).IsRoot r) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ r := by
  rw [← cauchyRootRadius_eq_of_nonneg_isRoot hp h0 hr0 hr]
  exact norm_le_cauchyRootRadius_of_isRoot hp hz

/-- For every nonconstant polynomial `p`, `cauchyRootRadius p` is strictly smaller than Mathlib's
`Polynomial.cauchyBound p`. -/
theorem cauchyRootRadius_lt_cauchyBound {p : K[X]} (hp : 1 ≤ p.natDegree) :
    cauchyRootRadius p < (p.cauchyBound : ℝ) := by
  set B : ℝ := (p.cauchyBound : ℝ)
  have hB1 : 1 ≤ B := by exact_mod_cast one_le_cauchyBound p
  have hlead : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  by_cases hM : Finset.sup (Finset.range p.natDegree) (‖p.coeff ·‖₊) = 0
  · have hzero : ∀ j < p.natDegree, p.coeff j = 0 := fun j hj ↦ by
      have hj_le :
          ‖p.coeff j‖₊ ≤ Finset.sup (Finset.range p.natDegree) (fun k ↦ ‖p.coeff k‖₊) :=
        Finset.le_sup (f := fun k ↦ ‖p.coeff k‖₊) (Finset.mem_range.mpr hj)
      rw [hM, nonpos_iff_eq_zero, nnNorm_eq_zero] at hj_le
      exact hj_le
    rw [cauchyRootRadius_eq_zero_of_forall_coeff_zero hzero]
    exact lt_of_lt_of_le zero_lt_one hB1
  · have hB_eq :
        B = ((Finset.range p.natDegree).sup (fun k ↦ ‖p.coeff k‖₊) : NNReal) /
          ‖p.leadingCoeff‖ + 1 := by
      dsimp [B]; rw [cauchyBound]; push_cast; rfl
    have hbound :
        ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * B ^ j ≤
          ‖p.leadingCoeff‖ * (B ^ p.natDegree - 1) := by
      calc
        ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * B ^ j
            ≤ ∑ j ∈ Finset.range p.natDegree, (B - 1) * ‖p.leadingCoeff‖ * B ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le :
              ‖p.coeff j‖ ≤
                ((Finset.range p.natDegree).sup (fun k ↦ ‖p.coeff k‖₊) : NNReal) := by
            exact_mod_cast Finset.le_sup (f := fun k ↦ ‖p.coeff k‖₊) hj
          have hcoeff : ‖p.coeff j‖ ≤ (B - 1) * ‖p.leadingCoeff‖ := by
            rw [show B - 1 = ((Finset.range p.natDegree).sup (fun k ↦ ‖p.coeff k‖₊) : NNReal) /
              ‖p.leadingCoeff‖ by linarith [hB_eq], div_mul_cancel₀ _ hlead.ne']
            exact hj_le
          exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (zero_le_one.trans hB1) _)
        _ = ‖p.leadingCoeff‖ * ((∑ j ∈ Finset.range p.natDegree, B ^ j) * (B - 1)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ‖p.leadingCoeff‖ * (B ^ p.natDegree - 1) := by rw [geom_sum_mul]
    have hB_eval_pos : 0 < (cauchyComparisonPoly p).eval B := by
      rw [cauchyComparisonPoly_eval]; linarith
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hB_eval_pos.ne' (heq ▸ (cauchyRootRadius_isRoot hp).eq_zero)
    · linarith [cauchyComparisonPoly_eval_neg_of_lt hp (lt_of_lt_of_le zero_lt_one hB1) hlt]

end CauchyComparison

/-! ### Non-Degenerate Witnesses and Sharpness -/

section Witnesses

/-- Non-degenerate quadratic witness over `ℝ`: for `p = X ^ 2 - X - 1`, `p.natDegree = 2`,
`cauchyRootRadius p = (1 + Real.sqrt 5) / 2`, every real root `z` of `p` satisfies
`‖z‖ ≤ (1 + Real.sqrt 5) / 2`, and `(1 + Real.sqrt 5) / 2` itself is a root of `p`. -/
theorem cauchyRootRadius_quadratic_witness :
    let p : ℝ[X] := X ^ 2 - X - 1
    p.natDegree = 2 ∧
      cauchyRootRadius p = (1 + Real.sqrt 5) / 2 ∧
      p.IsRoot ((1 + Real.sqrt 5) / 2) ∧
      ∀ z : ℝ, p.IsRoot z → ‖z‖ ≤ (1 + Real.sqrt 5) / 2 := by
  intro p
  have hdeg : p.natDegree = 2 := by simp only [p]; compute_degree!
  have hp1 : 1 ≤ p.natDegree := by omega
  have hlead : p.leadingCoeff = 1 := by rw [leadingCoeff, hdeg]; simp [p, coeff_X, coeff_one]
  set phi : ℝ := (1 + Real.sqrt 5) / 2
  have hphi_sq : phi ^ 2 - phi - 1 = 0 := by
    dsimp [phi]
    linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
      show ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 =
        (Real.sqrt 5 ^ 2 - 5) / 4 by ring]
  have hphi_root : (cauchyComparisonPoly p).IsRoot phi := by
    rw [IsRoot, cauchyComparisonPoly_eval, hdeg, hlead, norm_one, one_mul,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : p.coeff 0 = -1 := by simp [p, coeff_X]
    have hc1 : p.coeff 1 = -1 := by simp [p, coeff_X, coeff_one]
    rw [hc0, hc1, norm_neg, norm_one]; norm_num; linarith
  have hrad : cauchyRootRadius p = phi :=
    cauchyRootRadius_eq_of_isRoot hp1 (by positivity) hphi_root
  have hphi_p : p.IsRoot phi := by
    simp only [p, IsRoot, eval_sub, eval_pow, eval_X, eval_one]; exact hphi_sq
  exact ⟨hdeg, hrad, hphi_p, fun z hz ↦ hrad ▸ norm_le_cauchyRootRadius_of_isRoot hp1 hz⟩

/-- Sharpness witness for the nonzero lower-coefficient hypothesis in
`existsUnique_pos_isRoot_cauchyComparisonPoly` and `cauchyRootRadius_pos`: for `p = (X : ℝ[X])`,
`1 ≤ p.natDegree`, `cauchyRootRadius p = 0`, and `cauchyComparisonPoly p` has no strictly positive
real root. -/
theorem cauchyRootRadius_monomial_sharpness :
    let p : ℝ[X] := X
    1 ≤ p.natDegree ∧
      cauchyRootRadius p = 0 ∧
      ∀ r : ℝ, 0 < r → ¬ (cauchyComparisonPoly p).IsRoot r := by
  intro p
  have hzero : ∀ j < p.natDegree, p.coeff j = 0 := fun j hj ↦ by
    have hj0 : j = 0 := by have hdeg : p.natDegree = 1 := natDegree_X; omega
    rw [hj0]; simp [p]
  have hcomp : cauchyComparisonPoly p = X := by
    rw [cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero hzero]; simp [p]
  refine ⟨by simp [p], cauchyRootRadius_eq_zero_of_forall_coeff_zero hzero, fun r hr0 hr ↦ ?_⟩
  rw [IsRoot, hcomp, eval_X] at hr; linarith

/-- Multiplicity witness showing why `existsUnique_nonneg_isRoot_cauchyComparisonPoly` and
`norm_le_of_nonneg_isRoot_cauchyComparisonPoly` require `p.coeff 0 ≠ 0 ∨ ∀ j < p.natDegree,
p.coeff j = 0` (or `0 < r`): for `p = X ^ 2 - X : ℝ[X]`, both `0` and `1` are nonnegative roots of
`cauchyComparisonPoly p`, `cauchyRootRadius p = 1`, and `z = 1` is a root of `p` with
`¬ ‖z‖ ≤ 0`. -/
theorem cauchyComparisonPoly_zero_coeff_sharpness :
    let p : ℝ[X] := X ^ 2 - X
    1 ≤ p.natDegree ∧
      (0 ≤ (0 : ℝ) ∧ (cauchyComparisonPoly p).IsRoot 0) ∧
      (0 < (1 : ℝ) ∧ (cauchyComparisonPoly p).IsRoot 1) ∧
      cauchyRootRadius p = 1 ∧
      p.IsRoot 1 ∧
      ¬ ‖(1 : ℝ)‖ ≤ (0 : ℝ) := by
  intro p
  have hdeg : p.natDegree = 2 := by simp only [p]; compute_degree!
  have hp1 : 1 ≤ p.natDegree := by omega
  have hlead : p.leadingCoeff = 1 := by rw [leadingCoeff, hdeg]; simp [p, coeff_X]
  have hc0 : p.coeff 0 = 0 := by simp [p]
  have hc1 : p.coeff 1 = -1 := by simp [p, coeff_X]
  have hr0 : (cauchyComparisonPoly p).IsRoot 0 := by
    rw [IsRoot, cauchyComparisonPoly_eval_zero hp1, hc0, norm_zero, neg_zero]
  have hr1 : (cauchyComparisonPoly p).IsRoot 1 := by
    rw [IsRoot, cauchyComparisonPoly_eval, hdeg, hlead, norm_one, one_mul,
      Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, norm_zero, norm_neg, norm_one]
    norm_num
  exact ⟨hp1, ⟨le_rfl, hr0⟩, ⟨zero_lt_one, hr1⟩,
    cauchyRootRadius_eq_of_isRoot hp1 zero_lt_one hr1, by simp [p, IsRoot], by norm_num⟩

end Witnesses

end Polynomial
