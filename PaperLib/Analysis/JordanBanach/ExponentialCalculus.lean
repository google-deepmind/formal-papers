/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Graded Jordan Cauchy Products, Differentiation, and Second-Order Expansions

This module develops graded nonassociative Cauchy products, the exponential addition law inside
associative closed Jordan subalgebras, and the differential calculus and second-order remainder
bounds for the Jordan exponential:

1. **Graded nonassociative Cauchy products and associative addition**: `JordanBanach.cauchyMul`,
   `JordanBanach.quadCauchy`, scalar exponential Cauchy product identities
   `Real.cauchyMul_pow_div_factorial` and `Real.cauchyMul_mul_pow_div_factorial`, absolute
   convergence and `tsum` product identities (`JordanBanach.tsum_mul_tsum_eq_tsum_cauchyMul`,
   `JordanBanach.tsum_quadCauchy_eq_quadOp`), degree `0, 1, 2` Taylor coefficient identities
   (`JordanBanach.expTerm_cauchyMul_deg_zero`, `JordanBanach.expTerm_cauchyMul_deg_one`,
   `JordanBanach.expTerm_cauchyMul_deg_two`, `JordanBanach.expTerm_quadCauchy_deg_zero`,
   `JordanBanach.expTerm_quadCauchy_deg_one`, `JordanBanach.expTerm_quadCauchy_deg_two`), and
   `JordanBanach.exp_add_of_isAssoc_closedSubalgebra`.
2. **Differentiation and second-order expansions**: general-field product, triple, and quadratic
   Leibniz rules (`HasDerivAt.jordanMul`, `HasDerivAt.jordanTriple`, `HasDerivAt.quadOp`, and
   their specializations at `0`), ray differentiation `JordanBanach.hasDerivAt_exp_smul`,
   first-order chain rule `JordanBanach.hasDerivAt_exp_comp_zero`, and second-order remainder
   bounds `JordanBanach.norm_exp_mul_exp_sub_one_sub_le`,
   `JordanBanach.norm_exp_mul_exp_sub_exp_add_le`, `JordanBanach.hasDerivAt_quadOp_exp_half_zero`,
   and `JordanBanach.norm_quadOp_exp_half_sub_one_sub_le`.

## Main declarations

* `JordanBanach.cauchyMul`, `JordanBanach.cauchyMul_def`, `JordanBanach.cauchyMul_eq_sum_range`,
  `JordanBanach.cauchyMul_zero`, `JordanBanach.cauchyMul_one`, `JordanBanach.cauchyMul_two`,
  `JordanBanach.quadCauchy`, `JordanBanach.quadCauchy_def`
* `Real.cauchyMul_pow_div_factorial`, `Real.cauchyMul_mul_pow_div_factorial`
* `JordanBanach.norm_cauchyMul_le`, `JordanBanach.norm_cauchyMul_le_of_le`,
  `JordanBanach.norm_cauchyMul_le_of_zero_eq_one`, `JordanBanach.summable_norm_cauchyMul`,
  `JordanBanach.summable_cauchyMul_of_norm_le`, `JordanBanach.tsum_mul_tsum_eq_tsum_cauchyMul`,
  `JordanBanach.norm_quadCauchy_le`, `JordanBanach.norm_quadCauchy_le_of_le`,
  `JordanBanach.norm_quadCauchy_le_of_zero_eq_one`, `JordanBanach.summable_quadCauchy_of_norm_le`,
  `JordanBanach.tsum_quadCauchy_eq_quadOp`
* `JordanBanach.expTerm_cauchyMul_deg_zero`, `JordanBanach.expTerm_cauchyMul_deg_one`,
  `JordanBanach.expTerm_cauchyMul_deg_two`, `JordanBanach.expTerm_quadCauchy_deg_zero`,
  `JordanBanach.expTerm_quadCauchy_deg_one`, `JordanBanach.expTerm_quadCauchy_deg_two`,
  `JordanBanach.exp_add_of_isAssoc_closedSubalgebra`
* `HasDerivAt.jordanMul`, `HasDerivAt.jordanMul_at_zero`, `HasDerivAt.jordanTriple`,
  `HasDerivAt.jordanTriple_at_zero`, `HasDerivAt.quadOp`, `HasDerivAt.quadOp_at_zero`
* `JordanBanach.hasDerivAt_exp_smul`, `JordanBanach.hasDerivAt_exp_comp_zero`,
  `JordanBanach.norm_exp_mul_exp_sub_one_sub_le`, `JordanBanach.norm_exp_mul_exp_sub_exp_add_le`,
  `JordanBanach.hasDerivAt_quadOp_exp_half_zero`, `JordanBanach.norm_quadOp_exp_half_sub_one_sub_le`

## References

* Sarah Chehade, Shuzhou Wang, Zhenhua Wang, *Suzuki Type Estimates for Exponentiated Sums and
  Generalized Lie-Trotter Formulas in JB-Algebras*, arXiv:2306.13168 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open scoped Nat

/-! ### 1. Graded Nonassociative Cauchy Products and Associative Addition -/

namespace JordanBanach

section CauchyDef

variable {A : Type*} [NonUnitalNonAssocSemiring A]

/-- Graded nonassociative Cauchy product
`cauchyMul f g p = ∑ ij ∈ Finset.antidiagonal p, f ij.1 * g ij.2`. -/
def cauchyMul (f g : ℕ → A) (p : ℕ) : A :=
  ∑ ij ∈ Finset.antidiagonal p, f ij.1 * g ij.2

/-- Definitional formula for `JordanBanach.cauchyMul`. -/
theorem cauchyMul_def (f g : ℕ → A) (p : ℕ) :
    cauchyMul f g p = ∑ ij ∈ Finset.antidiagonal p, f ij.1 * g ij.2 := rfl

/-- Range-sum formula `cauchyMul f g p = ∑ k ∈ Finset.range (p + 1), f k * g (p - k)`. -/
theorem cauchyMul_eq_sum_range (f g : ℕ → A) (p : ℕ) :
    cauchyMul f g p = ∑ k ∈ Finset.range (p + 1), f k * g (p - k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ f k * g l) p

@[simp]
theorem cauchyMul_zero (f g : ℕ → A) : cauchyMul f g 0 = f 0 * g 0 := by
  rw [cauchyMul_eq_sum_range, Finset.sum_range_one]

/-- Degree-`1` Cauchy product `cauchyMul f g 1 = f 0 * g 1 + f 1 * g 0`. -/
theorem cauchyMul_one (f g : ℕ → A) : cauchyMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  rw [cauchyMul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]

/-- Degree-`2` Cauchy product `cauchyMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0`. -/
theorem cauchyMul_two (f g : ℕ → A) :
    cauchyMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  rw [cauchyMul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

end CauchyDef

/-- Graded quadratic Cauchy product
`quadCauchy 𝕜 f g p = (2 : 𝕜) • cauchyMul f (cauchyMul f g) p - cauchyMul (cauchyMul f f) g p`. -/
def quadCauchy (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]
    (f g : ℕ → A) (p : ℕ) : A :=
  (2 : 𝕜) • cauchyMul f (cauchyMul f g) p - cauchyMul (cauchyMul f f) g p

/-- Definitional formula for `JordanBanach.quadCauchy`. -/
theorem quadCauchy_def (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]
    (f g : ℕ → A) (p : ℕ) :
    quadCauchy 𝕜 f g p =
      (2 : 𝕜) • cauchyMul f (cauchyMul f g) p - cauchyMul (cauchyMul f f) g p := rfl

end JordanBanach

namespace Real

/-- Scalar exponential Cauchy product identity:
`cauchyMul (fun k ↦ r ^ k / k !) (fun l ↦ s ^ l / l !) p = (r + s) ^ p / p !`. -/
theorem cauchyMul_pow_div_factorial (r s : ℝ) (p : ℕ) :
    JordanBanach.cauchyMul (fun k ↦ r ^ k / (k ! : ℝ)) (fun l ↦ s ^ l / (l ! : ℝ)) p =
      (r + s) ^ p / (p ! : ℝ) := by
  rw [JordanBanach.cauchyMul_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range (p + 1),
      (r ^ k / (k ! : ℝ)) * (s ^ (p - k) / ((p - k)! : ℝ)) =
        (p ! : ℝ)⁻¹ * (r ^ k * s ^ (p - k) * (p.choose k : ℝ)) := by
    intro k hk
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : (p.choose k : ℝ) * (k ! : ℝ) * ((p - k)! : ℝ) = (p ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hch0 : (p.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpk0 : ((p - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - k))
    rw [← hfac]
    field_simp [hch0, hk0, hpk0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, inv_mul_eq_div]

/-- Scaled scalar exponential Cauchy product identity:
`cauchyMul (fun k ↦ C₁ * (r ^ k / k !)) (fun l ↦ C₂ * (s ^ l / l !)) p =`
`(C₁ * C₂) * ((r + s) ^ p / p !)`. -/
theorem cauchyMul_mul_pow_div_factorial (C₁ C₂ r s : ℝ) (p : ℕ) :
    JordanBanach.cauchyMul (fun k ↦ C₁ * (r ^ k / (k ! : ℝ)))
      (fun l ↦ C₂ * (s ^ l / (l ! : ℝ))) p = (C₁ * C₂) * ((r + s) ^ p / (p ! : ℝ)) := by
  have hmul : JordanBanach.cauchyMul (fun k ↦ C₁ * (r ^ k / (k ! : ℝ)))
      (fun l ↦ C₂ * (s ^ l / (l ! : ℝ))) p =
      (C₁ * C₂) * JordanBanach.cauchyMul (fun k ↦ r ^ k / (k ! : ℝ))
        (fun l ↦ s ^ l / (l ! : ℝ)) p := by
    simp only [JordanBanach.cauchyMul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    ring
  rw [hmul, cauchyMul_pow_div_factorial]

end Real

namespace JordanBanach

section CauchyAnalysis

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]

/-- Norm bound for `JordanBanach.cauchyMul` in terms of `cauchyMul` of the norms. -/
theorem norm_cauchyMul_le (f g : ℕ → A) (p : ℕ) :
    ‖cauchyMul f g p‖ ≤ cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖g n‖) p := by
  rw [cauchyMul_def, cauchyMul_def]
  calc
    ‖∑ ij ∈ Finset.antidiagonal p, f ij.1 * g ij.2‖
        ≤ ∑ ij ∈ Finset.antidiagonal p, ‖f ij.1 * g ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal p, ‖f ij.1‖ * ‖g ij.2‖ :=
      Finset.sum_le_sum fun ij _ ↦ PaperLib.JordanBanach.norm_mul_le' _ _

/-- Majorant norm bound `‖cauchyMul f g p‖ ≤ cauchyMul α β p` from termwise bounds. -/
theorem norm_cauchyMul_le_of_le {f g : ℕ → A} {α β : ℕ → ℝ}
    (hf : ∀ n, ‖f n‖ ≤ α n) (hg : ∀ n, ‖g n‖ ≤ β n) (p : ℕ) :
    ‖cauchyMul f g p‖ ≤ cauchyMul α β p := by
  refine (norm_cauchyMul_le f g p).trans ?_
  simp only [cauchyMul_def]
  exact Finset.sum_le_sum fun ij _ ↦
    mul_le_mul (hf ij.1) (hg ij.2) (norm_nonneg _) (le_trans (norm_nonneg _) (hf ij.1))

/-- Positive-degree norm bound `‖cauchyMul f g p‖ ≤ cauchyMul α β p` for unit-anchored sequences
(`f 0 = 1`, `g 0 = 1`, `α 0 = 1`, `β 0 = 1`), requiring no `‖(1 : A)‖ ≤ 1` hypothesis. -/
theorem norm_cauchyMul_le_of_zero_eq_one {A' : Type*} [JordanBanachAlgebra 𝕜 A']
    {f g : ℕ → A'} {α β : ℕ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ α n) (hg : ∀ n, 0 < n → ‖g n‖ ≤ β n)
    {p : ℕ} (hp : 0 < p) :
    ‖cauchyMul f g p‖ ≤ cauchyMul α β p := by
  rw [cauchyMul_def, cauchyMul_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij ↦ ?_)
  have hsum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.1 with hi0 | hi_pos
  · have hj_pos : 0 < ij.2 := by omega
    rw [hi0, hf0, one_mul, hα0, one_mul]
    exact hg ij.2 hj_pos
  · rcases Nat.eq_zero_or_pos ij.2 with hj0 | hj_pos
    · rw [hj0, hg0, mul_one, hβ0, mul_one]
      exact hf ij.1 hi_pos
    · exact (PaperLib.JordanBanach.norm_mul_le' _ _).trans
        (mul_le_mul (hf ij.1 hi_pos) (hg ij.2 hj_pos) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hf ij.1 hi_pos)))

/-- Summability of `‖cauchyMul f g p‖` from absolute summability of `f` and `g`. -/
theorem summable_norm_cauchyMul {f g : ℕ → A}
    (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    Summable fun p ↦ ‖cauchyMul f g p‖ := by
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hanti : Summable (cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖g n‖)) :=
    summable_sum_mul_antidiagonal_of_summable_mul (A := ℕ)
      (f := fun n ↦ ‖f n‖) (g := fun n ↦ ‖g n‖) hprod
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cauchyMul_le f g) hanti

/-- Summability of `cauchyMul f g` from majorized norm bounds. -/
theorem summable_cauchyMul_of_norm_le {f g : ℕ → A} {α β : ℕ → ℝ}
    (hf : ∀ n, ‖f n‖ ≤ α n) (hα : Summable α) (hg : ∀ n, ‖g n‖ ≤ β n) (hβ : Summable β) :
    Summable (cauchyMul f g) :=
  (summable_norm_cauchyMul (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf hα)
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hβ)).of_norm

/-- Nonassociative Cauchy product formula: for absolutely summable `f, g : ℕ → A`,
`(∑' n, f n) * (∑' n, g n) = ∑' p, cauchyMul f g p`. -/
theorem tsum_mul_tsum_eq_tsum_cauchyMul {f g : ℕ → A}
    (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    (∑' n, f n) * (∑' n, g n) = ∑' p, cauchyMul f g p := by
  have _cm : ContinuousMul A := PaperLib.JordanBanach.continuousMul 𝕜
  have _ts : IsTopologicalSemiring A := ⟨⟩
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ PaperLib.JordanBanach.norm_mul_le' _ _)
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  exact hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm hprod_norm.of_norm

/-- Pointwise norm bound for `JordanBanach.quadCauchy`. -/
theorem norm_quadCauchy_le (f g : ℕ → A) (p : ℕ) :
    ‖quadCauchy 𝕜 f g p‖ ≤
      2 * cauchyMul (fun n ↦ ‖f n‖) (cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖g n‖)) p +
        cauchyMul (cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖f n‖)) (fun n ↦ ‖g n‖) p := by
  rw [quadCauchy_def]
  have hsmul : ‖(2 : 𝕜) • cauchyMul f (cauchyMul f g) p‖ ≤
      2 * cauchyMul (fun n ↦ ‖f n‖) (cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖g n‖)) p := by
    rw [norm_smul, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (norm_cauchyMul_le_of_le (fun _ ↦ le_rfl) (norm_cauchyMul_le f g) p) (by positivity)
  have hright : ‖cauchyMul (cauchyMul f f) g p‖ ≤
      cauchyMul (cauchyMul (fun n ↦ ‖f n‖) (fun n ↦ ‖f n‖)) (fun n ↦ ‖g n‖) p :=
    norm_cauchyMul_le_of_le (norm_cauchyMul_le f f) (fun _ ↦ le_rfl) p
  exact (norm_sub_le _ _).trans (add_le_add hsmul hright)

/-- Majorant norm bound for `JordanBanach.quadCauchy` from termwise norm bounds. -/
theorem norm_quadCauchy_le_of_le {f g : ℕ → A} {α β : ℕ → ℝ}
    (hf : ∀ n, ‖f n‖ ≤ α n) (hg : ∀ n, ‖g n‖ ≤ β n) (p : ℕ) :
    ‖quadCauchy 𝕜 f g p‖ ≤
      2 * cauchyMul α (cauchyMul α β) p + cauchyMul (cauchyMul α α) β p := by
  have h1 : ‖(2 : 𝕜) • cauchyMul f (cauchyMul f g) p‖ ≤ 2 * cauchyMul α (cauchyMul α β) p := by
    rw [norm_smul, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (norm_cauchyMul_le_of_le hf (norm_cauchyMul_le_of_le hf hg) p) (by positivity)
  have h2 : ‖cauchyMul (cauchyMul f f) g p‖ ≤ cauchyMul (cauchyMul α α) β p :=
    norm_cauchyMul_le_of_le (norm_cauchyMul_le_of_le hf hf) hg p
  rw [quadCauchy_def]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Positive-degree norm bound for `JordanBanach.quadCauchy` on unit-anchored sequences. -/
theorem norm_quadCauchy_le_of_zero_eq_one {A' : Type*} [JordanBanachAlgebra 𝕜 A']
    {f g : ℕ → A'} {α β : ℕ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ α n) (hg : ∀ n, 0 < n → ‖g n‖ ≤ β n)
    {p : ℕ} (hp : 0 < p) :
    ‖quadCauchy 𝕜 f g p‖ ≤
      2 * cauchyMul α (cauchyMul α β) p + cauchyMul (cauchyMul α α) β p := by
  have hfg : ∀ n, 0 < n → ‖cauchyMul f g n‖ ≤ cauchyMul α β n :=
    fun _ hn ↦ norm_cauchyMul_le_of_zero_eq_one hf0 hg0 hα0 hβ0 hf hg hn
  have hff : ∀ n, 0 < n → ‖cauchyMul f f n‖ ≤ cauchyMul α α n :=
    fun _ hn ↦ norm_cauchyMul_le_of_zero_eq_one hf0 hf0 hα0 hα0 hf hf hn
  have h1 : ‖(2 : 𝕜) • cauchyMul f (cauchyMul f g) p‖ ≤ 2 * cauchyMul α (cauchyMul α β) p := by
    rw [norm_smul, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (norm_cauchyMul_le_of_zero_eq_one hf0 (by simp [hf0, hg0]) hα0 (by simp [hα0, hβ0])
        hf hfg hp) (by positivity)
  have h2 : ‖cauchyMul (cauchyMul f f) g p‖ ≤ cauchyMul (cauchyMul α α) β p :=
    norm_cauchyMul_le_of_zero_eq_one (by simp [hf0]) hg0 (by simp [hα0]) hβ0 hff hg hp
  rw [quadCauchy_def]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Summability of `quadCauchy 𝕜 f g` from majorized norm bounds. -/
theorem summable_quadCauchy_of_norm_le {f g : ℕ → A} {α β : ℕ → ℝ}
    (hf : ∀ n, ‖f n‖ ≤ α n) (hα : Summable α) (hg : ∀ n, ‖g n‖ ≤ β n) (hβ : Summable β) :
    Summable (quadCauchy 𝕜 f g) := by
  have hfn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf hα
  have hgn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hβ
  have h1 : Summable (cauchyMul f (cauchyMul f g)) :=
    (summable_norm_cauchyMul hfn (summable_norm_cauchyMul hfn hgn)).of_norm
  have h2 : Summable (cauchyMul (cauchyMul f f) g) :=
    (summable_norm_cauchyMul (summable_norm_cauchyMul hfn hfn) hgn).of_norm
  exact (h1.const_smul (2 : 𝕜)).sub h2

/-- Graded Cauchy product identity for McCrimmon's quadratic operator:
`CommJordan.quadOp 𝕜 (∑' n, f n) (∑' n, g n) = ∑' p, quadCauchy 𝕜 f g p`. -/
theorem tsum_quadCauchy_eq_quadOp {f g : ℕ → A}
    (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    CommJordan.quadOp 𝕜 (∑' n, f n) (∑' n, g n) = ∑' p, quadCauchy 𝕜 f g p := by
  have hfg_n := summable_norm_cauchyMul hf hg
  have hff_n := summable_norm_cauchyMul hf hf
  have h1 : Summable (cauchyMul f (cauchyMul f g)) := (summable_norm_cauchyMul hf hfg_n).of_norm
  have h2 : Summable (cauchyMul (cauchyMul f f) g) := (summable_norm_cauchyMul hff_n hg).of_norm
  rw [CommJordan.quadOp_apply, tsum_mul_tsum_eq_tsum_cauchyMul hf hg,
    tsum_mul_tsum_eq_tsum_cauchyMul hf hfg_n, tsum_mul_tsum_eq_tsum_cauchyMul hf hf,
    tsum_mul_tsum_eq_tsum_cauchyMul hff_n hg, ← h1.tsum_const_smul (2 : 𝕜),
    ← (h1.const_smul (2 : 𝕜)).tsum_sub h2]
  rfl

end CauchyAnalysis

section ExpTaylorDeg

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Degree-`0` Taylor identity `cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 0 = 1`. -/
theorem expTerm_cauchyMul_deg_zero (a b : A) :
    cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 0 = 1 := by
  simp

/-- Degree-`1` Taylor identity `cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 1 = a + b`. -/
theorem expTerm_cauchyMul_deg_one (a b : A) :
    cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 1 = a + b := by
  simp only [cauchyMul_one, expTerm_zero, expTerm_one, one_mul, mul_one, add_comm]

/-- Degree-`2` Taylor identity `cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 2 = expTerm 𝕜 (a + b) 2`. -/
theorem expTerm_cauchyMul_deg_two (a b : A) :
    cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) 2 = expTerm 𝕜 (a + b) 2 := by
  simp only [cauchyMul_two, expTerm_zero, expTerm_one, expTerm_two, one_mul, mul_one,
    add_mul, mul_add, mul_comm b a, smul_add]
  have h2 : (2⁻¹ : 𝕜) • (a * b) + (2⁻¹ : 𝕜) • (a * b) = a * b := by
    rw [← add_smul]
    norm_num
  calc
    (2⁻¹ : 𝕜) • (b * b) + a * b + (2⁻¹ : 𝕜) • (a * a)
        = (2⁻¹ : 𝕜) • (b * b) + ((2⁻¹ : 𝕜) • (a * b) + (2⁻¹ : 𝕜) • (a * b)) +
          (2⁻¹ : 𝕜) • (a * a) := by rw [h2]
    _ = (2⁻¹ : 𝕜) • (a * a) + (2⁻¹ : 𝕜) • (a * b) +
          ((2⁻¹ : 𝕜) • (a * b) + (2⁻¹ : 𝕜) • (b * b)) := by abel

/-- Degree-`0` quadratic Taylor identity `quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 0 = 1`. -/
theorem expTerm_quadCauchy_deg_zero (a b : A) :
    quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 0 = 1 := by
  simp only [quadCauchy_def, cauchyMul_zero, expTerm_zero, one_mul, two_smul, add_sub_cancel_right]

/-- Degree-`1` quadratic Taylor identity
`quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 1 = (2 : 𝕜) • a + b`. -/
theorem expTerm_quadCauchy_deg_one (a b : A) :
    quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 1 = (2 : 𝕜) • a + b := by
  simp only [quadCauchy_def, cauchyMul_one, expTerm_zero, expTerm_one,
    expTerm_cauchyMul_deg_zero, one_mul, mul_one, two_smul]
  abel

/-- Degree-`2` quadratic Taylor identity
`quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 2 = expTerm 𝕜 ((2 : 𝕜) • a + b) 2`. -/
theorem expTerm_quadCauchy_deg_two (a b : A) :
    quadCauchy 𝕜 (expTerm 𝕜 a) (expTerm 𝕜 b) 2 = expTerm 𝕜 ((2 : 𝕜) • a + b) 2 := by
  have hrhs : expTerm 𝕜 ((2 : 𝕜) • a + b) 2 =
      (2 : 𝕜) • (a * a) + (2 : 𝕜) • (a * b) + (2⁻¹ : 𝕜) • (b * b) := by
    simp only [expTerm_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm b a]
    norm_num
    module
  have h4 : (2⁻¹ : 𝕜) • (a * a) + (2⁻¹ : 𝕜) • (a * a) = a * a := by
    rw [← add_smul]
    norm_num
  have h4' : (2 : 𝕜) • (a * a) = (2⁻¹ : 𝕜) • (a * a) + a * a + (2⁻¹ : 𝕜) • (a * a) := by
    calc
      (2 : 𝕜) • (a * a) = a * a + a * a := two_smul 𝕜 (a * a)
      _ = ((2⁻¹ : 𝕜) • (a * a) + (2⁻¹ : 𝕜) • (a * a)) + a * a := by rw [h4]
      _ = (2⁻¹ : 𝕜) • (a * a) + a * a + (2⁻¹ : 𝕜) • (a * a) := by abel
  have h1 : cauchyMul (expTerm 𝕜 a) (cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b)) 2 =
      expTerm 𝕜 ((2 : 𝕜) • a + b) 2 := by
    rw [hrhs]
    simp only [cauchyMul_two, expTerm_zero, expTerm_one, expTerm_two, expTerm_cauchyMul_deg_zero,
      expTerm_cauchyMul_deg_one, one_mul, mul_one, mul_add]
    rw [h4', two_smul]
    abel
  have h2 : cauchyMul (cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 a)) (expTerm 𝕜 b) 2 =
      expTerm 𝕜 ((2 : 𝕜) • a + b) 2 := by
    rw [hrhs]
    simp only [cauchyMul_two, expTerm_zero, expTerm_one, expTerm_two, expTerm_cauchyMul_deg_zero,
      expTerm_cauchyMul_deg_one, one_mul, mul_one, add_mul]
    rw [h4', two_smul]
    abel
  rw [quadCauchy_def, h1, h2, two_smul, add_sub_cancel_right]

end ExpTaylorDeg

section AssocSubalgebra

private lemma unitalMulPow_succ_left {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (a : A) (n : ℕ) : unitalMulPow a (n + 1) = a * unitalMulPow a n := by
  rw [add_comm, PaperLib.JordanBanach.unitalMulPow_add, unitalMulPow_one]

private lemma unitalMulPow_mem_closedSubalgebra {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (S : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 A) {a : A} (ha : a ∈ S) (n : ℕ) :
    unitalMulPow a n ∈ S := by
  induction n with
  | zero => simpa only [unitalMulPow_zero] using S.one_mem
  | succ n ih => rw [unitalMulPow_succ_left]; exact S.mul_mem ha ih

private lemma unitalMulPow_add_of_isAssoc {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (S : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 A)
    (hassoc : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x * y * z = x * (y * z))
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (p : ℕ) :
    unitalMulPow (a + b) p =
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : 𝕜) • (unitalMulPow a k * unitalMulPow b (p - k)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [unitalMulPow_succ_left, ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hL : ∑ k ∈ Finset.range (p + 1),
        a * ((p.choose k : 𝕜) • (unitalMulPow a k * unitalMulPow b (p - k))) =
        ∑ k ∈ Finset.range (p + 1),
          (p.choose k : 𝕜) • (unitalMulPow a (k + 1) * unitalMulPow b (p - k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, ← hassoc a _ _ ha (unitalMulPow_mem_closedSubalgebra S ha k)
        (unitalMulPow_mem_closedSubalgebra S hb (p - k)), ← unitalMulPow_succ_left]
    have hR : ∑ k ∈ Finset.range (p + 1),
        b * ((p.choose k : 𝕜) • (unitalMulPow a k * unitalMulPow b (p - k))) =
        ∑ k ∈ Finset.range (p + 1),
          (p.choose k : 𝕜) • (unitalMulPow a k * unitalMulPow b (p - k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, mul_comm b, hassoc _ _ _ (unitalMulPow_mem_closedSubalgebra S ha k)
        (unitalMulPow_mem_closedSubalgebra S hb (p - k)) hb, mul_comm _ b,
        ← unitalMulPow_succ_left]
    rw [hL, hR, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
      one_smul]
    have hmid : ∑ k ∈ Finset.range p,
        (p.choose k : 𝕜) • (unitalMulPow a (k + 1) * unitalMulPow b (p - k)) +
        ∑ k ∈ Finset.range p,
          (p.choose (k + 1) : 𝕜) • (unitalMulPow a (k + 1) * unitalMulPow b (p - (k + 1) + 1)) =
        ∑ k ∈ Finset.range p, ((p + 1).choose (k + 1) : 𝕜) •
          (unitalMulPow a (k + 1) * unitalMulPow b (p + 1 - (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < p := Finset.mem_range.mp hk
      rw [show p - (k + 1) + 1 = p - k by omega, show p + 1 - (k + 1) = p - k by omega,
        ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ p k]
    rw [add_add_add_comm, hmid]
    abel

/-- Exponential addition law inside any associative closed Jordan subalgebra `S`: if `a, b ∈ S`
and `S` is associative, then `exp 𝕜 (a + b) = exp 𝕜 a * exp 𝕜 b`. -/
theorem exp_add_of_isAssoc_closedSubalgebra {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (S : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 A)
    (hassoc : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x * y * z = x * (y * z))
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    exp 𝕜 (a + b) = exp 𝕜 a * exp 𝕜 b := by
  have hmul : exp 𝕜 a * exp 𝕜 b = ∑' p, cauchyMul (expTerm 𝕜 a) (expTerm 𝕜 b) p := by
    rw [exp_def, exp_def]
    exact tsum_mul_tsum_eq_tsum_cauchyMul (summable_norm_expTerm 𝕜 a) (summable_norm_expTerm 𝕜 b)
  rw [hmul, exp_def]
  refine tsum_congr fun p ↦ ?_
  rw [expTerm_def, unitalMulPow_add_of_isAssoc S hassoc ha hb p, Finset.smul_sum,
    cauchyMul_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac_k : (p.choose k : 𝕜) * (k ! : 𝕜) * ((p - k)! : 𝕜) = (p ! : 𝕜) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
  have hch0 : (p.choose k : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  have hk0 : (k ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpk0 : ((p - k)! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - k))
  have hcoeff : (p !⁻¹ : 𝕜) * (p.choose k : 𝕜) = (k !⁻¹ : 𝕜) * ((p - k)!⁻¹ : 𝕜) := by
    rw [← hfac_k]
    field_simp [hch0, hk0, hpk0]
  rw [smul_smul, hcoeff, expTerm_def, expTerm_def, smul_mul_smul_comm]

end AssocSubalgebra

end JordanBanach

/-! ### 2. Differentiation and Second-Order Expansions -/

section Derivatives

private noncomputable def jordanMulBL {𝕜 𝔽 A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A] : A →L[𝔽] A →L[𝔽] A :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝔽 (fun x y : A ↦ x * y) add_mul smul_mul_assoc mul_add mul_smul_comm) 1
    fun x y ↦ by
      simpa only [LinearMap.mk₂_apply, one_mul] using PaperLib.JordanBanach.norm_mul_le' x y

@[simp]
private lemma jordanMulBL_apply {𝕜 𝔽 A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A] (x y : A) :
    jordanMulBL (𝕜 := 𝕜) (𝔽 := 𝔽) x y = x * y := rfl

/-- Product rule for `𝔽`-differentiable curves in any non-unital Jordan–Banach `𝕜`-algebra `A`. -/
theorem HasDerivAt.jordanMul (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g : 𝔽 → A} {f' g' : A} {t₀ : 𝔽}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g t₀ + f t₀ * g') t₀ := by
  have h := (jordanMulBL (𝕜 := 𝕜) (𝔽 := 𝔽) (A := A)).hasDerivAt_of_bilinear
    (fun _ ↦ hf) (fun _ ↦ hg)
  simpa only [jordanMulBL_apply, add_comm] using h

/-- Specialization of `HasDerivAt.jordanMul` at `t₀ = 0` when `f 0 = 1` and `g 0 = 1`. -/
theorem HasDerivAt.jordanMul_at_zero (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g : 𝔽 → A} {f' g' : A}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    HasDerivAt (fun t ↦ f t * g t) (f' + g') 0 := by
  simpa only [hf0, hg0, mul_one, one_mul] using hf.jordanMul 𝕜 hg

/-- Triple-product Leibniz rule for `CommJordan.jordanTriple` along `𝔽`-differentiable curves. -/
theorem HasDerivAt.jordanTriple (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g h : 𝔽 → A} {f' g' h' : A} {t₀ : 𝔽}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) (hh : HasDerivAt h h' t₀) :
    HasDerivAt (fun t ↦ PaperLib.CommJordan.jordanTriple (f t) (g t) (h t))
      (PaperLib.CommJordan.jordanTriple f' (g t₀) (h t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) g' (h t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) (g t₀) h') t₀ := by
  have h1 := (hf.jordanMul 𝕜 hg).jordanMul 𝕜 hh
  have h2 := (hg.jordanMul 𝕜 hh).jordanMul 𝕜 hf
  have h3 := (hf.jordanMul 𝕜 hh).jordanMul 𝕜 hg
  have hcomb := (h1.add h2).sub h3
  have hfun : (fun t ↦ f t * g t * h t + g t * h t * f t - f t * h t * g t) =
      (fun t ↦ PaperLib.CommJordan.jordanTriple (f t) (g t) (h t)) :=
    funext fun t ↦ (PaperLib.CommJordan.jordanTriple_apply (f t) (g t) (h t)).symm
  have hval : (f' * g t₀ + f t₀ * g') * h t₀ + f t₀ * g t₀ * h' +
        ((g' * h t₀ + g t₀ * h') * f t₀ + g t₀ * h t₀ * f') -
        ((f' * h t₀ + f t₀ * h') * g t₀ + f t₀ * h t₀ * g') =
      PaperLib.CommJordan.jordanTriple f' (g t₀) (h t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) g' (h t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) (g t₀) h' := by
    simp only [PaperLib.CommJordan.jordanTriple_apply, add_mul]
    abel
  change HasDerivAt (fun t ↦ f t * g t * h t + g t * h t * f t - f t * h t * g t) _ t₀ at hcomb
  rw [hfun, hval] at hcomb
  exact hcomb

/-- Specialization of `HasDerivAt.jordanTriple` at `t₀ = 0` when `f 0 = g 0 = h 0 = 1`. -/
theorem HasDerivAt.jordanTriple_at_zero (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g h : 𝔽 → A} {f' g' h' : A}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hh0 : h 0 = 1) :
    HasDerivAt (fun t ↦ PaperLib.CommJordan.jordanTriple (f t) (g t) (h t)) (f' + g' + h') 0 := by
  have hd := hf.jordanTriple 𝕜 hg hh
  simpa only [hf0, hg0, hh0, PaperLib.CommJordan.jordanTriple_apply, mul_one, one_mul,
    add_sub_cancel_right] using hd

/-- Quadratic Leibniz rule for `CommJordan.quadOp 𝕜` along `𝔽`-differentiable curves. -/
theorem HasDerivAt.quadOp (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g : 𝔽 → A} {f' g' : A} {t₀ : 𝔽}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ CommJordan.quadOp 𝕜 (f t) (g t))
      ((2 : 𝕜) • PaperLib.CommJordan.jordanTriple f' (g t₀) (f t₀) +
        CommJordan.quadOp 𝕜 (f t₀) g') t₀ := by
  have hd := hf.jordanTriple 𝕜 hg hf
  have hfun : (fun t ↦ PaperLib.CommJordan.jordanTriple (f t) (g t) (f t)) =
      (fun t ↦ CommJordan.quadOp 𝕜 (f t) (g t)) :=
    funext fun t ↦ (PaperLib.CommJordan.quadOp_eq_jordanTriple 𝕜 (f t) (g t)).symm
  have hval : PaperLib.CommJordan.jordanTriple f' (g t₀) (f t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) g' (f t₀) +
        PaperLib.CommJordan.jordanTriple (f t₀) (g t₀) f' =
      (2 : 𝕜) • PaperLib.CommJordan.jordanTriple f' (g t₀) (f t₀) +
        CommJordan.quadOp 𝕜 (f t₀) g' := by
    rw [PaperLib.CommJordan.jordanTriple_comm (f t₀) (g t₀) f',
      ← PaperLib.CommJordan.quadOp_eq_jordanTriple 𝕜 (f t₀) g', two_smul]
    abel
  rw [hfun, hval] at hd
  exact hd

/-- Specialization of `HasDerivAt.quadOp` at `t₀ = 0` when `f 0 = 1` and `g 0 = 1`. -/
theorem HasDerivAt.quadOp_at_zero (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A]
    [IsScalarTower 𝔽 A A] [SMulCommClass 𝔽 A A]
    {f g : 𝔽 → A} {f' g' : A}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    HasDerivAt (fun t ↦ CommJordan.quadOp 𝕜 (f t) (g t)) ((2 : 𝕜) • f' + g') 0 := by
  have hd := hf.quadOp 𝕜 hg
  simpa only [hf0, hg0, PaperLib.CommJordan.jordanTriple_apply, CommJordan.quadOp_one,
    one_apply_eq_self, mul_one, one_mul, add_sub_cancel_right] using hd

end Derivatives

namespace JordanBanach

section ExpDeriv

/-- Ray differentiation of the Jordan exponential: `t ↦ exp 𝕜 (t • a)` has `𝕜`-derivative
`a * exp 𝕜 (t₀ • a)` at every `t₀ : 𝕜`. -/
theorem hasDerivAt_exp_smul {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (t₀ : 𝕜) (a : A) :
    HasDerivAt (fun t : 𝕜 ↦ exp 𝕜 (t • a)) (a * exp 𝕜 (t₀ • a)) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hid : (fun h : 𝕜 ↦ exp 𝕜 ((t₀ + h) • a) - exp 𝕜 (t₀ • a) - h • (a * exp 𝕜 (t₀ • a))) =
      fun h : 𝕜 ↦ (exp 𝕜 (h • a) - 1 - h • a) * exp 𝕜 (t₀ • a) := by
    ext h
    rw [add_comm t₀ h, exp_smul_add, sub_mul, sub_mul, one_mul, smul_mul_assoc]
  rw [hid]
  have hbigO : (fun h : 𝕜 ↦ (exp 𝕜 (h • a) - 1 - h • a) * exp 𝕜 (t₀ • a)) =O[𝓝 0]
      (fun h : 𝕜 ↦ ‖h‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound
      ((‖a‖ ^ 2 / 2 * Real.exp ‖a‖) * ‖exp 𝕜 (t₀ • a)‖) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) zero_lt_one] with h hh
    have hh1 : ‖h‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hh
    have hha : ‖h‖ * ‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg a) hh1
    have h1 : ‖exp 𝕜 (h • a) - 1 - h • a‖ ≤
        (‖h‖ ^ 2 * ‖a‖ ^ 2 / 2) * Real.exp ‖a‖ := by
      calc
        ‖exp 𝕜 (h • a) - 1 - h • a‖ ≤ Real.exp ‖h • a‖ - 1 - ‖h • a‖ :=
          norm_exp_sub_one_sub_le 𝕜 (h • a)
        _ ≤ ‖h • a‖ ^ 2 / 2 * Real.exp ‖h • a‖ := Real.exp_sub_one_sub_le (norm_nonneg _)
        _ = (‖h‖ ^ 2 * ‖a‖ ^ 2 / 2) * Real.exp (‖h‖ * ‖a‖) := by rw [norm_smul, mul_pow]
        _ ≤ (‖h‖ ^ 2 * ‖a‖ ^ 2 / 2) * Real.exp ‖a‖ := by gcongr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖(exp 𝕜 (h • a) - 1 - h • a) * exp 𝕜 (t₀ • a)‖
          ≤ ‖exp 𝕜 (h • a) - 1 - h • a‖ * ‖exp 𝕜 (t₀ • a)‖ := norm_mul_le' _ _
      _ ≤ ((‖h‖ ^ 2 * ‖a‖ ^ 2 / 2) * Real.exp ‖a‖) * ‖exp 𝕜 (t₀ • a)‖ := by gcongr
      _ = ((‖a‖ ^ 2 / 2 * Real.exp ‖a‖) * ‖exp 𝕜 (t₀ • a)‖) * ‖h‖ ^ 2 := by ring
  have hpow : (fun h : 𝕜 ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : 𝕜 ↦ h) := by
    have h1 : (fun x : ℝ ↦ x ^ 2) =o[𝓝 (0 : ℝ)] (fun x ↦ x) :=
      Asymptotics.isLittleO_pow_id one_lt_two
    have h2 : (fun h : 𝕜 ↦ ‖h‖ ^ 2) =o[𝓝 (0 : 𝕜)] (fun h : 𝕜 ↦ ‖h‖) :=
      h1.comp_tendsto (continuous_norm.tendsto' (0 : 𝕜) 0 norm_zero)
    exact h2.trans_isBigO (Asymptotics.isBigO_norm_left.mpr (Asymptotics.isBigO_refl _ _))
  exact hbigO.trans_isLittleO hpow

/-- Chain rule at `0`: if `γ : 𝔽 → A` has `HasDerivAt γ c 0` and `γ 0 = 0`, then
`t ↦ exp 𝕜 (γ t)` has derivative `c` at `0`. -/
theorem hasDerivAt_exp_comp_zero (𝕜 : Type*) {𝔽 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    [NontriviallyNormedField 𝔽] [NormedSpace 𝔽 A] {γ : 𝔽 → A} {c : A}
    (hγ : HasDerivAt γ c 0) (h0 : γ 0 = 0) :
    HasDerivAt (fun t : 𝔽 ↦ exp 𝕜 (γ t)) c 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hγ_lo : (fun t : 𝔽 ↦ γ t - t • c) =o[𝓝 (0 : 𝔽)] (fun t ↦ t) := by
    simpa only [zero_add, h0, sub_zero] using (hasDerivAt_iff_isLittleO_nhds_zero.mp hγ)
  have hγ_bigO : γ =O[𝓝 (0 : 𝔽)] (fun t ↦ t) := by
    have htc : (fun t : 𝔽 ↦ t • c) =O[𝓝 (0 : 𝔽)] (fun t ↦ t) := by
      refine Asymptotics.IsBigO.of_bound ‖c‖ (Eventually.of_forall fun t ↦ ?_)
      rw [norm_smul, mul_comm]
    simpa only [sub_add_cancel] using hγ_lo.isBigO.add htc
  have hγ_cont : Tendsto γ (𝓝 (0 : 𝔽)) (𝓝 (0 : A)) := by
    simpa only [h0] using hγ.continuousAt.tendsto
  have h_quad : (fun t : 𝔽 ↦ exp 𝕜 (γ t) - 1 - γ t) =o[𝓝 (0 : 𝔽)] (fun t ↦ t) := by
    have hbigO : (fun t : 𝔽 ↦ exp 𝕜 (γ t) - 1 - γ t) =O[𝓝 (0 : 𝔽)] (fun t ↦ ‖γ t‖ ^ 2) := by
      refine Asymptotics.IsBigO.of_bound (Real.exp 1 / 2) ?_
      filter_upwards [hγ_cont (Metric.closedBall_mem_nhds (0 : A) zero_lt_one)] with t ht
      have ht1 : ‖γ t‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using Metric.mem_closedBall.mp ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ‖exp 𝕜 (γ t) - 1 - γ t‖ ≤ Real.exp ‖γ t‖ - 1 - ‖γ t‖ := norm_exp_sub_one_sub_le 𝕜 (γ t)
        _ ≤ ‖γ t‖ ^ 2 / 2 * Real.exp ‖γ t‖ := Real.exp_sub_one_sub_le (norm_nonneg _)
        _ ≤ ‖γ t‖ ^ 2 / 2 * Real.exp 1 := by gcongr
        _ = (Real.exp 1 / 2) * ‖γ t‖ ^ 2 := by ring
    have hsq_bigO : (fun t : 𝔽 ↦ ‖γ t‖ ^ 2) =O[𝓝 (0 : 𝔽)] (fun t ↦ ‖t‖ ^ 2) :=
      (hγ_bigO.norm_left.norm_right).pow 2
    have hsq_lo : (fun t : 𝔽 ↦ ‖t‖ ^ 2) =o[𝓝 (0 : 𝔽)] (fun t ↦ t) := by
      have h1 : (fun x : ℝ ↦ x ^ 2) =o[𝓝 (0 : ℝ)] (fun x ↦ x) :=
        Asymptotics.isLittleO_pow_id one_lt_two
      have h2 : (fun t : 𝔽 ↦ ‖t‖ ^ 2) =o[𝓝 (0 : 𝔽)] (fun t : 𝔽 ↦ ‖t‖) :=
        h1.comp_tendsto (continuous_norm.tendsto' (0 : 𝔽) 0 norm_zero)
      exact h2.trans_isBigO (Asymptotics.isBigO_norm_left.mpr (Asymptotics.isBigO_refl _ _))
    exact (hbigO.trans hsq_bigO).trans_isLittleO hsq_lo
  have hsum : (fun t : 𝔽 ↦ (exp 𝕜 (γ t) - 1 - γ t) + (γ t - t • c)) =o[𝓝 (0 : 𝔽)] (fun t ↦ t) :=
    h_quad.add hγ_lo
  simpa only [zero_add, h0, exp_zero, sub_add_sub_cancel] using hsum

/-- Second-order linear remainder bound for products of Jordan exponentials:
`‖exp 𝕜 (t • a) * exp 𝕜 (t • b) - 1 - t • (a + b)‖ ≤`
`(‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖))`. -/
theorem norm_exp_mul_exp_sub_one_sub_le {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (a b : A) (t : 𝕜) :
    ‖exp 𝕜 (t • a) * exp 𝕜 (t • b) - 1 - t • (a + b)‖ ≤
      (‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
  let f := cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b))
  let α : ℕ → ℝ := fun n ↦ (‖t‖ * (‖a‖ + ‖b‖)) ^ n / (n ! : ℝ)
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    summable_norm_cauchyMul (summable_norm_expTerm 𝕜 (t • a)) (summable_norm_expTerm 𝕜 (t • b))
  have hf_le : ∀ n, 0 < n → ‖f n‖ ≤ α n := by
    intro n hn
    have hle := norm_cauchyMul_le_of_zero_eq_one
      (expTerm_zero 𝕜 (t • a)) (expTerm_zero 𝕜 (t • b))
      (by simp : (‖t • a‖ ^ 0 / (0 ! : ℝ)) = 1)
      (by simp : (‖t • b‖ ^ 0 / (0 ! : ℝ)) = 1)
      (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 (t • a) hk)
      (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 (t • b) hk) hn
    have hrhs : cauchyMul (fun k ↦ ‖t • a‖ ^ k / (k ! : ℝ))
        (fun k ↦ ‖t • b‖ ^ k / (k ! : ℝ)) n = α n := by
      rw [Real.cauchyMul_pow_div_factorial, norm_smul, norm_smul, ← mul_add]
    exact hle.trans_eq hrhs
  have htsum : exp 𝕜 (t • a) * exp 𝕜 (t • b) = ∑' n, f n :=
    tsum_mul_tsum_eq_tsum_cauchyMul (summable_norm_expTerm 𝕜 (t • a))
      (summable_norm_expTerm 𝕜 (t • b))
  have hsum2 : ∑ k ∈ Finset.range 2, f k = 1 + t • (a + b) := by
    dsimp only [f]
    rw [Finset.sum_range_succ, Finset.sum_range_one, expTerm_cauchyMul_deg_zero,
      expTerm_cauchyMul_deg_one, ← smul_add]
  have htail := norm_tsum_sub_sum_range_le_of_ge hf_norm
    (fun n hn ↦ hf_le n (lt_of_lt_of_le Nat.zero_lt_two hn))
    (Real.summable_pow_div_factorial (‖t‖ * (‖a‖ + ‖b‖))) (fun _ _ ↦ rfl)
  rw [← htsum, hsum2, sub_add_eq_sub_sub] at htail
  have hrhs_tsum : (∑' n, α n) = Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
    simpa only [α, Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum (‖t‖ * (‖a‖ + ‖b‖)) 0).symm
  have hsum_alpha : ∑ k ∈ Finset.range 2, α k = 1 + ‖t‖ * (‖a‖ + ‖b‖) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [α]
  rw [hrhs_tsum, hsum_alpha, sub_add_eq_sub_sub] at htail
  calc
    ‖exp 𝕜 (t • a) * exp 𝕜 (t • b) - 1 - t • (a + b)‖
        ≤ Real.exp (‖t‖ * (‖a‖ + ‖b‖)) - 1 - ‖t‖ * (‖a‖ + ‖b‖) := htail
    _ ≤ (‖t‖ * (‖a‖ + ‖b‖)) ^ 2 / 2 * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) :=
      Real.exp_sub_one_sub_le (by positivity)
    _ = (‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by ring

/-- Third-order discrepancy bound between `exp 𝕜 (t • a) * exp 𝕜 (t • b)` and
`exp 𝕜 (t • (a + b))`. -/
theorem norm_exp_mul_exp_sub_exp_add_le {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (a b : A) (t : 𝕜) :
    ‖exp 𝕜 (t • a) * exp 𝕜 (t • b) - exp 𝕜 (t • (a + b))‖ ≤
      (‖t‖ ^ 3 * (‖a‖ + ‖b‖) ^ 3 / 3) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
  let f : ℕ → A := fun n ↦
    cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b)) n - expTerm 𝕜 (t • (a + b)) n
  let r : ℝ := ‖t‖ * (‖a‖ + ‖b‖)
  let α : ℕ → ℝ := fun n ↦ 2 * (r ^ n / (n ! : ℝ))
  have hc_norm : Summable fun n ↦ ‖cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b)) n‖ :=
    summable_norm_cauchyMul (summable_norm_expTerm 𝕜 (t • a)) (summable_norm_expTerm 𝕜 (t • b))
  have hc_sum : Summable (cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b))) := hc_norm.of_norm
  have he_sum : Summable (expTerm 𝕜 (t • (a + b))) := summable_expTerm 𝕜 (t • (a + b))
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    (hc_norm.add (summable_norm_expTerm 𝕜 (t • (a + b)))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
  have hf_eq : ∀ k < 3, f k = 0 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [f]
    · simp only [f, expTerm_cauchyMul_deg_one, expTerm_one, ← smul_add, sub_self]
    · simp only [f, expTerm_cauchyMul_deg_two, ← smul_add, sub_self]
  have hf_le : ∀ n, 3 ≤ n → ‖f n‖ ≤ α n := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have h1 : ‖cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b)) n‖ ≤ r ^ n / (n ! : ℝ) := by
      have hle := norm_cauchyMul_le_of_zero_eq_one
        (expTerm_zero 𝕜 (t • a)) (expTerm_zero 𝕜 (t • b))
        (by simp : (‖t • a‖ ^ 0 / (0 ! : ℝ)) = 1)
        (by simp : (‖t • b‖ ^ 0 / (0 ! : ℝ)) = 1)
        (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 (t • a) hk)
        (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 (t • b) hk) hn_pos
      have hrhs : cauchyMul (fun k ↦ ‖t • a‖ ^ k / (k ! : ℝ))
          (fun k ↦ ‖t • b‖ ^ k / (k ! : ℝ)) n = r ^ n / (n ! : ℝ) := by
        rw [Real.cauchyMul_pow_div_factorial, norm_smul, norm_smul, ← mul_add]
      exact hle.trans_eq hrhs
    have h2 : ‖expTerm 𝕜 (t • (a + b)) n‖ ≤ r ^ n / (n ! : ℝ) := by
      refine (norm_expTerm_le_of_pos 𝕜 (t • (a + b)) hn_pos).trans ?_
      rw [norm_smul]
      have hnorm : ‖t‖ * ‖a + b‖ ≤ r := by dsimp only [r]; gcongr; exact norm_add_le a b
      gcongr
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [α]; ring))
  have hmul : exp 𝕜 (t • a) * exp 𝕜 (t • b) =
      ∑' n, cauchyMul (expTerm 𝕜 (t • a)) (expTerm 𝕜 (t • b)) n :=
    tsum_mul_tsum_eq_tsum_cauchyMul (summable_norm_expTerm 𝕜 (t • a))
      (summable_norm_expTerm 𝕜 (t • b))
  have htsum : exp 𝕜 (t • a) * exp 𝕜 (t • b) - exp 𝕜 (t • (a + b)) = ∑' n, f n := by
    rw [hmul, exp_def, ← hc_sum.tsum_sub he_sum]
  have htail := norm_tsum_sub_sum_range_le_of_ge (g := fun _ ↦ (0 : A)) hf_norm hf_le
    ((Real.summable_pow_div_factorial r).mul_left 2) hf_eq
  simp only [Finset.sum_const_zero, sub_zero] at htail
  have htsum_α : (∑' n, α n) = 2 * Real.exp r := by
    dsimp only [α]
    rw [tsum_mul_left]
    congr 1
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum r 0).symm
  have hsum_α : ∑ k ∈ Finset.range 3, α k = 2 * (1 + r + r ^ 2 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [htsum_α, hsum_α, ← mul_sub] at htail
  calc
    ‖exp 𝕜 (t • a) * exp 𝕜 (t • b) - exp 𝕜 (t • (a + b))‖
        ≤ 2 * (Real.exp r - 1 - r - r ^ 2 / 2) := by
          rw [← htsum] at htail
          simpa only [sub_add_eq_sub_sub] using htail
    _ ≤ 2 * (r ^ 3 / 6 * Real.exp r) := by gcongr; exact Real.exp_sub_quadratic_le (by positivity)
    _ = (‖t‖ ^ 3 * (‖a‖ + ‖b‖) ^ 3 / 3) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
      dsimp only [r]; ring

/-- Derivative at `0` of the quadratic exponential curve
`t ↦ CommJordan.quadOp 𝕜 (exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (t • b))`. -/
theorem hasDerivAt_quadOp_exp_half_zero {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (a b : A) :
    HasDerivAt (fun t : 𝕜 ↦ CommJordan.quadOp 𝕜 (exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (t • b)))
      (a + b) 0 := by
  have hf : HasDerivAt (fun t : 𝕜 ↦ exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) ((2 : 𝕜)⁻¹ • a) 0 := by
    simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) ((2 : 𝕜)⁻¹ • a)
  have hg : HasDerivAt (fun t : 𝕜 ↦ exp 𝕜 (t • b)) b 0 := by
    simpa only [zero_smul, exp_zero, mul_one] using hasDerivAt_exp_smul (0 : 𝕜) b
  have h := hf.quadOp_at_zero 𝕜 hg (by simp) (by simp)
  simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul] using h

/-- Second-order remainder bound for the quadratic exponential curve
`CommJordan.quadOp 𝕜 (exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (t • b))` valid unconditionally in any
unital Jordan–Banach algebra. -/
theorem norm_quadOp_exp_half_sub_one_sub_le {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    (a b : A) (t : 𝕜) :
    ‖CommJordan.quadOp 𝕜 (exp 𝕜 (t • ((2 : 𝕜)⁻¹ • a))) (exp 𝕜 (t • b)) - 1 - t • (a + b)‖ ≤
      (3 * ‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
  let u : A := t • ((2 : 𝕜)⁻¹ • a)
  let v : A := t • b
  let f := quadCauchy 𝕜 (expTerm 𝕜 u) (expTerm 𝕜 v)
  let α₁ : ℕ → ℝ := fun n ↦ ‖u‖ ^ n / (n ! : ℝ)
  let α₂ : ℕ → ℝ := fun n ↦ ‖v‖ ^ n / (n ! : ℝ)
  let r : ℝ := ‖t‖ * (‖a‖ + ‖b‖)
  let α : ℕ → ℝ := fun n ↦ 3 * (r ^ n / (n ! : ℝ))
  have hr_eq : 2 * ‖u‖ + ‖v‖ = r := by
    dsimp only [u, v, r]
    rw [norm_smul, norm_smul, norm_smul, norm_inv, RCLike.norm_ofNat]
    ring
  have hf_le : ∀ n, 0 < n → ‖f n‖ ≤ α n := by
    intro n hn
    have hle := norm_quadCauchy_le_of_zero_eq_one
      (expTerm_zero 𝕜 u) (expTerm_zero 𝕜 v) (by simp) (by simp)
      (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 u hk)
      (fun k hk ↦ norm_expTerm_le_of_pos 𝕜 v hk) hn
    have h1 : cauchyMul α₁ (cauchyMul α₁ α₂) n = r ^ n / (n ! : ℝ) := by
      have hmid : cauchyMul α₁ α₂ = fun m ↦ (‖u‖ + ‖v‖) ^ m / (m ! : ℝ) := by
        ext m; exact Real.cauchyMul_pow_div_factorial ‖u‖ ‖v‖ m
      rw [hmid, Real.cauchyMul_pow_div_factorial, show ‖u‖ + (‖u‖ + ‖v‖) = 2 * ‖u‖ + ‖v‖ by ring,
        hr_eq]
    have h2 : cauchyMul (cauchyMul α₁ α₁) α₂ n = r ^ n / (n ! : ℝ) := by
      have hmid : cauchyMul α₁ α₁ = fun m ↦ (‖u‖ + ‖u‖) ^ m / (m ! : ℝ) := by
        ext m; exact Real.cauchyMul_pow_div_factorial ‖u‖ ‖u‖ m
      rw [hmid, Real.cauchyMul_pow_div_factorial, show ‖u‖ + ‖u‖ + ‖v‖ = 2 * ‖u‖ + ‖v‖ by ring,
        hr_eq]
    rw [h1, h2] at hle
    exact hle.trans_eq (by dsimp only [α]; ring)
  have hf_norm : Summable fun n ↦ ‖f n‖ := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ hf_le (m + 1) m.succ_pos)
      ((summable_nat_add_iff 1).mpr ((Real.summable_pow_div_factorial r).mul_left 3))
  have htsum : CommJordan.quadOp 𝕜 (exp 𝕜 u) (exp 𝕜 v) = ∑' n, f n :=
    tsum_quadCauchy_eq_quadOp (summable_norm_expTerm 𝕜 u) (summable_norm_expTerm 𝕜 v)
  have hsum2 : ∑ k ∈ Finset.range 2, f k = 1 + t • (a + b) := by
    dsimp only [f]
    rw [Finset.sum_range_succ, Finset.sum_range_one, expTerm_quadCauchy_deg_zero,
      expTerm_quadCauchy_deg_one]
    have h2u : (2 : 𝕜) • u + v = t • (a + b) := by
      dsimp only [u, v]
      rw [smul_comm (2 : 𝕜) t, smul_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), mul_one, smul_add]
    rw [h2u]
  have htail := norm_tsum_sub_sum_range_le_of_ge hf_norm
    (fun n hn ↦ hf_le n (lt_of_lt_of_le Nat.zero_lt_two hn))
    ((Real.summable_pow_div_factorial r).mul_left 3) (fun _ _ ↦ rfl)
  rw [← htsum, hsum2, sub_add_eq_sub_sub] at htail
  have htsum_α : (∑' n, α n) = 3 * Real.exp r := by
    dsimp only [α]
    rw [tsum_mul_left]
    congr 1
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum r 0).symm
  have hsum_α : ∑ k ∈ Finset.range 2, α k = 3 * (1 + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    ring
  rw [htsum_α, hsum_α, ← mul_sub] at htail
  calc
    ‖CommJordan.quadOp 𝕜 (exp 𝕜 u) (exp 𝕜 v) - 1 - t • (a + b)‖
        ≤ 3 * (Real.exp r - 1 - r) := by simpa only [sub_add_eq_sub_sub] using htail
    _ ≤ 3 * (r ^ 2 / 2 * Real.exp r) := by gcongr; exact Real.exp_sub_one_sub_le (by positivity)
    _ = (3 * ‖t‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 / 2) * Real.exp (‖t‖ * (‖a‖ + ‖b‖)) := by
      dsimp only [r]; ring

end ExpDeriv

end JordanBanach
