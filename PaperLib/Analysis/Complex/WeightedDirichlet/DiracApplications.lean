/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedDirichlet.LocalDouglas

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Applications of the Higher-Order Local Douglas Formula

Formalizes the three applications of the Higher-Order
Local Douglas Formula on `Metric.ball (0: ℂ) 1`, together with circle measurability of the Dirac
Dirichlet integral and concrete positive and negative benchmarks.

## Main declarations

* `Complex.tendsto_sum_diskTaylorCoeff_mul_pow_sphere_of_dirac`,
  `Complex.hasSum_diskTaylorCoeff_mul_pow_sphere_of_dirac`: Taylor series convergence on
  `Metric.sphere (0: ℂ) 1` (partial-sum convergence for `1 ≤ m`, unconditional `HasSum` for
  `3 ≤ m`).
* `Complex.eWeightedDirichletIntegral_dirac_partialSum_ne_top`,
  `Complex.partialSumZeroDiracSpace`, `Complex.partialSumZeroDiracSpace_def`,
  `Complex.eWeightedDirichletIntegral_dirac_partialSum_eq`,
  `Complex.weightedDirichletIntegral_dirac_partialSum_eq`: shifted Taylor partial-sum invariance in
  `ZeroWeightedDirichletSpace (Measure.dirac ζ) m`.
* `Complex.eWeightedDirichletIntegral_finset_sum_dirac`,
  `Complex.eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac`,
  `Complex.eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff`,
  `Complex.eWeightedDirichletIntegral_finset_sum_dirac_eq`,
  `Complex.weightedDirichletIntegral_finset_sum_dirac_eq`,
  `Complex.weightedDirichletIntegral_finset_sum_dirac_eq_of_factorization`: finite linear
  combinations of Dirac boundary measures.
* `Complex.aestronglyMeasurable_weightedDirichletIntegral_dirac`: measurability of
  `ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m f` on `Metric.sphere (0: ℂ) 1`.
* `Complex.localDouglasLimit_pow`, `Complex.eWeightedDirichletIntegral_dirac_pow_self`,
  `Complex.weightedDirichletIntegral_dirac_pow_self`, `Complex.monomialDiracSpace`,
  `Complex.monomialDiracSpace_def`, `Complex.monomialZeroDiracSpace`,
  `Complex.monomialZeroDiracSpace_def`, `Complex.eWeightedDirichletIntegral_dirac_inv_one_sub`,
  `Complex.exists_dirac_one_ne_top_not_summable_diskTaylorCoeff`: positive and negative
  benchmarks.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Private Helpers -/

section Helpers

private lemma one_sub_ne_zero_of_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : z = 1 := by linear_combination -h0
  rw [h1, norm_one] at hz1; linarith

private lemma measurable_ball_indicator_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) : Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  refine measurable_of_restrict_of_restrict_compl
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet ?_ ?_
  · rw [show (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator φ) =
        (ball (0 : ℂ) 1).domRestrict φ by ext z; exact indicator_of_mem z.property _]
    exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · rw [show (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator φ) = fun _ ↦ 0 by
        ext z; exact indicator_of_notMem z.property _]
    exact measurable_const

end Helpers

/-! ### Applications of the Higher-Order Local Douglas Formula -/

section Applications

/-- **Taylor series convergence on the boundary**: partial sums
`∑ k ∈ Finset.range N, diskTaylorCoeff f k * ζ ^ k` converge to `localDouglasLimit ζ f`. -/
theorem tendsto_sum_diskTaylorCoeff_mul_pow_sphere_of_dirac {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, diskTaylorCoeff f k * ζ ^ k)
      atTop (𝓝 (localDouglasLimit ζ f)) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let g := localDouglasQuotient ζ f
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := differentiableOn_localDouglasQuotient hζ hf
  have hsumb : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖ ^ 2) := by
    simpa using (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 hg).mp
      (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos hg
        (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm hζ hf hfin))
  have hb_zero : Tendsto (fun N : ℕ ↦ diskTaylorCoeff g N * ζ ^ (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun N : ℕ ↦ ‖diskTaylorCoeff g N * ζ ^ (N + 1)‖) =
        fun N : ℕ ↦ ‖diskTaylorCoeff g N‖ from funext fun N ↦ by
        rw [norm_mul, norm_pow, hζ1, one_pow, mul_one]]
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (‖diskTaylorCoeff g N‖ ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsumb.tendsto_atTop_zero
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hsum_id : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), diskTaylorCoeff f k * ζ ^ k =
      localDouglasLimit ζ f - diskTaylorCoeff g N * ζ ^ (N + 1) := fun N ↦ by
    induction N with
    | zero =>
      rw [Finset.sum_range_one, pow_zero, mul_one, pow_one,
        diskTaylorCoeff_zero_localDouglasQuotient hζ hf]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← diskTaylorCoeff_succ_localDouglasQuotient hζ hf N]; ring
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simp_rw [hsum_id]; simpa using tendsto_const_nhds.sub hb_zero

private lemma two_mul_choose_add_two (j : ℕ) : 2 * Nat.choose (j + 2) 2 = (j + 2) * (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 2 = j + 2 + 1 by omega, Nat.choose_succ_succ, mul_add, ih,
      Nat.choose_one_right]; ring

private lemma sq_add_one_div_two_le_choose {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    ((j + 1 : ℝ) ^ 2) / 2 ≤ (Nat.choose (j + (m - 1)) (m - 1) : ℝ) := by
  have h2 : Nat.choose (j + 2) 2 ≤ Nat.choose (j + (m - 1)) (m - 1) := by
    rw [← Nat.choose_symm (by omega : 2 ≤ j + 2),
      ← Nat.choose_symm (by omega : m - 1 ≤ j + (m - 1)), Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact Nat.choose_le_choose j (by omega)
  have h12 : (j + 2 : ℝ) * (j + 1 : ℝ) ≤ 2 * (Nat.choose (j + (m - 1)) (m - 1) : ℝ) := by
    exact_mod_cast (two_mul_choose_add_two j).symm.le.trans (Nat.mul_le_mul_left 2 h2)
  have h3 : ((j + 1 : ℝ) ^ 2) ≤ (j + 2 : ℝ) * (j + 1 : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  linarith

private lemma summable_norm_diskTaylorCoeff_of_two_le {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure m g ≠ ⊤) :
    Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖) := by
  have hsumb := (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m hg).mp hgfin
  have hinv_sq : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ 2)⁻¹) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at h; simpa [one_div, Nat.cast_add, Nat.cast_one] using h
  have hsum_dom : Summable (fun j : ℕ ↦
      (Nat.choose (j + m) m : ℝ) * ‖diskTaylorCoeff g (j + m)‖ ^ 2 +
        2⁻¹ * ((j + 1 : ℝ) ^ 2)⁻¹) :=
    hsumb.add (hinv_sq.mul_left (2⁻¹ : ℝ))
  have hle : ∀ j : ℕ, ‖diskTaylorCoeff g (j + m)‖ ≤
      (Nat.choose (j + m) m : ℝ) * ‖diskTaylorCoeff g (j + m)‖ ^ 2 +
        2⁻¹ * ((j + 1 : ℝ) ^ 2)⁻¹ := fun j ↦ by
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    have hsq : 0 ≤ ((j + 1 : ℝ) * ‖diskTaylorCoeff g (j + m)‖ - (j + 1 : ℝ)⁻¹) ^ 2 :=
      sq_nonneg _
    have hexp : ((j + 1 : ℝ) * ‖diskTaylorCoeff g (j + m)‖ - (j + 1 : ℝ)⁻¹) ^ 2 =
        (j + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff g (j + m)‖ ^ 2 -
          2 * ‖diskTaylorCoeff g (j + m)‖ + ((j + 1 : ℝ) ^ 2)⁻¹ := by
      field_simp [hj]; ring
    have hchoose_ge := sq_add_one_div_two_le_choose (m := m + 1) (by omega) j
    rw [Nat.add_sub_cancel] at hchoose_ge
    have hdom : (j + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff g (j + m)‖ ^ 2 ≤
        2 * ((Nat.choose (j + m) m : ℝ) * ‖diskTaylorCoeff g (j + m)‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hchoose_ge (sq_nonneg ‖diskTaylorCoeff g (j + m)‖)
      linarith
    linarith
  exact (summable_nat_add_iff m).mp
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum_dom)

private lemma summable_diskTaylorCoeff_mul_pow_of_rec {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f g : ℂ → ℂ} (hnorm_g : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖))
    (hrec : ∀ k : ℕ,
      diskTaylorCoeff g k - ζ * diskTaylorCoeff g (k + 1) = diskTaylorCoeff f (k + 1)) :
    Summable (fun k : ℕ ↦ diskTaylorCoeff f k * ζ ^ k) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hsum_add : Summable (fun k : ℕ ↦
      ‖diskTaylorCoeff g k‖ + ‖diskTaylorCoeff g (k + 1)‖) :=
    hnorm_g.add ((summable_nat_add_iff 1).mpr hnorm_g)
  have hle_f : ∀ k : ℕ, ‖diskTaylorCoeff f (k + 1) * ζ ^ (k + 1)‖ ≤
      ‖diskTaylorCoeff g k‖ + ‖diskTaylorCoeff g (k + 1)‖ := fun k ↦ by
    rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, ← hrec k]
    exact (norm_sub_le _ _).trans (by rw [norm_mul, hζ1, one_mul])
  exact summable_norm_iff.mp ((summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_f hsum_add))

/-- **Unconditional Taylor series convergence on the boundary for order `3 ≤ m`**. -/
theorem hasSum_diskTaylorCoeff_mul_pow_sphere_of_dirac {m : ℕ} (hm : 3 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤) :
    HasSum (fun k : ℕ ↦ diskTaylorCoeff f k * ζ ^ k) (localDouglasLimit ζ f) := by
  have hm1 : 1 ≤ m := by omega
  have hnorm_g := summable_norm_diskTaylorCoeff_of_two_le (by omega : 2 ≤ m - 1)
    (differentiableOn_localDouglasQuotient hζ hf)
    (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm1 hζ hf hfin)
  have hsum_f := summable_diskTaylorCoeff_mul_pow_of_rec hζ hnorm_g
    (diskTaylorCoeff_succ_localDouglasQuotient hζ hf)
  have heq : ∑' k : ℕ, diskTaylorCoeff f k * ζ ^ k = localDouglasLimit ζ f :=
    tendsto_nhds_unique hsum_f.hasSum.tendsto_sum_nat
      (tendsto_sum_diskTaylorCoeff_mul_pow_sphere_of_dirac hm1 hζ hf hfin)
  rw [← heq]
  exact hsum_f.hasSum

/-- **Partial-sum finiteness in `H_{δ_ζ, m}`**: `partialSum m n f` has finite Dirac integral. -/
theorem eWeightedDirichletIntegral_dirac_partialSum_ne_top {m : ℕ} (hm : 1 ≤ m)
    (ζ : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f) ≠ ⊤ := by
  have hsum_ne : ∀ s : Finset ℕ, eWeightedDirichletIntegral (Measure.dirac ζ) m
      (fun z : ℂ ↦ ∑ k ∈ s, diskTaylorCoeff f k * z ^ k) ≠ ⊤ := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl,
        WeightedDirichletSpace.eWeightedDirichletIntegral_zero_fun]
      exact ENNReal.zero_ne_top
    | insert k s hk ih =>
      have hterm_ne : eWeightedDirichletIntegral (Measure.dirac ζ) m
          (fun z : ℂ ↦ diskTaylorCoeff f k * z ^ k) ≠ ⊤ := by
        change eWeightedDirichletIntegral (Measure.dirac ζ) m
          (diskTaylorCoeff f k • fun z : ℂ ↦ z ^ k) ≠ ⊤
        rw [WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
          eWeightedDirichletIntegral_pow (Measure.dirac ζ) hm]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      rw [show (fun z : ℂ ↦ ∑ j ∈ insert k s, diskTaylorCoeff f j * z ^ j) =
          (fun z : ℂ ↦ diskTaylorCoeff f k * z ^ k) +
            (fun z : ℂ ↦ ∑ j ∈ s, diskTaylorCoeff f j * z ^ j) by
        ext z; rw [Finset.sum_insert hk]; rfl]
      exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
        ((differentiableOn_const _).mul (differentiableOn_pow k))
        (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j))
        hterm_ne ih
  rw [show partialSum m n f = fun z : ℂ ↦ ∑ k ∈ Finset.Icc m (m + n),
      diskTaylorCoeff f k * z ^ k from funext (partialSum_def m n f)]
  exact hsum_ne (Finset.Icc m (m + n))

/-- Construct an element of `ZeroWeightedDirichletSpace (Measure.dirac ζ) m` from
`partialSum m n f` for `1 ≤ m` and `ζ : ℂ`. -/
def partialSumZeroDiracSpace {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (n : ℕ) (f : ℂ → ℂ) :
    ZeroWeightedDirichletSpace (Measure.dirac ζ) m :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) m (partialSum m n f)
    (differentiableOn_partialSum m n f (ball (0 : ℂ) 1))
    (eWeightedDirichletIntegral_dirac_partialSum_ne_top hm ζ f n)
    fun k hk ↦ by rw [diskTaylorCoeff_partialSum, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Definitional expansion of `Complex.partialSumZeroDiracSpace`. -/
theorem partialSumZeroDiracSpace_def {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    partialSumZeroDiracSpace hm ζ n f z = (ball (0 : ℂ) 1).indicator (partialSum m n f) z := rfl

@[simp, grind =]
theorem partialSumZeroDiracSpace_apply_of_mem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    partialSumZeroDiracSpace hm ζ n f z = partialSum m n f z :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz

@[grind =]
theorem partialSumZeroDiracSpace_apply_of_notMem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    partialSumZeroDiracSpace hm ζ n f z = 0 :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ _ hz

private lemma eWeightedDirichletIntegral_unitCircleMeasure_poly_ne_top (n : ℕ) (c : ℕ → ℂ)
    (N : ℕ) :
    eWeightedDirichletIntegral unitCircleMeasure n
        (fun z : ℂ ↦ ∑ k ∈ Finset.range N, c k * z ^ k) ≠ ⊤ := by
  let p : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range N, c k * z ^ k
  have hp : DifferentiableOn ℂ p (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k)
  rw [eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff n hp]
  have hcoeff : ∀ k : ℕ, N ≤ k → diskTaylorCoeff p k = 0 := fun k hk ↦ by
    rw [show p = ∑ j ∈ Finset.range N, fun z : ℂ ↦ c j * z ^ j from by ext z; simp [p],
      diskTaylorCoeff_finset_sum (Finset.range N) (f := fun j z ↦ c j * z ^ j)
        (fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j))]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    change diskTaylorCoeff (c j • fun z : ℂ ↦ z ^ j) k = 0
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow,
      ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hj; omega, mul_zero]
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  rw [hcoeff (k + n) (by simp only [Finset.mem_range, not_lt] at hk; omega), norm_zero]; simp

private lemma partialSum_factorization_identity {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) (z : ℂ) :
    let α := localDouglasLimit ζ f
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    partialSum m n f z = (α - ζ ^ (m + n + 1) * b (m + n)) +
      (z - ζ) * ∑ k ∈ Finset.range (m + n), (b k - ζ ^ (m + n - k) * b (m + n)) * z ^ k := by
  intro α b
  have hvan : ∀ k < m, diskTaylorCoeff f k = 0 := fun k hk ↦ f.coeff_eq_zero hk
  have hα_b0 : α - ζ * b 0 = 0 := by
    simpa [α, b] using (diskTaylorCoeff_zero_localDouglasQuotient hζ f.differentiableOn).symm.trans
      (hvan 0 hm)
  have hsplit : ∑ k ∈ Finset.range (m + n), (b k - ζ ^ (m + n - k) * b (m + n)) * z ^ k =
      (∑ k ∈ Finset.range (m + n), b k * z ^ k) -
        b (m + n) * ∑ k ∈ Finset.range (m + n), ζ ^ (m + n - k) * z ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have htele1 : (z - ζ) * ∑ k ∈ Finset.range (m + n), ζ ^ (m + n - k) * z ^ k =
      ζ * z ^ (m + n) - ζ ^ (m + n + 1) := by
    rw [Finset.mul_sum]
    let G : ℕ → ℂ := fun k ↦ ζ ^ (m + n + 1 - k) * z ^ k
    rw [Finset.sum_congr rfl fun k hk ↦ show (z - ζ) * (ζ ^ (m + n - k) * z ^ k) =
        G (k + 1) - G k by
      have hk_lt : k < m + n := Finset.mem_range.mp hk
      dsimp [G]; rw [show m + n + 1 - (k + 1) = m + n - k by omega,
        show m + n + 1 - k = (m + n - k) + 1 by omega, pow_succ, pow_succ]; ring,
      Finset.sum_range_sub G (m + n)]
    dsimp [G]; rw [show m + n + 1 - (m + n) = 1 by omega, pow_one, pow_zero, mul_one]
  have htele2 : (z - ζ) * ∑ k ∈ Finset.range (m + n), b k * z ^ k =
      b (m + n - 1) * z ^ (m + n) - ζ * b 0 +
        ∑ k ∈ Finset.range (m + n - 1), (b k - ζ * b (k + 1)) * z ^ (k + 1) := by
    have hmn : m + n = (m + n - 1) + 1 := by omega
    have h0 : (z - ζ) * ∑ k ∈ Finset.range (m + n), b k * z ^ k =
        (∑ k ∈ Finset.range (m + n), z * (b k * z ^ k)) -
          ∑ k ∈ Finset.range (m + n), ζ * (b k * z ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : ∑ k ∈ Finset.range (m + n), z * (b k * z ^ k) =
        (∑ k ∈ Finset.range (m + n - 1), b k * z ^ (k + 1)) + b (m + n - 1) * z ^ (m + n) := by
      nth_rw 1 [hmn]; rw [Finset.sum_range_succ]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      · rw [show z ^ (m + n) = z ^ ((m + n - 1) + 1) from congrArg (z ^ ·) hmn, pow_succ]; ring
    have h2 : ∑ k ∈ Finset.range (m + n), ζ * (b k * z ^ k) =
        ζ * b 0 + ∑ k ∈ Finset.range (m + n - 1), ζ * b (k + 1) * z ^ (k + 1) := by
      nth_rw 1 [hmn]; rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    let S1 : ℂ := ∑ k ∈ Finset.range (m + n - 1), b k * z ^ (k + 1)
    let S2 : ℂ := ∑ k ∈ Finset.range (m + n - 1), ζ * b (k + 1) * z ^ (k + 1)
    have h3 : S1 - S2 = ∑ k ∈ Finset.range (m + n - 1), (b k - ζ * b (k + 1)) * z ^ (k + 1) := by
      dsimp [S1, S2]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h0, h1, h2]
    calc (S1 + b (m + n - 1) * z ^ (m + n)) - (ζ * b 0 + S2)
        = b (m + n - 1) * z ^ (m + n) - ζ * b 0 + (S1 - S2) := by ring
      _ = _ := by rw [h3]
  have hsum_f : ∑ k ∈ Finset.range (m + n), diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
      partialSum m n f z := by
    rw [show ∑ k ∈ Finset.range (m + n), diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
        ∑ k ∈ Finset.range (m + n + 1), diskTaylorCoeff f k * z ^ k by
      rw [Finset.sum_range_succ', hvan 0 hm, zero_mul, add_zero],
      ← Finset.sum_range_add_sum_Ico (fun k ↦ diskTaylorCoeff f k * z ^ k)
        (by omega : m ≤ m + n + 1), Finset.sum_eq_zero fun k hk ↦ by
        rw [hvan k (Finset.mem_range.mp hk), zero_mul], zero_add, partialSum_def,
      show Finset.Ico m (m + n + 1) = Finset.Icc m (m + n) from rfl]
  have hrec_sum : (∑ k ∈ Finset.range (m + n - 1), (b k - ζ * b (k + 1)) * z ^ (k + 1)) +
      (b (m + n - 1) - ζ * b (m + n)) * z ^ (m + n) = partialSum m n f z := by
    have hmn : m + n = (m + n - 1) + 1 := by omega
    have hsum1 : ∑ k ∈ Finset.range (m + n - 1), (b k - ζ * b (k + 1)) * z ^ (k + 1) =
        ∑ k ∈ Finset.range (m + n - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn k]
    have hterm : b (m + n - 1) - ζ * b (m + n) = diskTaylorCoeff f (m + n) := by
      have hs := diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn (m + n - 1)
      rwa [← hmn] at hs
    have hsplit_f : ∑ k ∈ Finset.range (m + n), diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
        (∑ k ∈ Finset.range (m + n - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1)) +
          diskTaylorCoeff f (m + n) * z ^ (m + n) := by
      nth_rw 1 [hmn]; rw [Finset.sum_range_succ, ← hmn]
    rw [hsum1, hterm, ← hsplit_f, hsum_f]
  rw [hsplit, mul_sub, htele2, ← mul_assoc, mul_comm (z - ζ) (b (m + n)), mul_assoc, htele1]
  have hζb0 : ζ * b 0 = α := by linear_combination -hα_b0
  calc partialSum m n f z
      = (α - ζ * b 0) +
          ((∑ k ∈ Finset.range (m + n - 1), (b k - ζ * b (k + 1)) * z ^ (k + 1)) +
            (b (m + n - 1) - ζ * b (m + n)) * z ^ (m + n)) := by
          rw [hζb0, sub_self, zero_add, hrec_sum]
    _ = _ := by ring

/-- **Extended Local Douglas formula for shifted Taylor partial sums** (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_dirac_partialSum_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) :
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    eWeightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f) =
      eWeightedDirichletIntegral unitCircleMeasure (m - 1)
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (m + n),
          (b k - ζ ^ (m + n - k) * b (m + n)) * z ^ k) := by
  intro b
  exact eWeightedDirichletIntegral_dirac_eq_of_factorization hm hζ
    (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k))
    (eWeightedDirichletIntegral_unitCircleMeasure_poly_ne_top (m - 1) _ (m + n))
    fun z _ ↦ partialSum_factorization_identity hm hζ f n z

/-- **Real-valued Local Douglas formula for shifted Taylor partial sums** (`1 ≤ m`). -/
theorem weightedDirichletIntegral_dirac_partialSum_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) :
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    weightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f) =
      weightedDirichletIntegral unitCircleMeasure (m - 1)
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (m + n),
          (b k - ζ ^ (m + n - k) * b (m + n)) * z ^ k) := by
  intro b
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_dirac_partialSum_eq hm hζ f n]

/-- **Finite Dirac linear-combination expansion** (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_finset_sum_dirac {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) {m : ℕ} (hm : 1 ≤ m) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f =
      ∑ j ∈ s, ENNReal.ofReal (c j) * eWeightedDirichletIntegral (Measure.dirac (ζ j)) m f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_fin : IsFiniteMeasure (ENNReal.ofReal (c a) • Measure.dirac (ζ a)) := ⟨by simp⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      eWeightedDirichletIntegral_add_measure _ _ hm f,
      eWeightedDirichletIntegral_smul_measure _ _ m f, ih]

/-- Finiteness of a positively weighted finite sum of Dirac Dirichlet integrals is equivalent to
finiteness at every summand point. -/
theorem eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) (hc : ∀ j ∈ s, 0 < c j) {m : ℕ} (hm : 1 ≤ m) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f ≠ ⊤ ↔
      ∀ j ∈ s, eWeightedDirichletIntegral (Measure.dirac (ζ j)) m f ≠ ⊤ := by
  rw [eWeightedDirichletIntegral_finset_sum_dirac s c ζ hm f, ← lt_top_iff_ne_top,
    ENNReal.sum_lt_top]
  refine ⟨fun h j hj htop ↦ ?_,
    fun h j hj ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h j hj).lt_top⟩
  have hlt := h j hj
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc j hj)).ne'] at hlt
  exact lt_irrefl ⊤ hlt

/-- **Finite Dirac linear-combination Local Douglas characterization** (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) (hζ : ∀ j ∈ s, ζ j ∈ sphere (0 : ℂ) 1)
    (hc : ∀ j ∈ s, 0 < c j) {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f ≠ ⊤ ↔
      ∀ j ∈ s, ∃ (α : ℂ) (g : ℂ → ℂ),
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤ ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ j) * g z := by
  rw [eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac s c ζ hc hm f]
  exact ⟨fun h j hj ↦ (eWeightedDirichletIntegral_dirac_ne_top_iff hm (hζ j hj) hf).mp (h j hj),
    fun h j hj ↦ (eWeightedDirichletIntegral_dirac_ne_top_iff hm (hζ j hj) hf).mpr (h j hj)⟩

/-- **Extended finite Dirac Local Douglas formula** (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_finset_sum_dirac_eq {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) (hζ : ∀ j ∈ s, ζ j ∈ sphere (0 : ℂ) 1)
    (hc : ∀ j ∈ s, 0 < c j) {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral
      (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f ≠ ⊤) :
    eWeightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f =
      ∑ j ∈ s, ENNReal.ofReal (c j) *
        eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient (ζ j) f) := by
  have hfin_j :=
    (eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac s c ζ hc hm f).mp hfin
  rw [eWeightedDirichletIntegral_finset_sum_dirac s c ζ hm f]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [eWeightedDirichletIntegral_dirac_eq_localDouglasQuotient hm (hζ j hj) hf (hfin_j j hj)]

/-- **Real-valued finite Dirac Local Douglas formula** (`1 ≤ m`). -/
theorem weightedDirichletIntegral_finset_sum_dirac_eq {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) (hζ : ∀ j ∈ s, ζ j ∈ sphere (0 : ℂ) 1)
    (hc : ∀ j ∈ s, 0 < c j) {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral
      (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f ≠ ⊤) :
    weightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f =
      ∑ j ∈ s, c j *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient (ζ j) f) := by
  have hfin_j :=
    (eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac s c ζ hc hm f).mp hfin
  rw [weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_finset_sum_dirac_eq s c ζ hζ hc hm hf hfin, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc j hj).le, weightedDirichletIntegral_def]
  · intro j hj
    rw [← eWeightedDirichletIntegral_dirac_eq_localDouglasQuotient hm (hζ j hj) hf (hfin_j j hj)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_j j hj)

/-- Real-valued finite Dirac Local Douglas formula from explicit factorizations `(α j, g j)`. -/
theorem weightedDirichletIntegral_finset_sum_dirac_eq_of_factorization {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ζ : ι → ℂ) (hζ : ∀ j ∈ s, ζ j ∈ sphere (0 : ℂ) 1)
    (hc : ∀ j ∈ s, 0 ≤ c j) {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (α : ι → ℂ) (g : ι → ℂ → ℂ) (hg : ∀ j ∈ s, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1))
    (hgfin : ∀ j ∈ s, eWeightedDirichletIntegral unitCircleMeasure (m - 1) (g j) ≠ ⊤)
    (hrep : ∀ j ∈ s, ∀ z ∈ ball (0 : ℂ) 1, f z = α j + (z - ζ j) * g j z) :
    weightedDirichletIntegral (∑ j ∈ s, ENNReal.ofReal (c j) • Measure.dirac (ζ j)) m f =
      ∑ j ∈ s, c j * weightedDirichletIntegral unitCircleMeasure (m - 1) (g j) := by
  have hdirac_eq : ∀ j ∈ s, eWeightedDirichletIntegral (Measure.dirac (ζ j)) m f =
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) (g j) := fun j hj ↦
    eWeightedDirichletIntegral_dirac_eq_of_factorization hm (hζ j hj) (hg j hj) (hgfin j hj)
      (hrep j hj)
  rw [weightedDirichletIntegral_def, eWeightedDirichletIntegral_finset_sum_dirac s c ζ hm f,
    ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hdirac_eq j hj, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc j hj),
        weightedDirichletIntegral_def]
  · intro j hj; rw [hdirac_eq j hj]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgfin j hj)

end Applications

/-! ### Measurability on the Unit Circle -/

section Measurability

/-- **Circle measurability of the Dirac weighted Dirichlet integral** (`1 ≤ m`). -/
theorem aestronglyMeasurable_weightedDirichletIntegral_dirac (μ : Measure ℂ)
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable (fun ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m f)
      (μ.restrict (sphere (0 : ℂ) 1)) := by
  have h1m : Fact ((-1 : ℝ) < (m : ℝ) - 1) :=
    ⟨by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]⟩
  let Ψ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2))
  have hΨ_meas : Measurable Ψ := measurable_ball_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((differentiableOn_iteratedDeriv hf m).continuousOn.norm.pow 2))
  have hp_meas : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (_root_.poissonKernel 0 p.1 p.2)) := by
    refine Measurable.ennreal_ofReal ?_; simp_rw [_root_.poissonKernel_def, sub_zero]
    exact (((continuous_norm.comp continuous_snd).pow 2).sub
      ((continuous_norm.comp continuous_fst).pow 2)).measurable.div
      ((continuous_norm.comp (continuous_snd.sub continuous_fst)).pow 2).measurable
  have hmeas : Measurable (fun ζ : ℂ ↦
      ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) * Ψ z
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1)) :=
    measurable_const.mul (hp_meas.mul (hΨ_meas.comp measurable_fst)).lintegral_prod_left
  exact (hmeas.aemeasurable.congr ((ae_restrict_mem isClosed_sphere.measurableSet).mono
    fun _ hζ ↦ (eWeightedDirichletIntegral_dirac_kernel_eq hm hf hζ).symm)).ennreal_toReal
    |>.aestronglyMeasurable

end Measurability

/-! ### Positive and Negative Benchmarks -/

section Benchmarks

/-- Positive benchmark: `localDouglasLimit ζ (fun z ↦ z ^ m) = ζ ^ m`. -/
theorem localDouglasLimit_pow (ζ : ℂ) (m : ℕ) :
    localDouglasLimit ζ (fun z : ℂ ↦ z ^ m) = ζ ^ m := by
  refine localDouglasLimit_eq_of_tendsto ?_
  have ht : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ζ) ^ m) (𝓝 (1 : ℝ)) (𝓝 ((1 * ζ) ^ m)) :=
    ((continuous_ofReal.mul continuous_const).pow m).tendsto (1 : ℝ)
  simpa using ht.mono_left nhdsWithin_le_nhds

/-- Positive benchmark: `eWeightedDirichletIntegral (Measure.dirac ζ) m (fun z ↦ z ^ m) = 1`. -/
theorem eWeightedDirichletIntegral_dirac_pow_self {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ m) = 1 := by
  rw [eWeightedDirichletIntegral_pow (Measure.dirac ζ) hm m,
    Measure.dirac_apply' _ isClosed_sphere.measurableSet, Set.indicator_of_mem hζ,
    Pi.one_apply, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.choose_self,
    Nat.cast_one, ENNReal.ofReal_one]

/-- Positive benchmark: `weightedDirichletIntegral (Measure.dirac ζ) m (fun z ↦ z ^ m) = 1`. -/
theorem weightedDirichletIntegral_dirac_pow_self {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    weightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ m) = 1 := by
  rw [weightedDirichletIntegral_def, eWeightedDirichletIntegral_dirac_pow_self hm hζ,
    ENNReal.toReal_one]

/-- The monomial `z ↦ z ^ m` in `WeightedDirichletSpace (Measure.dirac ζ) m` (`1 ≤ m`). -/
def monomialDiracSpace {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    WeightedDirichletSpace (Measure.dirac ζ) m :=
  WeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ m)
    (differentiableOn_pow m)
    (by rw [eWeightedDirichletIntegral_dirac_pow_self hm hζ]; exact ENNReal.one_ne_top)

/-- Definitional expansion of `Complex.monomialDiracSpace`. -/
theorem monomialDiracSpace_def {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (z : ℂ) :
    monomialDiracSpace hm ζ hζ z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ w ^ m) z := rfl

@[simp, grind =]
theorem monomialDiracSpace_apply_of_mem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : monomialDiracSpace hm ζ hζ z = z ^ m :=
  WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

@[grind =]
theorem monomialDiracSpace_apply_of_notMem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomialDiracSpace hm ζ hζ z = 0 :=
  WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

/-- The monomial `z ↦ z ^ m` in `ZeroWeightedDirichletSpace (Measure.dirac ζ) m` (`1 ≤ m`). -/
def monomialZeroDiracSpace {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ZeroWeightedDirichletSpace (Measure.dirac ζ) m :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ m)
    (differentiableOn_pow m)
    (by rw [eWeightedDirichletIntegral_dirac_pow_self hm hζ]; exact ENNReal.one_ne_top)
    fun k hk ↦ by rw [diskTaylorCoeff_pow, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Definitional expansion of `Complex.monomialZeroDiracSpace`. -/
theorem monomialZeroDiracSpace_def {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (z : ℂ) :
    monomialZeroDiracSpace hm ζ hζ z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ w ^ m) z := rfl

@[simp, grind =]
theorem monomialZeroDiracSpace_apply_of_mem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomialZeroDiracSpace hm ζ hζ z = z ^ m :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz

@[grind =]
theorem monomialZeroDiracSpace_apply_of_notMem {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomialZeroDiracSpace hm ζ hζ z = 0 :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ _ hz

/-- Negative benchmark: for every `1 ≤ m`, `z ↦ (1 - z)⁻¹` has infinite Dirac integral at `1`. -/
theorem eWeightedDirichletIntegral_dirac_inv_one_sub {m : ℕ} (hm : 1 ≤ m) :
    eWeightedDirichletIntegral (Measure.dirac 1) m (fun z : ℂ ↦ (1 - z)⁻¹) = ⊤ := by
  by_contra hne
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ hz ↦ one_sub_ne_zero_of_ball hz
  have hlim := tendsto_sum_diskTaylorCoeff_mul_pow_sphere_of_dirac hm
    (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hd hne
  rw [show (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      diskTaylorCoeff (fun z : ℂ ↦ (1 - z)⁻¹) k * (1 : ℂ) ^ k) = fun N : ℕ ↦ (N : ℂ) from by
    ext N; simp [diskTaylorCoeff_inv_one_sub]] at hlim
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ (by simpa using hlim.norm)

private lemma diskTaylorCoeff_log_one_add (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ Complex.log (1 + z)) (k + 1) = (-1 : ℂ) ^ k / (k + 1 : ℂ) := by
  have hmem_slit : ∀ z ∈ ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -‖z‖ ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.add_re, Complex.one_re]; linarith))
  have hderiv_g : Set.EqOn (deriv (fun z : ℂ ↦ Complex.log (1 + z)))
      (fun z : ℂ ↦ (1 + z)⁻¹) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hhas : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 + z)⁻¹ * 1) z :=
      (Complex.hasDerivAt_log (hmem_slit z hz)).comp z ((hasDerivAt_id z).const_add (1 : ℂ))
    simpa using hhas.deriv
  have hinv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).inv fun z hz ↦
      Complex.slitPlane_ne_zero (hmem_slit z hz)
  have hinv_rep : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) = 0 + (z - (-1)) * (1 + z)⁻¹ := fun z hz ↦ by
    rw [zero_add, sub_neg_eq_add, add_comm z 1,
      mul_inv_cancel₀ (Complex.slitPlane_ne_zero (hmem_slit z hz))]
  have hinv_coeff : ∀ j : ℕ, diskTaylorCoeff (fun z : ℂ ↦ (1 + z)⁻¹) j = (-1 : ℂ) ^ j := fun j ↦ by
    induction j with
    | zero =>
      have h0 := diskTaylorCoeff_zero_of_factorization hinv_diff hinv_rep
      rw [show diskTaylorCoeff (fun _ : ℂ ↦ (1 : ℂ)) 0 = 1 by simp, zero_sub, neg_mul,
        neg_neg, one_mul] at h0; exact h0.symm
    | succ j ih =>
      have hs := diskTaylorCoeff_succ_of_factorization hinv_diff hinv_rep j
      rw [show diskTaylorCoeff (fun _ : ℂ ↦ (1 : ℂ)) (j + 1) = 0 by simp, ih] at hs
      rw [pow_succ']
      have hs' : (-1 : ℂ) ^ j + diskTaylorCoeff (fun z : ℂ ↦ (1 + z)⁻¹) (j + 1) = 0 := by
        linear_combination hs
      linear_combination hs'
  have hd := diskTaylorCoeff_iteratedDeriv (fun z : ℂ ↦ Complex.log (1 + z)) 1 k
  rw [iteratedDeriv_one, diskTaylorCoeff_congr hderiv_g k, hinv_coeff k, Nat.factorial_one,
    Nat.cast_one, one_mul, Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hd
  rw [eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0)]; linear_combination -hd

/-- Negative sharpness benchmark for unconditional Taylor convergence at order `m = 1`:
there exists `f` holomorphic on `Metric.ball (0 : ℂ) 1` with `D_{δ_1, 1}(f) < ∞` whose
boundary Taylor series `k ↦ diskTaylorCoeff f k * 1 ^ k` is not unconditionally `Summable`. -/
theorem exists_dirac_one_ne_top_not_summable_diskTaylorCoeff :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral (Measure.dirac 1) 1 f ≠ ⊤ ∧
      ¬ Summable (fun k : ℕ ↦ diskTaylorCoeff f k * (1 : ℂ) ^ k) := by
  let g : ℂ → ℂ := fun z ↦ Complex.log (1 + z)
  have hmem_slit : ∀ z ∈ ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -‖z‖ ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.add_re, Complex.one_re]; linarith))
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).clog hmem_slit
  have hsumb_sq : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      rwa [← summable_nat_add_iff 1] at h
    refine hp.congr fun k ↦ ?_
    change _ = ‖diskTaylorCoeff (fun z : ℂ ↦ Complex.log (1 + z)) (k + 1)‖ ^ 2
    rw [diskTaylorCoeff_log_one_add k, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      show (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), div_pow, one_pow]
  have hg0 : eWeightedDirichletIntegral unitCircleMeasure 0 g ≠ ⊤ :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 hg).mpr (by simpa using hsumb_sq)
  let f : ℂ → ℂ := fun z ↦ (z - 1) * g z
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    (differentiableOn_id.sub (differentiableOn_const 1)).mul hg
  have hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 + (z - 1) * g z := fun _ _ ↦ (zero_add _).symm
  have hfin : eWeightedDirichletIntegral (Measure.dirac 1) 1 f ≠ ⊤ :=
    eWeightedDirichletIntegral_dirac_ne_top_of_factorization le_rfl
      (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hg hg0 hrep
  refine ⟨f, hf, hfin, fun hsum ↦ ?_⟩
  have hnorm_shift : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff f (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr ((summable_norm_iff.mpr hsum).congr fun k ↦ by
      rw [norm_mul, one_pow, norm_one, mul_one])
  have hle : ∀ k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ ‖diskTaylorCoeff f (k + 2)‖ := fun k ↦ by
    have hrec := diskTaylorCoeff_succ_of_factorization hg hrep (k + 1)
    rw [one_mul] at hrec; change _ ≤ ‖diskTaylorCoeff f (k + 1 + 1)‖; rw [← hrec]
    change _ ≤ ‖diskTaylorCoeff (fun z ↦ Complex.log (1 + z)) (k + 1) -
      diskTaylorCoeff (fun z ↦ Complex.log (1 + z)) (k + 1 + 1)‖
    rw [diskTaylorCoeff_log_one_add k, diskTaylorCoeff_log_one_add (k + 1), pow_succ',
      show (-1 : ℂ) ^ k / (k + 1 : ℂ) - -1 * (-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) + 1) =
        (-1 : ℂ) ^ k * (((1 : ℝ) / (k + 1 : ℝ) + (1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hnorm_shift))

end Benchmarks

end Complex
