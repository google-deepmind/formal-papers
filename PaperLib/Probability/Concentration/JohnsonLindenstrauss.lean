module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic

/-!
# Johnson–Lindenstrauss Dimension Reduction and Chi-Squared Concentration

This module develops elementary chi-squared concentration inequalities, Gaussian random linear
projections on Euclidean space, the Johnson–Lindenstrauss dimension-reduction lemma (via the
Dasgupta–Gupta Gaussian proof), and its inner-product preservation corollary:

1. **Chi-squared tail bounds**: sharp upper, lower, and two-sided exponential tail bounds for
   `TauCeti.Probability.chiSquaredMeasure`, transferred to general chi-squared random variables and
   sums of squares of mutually independent standard Gaussians.
2. **Gaussian linear projections**: distribution of finite linear combinations of mutually
   independent real Gaussians, the i.i.d. standard Gaussian matrix law `jlGaussianMatrixMeasure`,
   the scaled projection `gaussianProjectionLinearMap`, and its two-sided squared-norm tail bound.
3. **Johnson–Lindenstrauss lemma and inner-product preservation**: probabilistic union bound,
   deterministic existence of a distance-preserving linear map
   `ProbabilityTheory.exists_linearMap_johnsonLindenstrauss`, inner-product preservation
   `ProbabilityTheory.exists_linearMap_inner_approx_johnsonLindenstrauss` via polarization and the
   parallelogram law, and concrete dimension-reducing nontrivial witnesses.

## Main declarations

* `ProbabilityTheory.chiSquaredMeasure_ge_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_le_le_exp_sq`,
  `ProbabilityTheory.chiSquaredMeasure_le_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_two_sided_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_strict_two_sided_le_exp`
* `ProbabilityTheory.HasLaw.chiSquared_div_ge_le_exp`,
  `ProbabilityTheory.HasLaw.chiSquared_div_le_le_exp_sq`,
  `ProbabilityTheory.HasLaw.chiSquared_div_le_le_exp`,
  `ProbabilityTheory.HasLaw.chiSquared_div_two_sided_le_exp`
* `ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussian_div_ge_le_exp`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussian_div_le_le_exp_sq`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussian_div_le_le_exp`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussian_div_two_sided_le_exp`
* `ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal`,
  `ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal`
* `ProbabilityTheory.jlGaussianMatrixMeasure`,
  `ProbabilityTheory.gaussianProjectionLinearMap`,
  `ProbabilityTheory.hasLaw_sum_sq_gaussianMatrixMeasure`,
  `ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le`,
  `ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le_of_ne_zero`
* `ProbabilityTheory.measureReal_bad_johnsonLindenstrauss_le`,
  `ProbabilityTheory.exists_linearMap_johnsonLindenstrauss`,
  `ProbabilityTheory.exists_linearMap_inner_approx_johnsonLindenstrauss`,
  `ProbabilityTheory.exists_nontrivial_johnsonLindenstrauss_witness`,
  `ProbabilityTheory.exists_nontrivial_inner_approx_johnsonLindenstrauss_witness`
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Elementary chi-squared concentration inequalities -/

section ChiSquaredTail

private lemma log_one_add_sub_le {η : ℝ} (hη : 0 ≤ η) :
    Real.log (1 + η) - η ≤ -(η ^ 2 / 2 - η ^ 3 / 3) := by
  let g : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 3 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (0 : ℝ) < 1 + x := by linarith [show 0 ≤ x from hx]
    exact (((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add
      (((hasDerivAt_id' x).pow 3).div_const 3)).sub
      (((hasDerivAt_id' x).const_add 1).log hx1.ne')).congr_deriv
      (by field_simp; ring))
  have hle : g 0 ≤ g η := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hη hη
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.log_one] at hle
  linarith

private lemma log_one_sub_add_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Real.log (1 - η) + η ≤ -(η ^ 2 / 2) := by
  let h : ℝ → ℝ := fun x ↦ -x - x ^ 2 / 2 - Real.log (1 - x)
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt h (x ^ 2 / (1 - x)) x := fun x hx ↦ by
    have hx1 : (0 : ℝ) < 1 - x := sub_pos.mpr hx.2
    exact ((((hasDerivAt_id' x).neg.sub (((hasDerivAt_id' x).pow 2).div_const 2)).sub
      (((hasDerivAt_id' x).const_sub 1).log hx1.ne')).congr_deriv
      (by field_simp; ring))
  have hle : h 0 ≤ h η := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx'.2
      have hx0 : 0 ≤ x := hx'.1
      positivity)
    ⟨le_rfl, zero_lt_one⟩ ⟨hη0, hη1⟩ hη0
  simp only [h, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.log_one] at hle
  linarith

private lemma integrable_exp_mul_id_chiSquaredMeasure {k t : ℝ} (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (TauCeti.Probability.chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | hk_pos
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 0) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]; trivial
    simpa [integrableExpSet] using hmem
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos, mem_Iio]
      rwa [one_div]
    simpa [integrableExpSet] using hmem

/-- **Chi-squared upper tail bound (Dasgupta–Gupta)**: for `0 ≤ k` and `0 ≤ η`,
`(chiSquaredMeasure k).real {x | (1 + η) * k ≤ x} ≤ exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem chiSquaredMeasure_ge_le_exp {k η : ℝ} (hk : 0 ≤ k) (hη : 0 ≤ η) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | (1 + η) * k ≤ x} ≤
      Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set t : ℝ := η / (2 * (1 + η))
  have h1η : 0 < 1 + η := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht_half : t < 2⁻¹ := by
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h12t : 1 - 2 * t = (1 + η)⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
    (X := id) ((1 + η) * k) ht0 (integrable_exp_mul_id_chiSquaredMeasure hk ht_half)
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half, h12t,
    Real.inv_rpow h1η.le, Real.rpow_neg h1η.le, inv_inv, Real.rpow_def_of_pos h1η, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -t * ((1 + η) * k) + Real.log (1 + η) * (k / 2) =
      (k / 2) * (Real.log (1 + η) - η) := by
    dsimp [t]
    field_simp
    ring
  rw [hlin]
  have hmul := mul_le_mul_of_nonneg_left (log_one_add_sub_le hη) (by positivity : 0 ≤ k / 2)
  linarith

/-- **Sharp chi-squared lower tail bound**: for `0 ≤ k` and `0 ≤ η < 1`,
`(chiSquaredMeasure k).real {x | x ≤ (1 - η) * k} ≤ exp (-k * η ^ 2 / 4)`. -/
theorem chiSquaredMeasure_le_le_exp_sq {k η : ℝ} (hk : 0 ≤ k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | x ≤ (1 - η) * k} ≤
      Real.exp (-k * η ^ 2 / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set t : ℝ := -(η / (2 * (1 - η)))
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have ht0 : t ≤ 0 := by dsimp [t]; exact neg_nonpos.mpr (by positivity)
  have ht_half : t < 2⁻¹ := lt_of_le_of_lt ht0 (by norm_num)
  have h12t : 1 - 2 * t = (1 - η)⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hchernoff := measure_le_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
    (X := id) ((1 - η) * k) ht0 (integrable_exp_mul_id_chiSquaredMeasure hk ht_half)
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half, h12t,
    Real.inv_rpow h1η.le, Real.rpow_neg h1η.le, inv_inv, Real.rpow_def_of_pos h1η, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -t * ((1 - η) * k) + Real.log (1 - η) * (k / 2) =
      (k / 2) * (Real.log (1 - η) + η) := by
    dsimp [t]
    field_simp
    ring
  rw [hlin]
  have hmul := mul_le_mul_of_nonneg_left (log_one_sub_add_le hη0 hη1) (by positivity : 0 ≤ k / 2)
  linarith

/-- **Chi-squared lower tail bound (symmetric Dasgupta–Gupta exponent)**: for `0 ≤ k` and
`0 ≤ η < 1`,
`(chiSquaredMeasure k).real {x | x ≤ (1 - η) * k} ≤ exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem chiSquaredMeasure_le_le_exp {k η : ℝ} (hk : 0 ≤ k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | x ≤ (1 - η) * k} ≤
      Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  refine (chiSquaredMeasure_le_le_exp_sq hk hη0 hη1).trans (Real.exp_le_exp.mpr ?_)
  have hcube : 0 ≤ k * η ^ 3 := by positivity
  linarith

/-- **Chi-squared two-sided weak tail bound**: for `0 ≤ k` and `0 ≤ η < 1`,
`(chiSquaredMeasure k).real {x | x ≤ (1 - η) * k ∨ (1 + η) * k ≤ x}` is at most
`2 * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem chiSquaredMeasure_two_sided_le_exp {k η : ℝ} (hk : 0 ≤ k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {x : ℝ | x ≤ (1 - η) * k ∨ (1 + η) * k ≤ x} ≤
      2 * Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have hset : {x : ℝ | x ≤ (1 - η) * k ∨ (1 + η) * k ≤ x} =
      {x : ℝ | x ≤ (1 - η) * k} ∪ {x : ℝ | (1 + η) * k ≤ x} := rfl
  rw [hset]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (chiSquaredMeasure_le_le_exp hk hη0 hη1)
      (chiSquaredMeasure_ge_le_exp hk hη0)).trans_eq (by ring))

/-- **Chi-squared two-sided strict tail bound**: for `0 ≤ k` and `0 ≤ η < 1`,
`(chiSquaredMeasure k).real {x | x < (1 - η) * k ∨ (1 + η) * k < x}` is at most
`2 * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem chiSquaredMeasure_strict_two_sided_le_exp {k η : ℝ} (hk : 0 ≤ k) (hη0 : 0 ≤ η)
    (hη1 : η < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {x : ℝ | x < (1 - η) * k ∨ (1 + η) * k < x} ≤
      2 * Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have hsub : {x : ℝ | x < (1 - η) * k ∨ (1 + η) * k < x} ⊆
      {x : ℝ | x ≤ (1 - η) * k ∨ (1 + η) * k ≤ x} :=
    fun _ hx ↦ hx.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
  exact (measureReal_mono hsub).trans (chiSquaredMeasure_two_sided_le_exp hk hη0 hη1)

section HasLawChiSquared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {k η : ℝ}

private lemma measureReal_preimage_eq_of_hasLaw {ν : Measure ℝ} (hY : HasLaw Y ν μ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real (Y ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply_of_aemeasurable hY.aemeasurable hs]

/-- **Upper tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `0 ≤ η`,
`μ.real {ω | 1 + η ≤ Y ω / k} ≤ exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem HasLaw.chiSquared_div_ge_le_exp (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hη : 0 ≤ η) :
    μ.real {ω | 1 + η ≤ Y ω / k} ≤ Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  have hset : {ω | 1 + η ≤ Y ω / k} = Y ⁻¹' Ici ((1 + η) * k) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ici, le_div_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY measurableSet_Ici]
  exact chiSquaredMeasure_ge_le_exp hk.le hη

/-- **Sharp lower tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `0 ≤ η < 1`,
`μ.real {ω | Y ω / k ≤ 1 - η} ≤ exp (-k * η ^ 2 / 4)`. -/
theorem HasLaw.chiSquared_div_le_le_exp_sq
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | Y ω / k ≤ 1 - η} ≤ Real.exp (-k * η ^ 2 / 4) := by
  have hset : {ω | Y ω / k ≤ 1 - η} = Y ⁻¹' Iic ((1 - η) * k) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, div_le_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY measurableSet_Iic]
  exact chiSquaredMeasure_le_le_exp_sq hk.le hη0 hη1

/-- **Lower tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `0 ≤ η < 1`,
`μ.real {ω | Y ω / k ≤ 1 - η} ≤ exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem HasLaw.chiSquared_div_le_le_exp (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | Y ω / k ≤ 1 - η} ≤ Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  have hset : {ω | Y ω / k ≤ 1 - η} = Y ⁻¹' Iic ((1 - η) * k) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, div_le_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY measurableSet_Iic]
  exact chiSquaredMeasure_le_le_exp hk.le hη0 hη1

/-- **Two-sided tail bound for a normalized chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` (`0 < k`), then for `0 ≤ η < 1`,
`μ.real {ω | Y ω / k < 1 - η ∨ 1 + η < Y ω / k} ≤ 2 * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem HasLaw.chiSquared_div_two_sided_le_exp
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | Y ω / k < 1 - η ∨ 1 + η < Y ω / k} ≤
      2 * Real.exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  have hset : {ω | Y ω / k < 1 - η ∨ 1 + η < Y ω / k} =
      Y ⁻¹' (Iio ((1 - η) * k) ∪ Ioi ((1 + η) * k)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_union, mem_Iio, mem_Ioi,
      div_lt_iff₀ hk, lt_div_iff₀ hk]
  rw [hset, measureReal_preimage_eq_of_hasLaw hY (measurableSet_Iio.union measurableSet_Ioi)]
  exact chiSquaredMeasure_strict_two_sided_le_exp hk.le hη0 hη1

end HasLawChiSquared

section SumSqGaussianTail

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {μ : Measure Ω}
  {Z : ι → Ω → ℝ} {η : ℝ}

/-- **Upper tail bound for the mean square of i.i.d. standard Gaussians**: for a nonempty finite
independent standard Gaussian family `(Z i)`,
`μ.real {ω | 1 + η ≤ (∑ i, Z i ω ^ 2) / card ι} ≤ exp (-(card ι) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussian_div_ge_le_exp (hindep : iIndepFun Z μ)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (hη : 0 ≤ η) :
    μ.real {ω | 1 + η ≤ (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) :=
  (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw).chiSquared_div_ge_le_exp
    (Nat.cast_pos.mpr Fintype.card_pos) hη

/-- **Sharp lower tail bound for the mean square of i.i.d. standard Gaussians**: for a nonempty
finite independent standard Gaussian family `(Z i)` and `0 ≤ η < 1`,
`μ.real {ω | (∑ i, Z i ω ^ 2) / card ι ≤ 1 - η} ≤ exp (-(card ι) * η ^ 2 / 4)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussian_div_le_le_exp_sq (hindep : iIndepFun Z μ)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ) ≤ 1 - η} ≤
      Real.exp (-(Fintype.card ι : ℝ) * η ^ 2 / 4) :=
  (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw).chiSquared_div_le_le_exp_sq
    (Nat.cast_pos.mpr Fintype.card_pos) hη0 hη1

/-- **Lower tail bound for the mean square of i.i.d. standard Gaussians**: for a nonempty finite
independent standard Gaussian family `(Z i)` and `0 ≤ η < 1`,
`μ.real {ω | (∑ i, Z i ω ^ 2) / card ι ≤ 1 - η} ≤ exp (-(card ι) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussian_div_le_le_exp (hindep : iIndepFun Z μ)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ) ≤ 1 - η} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) :=
  (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw).chiSquared_div_le_le_exp
    (Nat.cast_pos.mpr Fintype.card_pos) hη0 hη1

/-- **Two-sided tail bound for the mean square of i.i.d. standard Gaussians**: for a nonempty
finite independent standard Gaussian family `(Z i)` and `0 ≤ η < 1`, the strict two-sided tail
probability of `(∑ i, Z i ω ^ 2) / card ι` outside `[1 - η, 1 + η]` is at most
`2 * exp (-(card ι) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussian_div_two_sided_le_exp (hindep : iIndepFun Z μ)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    μ.real {ω | (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ) < 1 - η ∨
        1 + η < (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ)} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) :=
  (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw).chiSquared_div_two_sided_le_exp
    (Nat.cast_pos.mpr Fintype.card_pos) hη0 hη1

end SumSqGaussianTail

end ChiSquaredTail

/-! ### 2. Gaussian linear projections -/

section GaussianProjection

/-- A finite sum of mutually independent real Gaussian random variables is Gaussian with mean equal
to the sum of the means and variance equal to the sum of the variances. -/
theorem iIndepFun.hasLaw_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (∑ i, m i) (∑ i, v i)) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsum (s : Finset ι) :
      HasLaw (∑ i ∈ s, X i) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hadd :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable) hi).symm.hasLaw_add
          (hlaw i) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hX : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    exact (Fintype.sum_apply ω X).symm
  rw [hX]
  exact hsum Finset.univ

/-- Under the product standard Gaussian law on `ι → ℝ`, the linear functional
`g ↦ ∑ j, g j * v j` has law `gaussianReal 0 (‖v‖₊ ^ 2)`. -/
theorem hasLaw_dotProduct_pi_gaussianReal {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    HasLaw (fun g : ι → ℝ ↦ ∑ j, g j * v j) (gaussianReal 0 (‖v‖₊ ^ 2))
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ g j * v j) μ := by
    have hpi : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ g j) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using hpi.comp (fun j (x : ℝ) ↦ x * v j) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : ι,
      HasLaw (fun g : ι → ℝ ↦ g j * v j) (gaussianReal 0 (‖v j‖₊ ^ 2)) μ := fun j ↦ by
    have hcoord : HasLaw (fun g : ι → ℝ ↦ g j) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    have hm := gaussianReal_mul_const hcoord (v j)
    have hvj : NNReal.mk ((v j) ^ 2) (sq_nonneg _) * 1 = ‖v j‖₊ ^ 2 := by
      apply NNReal.coe_injective
      simp [coe_nnNorm, Real.norm_eq_abs, sq_abs]
    simpa only [mul_zero, hvj] using hm
  have hsum := hindep.hasLaw_sum_gaussianReal hlaw
  have hvar : (∑ j : ι, ‖v j‖₊ ^ 2) = ‖v‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    simp only [EuclideanSpace.norm_sq_eq]
  have hzero : (∑ _j : ι, (0 : ℝ)) = 0 := Finset.sum_const_zero
  rwa [hzero, hvar] at hsum

/-- The i.i.d. standard Gaussian matrix probability measure on `Fin k → Fin n → ℝ`, structured as
the product of `k` independent rows each carrying the product standard Gaussian law on
`Fin n → ℝ`. -/
noncomputable def jlGaussianMatrixMeasure (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1

/-- Definitional unfolding of `jlGaussianMatrixMeasure`. -/
lemma jlGaussianMatrixMeasure_def (k n : ℕ) :
    jlGaussianMatrixMeasure k n =
      Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1 := by rfl

/-- `jlGaussianMatrixMeasure k n` is a probability measure for all dimensions `k, n : ℕ`. -/
instance isProbabilityMeasure_jlGaussianMatrixMeasure (k n : ℕ) :
    IsProbabilityMeasure (jlGaussianMatrixMeasure k n) := by
  rw [jlGaussianMatrixMeasure_def]
  infer_instance

/-- The scaled Gaussian projection linear map from `EuclideanSpace ℝ (Fin n)` to
`EuclideanSpace ℝ (Fin k)` defined coordinatewise by `(φ_G v) i = (1 / √k) * ∑ j, G i j * v j`. -/
noncomputable def gaussianProjectionLinearMap {k n : ℕ} (G : Fin k → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 fun i : Fin k ↦ (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    change (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * (c * v j) =
      c * ((1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j)
    have hsum : (∑ j : Fin n, G i j * (c * v j)) = c * ∑ j : Fin n, G i j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring

/-- Definitional unfolding of `gaussianProjectionLinearMap`. -/
lemma gaussianProjectionLinearMap_def {k n : ℕ} (G : Fin k → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    gaussianProjectionLinearMap G v =
      WithLp.toLp 2 fun i : Fin k ↦ (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j := by rfl

/-- Coordinate evaluation of `gaussianProjectionLinearMap`. -/
@[simp, grind =]
lemma gaussianProjectionLinearMap_apply {k n : ℕ} (G : Fin k → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    gaussianProjectionLinearMap G v i = (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j := by rfl

/-- Squared Euclidean norm formula for `gaussianProjectionLinearMap`: for all `k, n : ℕ`,
`‖φ_G v‖ ^ 2 = (∑ i, (∑ j, G i j * v j) ^ 2) / k`. -/
theorem norm_sq_gaussianProjectionLinearMap {k n : ℕ} (G : Fin k → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖gaussianProjectionLinearMap G v‖ ^ 2 =
      (∑ i : Fin k, (∑ j : Fin n, G i j * v j) ^ 2) / (k : ℝ) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hterm : ∀ i : Fin k, ‖gaussianProjectionLinearMap G v i‖ ^ 2 =
      (k : ℝ)⁻¹ * (∑ j : Fin n, G i j * v j) ^ 2 := fun i ↦ by
    rw [gaussianProjectionLinearMap_apply, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow,
      Real.sq_sqrt hk_nonneg, one_div]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    div_eq_inv_mul]

/-- For every unit vector `v : EuclideanSpace ℝ (Fin n)`, the unscaled squared projection norm
`G ↦ ∑ i, (∑ j, G i j * v j) ^ 2` has law `chiSquaredMeasure k` under
`jlGaussianMatrixMeasure k n`. -/
theorem hasLaw_sum_sq_gaussianMatrixMeasure {k n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) :
    HasLaw (fun G : Fin k → Fin n → ℝ ↦ ∑ i : Fin k, (∑ j : Fin n, G i j * v j) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure k) (jlGaussianMatrixMeasure k n) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let f : (Fin n → ℝ) → ℝ := fun g ↦ ∑ j : Fin n, g j * v j
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  have hf_law : HasLaw f (gaussianReal 0 1) rowLaw := by
    have hdot := hasLaw_dotProduct_pi_gaussianReal v
    have h1 : ‖v‖₊ ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      simp [coe_nnNorm, hv]
    rwa [h1] at hdot
  have hindep_rows : iIndepFun (fun (i : Fin k) (G : Fin k → Fin n → ℝ) ↦ G i)
      (jlGaussianMatrixMeasure k n) :=
    iIndepFun_pi (X := fun _ ↦ (id : (Fin n → ℝ) → Fin n → ℝ)) fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun (i : Fin k) (G : Fin k → Fin n → ℝ) ↦ f (G i))
      (jlGaussianMatrixMeasure k n) := by
    simpa [Function.comp_def] using hindep_rows.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hlaw_i : ∀ i : Fin k,
      HasLaw (fun G : Fin k → Fin n → ℝ ↦ f (G i)) (gaussianReal 0 1)
        (jlGaussianMatrixMeasure k n) := fun i ↦ by
    have hrow : HasLaw (fun G : Fin k → Fin n → ℝ ↦ G i) rowLaw (jlGaussianMatrixMeasure k n) :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    simpa [Function.comp_def] using hf_law.comp hrow
  simpa [f, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw_i

/-- **Gaussian projection weak two-sided tail bound**: for `1 ≤ k`, `0 ≤ η < 1`, and any nonzero
vector `v : EuclideanSpace ℝ (Fin n)`, the weak two-sided deviation probability of `‖φ_G v‖ ^ 2`
outside `[(1 - η) * ‖v‖ ^ 2, (1 + η) * ‖v‖ ^ 2]` is at most
`2 * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le_of_ne_zero {k n : ℕ}
    (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    (jlGaussianMatrixMeasure k n).real
        {G | ‖gaussianProjectionLinearMap G v‖ ^ 2 ≤ (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 ≤ ‖gaussianProjectionLinearMap G v‖ ^ 2} ≤
      2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  set u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hv_pos.ne'
  have hv_eq : v = ‖v‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  have hnorm_scale : ∀ G : Fin k → Fin n → ℝ,
      ‖gaussianProjectionLinearMap G v‖ ^ 2 =
        ‖v‖ ^ 2 * ((∑ i : Fin k, (∑ j : Fin n, G i j * u j) ^ 2) / (k : ℝ)) := fun G ↦ by
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_pow,
      norm_sq_gaussianProjectionLinearMap G u]
  let Y : (Fin k → Fin n → ℝ) → ℝ := fun G ↦ ∑ i : Fin k, (∑ j : Fin n, G i j * u j) ^ 2
  have hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) (jlGaussianMatrixMeasure k n) :=
    hasLaw_sum_sq_gaussianMatrixMeasure hu
  have hset :
      {G : Fin k → Fin n → ℝ | ‖gaussianProjectionLinearMap G v‖ ^ 2 ≤ (1 - η) * ‖v‖ ^ 2 ∨
        (1 + η) * ‖v‖ ^ 2 ≤ ‖gaussianProjectionLinearMap G v‖ ^ 2} =
      Y ⁻¹' (Iic ((1 - η) * (k : ℝ)) ∪ Ici ((1 + η) * (k : ℝ))) := by
    ext G
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici, hnorm_scale G]
    constructor
    · rintro (h | h)
      · left
        have h' : Y G / (k : ℝ) ≤ 1 - η := by nlinarith
        exact (div_le_iff₀ hk_pos).mp h'
      · right
        have h' : 1 + η ≤ Y G / (k : ℝ) := by nlinarith
        exact (le_div_iff₀ hk_pos).mp h'
    · rintro (h | h)
      · left
        have h' : Y G / (k : ℝ) ≤ 1 - η := (div_le_iff₀ hk_pos).mpr h
        nlinarith
      · right
        have h' : 1 + η ≤ Y G / (k : ℝ) := (le_div_iff₀ hk_pos).mpr h
        nlinarith
  rw [hset, measureReal_preimage_eq_of_hasLaw hY (measurableSet_Iic.union measurableSet_Ici)]
  exact chiSquaredMeasure_two_sided_le_exp hk_pos.le hη0 hη1

/-- **Gaussian projection strict two-sided tail bound**: for `1 ≤ k`, `0 ≤ η < 1`, and every
vector `v : EuclideanSpace ℝ (Fin n)` (including `v = 0`), the strict two-sided deviation
probability of `‖φ_G v‖ ^ 2` outside `[(1 - η) * ‖v‖ ^ 2, (1 + η) * ‖v‖ ^ 2]` is at most
`2 * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le {k n : ℕ}
    (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (v : EuclideanSpace ℝ (Fin n)) :
    (jlGaussianMatrixMeasure k n).real
        {G | ‖gaussianProjectionLinearMap G v‖ ^ 2 < (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 < ‖gaussianProjectionLinearMap G v‖ ^ 2} ≤
      2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  by_cases hv : v = 0
  · subst hv
    have hempty :
        {G : Fin k → Fin n → ℝ |
          ‖gaussianProjectionLinearMap G 0‖ ^ 2 <
              (1 - η) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∨
            (1 + η) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 <
              ‖gaussianProjectionLinearMap G 0‖ ^ 2} = ∅ := by
      ext G
      simp
    rw [hempty, measureReal_empty]
    positivity
  · have hsub :
        {G : Fin k → Fin n → ℝ | ‖gaussianProjectionLinearMap G v‖ ^ 2 < (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 < ‖gaussianProjectionLinearMap G v‖ ^ 2} ⊆
        {G : Fin k → Fin n → ℝ | ‖gaussianProjectionLinearMap G v‖ ^ 2 ≤ (1 - η) * ‖v‖ ^ 2 ∨
          (1 + η) * ‖v‖ ^ 2 ≤ ‖gaussianProjectionLinearMap G v‖ ^ 2} :=
      fun _ hG ↦ hG.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
    exact (measureReal_mono hsub).trans
      (measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le_of_ne_zero hk hη0 hη1 hv)

end GaussianProjection

/-! ### 3. Johnson–Lindenstrauss lemma and inner-product preservation corollary -/

section JohnsonLindenstrauss

private lemma card_filter_lt_fin (M : ℕ) :
    2 * (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2).card + M = M * M := by
  let Slt : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 < p.2
  let Sgt : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.2 < p.1
  let Sdiag : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hdiag : Sdiag.card = M := by
    have hbij : Sdiag.card = (Finset.univ : Finset (Fin M)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [Sdiag], rfl⟩
    simpa [Fintype.card_fin] using hbij
  have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h1 h2⟩
  have hunion : Slt ∪ Sgt ∪ Sdiag = Finset.univ := by
    ext ⟨i, j⟩
    simp only [Slt, Sgt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcard : (Slt ∪ Sgt ∪ Sdiag).card = M * M := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    ← hswap, hdiag, ← two_mul] at hcard
  exact hcard

/-- **Probabilistic union bound for Gaussian Johnson–Lindenstrauss projections**: for `1 ≤ k`,
`0 ≤ η < 1`, and any `M` points `x : Fin M → EuclideanSpace ℝ (Fin n)`, the probability under
`jlGaussianMatrixMeasure k n` that `gaussianProjectionLinearMap G` fails to preserve every pairwise
squared distance within a factor `1 ± η` is at most
`M * (M - 1) * exp (-k * (η ^ 2 / 2 - η ^ 3 / 3) / 2)`. -/
theorem measureReal_bad_johnsonLindenstrauss_le {M n k : ℕ} (hk : 1 ≤ k) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    (jlGaussianMatrixMeasure k n).real
        {G | ∃ i j : Fin M,
          ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2 <
              (1 - η) * ‖x i - x j‖ ^ 2 ∨
            (1 + η) * ‖x i - x j‖ ^ 2 <
              ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2} ≤
      (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
  let S : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 < p.2
  let bad : Fin M × Fin M → Set (Fin k → Fin n → ℝ) := fun p ↦
    {G | ‖gaussianProjectionLinearMap G (x p.1 - x p.2)‖ ^ 2 < (1 - η) * ‖x p.1 - x p.2‖ ^ 2 ∨
      (1 + η) * ‖x p.1 - x p.2‖ ^ 2 < ‖gaussianProjectionLinearMap G (x p.1 - x p.2)‖ ^ 2}
  have hsub :
      {G : Fin k → Fin n → ℝ | ∃ i j : Fin M,
        ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2 <
            (1 - η) * ‖x i - x j‖ ^ 2 ∨
          (1 + η) * ‖x i - x j‖ ^ 2 <
            ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2} ⊆
      ⋃ p ∈ S, bad p := by
    rintro G ⟨i, j, hG⟩
    rw [mem_iUnion₂]
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨(i, j), by simp [S, hij], ?_⟩
      simpa only [bad, Set.mem_ofPred_eq, map_sub] using hG
    · simp at hG
    · refine ⟨(j, i), by simp [S, hji], ?_⟩
      simpa only [bad, Set.mem_ofPred_eq, map_sub, norm_sub_rev (x j) (x i),
        norm_sub_rev (gaussianProjectionLinearMap G (x j)) (gaussianProjectionLinearMap G (x i))]
        using hG
  have hcard : (S.card : ℝ) * 2 = (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat : (2 * S.card + M : ℝ) = (M * M : ℝ) := by
      exact_mod_cast card_filter_lt_fin M
    linarith
  calc (jlGaussianMatrixMeasure k n).real _
      ≤ (jlGaussianMatrixMeasure k n).real (⋃ p ∈ S, bad p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ S, (jlGaussianMatrixMeasure k n).real (bad p) := measureReal_biUnion_finset_le S bad
    _ ≤ ∑ _p ∈ S, (2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) :=
        Finset.sum_le_sum fun p _ ↦
          measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hk hη0 hη1 (x p.1 - x p.2)
    _ = (S.card : ℝ) * (2 * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
        rw [← mul_assoc, hcard]

/-- **Johnson–Lindenstrauss Lemma** (Dasgupta–Gupta linear version): for any `M ≥ 2`, `0 < η < 1`,
and target dimension `k` satisfying `4 * log M / (η ^ 2 / 2 - η ^ 3 / 3) ≤ k`, every family of
`M` vectors in `EuclideanSpace ℝ (Fin n)` admits a linear map into `EuclideanSpace ℝ (Fin k)`
preserving all pairwise squared Euclidean distances within a multiplicative factor `1 ± η`. -/
theorem exists_linearMap_johnsonLindenstrauss {M n k : ℕ} (hM : 2 ≤ M) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hk : 4 * Real.log (M : ℝ) / (η ^ 2 / 2 - η ^ 3 / 3) ≤ (k : ℝ))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    ∃ φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ i j : Fin M,
        (1 - η) * ‖x i - x j‖ ^ 2 ≤ ‖φ (x i) - φ (x j)‖ ^ 2 ∧
          ‖φ (x i) - φ (x j)‖ ^ 2 ≤ (1 + η) * ‖x i - x j‖ ^ 2 := by
  have hd_pos : 0 < η ^ 2 / 2 - η ^ 3 / 3 := by
    have h1 : 0 < η ^ 2 := sq_pos_of_pos hη0
    have h2 : 0 < 1 / 2 - η / 3 := by linarith
    nlinarith
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt_one
  have hk_pos_real : (0 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) hd_pos) hk
  have hk_ge_one : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos_real)
  have hexp_le : Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) ≤ ((M : ℝ) ^ 2)⁻¹ := by
    have hkd : 4 * Real.log (M : ℝ) ≤ (k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) :=
      (div_le_iff₀ hd_pos).mp hk
    have h1 : -(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 ≤ -(2 * Real.log (M : ℝ)) := by linarith
    refine (Real.exp_le_exp.mpr h1).trans_eq ?_
    rw [Real.exp_neg,
      show (2 : ℝ) * Real.log (M : ℝ) = ((2 : ℕ) : ℝ) * Real.log (M : ℝ) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hM_pos]
  let badAll : Set (Fin k → Fin n → ℝ) :=
    {G | ∃ i j : Fin M,
      ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2 <
          (1 - η) * ‖x i - x j‖ ^ 2 ∨
        (1 + η) * ‖x i - x j‖ ^ 2 <
          ‖gaussianProjectionLinearMap G (x i) - gaussianProjectionLinearMap G (x j)‖ ^ 2}
  have hlt_one : (jlGaussianMatrixMeasure k n).real badAll < 1 := by
    have hM_sub : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
    calc (jlGaussianMatrixMeasure k n).real badAll
        ≤ (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) :=
          measureReal_bad_johnsonLindenstrauss_le hk_ge_one hη0.le hη1 x
      _ ≤ (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hM_sub
      _ = 1 - (M : ℝ)⁻¹ := by field_simp
      _ < 1 := by linarith [inv_pos.mpr hM_pos]
  have hne_univ : badAll ≠ Set.univ := by
    intro hEq
    rw [hEq, probReal_univ] at hlt_one
    exact lt_irrefl 1 hlt_one
  obtain ⟨G, hG⟩ : ∃ G : Fin k → Fin n → ℝ, G ∉ badAll := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_of_forall h)
  refine ⟨gaussianProjectionLinearMap G, fun i j ↦ ?_⟩
  simp only [badAll, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hG
  exact hG i j

/-- **Johnson–Lindenstrauss Inner-Product Preservation Corollary**: for any `N ≥ 1`, `0 < η < 1`,
`γ : ℝ`, and target dimension `k` satisfying `4 * log (N ^ 2 + 1) / (η ^ 2 / 2 - η ^ 3 / 3) ≤ k`,
every family `a : Fin N → EuclideanSpace ℝ (Fin n)` with `‖a u‖ ^ 2 ≤ γ` admits a linear map
`φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)` satisfying
`|⟪φ (a u), φ (a v)⟫_ℝ - ⟪a u, a v⟫_ℝ| ≤ η * γ` for all `u, v : Fin N`. -/
theorem exists_linearMap_inner_approx_johnsonLindenstrauss {N n k : ℕ} (hN : 1 ≤ N) {η γ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hk : 4 * Real.log ((N ^ 2 + 1 : ℕ) : ℝ) / (η ^ 2 / 2 - η ^ 3 / 3) ≤ (k : ℝ))
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (ha : ∀ u, ‖a u‖ ^ 2 ≤ γ) :
    ∃ φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ u v : Fin N,
        |@inner ℝ _ _ (φ (a u)) (φ (a v)) - @inner ℝ _ _ (a u) (a v)| ≤ η * γ := by
  have hM : 2 ≤ N ^ 2 + 1 := by
    have hsq : 1 ≤ N ^ 2 := by nlinarith
    omega
  have hcard : Fintype.card (Option (Fin N × Fin N)) = N ^ 2 + 1 := by
    simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, sq]
  let e : Fin (N ^ 2 + 1) ≃ Option (Fin N × Fin N) := (Fintype.equivFinOfCardEq hcard).symm
  let f : Option (Fin N × Fin N) → EuclideanSpace ℝ (Fin n)
    | none => 0
    | some (u, v) => if u = v then a u else if u < v then a u + a v else a u - a v
  obtain ⟨φ, hφ⟩ := exists_linearMap_johnsonLindenstrauss hM hη0 hη1 hk (f ∘ e)
  have hnorm : ∀ z : Option (Fin N × Fin N),
      |‖φ (f z)‖ ^ 2 - ‖f z‖ ^ 2| ≤ η * ‖f z‖ ^ 2 := fun z ↦ by
    have h := hφ (e.symm z) (e.symm none)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, f, sub_zero, map_zero] at h
    exact abs_sub_le_iff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have hlt : ∀ u v : Fin N, u < v →
      |@inner ℝ _ _ (φ (a u)) (φ (a v)) - @inner ℝ _ _ (a u) (a v)| ≤ η * γ := fun u v huv ↦ by
    have hadd_z : f (some (u, v)) = a u + a v := by
      simp [f, ne_of_lt huv, huv]
    have hsub_z : f (some (v, u)) = a v - a u := by
      simp [f, ne_of_gt huv, not_lt_of_gt huv]
    have h1 : |‖φ (a u) + φ (a v)‖ ^ 2 - ‖a u + a v‖ ^ 2| ≤ η * ‖a u + a v‖ ^ 2 := by
      simpa only [hadd_z, map_add] using hnorm (some (u, v))
    have h2 : |‖φ (a u) - φ (a v)‖ ^ 2 - ‖a u - a v‖ ^ 2| ≤ η * ‖a u - a v‖ ^ 2 := by
      simpa only [hsub_z, map_sub, norm_sub_rev (a v) (a u),
        norm_sub_rev (φ (a v)) (φ (a u))] using hnorm (some (v, u))
    have hpol_a : 4 * @inner ℝ _ _ (a u) (a v) = ‖a u + a v‖ ^ 2 - ‖a u - a v‖ ^ 2 := by
      linarith [norm_add_sq_real (a u) (a v), norm_sub_sq_real (a u) (a v)]
    have hpol_φ : 4 * @inner ℝ _ _ (φ (a u)) (φ (a v)) =
        ‖φ (a u) + φ (a v)‖ ^ 2 - ‖φ (a u) - φ (a v)‖ ^ 2 := by
      linarith [norm_add_sq_real (φ (a u)) (φ (a v)), norm_sub_sq_real (φ (a u)) (φ (a v))]
    have hpara : ‖a u + a v‖ ^ 2 + ‖a u - a v‖ ^ 2 = 2 * ‖a u‖ ^ 2 + 2 * ‖a v‖ ^ 2 := by
      linarith [norm_add_sq_real (a u) (a v), norm_sub_sq_real (a u) (a v)]
    have h4 : 4 * |@inner ℝ _ _ (φ (a u)) (φ (a v)) - @inner ℝ _ _ (a u) (a v)| ≤ 4 * (η * γ) := by
      calc 4 * |@inner ℝ _ _ (φ (a u)) (φ (a v)) - @inner ℝ _ _ (a u) (a v)|
          = |4 * @inner ℝ _ _ (φ (a u)) (φ (a v)) - 4 * @inner ℝ _ _ (a u) (a v)| := by
            rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]; congr 1; ring
        _ = |(‖φ (a u) + φ (a v)‖ ^ 2 - ‖a u + a v‖ ^ 2) -
              (‖φ (a u) - φ (a v)‖ ^ 2 - ‖a u - a v‖ ^ 2)| := by
            rw [hpol_φ, hpol_a]; congr 1; ring
        _ ≤ |‖φ (a u) + φ (a v)‖ ^ 2 - ‖a u + a v‖ ^ 2| +
              |‖φ (a u) - φ (a v)‖ ^ 2 - ‖a u - a v‖ ^ 2| := abs_sub _ _
        _ ≤ η * ‖a u + a v‖ ^ 2 + η * ‖a u - a v‖ ^ 2 := add_le_add h1 h2
        _ = η * (2 * ‖a u‖ ^ 2 + 2 * ‖a v‖ ^ 2) := by rw [← mul_add, hpara]
        _ ≤ η * (2 * γ + 2 * γ) := by
            gcongr
            · exact ha u
            · exact ha v
        _ = 4 * (η * γ) := by ring
    linarith
  refine ⟨φ, fun u v ↦ ?_⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt u v huv
  · have hdiag : f (some (u, u)) = a u := by simp [f]
    have h : |‖φ (a u)‖ ^ 2 - ‖a u‖ ^ 2| ≤ η * ‖a u‖ ^ 2 := by
      simpa only [hdiag] using hnorm (some (u, u))
    have hle : |‖φ (a u)‖ ^ 2 - ‖a u‖ ^ 2| ≤ η * γ :=
      h.trans (mul_le_mul_of_nonneg_left (ha u) hη0.le)
    rwa [← real_inner_self_eq_norm_sq (φ (a u)), ← real_inner_self_eq_norm_sq (a u)] at hle
  · rw [real_inner_comm (a v) (a u), real_inner_comm (φ (a v)) (φ (a u))]
    exact hlt v u hvu

/-- Concrete dimension-reducing `[Nontrivial]` witness for
`exists_linearMap_johnsonLindenstrauss`: projecting two points from `EuclideanSpace ℝ (Fin 100)`
into `EuclideanSpace ℝ (Fin 50)` (`50 < 100`) at distortion `η = 1 / 2`. -/
theorem exists_nontrivial_johnsonLindenstrauss_witness :
    ∃ (n k : ℕ), k < n ∧
      Nontrivial (EuclideanSpace ℝ (Fin n)) ∧ Nontrivial (EuclideanSpace ℝ (Fin k)) ∧
      ∃ (M : ℕ) (η : ℝ) (x : Fin M → EuclideanSpace ℝ (Fin n)),
        2 ≤ M ∧ 0 < η ∧ η < 1 ∧
        4 * Real.log (M : ℝ) / (η ^ 2 / 2 - η ^ 3 / 3) ≤ (k : ℝ) ∧
        ∃ φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
          ∀ i j : Fin M,
            (1 - η) * ‖x i - x j‖ ^ 2 ≤ ‖φ (x i) - φ (x j)‖ ^ 2 ∧
              ‖φ (x i) - φ (x j)‖ ^ 2 ≤ (1 + η) * ‖x i - x j‖ ^ 2 := by
  have hk : 4 * Real.log ((2 : ℕ) : ℝ) / (((1 : ℝ) / 2) ^ 2 / 2 - ((1 : ℝ) / 2) ^ 3 / 3) ≤
      ((50 : ℕ) : ℝ) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  let x : Fin 2 → EuclideanSpace ℝ (Fin 100) := fun i ↦
    if i = 0 then 0 else EuclideanSpace.single 0 1
  exact ⟨100, 50, by omega, inferInstance, inferInstance, 2, 1 / 2, x, le_rfl, by norm_num,
    by norm_num, hk,
    exists_linearMap_johnsonLindenstrauss (M := 2) (n := 100) (k := 50) le_rfl (by norm_num)
      (by norm_num) hk x⟩

/-- Concrete dimension-reducing `[Nontrivial]` witness for
`exists_linearMap_inner_approx_johnsonLindenstrauss`: projecting two unit vectors from
`EuclideanSpace ℝ (Fin 200)` into `EuclideanSpace ℝ (Fin 150)` (`150 < 200`) at distortion
`η = 1 / 2` and norm bound `γ = 1`. -/
theorem exists_nontrivial_inner_approx_johnsonLindenstrauss_witness :
    ∃ (n k : ℕ), k < n ∧
      Nontrivial (EuclideanSpace ℝ (Fin n)) ∧ Nontrivial (EuclideanSpace ℝ (Fin k)) ∧
      ∃ (N : ℕ) (η γ : ℝ) (a : Fin N → EuclideanSpace ℝ (Fin n)),
        1 ≤ N ∧ 0 < η ∧ η < 1 ∧ (∀ u, ‖a u‖ ^ 2 ≤ γ) ∧
        4 * Real.log ((N ^ 2 + 1 : ℕ) : ℝ) / (η ^ 2 / 2 - η ^ 3 / 3) ≤ (k : ℝ) ∧
        ∃ φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
          ∀ u v : Fin N,
            |@inner ℝ _ _ (φ (a u)) (φ (a v)) - @inner ℝ _ _ (a u) (a v)| ≤ η * γ := by
  have hk : 4 * Real.log ((2 ^ 2 + 1 : ℕ) : ℝ) /
      (((1 : ℝ) / 2) ^ 2 / 2 - ((1 : ℝ) / 2) ^ 3 / 3) ≤ ((150 : ℕ) : ℝ) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog5 : Real.log (5 : ℝ) < 3 * Real.log 2 := by
      have h58 : Real.log (5 : ℝ) < Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      simpa [Real.log_pow] using h58
    norm_num
    linarith
  let a : Fin 2 → EuclideanSpace ℝ (Fin 200) := fun u ↦
    if u = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have ha : ∀ u : Fin 2, ‖a u‖ ^ 2 ≤ (1 : ℝ) := fun u ↦ by
    fin_cases u <;> simp [a]
  exact ⟨200, 150, by omega, inferInstance, inferInstance, 2, 1 / 2, 1, a, by omega, by norm_num,
    by norm_num, ha, hk,
    exists_linearMap_inner_approx_johnsonLindenstrauss (N := 2) (n := 200) (k := 150) (by omega)
      (by norm_num) (by norm_num) hk a ha⟩

end JohnsonLindenstrauss

end ProbabilityTheory
