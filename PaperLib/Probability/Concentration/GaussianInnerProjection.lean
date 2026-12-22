module

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic

/-!
# Balanced Chi-Squared Concentration and Multiplicative Inner-Product Projections

This module develops polynomial-balanced chi-squared tail inequalities, the balanced Gaussian random
linear projection, and the Udell–Townsend multiplicative inner-product Johnson–Lindenstrauss theorem
(along with finite-index, matrix dot-product, nontrivial dimension-reducing, and zero-distortion
sharpness counterparts):

1. **Balanced chi-squared concentration**: rescaling the chi-squared threshold by
   `w(ε) = 1 + ε ^ 2 / 3` cancels the third-order asymmetry between the upper and lower Chernoff
   rates so that both `v(ε) - 1 - log v(ε)` and `u(ε) - 1 - log u(ε)` are bounded below by
   `ε ^ 2 / 2` across `0 ≤ ε < 1`, yielding two-sided tail decay `2 * exp (-k * ε ^ 2 / 4)`.
2. **Balanced Gaussian linear projections**: the rescaled linear map
   `balancedGaussianProjectionLinearMap G ε` from `EuclideanSpace ℝ (Fin d)` to
   `EuclideanSpace ℝ (Fin r)` preserves the squared Euclidean norm of any vector within `1 ± ε`
   outside an event of `jlGaussianMatrixMeasure r d`-probability at most
   `2 * exp (-r * ε ^ 2 / 4)`.
3. **Udell–Townsend multiplicative inner-product projection**: combining the deterministic
   three-term polarization bound `inner_sub_map_le_of_norm_sq_and_dist` with a union bound over the
   `(m + 1)`-point family `{0, x₁, …, xₘ}` produces linear maps and `r × d` real matrices satisfying
   `|⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤ ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ)` whenever
   `8 * log (m + 1) / ε ^ 2 ≤ r` (with no auxiliary `1 ≤ r` or `1 ≤ m` side conditions).

## Main declarations

* `ProbabilityTheory.balancedUpperFactor_sub_one_sub_log_ge`,
  `ProbabilityTheory.balancedLowerFactor_sub_one_sub_log_ge`,
  `ProbabilityTheory.chiSquaredMeasure_balanced_ge_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_balanced_le_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_balanced_two_sided_le_exp`,
  `ProbabilityTheory.chiSquaredMeasure_balanced_strict_two_sided_le_exp`,
  `ProbabilityTheory.HasLaw.chiSquared_balanced_div_notMem_Icc_le_exp`
* `ProbabilityTheory.balancedGaussianProjectionLinearMap`,
  `ProbabilityTheory.balancedGaussianProjectionLinearMap_def`,
  `ProbabilityTheory.balancedGaussianProjectionLinearMap_apply`,
  `ProbabilityTheory.norm_sq_balancedGaussianProjectionLinearMap`,
  `ProbabilityTheory.measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le`,
  `ProbabilityTheory.measureReal_norm_sq_balancedGaussianProjectionLinearMap_notMem_Icc_le`,
`ProbabilityTheory.measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le_of_ne_zero`
* `ProbabilityTheory.inner_sub_map_le_of_norm_sq_and_dist`,
  `ProbabilityTheory.inner_sub_map_le_of_forall_norm_sq_and_dist`,
  `ProbabilityTheory.measureReal_bad_balancedGaussianProjectionLinearMap_le`,
  `ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_of_le`,
  `ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_ceil`,
  `ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_fintype_of_le`,
  `ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_fintype_ceil`
* `ProbabilityTheory.exists_matrix_dotProduct_sub_le_udellTownsend_of_le`,
  `ProbabilityTheory.exists_matrix_dotProduct_sub_le_udellTownsend_ceil`,
  `ProbabilityTheory.exists_matrix_dotProduct_sub_le_udellTownsend_fintype_of_le`,
  `ProbabilityTheory.exists_matrix_dotProduct_sub_le_udellTownsend_fintype_ceil`,
  `ProbabilityTheory.exists_matrix_transpose_dotProduct_sub_le_udellTownsend_of_le`,
  `ProbabilityTheory.exists_matrix_transpose_dotProduct_sub_le_udellTownsend_ceil`,
  `ProbabilityTheory.exists_matrix_transpose_dotProduct_sub_le_udellTownsend_fintype_of_le`,
  `ProbabilityTheory.exists_matrix_transpose_dotProduct_sub_le_udellTownsend_fintype_ceil`
* `ProbabilityTheory.exists_nontrivial_udellTownsend_witness`,
  `ProbabilityTheory.not_exists_linearMap_inner_sub_zero_of_lt`

## References

* Paria Abbasi, Andreas Klingler, Tim Netzer, *Approximate Completely Positive Semidefinite
  Factorizations and Their Ranks*, arXiv:2012.06471 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Polynomial-balanced chi-squared Chernoff rate calculus and tail bounds -/

section BalancedChiSquared

private lemma integrable_exp_mul_id_chiSquaredMeasure' {k t : ℝ} (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    Integrable (fun y : ℝ ↦ Real.exp (t * y)) (TauCeti.Probability.chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | hk_pos
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 0) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]; trivial
    simpa [integrableExpSet] using hmem
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos, mem_Iio]
      rwa [one_div]
    simpa [integrableExpSet] using hmem

private lemma measureReal_preimage_eq_of_hasLaw' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {ν : Measure ℝ} (hY : HasLaw Y ν μ) {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real (Y ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply_of_aemeasurable hY.aemeasurable hs]

/-- **Upper balanced Chernoff rate inequality**: for `0 ≤ ε` and
`v(ε) = (1 + ε) * (1 + ε ^ 2 / 3)`, one has `ε ^ 2 / 2 ≤ v(ε) - 1 - log v(ε)`. -/
theorem balancedUpperFactor_sub_one_sub_log_ge {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 / 2 ≤
      (1 + ε) * (1 + ε ^ 2 / 3) - 1 - Real.log ((1 + ε) * (1 + ε ^ 2 / 3)) := by
  let v : ℝ → ℝ := fun x ↦ (1 + x) * (1 + x ^ 2 / 3)
  let f : ℝ → ℝ := fun x ↦ v x - 1 - Real.log (v x) - x ^ 2 / 2
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt f ((11 * x ^ 3 + 2 * x ^ 4 + 3 * x ^ 5) / (9 * v x)) x := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx
    have hv_pos : 0 < v x := by dsimp [v]; positivity
    have hv_deriv : HasDerivAt v (1 + 2 * x / 3 + x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 3) (2 * x / 3) x :=
        ((((hasDerivAt_id' x).pow 2).div_const 3).const_add 1).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    exact ((((hv_deriv.sub_const 1).sub (hv_deriv.log hv_pos.ne')).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv
      (by
        have hv_eq : v x = (1 + x) * (1 + x ^ 2 / 3) := rfl
        field_simp [hv_pos.ne']
        rw [hv_eq]
        ring))
  have hle : f 0 ≤ f ε := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx0 : 0 ≤ x := interior_subset hx
      have hv_pos : 0 < v x := by dsimp [v]; positivity
      positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hε hε
  have hf0 : f 0 = 0 := by simp [f, v]
  rw [hf0] at hle
  dsimp [f, v] at hle
  linarith

/-- **Lower balanced Chernoff rate inequality**: for `0 ≤ ε < 1` and
`u(ε) = (1 - ε) * (1 + ε ^ 2 / 3)`, one has `ε ^ 2 / 2 ≤ u(ε) - 1 - log u(ε)`. -/
theorem balancedLowerFactor_sub_one_sub_log_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 ≤
      (1 - ε) * (1 + ε ^ 2 / 3) - 1 - Real.log ((1 - ε) * (1 + ε ^ 2 / 3)) := by
  let u : ℝ → ℝ := fun x ↦ (1 - x) * (1 + x ^ 2 / 3)
  let f : ℝ → ℝ := fun x ↦ u x - 1 - Real.log (u x) - x ^ 2 / 2
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt f ((x ^ 3 * (11 - 2 * x + 3 * x ^ 2)) / (9 * u x)) x := fun x hx ↦ by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hw_pos : 0 < 1 + x ^ 2 / 3 := by positivity
    have hu_pos : 0 < u x := mul_pos hx1 hw_pos
    have hu_deriv : HasDerivAt u (-1 + 2 * x / 3 - x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id' x).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 3) (2 * x / 3) x :=
        ((((hasDerivAt_id' x).pow 2).div_const 3).const_add 1).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    exact ((((hu_deriv.sub_const 1).sub (hu_deriv.log hu_pos.ne')).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv
      (by
        have hu_eq : u x = (1 - x) * (1 + x ^ 2 / 3) := rfl
        field_simp [hu_pos.ne']
        rw [hu_eq]
        ring))
  have hle : f 0 ≤ f ε := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      have hx0 : 0 ≤ x := hx'.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx'.2
      have hu_pos : 0 < u x := mul_pos hx1 (by positivity)
      have hpoly : 0 ≤ 11 - 2 * x + 3 * x ^ 2 := by nlinarith [sq_nonneg x]
      positivity)
    ⟨le_rfl, zero_lt_one⟩ ⟨hε0, hε1⟩ hε0
  have hf0 : f 0 = 0 := by simp [f, u]
  rw [hf0] at hle
  dsimp [f, u] at hle
  linarith

/-- **Balanced chi-squared upper tail bound**: for `0 ≤ k` and `0 ≤ ε`,
`(chiSquaredMeasure k).real {y | k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} ≤ exp (-k * ε ^ 2 / 4)`. -/
theorem chiSquaredMeasure_balanced_ge_le_exp {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {y : ℝ | k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} ≤
      Real.exp (-k * ε ^ 2 / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set v : ℝ := (1 + ε) * (1 + ε ^ 2 / 3)
  have hv1 : 1 ≤ v := by dsimp [v]; nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) hε]
  have hv_pos : 0 < v := by linarith
  set t : ℝ := (v - 1) / (2 * v)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht_half : t < 2⁻¹ := by
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h12t : 1 - 2 * t = v⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
    (X := id) (k * v) ht0 (integrable_exp_mul_id_chiSquaredMeasure' hk ht_half)
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half, h12t,
    Real.inv_rpow hv_pos.le, Real.rpow_neg hv_pos.le, inv_inv, Real.rpow_def_of_pos hv_pos,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -t * (k * v) + Real.log v * (k / 2) = -(k / 2) * (v - 1 - Real.log v) := by
    dsimp [t]
    field_simp
    ring
  rw [hlin]
  have hrate : ε ^ 2 / 2 ≤ v - 1 - Real.log v := balancedUpperFactor_sub_one_sub_log_ge hε
  have hmul := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ k / 2)
  linarith

/-- **Balanced chi-squared lower tail bound**: for `0 ≤ k` and `0 ≤ ε < 1`,
`(chiSquaredMeasure k).real {y | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3))} ≤ exp (-k * ε ^ 2 / 4)`. -/
theorem chiSquaredMeasure_balanced_le_le_exp {k ε : ℝ} (hk : 0 ≤ k) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {y : ℝ | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3))} ≤
      Real.exp (-k * ε ^ 2 / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set u : ℝ := (1 - ε) * (1 + ε ^ 2 / 3)
  have hu_pos : 0 < u := mul_pos (sub_pos.mpr hε1) (by positivity)
  have hu_le : u ≤ 1 := by dsimp [u]; nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) hε0]
  set t : ℝ := (u - 1) / (2 * u)
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have ht_half : t < 2⁻¹ := lt_of_le_of_lt ht0 (by norm_num)
  have h12t : 1 - 2 * t = u⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hchernoff := measure_le_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
    (X := id) (k * u) ht0 (integrable_exp_mul_id_chiSquaredMeasure' hk ht_half)
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half, h12t,
    Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le, inv_inv, Real.rpow_def_of_pos hu_pos,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -t * (k * u) + Real.log u * (k / 2) = -(k / 2) * (u - 1 - Real.log u) := by
    dsimp [t]
    field_simp
    ring
  rw [hlin]
  have hrate : ε ^ 2 / 2 ≤ u - 1 - Real.log u := balancedLowerFactor_sub_one_sub_log_ge hε0 hε1
  have hmul := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ k / 2)
  linarith

/-- **Balanced chi-squared weak two-sided tail bound**: for `0 ≤ k` and `0 ≤ ε < 1`, the
probability under `chiSquaredMeasure k` that `y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3))` or
`k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y` is at most `2 * exp (-k * ε ^ 2 / 4)`. -/
theorem chiSquaredMeasure_balanced_two_sided_le_exp {k ε : ℝ} (hk : 0 ≤ k) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {y : ℝ | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3)) ∨
          k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} ≤
      2 * Real.exp (-k * ε ^ 2 / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have hset :
      {y : ℝ | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3)) ∨
        k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} =
      {y : ℝ | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3))} ∪
        {y : ℝ | k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} := rfl
  rw [hset]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (chiSquaredMeasure_balanced_le_le_exp hk hε0 hε1)
      (chiSquaredMeasure_balanced_ge_le_exp hk hε0)).trans_eq (by ring))

/-- **Balanced chi-squared strict two-sided tail bound**: for `0 ≤ k` and `0 ≤ ε < 1`, the
probability under `chiSquaredMeasure k` that `y < k * ((1 - ε) * (1 + ε ^ 2 / 3))` or
`k * ((1 + ε) * (1 + ε ^ 2 / 3)) < y` is at most `2 * exp (-k * ε ^ 2 / 4)`. -/
theorem chiSquaredMeasure_balanced_strict_two_sided_le_exp {k ε : ℝ} (hk : 0 ≤ k) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {y : ℝ | y < k * ((1 - ε) * (1 + ε ^ 2 / 3)) ∨
          k * ((1 + ε) * (1 + ε ^ 2 / 3)) < y} ≤
      2 * Real.exp (-k * ε ^ 2 / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have hsub :
      {y : ℝ | y < k * ((1 - ε) * (1 + ε ^ 2 / 3)) ∨
        k * ((1 + ε) * (1 + ε ^ 2 / 3)) < y} ⊆
      {y : ℝ | y ≤ k * ((1 - ε) * (1 + ε ^ 2 / 3)) ∨
        k * ((1 + ε) * (1 + ε ^ 2 / 3)) ≤ y} :=
    fun _ hy ↦ hy.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
  exact (measureReal_mono hsub).trans (chiSquaredMeasure_balanced_two_sided_le_exp hk hε0 hε1)

/-- **Balanced two-sided tail bound for a chi-squared random variable**: if `Y` has law
`chiSquaredMeasure k` with `0 < k`, then for `0 ≤ ε < 1`,
`μ.real {ω | Y ω / (k * (1 + ε ^ 2 / 3)) ∉ Icc (1 - ε) (1 + ε)} ≤ 2 * exp (-k * ε ^ 2 / 4)`. -/
theorem HasLaw.chiSquared_balanced_div_notMem_Icc_le_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {k ε : ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) μ)
    (hk : 0 < k) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    μ.real {ω | Y ω / (k * (1 + ε ^ 2 / 3)) ∉ Icc (1 - ε) (1 + ε)} ≤
      2 * Real.exp (-k * ε ^ 2 / 4) := by
  have hkw : 0 < k * (1 + ε ^ 2 / 3) := mul_pos hk (by positivity)
  have hset :
      {ω | Y ω / (k * (1 + ε ^ 2 / 3)) ∉ Icc (1 - ε) (1 + ε)} =
      Y ⁻¹' (Iio (k * ((1 - ε) * (1 + ε ^ 2 / 3))) ∪
        Ioi (k * ((1 + ε) * (1 + ε ^ 2 / 3)))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_Icc, not_and_or, not_le, mem_preimage, mem_union, mem_Iio,
      mem_Ioi, div_lt_iff₀ hkw, lt_div_iff₀ hkw]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [hset, measureReal_preimage_eq_of_hasLaw' hY (measurableSet_Iio.union measurableSet_Ioi)]
  exact chiSquaredMeasure_balanced_strict_two_sided_le_exp hk.le hε0 hε1

end BalancedChiSquared

/-! ### 2. Balanced Gaussian linear projections -/

section BalancedGaussianProjection

/-- The balanced Gaussian linear projection `ψ_{G, ε} : ℝ^d → ℝ^r` defined by rescaling
`gaussianProjectionLinearMap G` by `(1 + ε ^ 2 / 3) ^ (-1 / 2)`. -/
noncomputable def balancedGaussianProjectionLinearMap {r d : ℕ} (G : Fin r → Fin d → ℝ)
    (ε : ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  (1 / √(1 + ε ^ 2 / 3)) • gaussianProjectionLinearMap G

/-- Definitional unfolding of `balancedGaussianProjectionLinearMap`. -/
lemma balancedGaussianProjectionLinearMap_def {r d : ℕ} (G : Fin r → Fin d → ℝ) (ε : ℝ) :
    balancedGaussianProjectionLinearMap G ε =
      (1 / √(1 + ε ^ 2 / 3)) • gaussianProjectionLinearMap G := by rfl

/-- Coordinate evaluation of `balancedGaussianProjectionLinearMap`. -/
@[simp, grind =]
lemma balancedGaussianProjectionLinearMap_apply {r d : ℕ} (G : Fin r → Fin d → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) :
    balancedGaussianProjectionLinearMap G ε x i =
      (1 / √(1 + ε ^ 2 / 3)) * ((1 / √(r : ℝ)) * ∑ j : Fin d, G i j * x j) := by
  simp [balancedGaussianProjectionLinearMap_def]

/-- Squared Euclidean norm formula for `balancedGaussianProjectionLinearMap`: for all `r, d : ℕ`
and `ε : ℝ`,
`‖ψ_{G, ε} x‖ ^ 2 = (∑ i, (∑ j, G i j * x j) ^ 2) / (r * (1 + ε ^ 2 / 3))`. -/
theorem norm_sq_balancedGaussianProjectionLinearMap {r d : ℕ} (G : Fin r → Fin d → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 =
      (∑ i : Fin r, (∑ j : Fin d, G i j * x j) ^ 2) / ((r : ℝ) * (1 + ε ^ 2 / 3)) := by
  have hw : 0 < 1 + ε ^ 2 / 3 := by positivity
  have hc : 0 ≤ 1 / √(1 + ε ^ 2 / 3) := by positivity
  rw [balancedGaussianProjectionLinearMap_def, LinearMap.smul_apply, norm_smul,
    Real.norm_of_nonneg hc, mul_pow, div_pow, one_pow, Real.sq_sqrt hw.le,
    norm_sq_gaussianProjectionLinearMap, one_div, inv_mul_eq_div, div_div]

/-- **Balanced Gaussian projection weak two-sided tail bound**: for `1 ≤ r`, `0 ≤ ε < 1`, and any
nonzero vector `x : EuclideanSpace ℝ (Fin d)`, the weak two-sided deviation probability of
`‖ψ_{G, ε} x‖ ^ 2` outside `[(1 - ε) * ‖x‖ ^ 2, (1 + ε) * ‖x‖ ^ 2]` under
`jlGaussianMatrixMeasure r d` is at most `2 * exp (-r * ε ^ 2 / 4)`. -/
theorem measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le_of_ne_zero {r d : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    (jlGaussianMatrixMeasure r d).real
        {G | ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2 ∨
          (1 + ε) * ‖x‖ ^ 2 ≤ ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} ≤
      2 * Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hw_pos : 0 < 1 + ε ^ 2 / 3 := by positivity
  have hrw_pos : 0 < (r : ℝ) * (1 + ε ^ 2 / 3) := mul_pos hr_pos hw_pos
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  set u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hx_pos.ne'
  have hx_eq : x = ‖x‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  let Y : (Fin r → Fin d → ℝ) → ℝ := fun G ↦ ∑ i : Fin r, (∑ j : Fin d, G i j * u j) ^ 2
  have hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure r) (jlGaussianMatrixMeasure r d) :=
    hasLaw_sum_sq_gaussianMatrixMeasure hu
  have hnorm_scale : ∀ G : Fin r → Fin d → ℝ,
      ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 =
        ‖x‖ ^ 2 * (Y G / ((r : ℝ) * (1 + ε ^ 2 / 3))) := fun G ↦ by
    conv_lhs => rw [hx_eq]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le, mul_pow,
      norm_sq_balancedGaussianProjectionLinearMap G ε u]
  have hset :
      {G : Fin r → Fin d → ℝ |
        ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2 ∨
          (1 + ε) * ‖x‖ ^ 2 ≤ ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} =
      Y ⁻¹' (Iic ((r : ℝ) * ((1 - ε) * (1 + ε ^ 2 / 3))) ∪
        Ici ((r : ℝ) * ((1 + ε) * (1 + ε ^ 2 / 3)))) := by
    ext G
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici, hnorm_scale G]
    constructor
    · rintro (h | h)
      · left
        have h' : Y G / ((r : ℝ) * (1 + ε ^ 2 / 3)) ≤ 1 - ε := by nlinarith
        have h'' := (div_le_iff₀ hrw_pos).mp h'
        linarith
      · right
        have h' : 1 + ε ≤ Y G / ((r : ℝ) * (1 + ε ^ 2 / 3)) := by nlinarith
        have h'' := (le_div_iff₀ hrw_pos).mp h'
        linarith
    · rintro (h | h)
      · left
        have h' : Y G / ((r : ℝ) * (1 + ε ^ 2 / 3)) ≤ 1 - ε :=
          (div_le_iff₀ hrw_pos).mpr (by linarith)
        nlinarith
      · right
        have h' : 1 + ε ≤ Y G / ((r : ℝ) * (1 + ε ^ 2 / 3)) :=
          (le_div_iff₀ hrw_pos).mpr (by linarith)
        nlinarith
  rw [hset, measureReal_preimage_eq_of_hasLaw' hY (measurableSet_Iic.union measurableSet_Ici)]
  exact chiSquaredMeasure_balanced_two_sided_le_exp hr_pos.le hε0 hε1

/-- **Balanced Gaussian projection strict two-sided tail bound**: for `1 ≤ r`, `0 ≤ ε < 1`, and
every vector `x : EuclideanSpace ℝ (Fin d)` (including `x = 0`), the strict two-sided deviation
probability of `‖ψ_{G, ε} x‖ ^ 2` outside `[(1 - ε) * ‖x‖ ^ 2, (1 + ε) * ‖x‖ ^ 2]` under
`jlGaussianMatrixMeasure r d` is at most `2 * exp (-r * ε ^ 2 / 4)`. -/
theorem measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le {r d : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin d)) :
    (jlGaussianMatrixMeasure r d).real
        {G | ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
          (1 + ε) * ‖x‖ ^ 2 < ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} ≤
      2 * Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  by_cases hx : x = 0
  · subst hx
    have hempty :
        {G : Fin r → Fin d → ℝ |
          ‖balancedGaussianProjectionLinearMap G ε 0‖ ^ 2 <
              (1 - ε) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∨
            (1 + ε) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 <
              ‖balancedGaussianProjectionLinearMap G ε 0‖ ^ 2} = ∅ := by
      ext G
      simp
    rw [hempty, measureReal_empty]
    positivity
  · have hsub :
        {G : Fin r → Fin d → ℝ |
          ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
            (1 + ε) * ‖x‖ ^ 2 < ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} ⊆
        {G : Fin r → Fin d → ℝ |
          ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2 ∨
            (1 + ε) * ‖x‖ ^ 2 ≤ ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} :=
      fun _ hG ↦ hG.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
    exact (measureReal_mono hsub).trans
      (measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le_of_ne_zero
        hr hε0 hε1 hx)

/-- **Balanced Gaussian projection interval-complement tail bound**: for `1 ≤ r`, `0 ≤ ε < 1`, and
every vector `x : EuclideanSpace ℝ (Fin d)`,
`(jlGaussianMatrixMeasure r d).real {G | ‖ψ_{G, ε} x‖ ^ 2 ∉ Icc ((1 - ε) * ‖x‖ ^ 2)
  ((1 + ε) * ‖x‖ ^ 2)} ≤ 2 * exp (-r * ε ^ 2 / 4)`. -/
theorem measureReal_norm_sq_balancedGaussianProjectionLinearMap_notMem_Icc_le {r d : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin d)) :
    (jlGaussianMatrixMeasure r d).real
        {G | ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 ∉
          Icc ((1 - ε) * ‖x‖ ^ 2) ((1 + ε) * ‖x‖ ^ 2)} ≤
      2 * Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  have hset :
      {G : Fin r → Fin d → ℝ | ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 ∉
        Icc ((1 - ε) * ‖x‖ ^ 2) ((1 + ε) * ‖x‖ ^ 2)} =
      {G : Fin r → Fin d → ℝ |
        ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
          (1 + ε) * ‖x‖ ^ 2 < ‖balancedGaussianProjectionLinearMap G ε x‖ ^ 2} := by
    ext G
    simp only [Set.mem_ofPred_eq, mem_Icc, not_and_or, not_le]
  rw [hset]
  exact measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le hr hε0 hε1 x

end BalancedGaussianProjection

/-! ### 3. Multiplicative inner-product Johnson–Lindenstrauss theorem (Udell–Townsend) -/

section UdellTownsend

/-- **Deterministic three-term polarization bound (Udell–Townsend)**: if a map `Q : E → F` between
real inner product spaces preserves the squared norms of `x`, `y`, and `x - y` within a
multiplicative factor `1 ± ε`, then
`|⟪x, y⟫_ℝ - ⟪Q x, Q y⟫_ℝ| ≤ ε * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ⟪x, y⟫_ℝ)`. -/
theorem inner_sub_map_le_of_norm_sq_and_dist {E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q : E → F} {ε : ℝ} {x y : E}
    (hx : (1 - ε) * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2 ∧ ‖Q x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2)
    (hy : (1 - ε) * ‖y‖ ^ 2 ≤ ‖Q y‖ ^ 2 ∧ ‖Q y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2)
    (hxy : (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖Q x - Q y‖ ^ 2 ∧
      ‖Q x - Q y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2) :
    |⟪x, y⟫_ℝ - ⟪Q x, Q y⟫_ℝ| ≤ ε * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ⟪x, y⟫_ℝ) := by
  have hpol₁ : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hpol₂ : ‖Q x - Q y‖ ^ 2 = ‖Q x‖ ^ 2 - 2 * ⟪Q x, Q y⟫_ℝ + ‖Q y‖ ^ 2 :=
    norm_sub_sq_real (Q x) (Q y)
  have h1 : 2 * (⟪Q x, Q y⟫_ℝ - ⟪x, y⟫_ℝ) =
      (‖Q x‖ ^ 2 - ‖x‖ ^ 2) + (‖Q y‖ ^ 2 - ‖y‖ ^ 2) + (‖x - y‖ ^ 2 - ‖Q x - Q y‖ ^ 2) := by
    linarith
  have h2 : ε * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 + ε * ‖x - y‖ ^ 2 =
      2 * (ε * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ⟪x, y⟫_ℝ)) := by
    rw [hpol₁]; ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hx.2, hy.2, hxy.1, h1, h2,
      show (1 + ε) * ‖x‖ ^ 2 = ‖x‖ ^ 2 + ε * ‖x‖ ^ 2 by ring,
      show (1 + ε) * ‖y‖ ^ 2 = ‖y‖ ^ 2 + ε * ‖y‖ ^ 2 by ring,
      show (1 - ε) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 - ε * ‖x - y‖ ^ 2 by ring]
  · linarith [hx.1, hy.1, hxy.2, h1, h2,
      show (1 - ε) * ‖x‖ ^ 2 = ‖x‖ ^ 2 - ε * ‖x‖ ^ 2 by ring,
      show (1 - ε) * ‖y‖ ^ 2 = ‖y‖ ^ 2 - ε * ‖y‖ ^ 2 by ring,
      show (1 + ε) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 + ε * ‖x - y‖ ^ 2 by ring]

/-- Family version of `inner_sub_map_le_of_norm_sq_and_dist`: if `Q : E → F` preserves the squared
norms of all `x i` and all pairwise differences `x i - x j` within `1 ± ε`, then `Q` approximates
every inner product `⟪x i, x j⟫_ℝ` within `ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ)`. -/
theorem inner_sub_map_le_of_forall_norm_sq_and_dist {ι E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q : E → F} {ε : ℝ} {x : ι → E}
    (hnorm : ∀ i, (1 - ε) * ‖x i‖ ^ 2 ≤ ‖Q (x i)‖ ^ 2 ∧ ‖Q (x i)‖ ^ 2 ≤ (1 + ε) * ‖x i‖ ^ 2)
    (hdist : ∀ i j,
      (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖Q (x i) - Q (x j)‖ ^ 2 ∧
        ‖Q (x i) - Q (x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2)
    (i j : ι) :
    |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤ ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) :=
  inner_sub_map_le_of_norm_sq_and_dist (hnorm i) (hnorm j) (hdist i j)

private lemma card_filter_lt_fin' (M : ℕ) :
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

/-- **Probabilistic union bound for balanced Gaussian projections**: for `1 ≤ r`, `0 ≤ ε < 1`, and
any `M` points `z : Fin M → EuclideanSpace ℝ (Fin d)`, the probability under
`jlGaussianMatrixMeasure r d` that `balancedGaussianProjectionLinearMap G ε` fails to preserve
every pairwise squared distance within `1 ± ε` is at most
`M * (M - 1) * exp (-r * ε ^ 2 / 4)`. -/
theorem measureReal_bad_balancedGaussianProjectionLinearMap_le {M d r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (z : Fin M → EuclideanSpace ℝ (Fin d)) :
    (jlGaussianMatrixMeasure r d).real
        {G | ∃ a b : Fin M,
          ‖balancedGaussianProjectionLinearMap G ε (z a) -
              balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2 <
            (1 - ε) * ‖z a - z b‖ ^ 2 ∨
          (1 + ε) * ‖z a - z b‖ ^ 2 <
            ‖balancedGaussianProjectionLinearMap G ε (z a) -
              balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2} ≤
      (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
  let S : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 < p.2
  let bad : Fin M × Fin M → Set (Fin r → Fin d → ℝ) := fun p ↦
    {G | ‖balancedGaussianProjectionLinearMap G ε (z p.1 - z p.2)‖ ^ 2 <
          (1 - ε) * ‖z p.1 - z p.2‖ ^ 2 ∨
        (1 + ε) * ‖z p.1 - z p.2‖ ^ 2 <
          ‖balancedGaussianProjectionLinearMap G ε (z p.1 - z p.2)‖ ^ 2}
  have hsub :
      {G : Fin r → Fin d → ℝ | ∃ a b : Fin M,
        ‖balancedGaussianProjectionLinearMap G ε (z a) -
            balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2 <
          (1 - ε) * ‖z a - z b‖ ^ 2 ∨
        (1 + ε) * ‖z a - z b‖ ^ 2 <
          ‖balancedGaussianProjectionLinearMap G ε (z a) -
            balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2} ⊆
      ⋃ p ∈ S, bad p := by
    rintro G ⟨a, b, hG⟩
    rw [mem_iUnion₂]
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨(a, b), by simp [S, hab], ?_⟩
      simpa only [bad, Set.mem_ofPred_eq, map_sub] using hG
    · simp at hG
    · refine ⟨(b, a), by simp [S, hba], ?_⟩
      simpa only [bad, Set.mem_ofPred_eq, map_sub, norm_sub_rev (z b) (z a),
        norm_sub_rev (balancedGaussianProjectionLinearMap G ε (z b))
          (balancedGaussianProjectionLinearMap G ε (z a))] using hG
  have hcard : (S.card : ℝ) * 2 = (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat : (2 * S.card + M : ℝ) = (M * M : ℝ) := by
      exact_mod_cast card_filter_lt_fin' M
    linarith
  calc (jlGaussianMatrixMeasure r d).real _
      ≤ (jlGaussianMatrixMeasure r d).real (⋃ p ∈ S, bad p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ S, (jlGaussianMatrixMeasure r d).real (bad p) := measureReal_biUnion_finset_le S bad
    _ ≤ ∑ _p ∈ S, (2 * Real.exp (-(r : ℝ) * ε ^ 2 / 4)) :=
        Finset.sum_le_sum fun p _ ↦
          measureReal_norm_sq_balancedGaussianProjectionLinearMap_two_sided_le hr hε0 hε1
            (z p.1 - z p.2)
    _ = (S.card : ℝ) * (2 * Real.exp (-(r : ℝ) * ε ^ 2 / 4)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(r : ℝ) * ε ^ 2 / 4) := by
        rw [← mul_assoc, hcard]

/-- **Multiplicative Inner-Product Johnson–Lindenstrauss Theorem (Udell–Townsend)**: for any
`0 < ε < 1`, any `m, d, r : ℕ` with `8 * log (m + 1) / ε ^ 2 ≤ r`, and any `m` vectors
`x : Fin m → EuclideanSpace ℝ (Fin d)`, there exists a linear map
`Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)` satisfying
`|⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤ ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ)` for all
`i, j : Fin m`. -/
theorem exists_linearMap_inner_sub_le_udellTownsend_of_le {m d r : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((m : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r),
      ∀ i j : Fin m,
        |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤
          ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm_ne
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
  have hm1_gt_one : (1 : ℝ) < (m : ℝ) + 1 := by
    have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1_gt_one
  have hr_pos_real : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) hε_sq_pos) hr
  have hr_ge_one : 1 ≤ r := Nat.succ_le_of_lt (Nat.cast_pos.mp hr_pos_real)
  have hexp_le : Real.exp (-(r : ℝ) * ε ^ 2 / 4) ≤ (((m : ℝ) + 1) ^ 2)⁻¹ := by
    have hrε : 8 * Real.log ((m : ℝ) + 1) ≤ (r : ℝ) * ε ^ 2 := (div_le_iff₀ hε_sq_pos).mp hr
    have h1 : -(r : ℝ) * ε ^ 2 / 4 ≤ -(2 * Real.log ((m : ℝ) + 1)) := by linarith
    refine (Real.exp_le_exp.mpr h1).trans_eq ?_
    rw [Real.exp_neg,
      show (2 : ℝ) * Real.log ((m : ℝ) + 1) = ((2 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hm1_pos]
  let z : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases 0 x
  let badAll : Set (Fin r → Fin d → ℝ) :=
    {G | ∃ a b : Fin (m + 1),
      ‖balancedGaussianProjectionLinearMap G ε (z a) -
          balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2 <
        (1 - ε) * ‖z a - z b‖ ^ 2 ∨
      (1 + ε) * ‖z a - z b‖ ^ 2 <
        ‖balancedGaussianProjectionLinearMap G ε (z a) -
          balancedGaussianProjectionLinearMap G ε (z b)‖ ^ 2}
  have hlt_one : (jlGaussianMatrixMeasure r d).real badAll < 1 := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hprod_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      nlinarith
    calc (jlGaussianMatrixMeasure r d).real badAll
        ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r : ℝ) * ε ^ 2 / 4) :=
          measureReal_bad_balancedGaussianProjectionLinearMap_le hr_ge_one hε0.le hε1 z
      _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * (((m : ℝ) + 1) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hprod_nonneg
      _ = (m : ℝ) / ((m : ℝ) + 1) := by
          push_cast
          field_simp [hm1_pos.ne']
          ring
      _ < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have hne_univ : badAll ≠ Set.univ := by
    intro hEq
    rw [hEq, probReal_univ] at hlt_one
    exact lt_irrefl 1 hlt_one
  obtain ⟨G, hG⟩ : ∃ G : Fin r → Fin d → ℝ, G ∉ badAll := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_of_forall h)
  simp only [badAll, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hG
  let Q := balancedGaussianProjectionLinearMap G ε
  have hnorm : ∀ i : Fin m,
      (1 - ε) * ‖x i‖ ^ 2 ≤ ‖Q (x i)‖ ^ 2 ∧ ‖Q (x i)‖ ^ 2 ≤ (1 + ε) * ‖x i‖ ^ 2 := fun i ↦ by
    simpa [Q, z] using hG i.succ 0
  have hdist : ∀ i j : Fin m,
      (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖Q (x i) - Q (x j)‖ ^ 2 ∧
        ‖Q (x i) - Q (x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2 := fun i j ↦ by
    simpa [Q, z] using hG i.succ j.succ
  exact ⟨Q, inner_sub_map_le_of_forall_norm_sq_and_dist hnorm hdist⟩

/-- Ceiling-dimension specialization of `exists_linearMap_inner_sub_le_udellTownsend_of_le` with
`r = ⌈8 * log (m + 1) / ε ^ 2⌉₊`. -/
theorem exists_linearMap_inner_sub_le_udellTownsend_ceil {m d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin ⌈8 * Real.log ((m : ℝ) + 1) / ε ^ 2⌉₊),
      ∀ i j : Fin m,
        |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤
          ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) :=
  exists_linearMap_inner_sub_le_udellTownsend_of_le hε0 hε1 (Nat.le_ceil _) x

/-- Finite-index version of `exists_linearMap_inner_sub_le_udellTownsend_of_le` for any family
`x : ι → EuclideanSpace ℝ (Fin d)` indexed by `[Fintype ι]`. -/
theorem exists_linearMap_inner_sub_le_udellTownsend_fintype_of_le {ι : Type*} [Fintype ι]
    {d r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r),
      ∀ i j : ι,
        |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤
          ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨Q, hQ⟩ :=
    exists_linearMap_inner_sub_le_udellTownsend_of_le hε0 hε1 hr (x ∘ e.symm)
  refine ⟨Q, fun i j ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hQ (e i) (e j)

/-- Ceiling-dimension finite-index version of `exists_linearMap_inner_sub_le_udellTownsend_ceil`
for any family `x : ι → EuclideanSpace ℝ (Fin d)` indexed by `[Fintype ι]`. -/
theorem exists_linearMap_inner_sub_le_udellTownsend_fintype_ceil {ι : Type*} [Fintype ι]
    {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin ⌈8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2⌉₊),
      ∀ i j : ι,
        |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤
          ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) :=
  exists_linearMap_inner_sub_le_udellTownsend_fintype_of_le hε0 hε1 (Nat.le_ceil _) x

private lemma inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

private lemma norm_sq_toLp_eq_dotProduct {n : ℕ} (u : Fin n → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]

private lemma linearMap_toLp_eq_mulVec {d r : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (u : Fin d → ℝ) :
    L (WithLp.toLp 2 u) =
      WithLp.toLp 2
        ((Matrix.of fun (a : Fin r) (b : Fin d) ↦ L (EuclideanSpace.single b 1) a) *ᵥ u) := by
  have hu : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) =
      ∑ b : Fin d, u b • EuclideanSpace.single b (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  ext a
  rw [hu, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, LinearMap.map_smul, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_eq_dotProduct_transpose_mulVec {d r : ℕ}
    (Q : Matrix (Fin r) (Fin d) ℝ) (u v : Fin d → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec u Qᵀ (Q *ᵥ v), Matrix.vecMul_transpose]

/-- **Matrix dot-product Udell–Townsend theorem**: for `0 < ε < 1`, `8 * log (m + 1) / ε ^ 2 ≤ r`,
and any `x : Fin m → Fin d → ℝ`, there exists `Q : Matrix (Fin r) (Fin d) ℝ` such that
`|(x i ⬝ᵥ x j) - ((Q *ᵥ x i) ⬝ᵥ (Q *ᵥ x j))| ≤ ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j))`
for all `i, j : Fin m`. -/
theorem exists_matrix_dotProduct_sub_le_udellTownsend_of_le {m d r : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((m : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : Fin m → Fin d → ℝ) :
    ∃ Q : Matrix (Fin r) (Fin d) ℝ,
      ∀ i j : Fin m,
        |(x i ⬝ᵥ x j) - ((Q *ᵥ x i) ⬝ᵥ (Q *ᵥ x j))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) := by
  obtain ⟨L, hL⟩ := exists_linearMap_inner_sub_le_udellTownsend_of_le hε0 hε1 hr
    (fun i ↦ (WithLp.toLp 2 (x i) : EuclideanSpace ℝ (Fin d)))
  refine ⟨Matrix.of fun a b ↦ L (EuclideanSpace.single b 1) a, fun i j ↦ ?_⟩
  have h := hL i j
  rwa [linearMap_toLp_eq_mulVec L (x i), linearMap_toLp_eq_mulVec L (x j),
    inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct,
    norm_sq_toLp_eq_dotProduct] at h

/-- Ceiling-dimension specialization of `exists_matrix_dotProduct_sub_le_udellTownsend_of_le` with
`r = ⌈8 * log (m + 1) / ε ^ 2⌉₊`. -/
theorem exists_matrix_dotProduct_sub_le_udellTownsend_ceil {m d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Fin m → Fin d → ℝ) :
    ∃ Q : Matrix (Fin ⌈8 * Real.log ((m : ℝ) + 1) / ε ^ 2⌉₊) (Fin d) ℝ,
      ∀ i j : Fin m,
        |(x i ⬝ᵥ x j) - ((Q *ᵥ x i) ⬝ᵥ (Q *ᵥ x j))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) :=
  exists_matrix_dotProduct_sub_le_udellTownsend_of_le hε0 hε1 (Nat.le_ceil _) x

/-- Finite-index version of `exists_matrix_dotProduct_sub_le_udellTownsend_of_le` for `[Fintype ι]`
and `x : ι → Fin d → ℝ`. -/
theorem exists_matrix_dotProduct_sub_le_udellTownsend_fintype_of_le {ι : Type*} [Fintype ι]
    {d r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : ι → Fin d → ℝ) :
    ∃ Q : Matrix (Fin r) (Fin d) ℝ,
      ∀ i j : ι,
        |(x i ⬝ᵥ x j) - ((Q *ᵥ x i) ⬝ᵥ (Q *ᵥ x j))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨Q, hQ⟩ := exists_matrix_dotProduct_sub_le_udellTownsend_of_le hε0 hε1 hr (x ∘ e.symm)
  refine ⟨Q, fun i j ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hQ (e i) (e j)

/-- Ceiling-dimension finite-index version of
`exists_matrix_dotProduct_sub_le_udellTownsend_fintype_of_le`. -/
theorem exists_matrix_dotProduct_sub_le_udellTownsend_fintype_ceil {ι : Type*} [Fintype ι]
    {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : ι → Fin d → ℝ) :
    ∃ Q : Matrix (Fin ⌈8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2⌉₊) (Fin d) ℝ,
      ∀ i j : ι,
        |(x i ⬝ᵥ x j) - ((Q *ᵥ x i) ⬝ᵥ (Q *ᵥ x j))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) :=
  exists_matrix_dotProduct_sub_le_udellTownsend_fintype_of_le hε0 hε1 (Nat.le_ceil _) x

/-- Gram-form (`x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j))`) matrix Udell–Townsend theorem for
`8 * log (m + 1) / ε ^ 2 ≤ r`. -/
theorem exists_matrix_transpose_dotProduct_sub_le_udellTownsend_of_le {m d r : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((m : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : Fin m → Fin d → ℝ) :
    ∃ Q : Matrix (Fin r) (Fin d) ℝ,
      ∀ i j : Fin m,
        |(x i ⬝ᵥ x j) - (x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j)))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) := by
  obtain ⟨Q, hQ⟩ := exists_matrix_dotProduct_sub_le_udellTownsend_of_le hε0 hε1 hr x
  refine ⟨Q, fun i j ↦ ?_⟩
  rw [← dotProduct_mulVec_eq_dotProduct_transpose_mulVec]
  exact hQ i j

/-- Ceiling-dimension Gram-form (`x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j))`) matrix Udell–Townsend theorem with
`r = ⌈8 * log (m + 1) / ε ^ 2⌉₊`. -/
theorem exists_matrix_transpose_dotProduct_sub_le_udellTownsend_ceil {m d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Fin m → Fin d → ℝ) :
    ∃ Q : Matrix (Fin ⌈8 * Real.log ((m : ℝ) + 1) / ε ^ 2⌉₊) (Fin d) ℝ,
      ∀ i j : Fin m,
        |(x i ⬝ᵥ x j) - (x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j)))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) :=
  exists_matrix_transpose_dotProduct_sub_le_udellTownsend_of_le hε0 hε1 (Nat.le_ceil _) x

/-- Finite-index Gram-form (`x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j))`) matrix Udell–Townsend theorem for
`[Fintype ι]`. -/
theorem exists_matrix_transpose_dotProduct_sub_le_udellTownsend_fintype_of_le {ι : Type*}
    [Fintype ι] {d r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ))
    (x : ι → Fin d → ℝ) :
    ∃ Q : Matrix (Fin r) (Fin d) ℝ,
      ∀ i j : ι,
        |(x i ⬝ᵥ x j) - (x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j)))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) := by
  obtain ⟨Q, hQ⟩ := exists_matrix_dotProduct_sub_le_udellTownsend_fintype_of_le hε0 hε1 hr x
  refine ⟨Q, fun i j ↦ ?_⟩
  rw [← dotProduct_mulVec_eq_dotProduct_transpose_mulVec]
  exact hQ i j

/-- Ceiling-dimension finite-index Gram-form (`x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j))`) matrix Udell–Townsend
theorem. -/
theorem exists_matrix_transpose_dotProduct_sub_le_udellTownsend_fintype_ceil {ι : Type*}
    [Fintype ι] {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : ι → Fin d → ℝ) :
    ∃ Q : Matrix (Fin ⌈8 * Real.log ((Fintype.card ι : ℝ) + 1) / ε ^ 2⌉₊) (Fin d) ℝ,
      ∀ i j : ι,
        |(x i ⬝ᵥ x j) - (x i ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x j)))| ≤
          ε * ((x i ⬝ᵥ x i) + (x j ⬝ᵥ x j) - (x i ⬝ᵥ x j)) :=
  exists_matrix_transpose_dotProduct_sub_le_udellTownsend_fintype_of_le hε0 hε1 (Nat.le_ceil _) x

end UdellTownsend

/-! ### 4. Dimension-reducing witness and sharpness of positive distortion -/

section Witnesses

/-- Concrete dimension-reducing `[Nontrivial]` witness for
`exists_linearMap_inner_sub_le_udellTownsend_of_le`: projecting two non-orthogonal vectors from
`EuclideanSpace ℝ (Fin 100)` into `EuclideanSpace ℝ (Fin 64)` (`1 ≤ 64 < 100`) at distortion
`ε = 1 / 2`. -/
theorem exists_nontrivial_udellTownsend_witness :
    ∃ (d r : ℕ), 1 ≤ r ∧ r < d ∧
      Nontrivial (EuclideanSpace ℝ (Fin d)) ∧ Nontrivial (EuclideanSpace ℝ (Fin r)) ∧
      ∃ (m : ℕ) (ε : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d)),
        1 ≤ m ∧ 0 < ε ∧ ε < 1 ∧ (∃ i j, ⟪x i, x j⟫_ℝ ≠ 0) ∧
        8 * Real.log ((m : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ) ∧
        ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r),
          ∀ i j : Fin m,
            |⟪x i, x j⟫_ℝ - ⟪Q (x i), Q (x j)⟫_ℝ| ≤
              ε * (‖x i‖ ^ 2 + ‖x j‖ ^ 2 - ⟪x i, x j⟫_ℝ) := by
  have hr : 8 * Real.log (((2 : ℕ) : ℝ) + 1) / ((1 : ℝ) / 2) ^ 2 ≤ ((64 : ℕ) : ℝ) := by
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
    linarith
  let x : Fin 2 → EuclideanSpace ℝ (Fin 100) := fun i ↦
    if i = 0 then EuclideanSpace.single 0 1
    else EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hinner : ⟪x 0, x 1⟫_ℝ ≠ 0 := by
    simp [x, inner_add_right, PiLp.inner_apply]
  exact ⟨100, 64, by omega, by omega, inferInstance, inferInstance, 2, 1 / 2, x, by omega,
    by norm_num, by norm_num, ⟨0, 1, hinner⟩, hr,
    exists_linearMap_inner_sub_le_udellTownsend_of_le (m := 2) (d := 100) (r := 64)
      (by norm_num) (by norm_num) hr x⟩

/-- **Sharpness of `0 < ε` when `r < d`**: on the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)`, no linear map from `EuclideanSpace ℝ (Fin d)` to
`EuclideanSpace ℝ (Fin r)` with `r < d` can achieve zero inner-product distortion
`|⟪e i, e j⟫_ℝ - ⟪Q (e i), Q (e j)⟫_ℝ| ≤ 0` for all `i, j : Fin d`. -/
theorem not_exists_linearMap_inner_sub_zero_of_lt {r d : ℕ} (hrd : r < d) :
    ¬ ∃ Q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r),
      ∀ i j : Fin d,
        |⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
          ⟪Q (EuclideanSpace.single i (1 : ℝ)), Q (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| ≤ 0 := by
  rintro ⟨Q, hQ⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hortho : Orthonormal ℝ (fun i : Fin d ↦ Q (e i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij_eq : ⟪Q (e i), Q (e j)⟫_ℝ = ⟪e i, e j⟫_ℝ := by
      have h0 : |⟪e i, e j⟫_ℝ - ⟪Q (e i), Q (e j)⟫_ℝ| ≤ 0 := hQ i j
      linarith [abs_nonneg (⟪e i, e j⟫_ℝ - ⟪Q (e i), Q (e j)⟫_ℝ), abs_le.mp h0]
    rw [hij_eq]
    simp [e, PiLp.inner_apply, eq_comm]
  have hcard_le := hortho.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard_le
  omega

end Witnesses

end ProbabilityTheory
