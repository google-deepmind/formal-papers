module

public import PaperLib.InformationTheory.Entropy.CircleQuarterBall

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Quantitative Entropy Jump for Symmetric Decreasing Densities on the Circle

This module establishes quantitative lower bounds on the normalized Haar differential entropy gain
under convolution for symmetric decreasing probability densities on `AddCircle T` (`T > 0`) with
positive Kullback--Leibler divergence relative to normalized Haar measure `μ_T`, under standard
Lean axioms.

For any KL threshold `c > 0` and any symmetric decreasing probability densities `f, g` on
`AddCircle T` with `c ≤ D_KL(P_i ‖ μ_T) < ∞`, the normalized Haar differential entropy gain
`h(P₁ ∗ P₂) - (h(P₁) + h(P₂)) / 2` is at least `min (3 / 4000) (c / 20000)`. The proof splits by
the outer mass `ε` outside `circleQuarterBall T = Metric.closedBall (0 : AddCircle T) (T / 4)`:
- **Concentrated regime (`ε₁, ε₂ ≤ 1 / 200`)**: combine
  `PaperLib.InformationTheory.circle_quarterBall_epi` with joint convexity of `klDiv`.
- **Diffuse regime (`ε₁ > 1 / 200` or `ε₂ > 1 / 200`)**: extract a quarter-ball uniform component
  and apply `PaperLib.InformationTheory.klDiv_sub_conv_quarterUniform_ge`.

## Main definitions

- `PaperLib.InformationTheory.IsSymmDecreasingCircle`: predicate for real-valued functions on
  `AddCircle T` satisfying `‖x‖ ≤ ‖y‖ → f y ≤ f x`.

## Main results

- `PaperLib.InformationTheory.circle_symmDecreasing_concentrated_kl_jump`: concentrated-regime
  entropy gain lower bound `1 / 4` when both densities place at most `1 / 200` mass outside
  `circleQuarterBall T`.
- `PaperLib.InformationTheory.circle_antitone_norm_kl_jump_ennreal`: quantitative convolution
  entropy jump for extended-nonnegative radially decreasing densities `f, g : AddCircle T → ℝ≥0∞`
  for arbitrary `T > 0` and `c > 0`.
- `PaperLib.InformationTheory.circle_symmDecreasing_kl_jump`: parameterized quantitative entropy
  jump `min (3 / 4000) (c / 20000)` for `IsSymmDecreasingCircle` densities on `AddCircle T` with
  arbitrary `T > 0` and `c > 0`.
- `PaperLib.InformationTheory.circle_symmDecreasing_large_kl_jump`: specialization to `T = 1`
  and `c = 1 / 4` with lower bound `1 / 1048704`.

## References

- C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27
  (1948), 379--423 and 623--656, doi:10.1002/j.1538-7305.1948.tb01338.x.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control 2 (1959), 101--112, doi:10.1016/s0019-9958(59)90348-1.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
- T. Tao, *Sumset and Inverse Sumset Theory for Shannon Entropy*, Combinatorics, Probability
  and Computing 19 (2010), 603--639, doi:10.1017/s0963548309990642.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.InformationTheory

/-- A real-valued function on `AddCircle T` is symmetric decreasing if
`‖x‖ ≤ ‖y‖ → f y ≤ f x` for all `x, y : AddCircle T`. -/
@[expose]
def IsSymmDecreasingCircle {T : ℝ} (f : AddCircle T → ℝ) : Prop :=
  ∀ x y : AddCircle T, ‖x‖ ≤ ‖y‖ → f y ≤ f x

/-! ### Section 1: Circle Haar helpers and symmetric-decreasing bounds -/

private noncomputable abbrev μT (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T) :=
  Measure.addHaarProbMeasure (AddCircle T)

private lemma addHaarProbMeasure_addCircle_eq_haarAddCircle (T : ℝ) [Fact (0 < T)] :
    μT T = AddCircle.haarAddCircle :=
  (Measure.eq_addHaarProbMeasure_of_isAddLeftInvariant AddCircle.haarAddCircle).symm

private lemma volume_circleQuarterBall_compl {T : ℝ} [Fact (0 < T)] :
    μT T (circleQuarterBall T)ᶜ = ENNReal.ofReal (1 / 2) := by
  have hB : MeasurableSet (circleQuarterBall T) := Metric.isClosed_closedBall.measurableSet
  have hsum : μT T (circleQuarterBall T) + μT T (circleQuarterBall T)ᶜ = 1 := by
    rw [measure_add_measure_compl hB, measure_univ]
  rw [show μT T (circleQuarterBall T) = ENNReal.ofReal (1 / 2) from
    addHaarProbMeasure_circleQuarterBall T] at hsum
  exact (ENNReal.add_right_inj (by finiteness)).mp <| hsum.trans <|
    (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num :
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1).symm

private lemma addHaarProbMeasure_singleton_zero (T : ℝ) [hT : Fact (0 < T)] :
    μT T ({0} : Set (AddCircle T)) = 0 := by
  have hvol : (volume : Measure (AddCircle T)) ({0} : Set (AddCircle T)) = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ← addHaarProbMeasure_addCircle_eq_haarAddCircle, mul_eq_zero] at hvol
  exact hvol.resolve_left (ENNReal.ofReal_pos.mpr hT.out).ne'

private lemma volume_circleQuarterBall_sdiff_zero {T : ℝ} [Fact (0 < T)] :
    μT T (circleQuarterBall T \ {0}) = ENNReal.ofReal (1 / 2) := by
  rw [measure_sdiff_null (addHaarProbMeasure_singleton_zero T)]
  exact addHaarProbMeasure_circleQuarterBall T

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_int : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hf_int; norm_num at hf_int

private lemma klDiv_convex_left {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ ν : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν]
    {a b : ℝ≥0} (hab : a + b = 1) :
    klDiv (a • μ₁ + b • μ₂) ν ≤ a * klDiv μ₁ ν + b * klDiv μ₂ ν := by
  simpa only [← add_smul, hab, one_smul] using
    klDiv_smul_add_smul_le_add (μ₁ := μ₁) (μ₂ := μ₂) (ν₁ := ν) (ν₂ := ν) hab

private lemma conv_nnreal_smul_left {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] (s : ℝ≥0) : (s • μ) ∗ ν = s • (μ ∗ ν) := by
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, Measure.conv_smul_left]

private lemma conv_nnreal_smul_right {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] (s : ℝ≥0) : μ ∗ (s • ν) = s • (μ ∗ ν) := by
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, Measure.conv_smul_right]

private lemma toReal_le_of_le_nnreal_mix {x y z : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ≠ ⊤) (hz : z ≠ ⊤) (hle : x ≤ a.toNNReal * y + b.toNNReal * z) :
    x.toReal ≤ a * y.toReal + b * z.toReal := by
  have h := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at h

private lemma le_two_of_mem_circleQuarterBall_compl {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(μT T) = 1)
    (hf_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    {x : AddCircle T} (hx : x ∈ (circleQuarterBall T)ᶜ) : f x ≤ 2 := by
  have hf_i := integrable_of_integral_eq_one hf_int
  have hx_n : T / 4 < ‖x‖ := not_le.mp <| by simpa [mem_circleQuarterBall] using hx
  have hle : ∫ _ in circleQuarterBall T \ {0}, f x ∂(μT T) ≤
      ∫ y in circleQuarterBall T \ {0}, f y ∂(μT T) :=
    setIntegral_mono_on (integrableOn_const (by finiteness)) hf_i.integrableOn
      (Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton 0)) fun y hy ↦
        hf_symm y x (by simpa using hy.2) <| (mem_circleQuarterBall.mp hy.1).trans hx_n.le
  have hset := setIntegral_le_integral (s := circleQuarterBall T \ {0}) hf_i (ae_of_all _ hf_nn)
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_circleQuarterBall_sdiff_zero,
    ENNReal.toReal_ofReal (by norm_num)] at hle; rw [hf_int] at hset; linarith

private lemma two_mul_le_of_mem_circleQuarterBall_sdiff_zero {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T → ℝ} (hg_int : Integrable g (μT T))
    (hg_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    {δ : ℝ} (hδ : δ ≤ ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T)) {y : AddCircle T}
    (hy : y ∈ circleQuarterBall T \ {0}) : 2 * δ ≤ g y := by
  by_contra hlt; push Not at hlt
  have hy_n : ‖y‖ ≤ T / 4 := mem_circleQuarterBall.mp hy.1
  have hle : ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T) ≤
      ∫ _ in (circleQuarterBall T)ᶜ, g y ∂(μT T) :=
    setIntegral_mono_on hg_int.integrableOn (integrableOn_const (by finiteness))
      Metric.isClosed_closedBall.measurableSet.compl fun x hx ↦
        hg_symm y x (by simpa using hy.2) <| hy_n.trans
          (not_le.mp (by simpa [mem_circleQuarterBall] using hx : ¬‖x‖ ≤ T / 4)).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_circleQuarterBall_compl,
    ENNReal.toReal_ofReal (by norm_num)] at hle; linarith

/-! ### Section 2: Concentrated regime (`ε₁ ≤ 1 / 200` and `ε₂ ≤ 1 / 200`) -/

private lemma neg_mul_log_le_seven_div_200 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 200) :
    -r * Real.log r ≤ 7 / 200 := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp; norm_num
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (200 * r)⁻¹)
  rw [Real.log_inv, Real.log_mul (by norm_num) hr_pos.ne'] at hlog
  have hmul : -r * Real.log r ≤ r * Real.log 200 + 1 / 200 - r := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : -Real.log r ≤ Real.log 200 + ((200 * r)⁻¹ - 1)) hr0
    have h2 : r * (200 * r)⁻¹ = 1 / 200 := by field_simp [hr_pos.ne']
    linarith [h1, show r * (Real.log 200 + ((200 * r)⁻¹ - 1)) = r * Real.log 200 + 1 / 200 - r by
      linear_combination h2]
  have hlog200 : Real.log 200 ≤ 6 := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 200) (by norm_num : (200 : ℝ) ≤ 2 ^ 8)
    rw [Real.log_pow] at hle; norm_num at hle
    linarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 0.7)]
  nlinarith

private lemma neg_one_sub_mul_log_le {r : ℝ} (hr1 : r < 1) :
    -(1 - r) * Real.log (1 - r) ≤ r := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le, mul_inv_cancel₀ hpos.ne']

private lemma quarterBall_mixture_decomp {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(μT T) = 1)
    (hf_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hf_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤)
    (hε_le : ∫ x in (circleQuarterBall T)ᶜ, f x ∂(μT T) ≤ 1 / 200) :
    let ε := ∫ x in (circleQuarterBall T)ᶜ, f x ∂(μT T)
    let P := (μT T).withDensity fun x ↦ ENNReal.ofReal (f x)
    ∃ (f_in : AddCircle T → ℝ) (P_out : Measure (AddCircle T)),
      (∀ x, 0 ≤ f_in x) ∧ (∫ x, f_in x ∂(μT T) = 1) ∧
      (∀ x, x ∉ circleQuarterBall T → f_in x = 0) ∧ IsProbabilityMeasure P_out ∧
      let P_in := (μT T).withDensity fun x ↦ ENNReal.ofReal (f_in x)
      P = (1 - ε).toNNReal • P_in + ε.toNNReal • P_out ∧
      klDiv P_in (μT T) ≠ ⊤ ∧ klDiv P_out (μT T) ≠ ⊤ ∧
      (klDiv P (μT T)).toReal = (1 - ε) * (klDiv P_in (μT T)).toReal +
        ε * (klDiv P_out (μT T)).toReal + (1 - ε) * Real.log (1 - ε) + ε * Real.log ε ∧
      ε * (klDiv P_out (μT T)).toReal ≤ ε * Real.log 2 - ε * Real.log ε := by
  intro ε P
  have hA : MeasurableSet (circleQuarterBall T) := Metric.isClosed_closedBall.measurableSet
  have hf_i := integrable_of_integral_eq_one hf_int
  have hml_f := integrable_mul_log_of_klDiv_ne_top_circle hf_meas hf_nn hf_int hf_fin
  have hε_nn : 0 ≤ ε := setIntegral_nonneg hA.compl fun x _ ↦ hf_nn x
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hint_in : ∫ x in circleQuarterBall T, f x ∂(μT T) = 1 - ε := by
    linarith [integral_add_compl hA hf_i, hf_int]
  obtain ⟨_, hf_in_nn, hf_in_int, hPin_fin, hPin_val⟩ :=
    klDiv_restricted_density_circle hf_meas hf_nn hf_int hf_fin hA (hint_in.symm ▸ h1ε_pos)
  rw [hint_in] at hf_in_nn hf_in_int hPin_fin hPin_val
  set f_in : AddCircle T → ℝ := fun x ↦ (1 - ε)⁻¹ * (circleQuarterBall T).indicator f x
  set P_in := (μT T).withDensity fun x ↦ ENNReal.ofReal (f_in x)
  have hf_in_supp : ∀ x, x ∉ circleQuarterBall T → f_in x = 0 := fun x hx ↦ by
    simp [f_in, indicator_of_notMem hx]
  rcases hε_nn.eq_or_lt with hε0 | hε_pos
  · have hae0 : ∀ᵐ x ∂(μT T).restrict (circleQuarterBall T)ᶜ, f x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf_nn) hf_i.integrableOn).mp hε0.symm
    refine ⟨f_in, μT T, hf_in_nn, hf_in_int, hf_in_supp, inferInstance, ?_, hPin_fin,
      by simp, ?_, by simp [← hε0]⟩
    · have h1 : ∀ᵐ x ∂(μT T), x ∈ (circleQuarterBall T)ᶜ → f x = 0 := by
        rwa [ae_restrict_iff' hA.compl] at hae0
      have hP_eq : P = P_in := withDensity_congr_ae <| h1.mono fun x hx ↦ by
        by_cases hxA : x ∈ circleQuarterBall T <;> simp [f_in, hxA, ← hε0, hx]
      simp [← hε0, hP_eq, P_in]
    · have hml0 : ∫ x in (circleQuarterBall T)ᶜ, f x * Real.log (f x) ∂(μT T) = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
      have hPin' : (klDiv P_in (μT T)).toReal =
          ∫ x in circleQuarterBall T, f x * Real.log (f x) ∂(μT T) := by
        simpa [← hε0] using hPin_val
      rw [toReal_klDiv_withDensity_eq_integral_mul_log_circle hf_meas hf_nn hf_int hf_fin,
        ← integral_add_compl hA hml_f, hml0, add_zero, hPin', ← hε0]; simp
  · obtain ⟨_, hf_out_nn, hf_out_int, hPout_fin, hPout_val⟩ :=
      klDiv_restricted_density_circle hf_meas hf_nn hf_int hf_fin hA.compl hε_pos
    set P_out := (μT T).withDensity fun x ↦
      ENNReal.ofReal (ε⁻¹ * (circleQuarterBall T)ᶜ.indicator f x)
    have hcompl_le : ∫ x in (circleQuarterBall T)ᶜ, f x * Real.log (f x) ∂(μT T) ≤
        ε * Real.log 2 :=
      (setIntegral_mono_on hml_f.integrableOn (hf_i.mul_const _).integrableOn hA.compl fun x hx ↦ by
        rcases (hf_nn x).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos
            (le_two_of_mem_circleQuarterBall_compl hf_nn hf_int hf_symm hx)) hpos.le).trans_eq
        (integral_mul_const _ _)
    refine ⟨f_in, P_out, hf_in_nn, hf_in_int, hf_in_supp,
      isProbabilityMeasure_withDensity_circle hf_out_nn hf_out_int,
      withDensity_indicator_split_circle hf_meas hf_nn hA h1ε_pos hε_pos,
      hPin_fin, hPout_fin, ?_, by linarith⟩
    rw [toReal_klDiv_withDensity_eq_integral_mul_log_circle hf_meas hf_nn hf_int hf_fin,
      ← integral_add_compl hA hml_f]; linarith

private lemma concentrated_real_algebra {D₁ D₂ D₁i D₂i D₁o D₂o D₁₂ ε₁ ε₂ : ℝ}
    (hε₁_nn : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1 / 200) (hε₂_nn : 0 ≤ ε₂) (hε₂_le : ε₂ ≤ 1 / 200)
    (hD₁i_nn : 0 ≤ D₁i) (hD₂i_nn : 0 ≤ D₂i) (hD₁o_nn : 0 ≤ D₁o) (hD₂o_nn : 0 ≤ D₂o)
    (hD₁_eq : D₁ = (1 - ε₁) * D₁i + ε₁ * D₁o + (1 - ε₁) * Real.log (1 - ε₁) + ε₁ * Real.log ε₁)
    (hD₂_eq : D₂ = (1 - ε₂) * D₂i + ε₂ * D₂o + (1 - ε₂) * Real.log (1 - ε₂) + ε₂ * Real.log ε₂)
    (hD₁o_le : ε₁ * D₁o ≤ ε₁ * Real.log 2 - ε₁ * Real.log ε₁)
    (hD₂o_le : ε₂ * D₂o ≤ ε₂ * Real.log 2 - ε₂ * Real.log ε₂)
    (hD₁₂_le : D₁₂ ≤ (1 - ε₁) * (1 - ε₂) * ((D₁i + D₂i) / 2 - Real.log 2 / 2) +
      (1 - ε₁) * ε₂ * D₂o + ε₁ * (1 - ε₂) * D₁o + ε₁ * ε₂ * ((D₁o + D₂o) / 2)) :
    (1 / 4 : ℝ) ≤ (D₁ + D₂) / 2 - D₁₂ := by
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h_r1 := neg_mul_log_le_seven_div_200 hε₁_nn hε₁_le
  have h_r2 := neg_mul_log_le_seven_div_200 hε₂_nn hε₂_le
  have h_1r1 := neg_one_sub_mul_log_le (by linarith : ε₁ < 1)
  have h_1r2 := neg_one_sub_mul_log_le (by linarith : ε₂ < 1)
  have h1ε1 : 0 ≤ 1 - ε₁ := by linarith
  have h1ε2 : 0 ≤ 1 - ε₂ := by linarith
  have hprod_ge : (199 / 200 : ℝ) * (199 / 200) ≤ (1 - ε₁) * (1 - ε₂) := by nlinarith
  have hgain : (199 / 200 : ℝ) * (199 / 200) * (0.69 / 2) ≤
      (1 - ε₁) * (1 - ε₂) * (Real.log 2 / 2) :=
    (by nlinarith : (199 / 200 : ℝ) * (199 / 200) * (0.69 / 2) ≤ (1 - ε₁) * (1 - ε₂) * (0.69 / 2))
      |>.trans (by nlinarith)
  have hdrop : 0 ≤ (1 - ε₁) * ε₂ * D₁i + ε₁ * (1 - ε₂) * D₂i + ε₁ * ε₂ * (D₁o + D₂o) := by
    positivity
  have hloss1 : ε₁ * Real.log 2 ≤ (1 / 200) * 0.7 := by nlinarith
  have hloss2 : ε₂ * Real.log 2 ≤ (1 / 200) * 0.7 := by nlinarith
  linarith [hD₁_eq, hD₂_eq, hD₁₂_le, hdrop]

private lemma case_concentrated_jump_of_ne_zero {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(μT T) = 1) (hg_int : ∫ x, g x ∂(μT T) = 1)
    (hf_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hg_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hf_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤)
    (hg_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (g x)) (μT T) ≠ ⊤)
    (hε₁_le : ∫ x in (circleQuarterBall T)ᶜ, f x ∂(μT T) ≤ 1 / 200)
    (hε₂_le : ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T) ≤ 1 / 200) :
    let P₁ := (μT T).withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := (μT T).withDensity fun x ↦ ENNReal.ofReal (g x)
    (1 / 4 : ℝ) ≤
      ((klDiv P₁ (μT T)).toReal + (klDiv P₂ (μT T)).toReal) / 2 -
        (klDiv (P₁ ∗ P₂) (μT T)).toReal := by
  intro P₁ P₂
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_circle hg_nn hg_int
  set ε₁ := ∫ x in (circleQuarterBall T)ᶜ, f x ∂(μT T)
  set ε₂ := ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T)
  have hε₁_nn : 0 ≤ ε₁ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun x _ ↦ hf_nn x
  have hε₂_nn : 0 ≤ ε₂ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun x _ ↦ hg_nn x
  obtain ⟨f_in, P₁_out, hf_in_nn, hf_in_int, hf_in_supp, _, hP₁_mix,
      hP₁_in_fin, hP₁_out_fin, hD₁_eq, hP₁_out_le⟩ :=
    quarterBall_mixture_decomp hf_meas hf_nn hf_int hf_symm hf_fin hε₁_le
  obtain ⟨g_in, P₂_out, hg_in_nn, hg_in_int, hg_in_supp, _, hP₂_mix,
      hP₂_in_fin, hP₂_out_fin, hD₂_eq, hP₂_out_le⟩ :=
    quarterBall_mixture_decomp hg_meas hg_nn hg_int hg_symm hg_fin hε₂_le
  set P₁_in := (μT T).withDensity fun x ↦ ENNReal.ofReal (f_in x)
  set P₂_in := (μT T).withDensity fun x ↦ ENNReal.ofReal (g_in x)
  have : IsProbabilityMeasure P₁_in := isProbabilityMeasure_withDensity_circle hf_in_nn hf_in_int
  have : IsProbabilityMeasure P₂_in := isProbabilityMeasure_withDensity_circle hg_in_nn hg_in_int
  have h1ε1_nn : 0 ≤ 1 - ε₁ := by linarith
  have h1ε2_nn : 0 ≤ 1 - ε₂ := by linarith
  have hab₁ : (1 - ε₁).toNNReal + ε₁.toNNReal = 1 := NNReal.coe_injective (by
    simp [Real.coe_toNNReal _ hε₁_nn, Real.coe_toNNReal _ h1ε1_nn])
  have hab₂ : (1 - ε₂).toNNReal + ε₂.toNNReal = 1 := NNReal.coe_injective (by
    simp [Real.coe_toNNReal _ hε₂_nn, Real.coe_toNNReal _ h1ε2_nn])
  have hkl_conv_le : klDiv (P₁ ∗ P₂) (μT T) ≤
      (1 - ε₁).toNNReal * ((1 - ε₂).toNNReal * klDiv (P₁_in ∗ P₂_in) (μT T) +
        ε₂.toNNReal * klDiv (P₁_in ∗ P₂_out) (μT T)) +
      ε₁.toNNReal * ((1 - ε₂).toNNReal * klDiv (P₁_out ∗ P₂_in) (μT T) +
        ε₂.toNNReal * klDiv (P₁_out ∗ P₂_out) (μT T)) := by
    have hsplit : P₁ ∗ P₂ =
        (1 - ε₁).toNNReal • ((1 - ε₂).toNNReal • (P₁_in ∗ P₂_in) +
          ε₂.toNNReal • (P₁_in ∗ P₂_out)) +
        ε₁.toNNReal • ((1 - ε₂).toNNReal • (P₁_out ∗ P₂_in) +
          ε₂.toNNReal • (P₁_out ∗ P₂_out)) := by
      change ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
          ((μT T).withDensity fun x ↦ ENNReal.ofReal (g x)) = _
      rw [hP₁_mix, hP₂_mix, Measure.add_conv, Measure.conv_add, Measure.conv_add,
        conv_nnreal_smul_left, conv_nnreal_smul_left, conv_nnreal_smul_left, conv_nnreal_smul_left,
        conv_nnreal_smul_right, conv_nnreal_smul_right, conv_nnreal_smul_right,
        conv_nnreal_smul_right, smul_add, smul_add]
    rw [hsplit]
    exact (klDiv_convex_left hab₁).trans (add_le_add
      (mul_le_mul_right (klDiv_convex_left hab₂) _) (mul_le_mul_right (klDiv_convex_left hab₂) _))
  have hfin_ii := ne_top_of_le_ne_top hP₁_in_fin (klDiv_conv_le_left P₁_in P₂_in)
  have hfin_io := ne_top_of_le_ne_top hP₂_out_fin (klDiv_conv_le_right P₁_in P₂_out)
  have hfin_oi := ne_top_of_le_ne_top hP₁_out_fin (klDiv_conv_le_left P₁_out P₂_in)
  have hfin_oo := ne_top_of_le_ne_top hP₁_out_fin (klDiv_conv_le_left P₁_out P₂_out)
  have h1 := toReal_le_of_le_nnreal_mix h1ε1_nn hε₁_nn (by finiteness) (by finiteness) hkl_conv_le
  have h2 := toReal_le_of_le_nnreal_mix h1ε2_nn hε₂_nn hfin_ii hfin_io le_rfl
  have h3 := toReal_le_of_le_nnreal_mix h1ε2_nn hε₂_nn hfin_oi hfin_oo le_rfl
  have h_epi := circle_quarterBall_epi hf_in_nn hg_in_nn hf_in_int hg_in_int
    hf_in_supp hg_in_supp hP₁_in_fin hP₂_in_fin
  have h_io := ENNReal.toReal_mono hP₂_out_fin (klDiv_conv_le_right P₁_in P₂_out)
  have h_oi := ENNReal.toReal_mono hP₁_out_fin (klDiv_conv_le_left P₁_out P₂_in)
  have h_oo : (klDiv (P₁_out ∗ P₂_out) (μT T)).toReal ≤
      ((klDiv P₁_out (μT T)).toReal + (klDiv P₂_out (μT T)).toReal) / 2 := by
    linarith [ENNReal.toReal_mono hP₁_out_fin (klDiv_conv_le_left P₁_out P₂_out),
      ENNReal.toReal_mono hP₂_out_fin (klDiv_conv_le_right P₁_out P₂_out)]
  refine concentrated_real_algebra hε₁_nn hε₁_le hε₂_nn hε₂_le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hD₁_eq hD₂_eq hP₁_out_le hP₂_out_le ?_
  have hkl_tr : (klDiv (P₁ ∗ P₂) (μT T)).toReal ≤
      (1 - ε₁) * ((1 - ε₂) * (klDiv (P₁_in ∗ P₂_in) (μT T)).toReal +
          ε₂ * (klDiv (P₁_in ∗ P₂_out) (μT T)).toReal) +
      ε₁ * ((1 - ε₂) * (klDiv (P₁_out ∗ P₂_in) (μT T)).toReal +
          ε₂ * (klDiv (P₁_out ∗ P₂_out) (μT T)).toReal) := by nlinarith
  linarith [hkl_tr, mul_le_mul_of_nonneg_left h_epi (mul_nonneg h1ε1_nn h1ε2_nn),
    mul_le_mul_of_nonneg_left h_io (mul_nonneg h1ε1_nn hε₂_nn),
    mul_le_mul_of_nonneg_left h_oi (mul_nonneg hε₁_nn h1ε2_nn),
    mul_le_mul_of_nonneg_left h_oo (mul_nonneg hε₁_nn hε₂_nn)]

/-- **Concentrated-regime entropy jump on `AddCircle T`**: if symmetric decreasing probability
densities `f, g : AddCircle T → ℝ` each place at most `1 / 200` mass outside
`circleQuarterBall T`, then their convolution entropy gain is at least `1 / 4`. -/
theorem circle_symmDecreasing_concentrated_kl_jump {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_symm : IsSymmDecreasingCircle f) (hg_symm : IsSymmDecreasingCircle g)
    (hf_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hg_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (g x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hε₁_le : ∫ x in (circleQuarterBall T)ᶜ, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) ≤
      1 / 200)
    (hε₂_le : ∫ x in (circleQuarterBall T)ᶜ, g x ∂(Measure.addHaarProbMeasure (AddCircle T)) ≤
      1 / 200) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let P₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
    (1 / 4 : ℝ) ≤
      (InformationTheory.haarDiffEntropy (AddCircle T) (P₁ ∗ P₂)).toReal -
        ((InformationTheory.haarDiffEntropy (AddCircle T) P₁).toReal +
          (InformationTheory.haarDiffEntropy (AddCircle T) P₂).toReal) / 2 := by
  intro μ P₁ P₂
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_circle hg_nn hg_int
  rw [toReal_haarDiffEntropy (P₁ ∗ P₂), toReal_haarDiffEntropy P₁, toReal_haarDiffEntropy P₂]
  linarith [case_concentrated_jump_of_ne_zero hf_meas hg_meas hf_nn hg_nn hf_int hg_int
    (fun x y _ hxy ↦ hf_symm x y hxy) (fun x y _ hxy ↦ hg_symm x y hxy)
    hf_fin hg_fin hε₁_le hε₂_le]

/-! ### Section 3: Diffuse regime and parameterized quantitative jump theorems -/

private lemma case_diffuse_right_jump {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(μT T) = 1) (hg_int : ∫ x, g x ∂(μT T) = 1)
    (hg_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hf_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤)
    (hf_large : c ≤ (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T)).toReal)
    (hclose : |(klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T)).toReal -
        (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (g x)) (μT T)).toReal| <
        2 * min (3 / 4000 : ℝ) (c / 20000))
    (hε₂_gt : (1 / 200 : ℝ) < ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T)) :
    let P₁ := (μT T).withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := (μT T).withDensity fun x ↦ ENNReal.ofReal (g x)
    min (3 / 4000 : ℝ) (c / 20000) ≤
      ((klDiv P₁ (μT T)).toReal + (klDiv P₂ (μT T)).toReal) / 2 -
        (klDiv (P₁ ∗ P₂) (μT T)).toReal := by
  intro P₁ P₂
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_circle hg_nn hg_int
  have : IsProbabilityMeasure (quarterUniformMeasure T) :=
    isProbabilityMeasure_quarterUniformMeasure T
  have hg_i := integrable_of_integral_eq_one hg_int
  set δ : ℝ := 1 / 200; have hδ_pos : 0 < δ := by norm_num [δ]
  have h1δ_pos : 0 < 1 - δ := by norm_num [δ]
  have hg_ge_δU : ∀ y : AddCircle T, y ≠ 0 → δ * quarterUniformDensity T y ≤ g y := by
    intro y hy
    by_cases hyA : y ∈ circleQuarterBall T
    · rw [quarterUniformDensity_of_mem hyA]
      linarith [two_mul_le_of_mem_circleQuarterBall_sdiff_zero hg_i hg_symm hε₂_gt.le ⟨hyA, hy⟩]
    · rw [quarterUniformDensity_of_notMem hyA, mul_zero]; exact hg_nn y
  let g_tilde : AddCircle T → ℝ :=
    fun y ↦ max 0 ((1 - δ)⁻¹ * (g y - δ * quarterUniformDensity T y))
  have hg_tilde_m : Measurable g_tilde :=
    measurable_const.max
      ((hg_meas.sub ((measurable_quarterUniformDensity T).const_mul δ)).const_mul _)
  have hg_tilde_nn : ∀ y, 0 ≤ g_tilde y := fun y ↦ le_max_left 0 _
  have hg_tilde_ae : g_tilde =ᵐ[μT T] fun y ↦ (1 - δ)⁻¹ * (g y - δ * quarterUniformDensity T y) :=
    (ae_iff.mpr (by simp [addHaarProbMeasure_singleton_zero T])).mono fun y hy ↦
      max_eq_right (mul_nonneg (inv_nonneg.mpr h1δ_pos.le) (sub_nonneg.mpr (hg_ge_δU y hy)))
  have hg_tilde_int : ∫ y, g_tilde y ∂(μT T) = 1 := by
    rw [integral_congr_ae hg_tilde_ae, integral_const_mul,
      integral_sub hg_i
        ((integrable_of_integral_eq_one (integral_quarterUniformDensity T)).const_mul δ),
      integral_const_mul, hg_int, integral_quarterUniformDensity, mul_one]
    exact inv_mul_cancel₀ h1δ_pos.ne'
  set P_tilde := (μT T).withDensity fun y ↦ ENNReal.ofReal (g_tilde y)
  have : IsProbabilityMeasure P_tilde :=
    isProbabilityMeasure_withDensity_circle hg_tilde_nn hg_tilde_int
  have hP₂_mix : P₂ = δ.toNNReal • quarterUniformMeasure T + (1 - δ).toNNReal • P_tilde := by
    have hae_g : (fun y ↦ ENNReal.ofReal (g y)) =ᵐ[μT T]
        fun y ↦ ENNReal.ofReal (δ * quarterUniformDensity T y + (1 - δ) * g_tilde y) :=
      hg_tilde_ae.mono fun y hy ↦ by dsimp only; rw [hy]; congr 1; field_simp [h1δ_pos.ne']; ring
    rw [show P₂ = (μT T).withDensity fun y ↦ ENNReal.ofReal (g y) from rfl,
      withDensity_congr_ae hae_g]
    exact withDensity_add_smul_circle hδ_pos.le h1δ_pos.le (quarterUniformDensity_nonneg T)
      hg_tilde_nn (measurable_quarterUniformDensity T) hg_tilde_m
  have hab : δ.toNNReal + (1 - δ).toNNReal = 1 := NNReal.coe_injective (by
    simp [Real.coe_toNNReal _ hδ_pos.le, Real.coe_toNNReal _ h1δ_pos.le])
  have hkl_le : klDiv (P₁ ∗ P₂) (μT T) ≤
      δ.toNNReal * klDiv (P₁ ∗ quarterUniformMeasure T) (μT T) +
        (1 - δ).toNNReal * klDiv P₁ (μT T) := by
    rw [hP₂_mix, Measure.conv_add, conv_nnreal_smul_right, conv_nnreal_smul_right]
    exact (klDiv_convex_left hab).trans
      (add_le_add le_rfl (mul_le_mul_right (klDiv_conv_le_left P₁ P_tilde) _))
  have hkl_toReal := toReal_le_of_le_nnreal_mix hδ_pos.le h1δ_pos.le
    (ne_top_of_le_ne_top hf_fin (klDiv_conv_le_left P₁ (quarterUniformMeasure T))) hf_fin hkl_le
  have hdrop := klDiv_sub_conv_quarterUniform_ge hc hf_meas hf_nn hf_int hf_fin hf_large
  have hmin_eq : (1 / 200 : ℝ) * min (3 / 10 : ℝ) (c / 50) =
      2 * min (3 / 4000 : ℝ) (c / 20000) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    congr 1 <;> ring
  have hclose' := abs_lt.mp hclose
  dsimp only [δ] at hkl_toReal
  linarith [hkl_toReal, hdrop, hmin_eq, hclose'.1, hclose'.2]

private lemma circle_jump_of_ne_zero {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(μT T) = 1) (hg_int : ∫ x, g x ∂(μT T) = 1)
    (hf_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hg_symm : ∀ x y : AddCircle T, x ≠ 0 → ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hf_kl_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤)
    (hg_kl_fin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (g x)) (μT T) ≠ ⊤)
    (hf_large : c ≤ (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T)).toReal)
    (hg_large : c ≤ (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (g x)) (μT T)).toReal) :
    let P₁ := (μT T).withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := (μT T).withDensity fun x ↦ ENNReal.ofReal (g x)
    min (3 / 4000 : ℝ) (c / 20000) ≤
      (InformationTheory.haarDiffEntropy (AddCircle T) (P₁ ∗ P₂)).toReal -
        ((InformationTheory.haarDiffEntropy (AddCircle T) P₁).toReal +
          (InformationTheory.haarDiffEntropy (AddCircle T) P₂).toReal) / 2 := by
  intro P₁ P₂
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_circle hg_nn hg_int
  rw [toReal_haarDiffEntropy (P₁ ∗ P₂), toReal_haarDiffEntropy P₁, toReal_haarDiffEntropy P₂]
  suffices hgoal : min (3 / 4000 : ℝ) (c / 20000) ≤
      ((klDiv P₁ (μT T)).toReal + (klDiv P₂ (μT T)).toReal) / 2 -
        (klDiv (P₁ ∗ P₂) (μT T)).toReal by linarith
  by_cases hgap : 2 * min (3 / 4000 : ℝ) (c / 20000) ≤
      |(klDiv P₁ (μT T)).toReal - (klDiv P₂ (μT T)).toReal|
  · have hL := ENNReal.toReal_mono hf_kl_fin (klDiv_conv_le_left P₁ P₂)
    have hR := ENNReal.toReal_mono hg_kl_fin (klDiv_conv_le_right P₁ P₂)
    rcases le_abs.mp hgap with h1 | h2 <;> linarith
  · push Not at hgap
    by_cases hε₁ : ∫ x in (circleQuarterBall T)ᶜ, f x ∂(μT T) ≤ 1 / 200
    · by_cases hε₂ : ∫ x in (circleQuarterBall T)ᶜ, g x ∂(μT T) ≤ 1 / 200
      · exact (min_le_left _ _).trans <| (by norm_num : (3 / 4000 : ℝ) ≤ 1 / 4).trans <|
          case_concentrated_jump_of_ne_zero hf_meas hg_meas hf_nn hg_nn hf_int hg_int
            hf_symm hg_symm hf_kl_fin hg_kl_fin hε₁ hε₂
      · exact case_diffuse_right_jump hc hf_meas hg_meas hf_nn hg_nn hf_int hg_int
          hg_symm hf_kl_fin hf_large hgap (not_le.mp hε₂)
    · have hgap_symm : |(klDiv P₂ (μT T)).toReal - (klDiv P₁ (μT T)).toReal| <
          2 * min (3 / 4000 : ℝ) (c / 20000) := by rwa [abs_sub_comm]
      have hsymm := case_diffuse_right_jump hc hg_meas hf_meas hg_nn hf_nn hg_int hf_int
        hf_symm hg_kl_fin hg_large hgap_symm (not_le.mp hε₁)
      dsimp only at hsymm; rw [Measure.conv_comm P₂ P₁, add_comm] at hsymm; exact hsymm

private lemma antitone_norm_ne_top_of_ne_zero {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℝ≥0∞} (hf_int : ∫⁻ x, f x ∂(μT T) = 1)
    (hf_symm : ∀ x y : AddCircle T, ‖x‖ ≤ ‖y‖ → f y ≤ f x) {x : AddCircle T} (hx : x ≠ 0) :
    f x ≠ ⊤ := by
  intro htop
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball_pos : 0 < (μT T) (Metric.closedBall (0 : AddCircle T) ‖x‖) := by
    have hvol : (volume : Measure (AddCircle T)) (Metric.closedBall 0 ‖x‖) =
        ENNReal.ofReal (min T (2 * ‖x‖)) := AddCircle.volume_closedBall T ‖x‖
    have hmin_pos : 0 < min T (2 * ‖x‖) := lt_min hT.out (by positivity)
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
      ← addHaarProbMeasure_addCircle_eq_haarAddCircle] at hvol
    have hmul_pos : 0 < ENNReal.ofReal T * (μT T) (Metric.closedBall 0 ‖x‖) := by
      rw [hvol]; exact ENNReal.ofReal_pos.mpr hmin_pos
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmul_pos
  have hle : ∫⁻ _ in Metric.closedBall (0 : AddCircle T) ‖x‖, (⊤ : ℝ≥0∞) ∂(μT T) ≤
      ∫⁻ y, f y ∂(μT T) :=
    (setLIntegral_mono' measurableSet_closedBall fun y hy ↦ by
      have hy_n : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact htop ▸ hf_symm y x hy_n).trans (setLIntegral_le_lintegral _ _)
  rw [setLIntegral_const, ENNReal.top_mul hball_pos.ne', hf_int] at hle
  exact absurd (top_le_iff.mp hle) ENNReal.one_ne_top

/-- **Quantitative entropy jump for extended-nonnegative radially decreasing densities**:
for any `T > 0`, any KL threshold `c > 0`, and any measurable `ℝ≥0∞`-valued probability densities
`f, g : AddCircle T → ℝ≥0∞` satisfying `‖x‖ ≤ ‖y‖ → f y ≤ f x` and `‖x‖ ≤ ‖y‖ → g y ≤ g x`
whose induced measures `P₁, P₂` have finite relative entropy at least `c` against normalized Haar
measure `μ_T`, the Haar differential entropy gain under convolution is at least
`min (3 / 4000) (c / 20000)`. -/
theorem circle_antitone_norm_kl_jump_ennreal
    {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hg_int : ∫⁻ x, g x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_symm : ∀ x y : AddCircle T, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hg_symm : ∀ x y : AddCircle T, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hf_kl_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity f)
      (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hg_kl_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity g)
      (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hf_large : c ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity f)
      (Measure.addHaarProbMeasure (AddCircle T))).toReal)
    (hg_large : c ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity g)
      (Measure.addHaarProbMeasure (AddCircle T))).toReal) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let P₁ := μ.withDensity f
    let P₂ := μ.withDensity g
    min (3 / 4000 : ℝ) (c / 20000) ≤
      (InformationTheory.haarDiffEntropy (AddCircle T) (P₁ ∗ P₂)).toReal -
        ((InformationTheory.haarDiffEntropy (AddCircle T) P₁).toReal +
          (InformationTheory.haarDiffEntropy (AddCircle T) P₂).toReal) / 2 := by
  intro μ P₁ P₂
  let fℝ : AddCircle T → ℝ := fun x ↦ (f x).toReal
  let gℝ : AddCircle T → ℝ := fun x ↦ (g x).toReal
  have hf_ae : ∀ᵐ x ∂μ, f x < ⊤ :=
    ae_lt_top hf_meas (by rw [hf_int]; exact ENNReal.one_ne_top)
  have hg_ae : ∀ᵐ x ∂μ, g x < ⊤ :=
    ae_lt_top hg_meas (by rw [hg_int]; exact ENNReal.one_ne_top)
  have hwd₁ : μ.withDensity (fun x ↦ ENNReal.ofReal (fℝ x)) = P₁ :=
    withDensity_congr_ae (hf_ae.mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
  have hwd₂ : μ.withDensity (fun x ↦ ENNReal.ofReal (gℝ x)) = P₂ :=
    withDensity_congr_ae (hg_ae.mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
  have hmain := circle_jump_of_ne_zero hc hf_meas.ennreal_toReal hg_meas.ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (by rw [integral_toReal hf_meas.aemeasurable hf_ae, hf_int, ENNReal.toReal_one])
    (by rw [integral_toReal hg_meas.aemeasurable hg_ae, hg_int, ENNReal.toReal_one])
    (fun x y hx hxy ↦ ENNReal.toReal_mono
      (antitone_norm_ne_top_of_ne_zero hf_int hf_symm hx) (hf_symm x y hxy))
    (fun x y hx hxy ↦ ENNReal.toReal_mono
      (antitone_norm_ne_top_of_ne_zero hg_int hg_symm hx) (hg_symm x y hxy))
    (hwd₁.symm ▸ hf_kl_fin) (hwd₂.symm ▸ hg_kl_fin)
    (hwd₁.symm ▸ hf_large) (hwd₂.symm ▸ hg_large)
  dsimp only at hmain
  rwa [hwd₁, hwd₂] at hmain

/-- **Parameterized quantitative entropy jump for symmetric decreasing circle densities**:
for any `T > 0`, any KL threshold `c > 0`, and any symmetric decreasing probability densities
`f, g : AddCircle T → ℝ` with finite relative entropy at least `c` against normalized Haar measure
`μ_T`, convolving their induced probability measures `P₁` and `P₂` increases the normalized Haar
differential entropy over `(h(P₁) + h(P₂)) / 2` by at least `min (3 / 4000) (c / 20000)`. -/
theorem circle_symmDecreasing_kl_jump
    {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_symm : IsSymmDecreasingCircle f) (hg_symm : IsSymmDecreasingCircle g)
    (hf_kl_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hg_kl_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (g x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hf_large : c ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T))).toReal)
    (hg_large : c ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (g x)) (Measure.addHaarProbMeasure (AddCircle T))).toReal) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let P₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
    min (3 / 4000 : ℝ) (c / 20000) ≤
      (InformationTheory.haarDiffEntropy (AddCircle T) (P₁ ∗ P₂)).toReal -
        ((InformationTheory.haarDiffEntropy (AddCircle T) P₁).toReal +
          (InformationTheory.haarDiffEntropy (AddCircle T) P₂).toReal) / 2 :=
  circle_jump_of_ne_zero hc hf_meas hg_meas hf_nn hg_nn hf_int hg_int
    (fun x y _ hxy ↦ hf_symm x y hxy) (fun x y _ hxy ↦ hg_symm x y hxy)
    hf_kl_fin hg_kl_fin hf_large hg_large

/-- **Quantitative entropy jump specialization (`T = 1`, `c = 1 / 4`)**: if `f` and `g` are
symmetric decreasing probability densities on `AddCircle (1 : ℝ)` whose Kullback--Leibler
divergences relative to normalized Haar measure are finite and at least `1 / 4`, then convolving
their induced probability measures `P₁` and `P₂` increases the normalized Haar differential entropy
over `(h(P₁) + h(P₂)) / 2` by at least `1 / 1048704`. -/
theorem circle_symmDecreasing_large_kl_jump
    {f g : AddCircle (1 : ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(volume : Measure (AddCircle (1 : ℝ))) = 1)
    (hg_int : ∫ x, g x ∂(volume : Measure (AddCircle (1 : ℝ))) = 1)
    (hf_symm : IsSymmDecreasingCircle f) (hg_symm : IsSymmDecreasingCircle g)
    (hf_kl_fin : klDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤)
    (hg_kl_fin : klDiv (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤)
    (hf_large : (1 / 4 : ℝ) ≤ (klDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)))).toReal)
    (hg_large : (1 / 4 : ℝ) ≤ (klDiv (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)))).toReal) :
    let P₁ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    let P₂ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
    (1 / 1048704 : ℝ) ≤
      (InformationTheory.haarDiffEntropy (AddCircle (1 : ℝ)) (P₁ ∗ P₂)).toReal -
        ((InformationTheory.haarDiffEntropy (AddCircle (1 : ℝ)) P₁).toReal +
          (InformationTheory.haarDiffEntropy (AddCircle (1 : ℝ)) P₂).toReal) / 2 := by
  have hmain := circle_symmDecreasing_kl_jump (T := (1 : ℝ)) (c := (1 / 4 : ℝ)) (by norm_num)
    hf_meas hg_meas hf_nn hg_nn
    (by rwa [Measure.addHaarProbMeasure_addCircle_one_eq_volume])
    (by rwa [Measure.addHaarProbMeasure_addCircle_one_eq_volume])
    hf_symm hg_symm
    (by rwa [← Measure.addHaarProbMeasure_addCircle_one_eq_volume] at hf_kl_fin)
    (by rwa [← Measure.addHaarProbMeasure_addCircle_one_eq_volume] at hg_kl_fin)
    (by rwa [← Measure.addHaarProbMeasure_addCircle_one_eq_volume] at hf_large)
    (by rwa [← Measure.addHaarProbMeasure_addCircle_one_eq_volume] at hg_large)
  rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume] at hmain
  exact (by norm_num : (1 / 1048704 : ℝ) ≤ min (3 / 4000 : ℝ) ((1 / 4 : ℝ) / 20000)).trans hmain

-- Intended-domain non-vacuity witness for arbitrary `T > 0`: `quarterUniformDensity 2` satisfies
-- all hypotheses of `circle_symmDecreasing_kl_jump` with `c = 1 / 4`.
example :
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ f : AddCircle (2 : ℝ) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      (∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle (2 : ℝ))) = 1) ∧
      IsSymmDecreasingCircle f ∧
      klDiv ((Measure.addHaarProbMeasure (AddCircle (2 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle (2 : ℝ))) ≠ ⊤ ∧
      (1 / 4 : ℝ) ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle (2 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (f x))
        (Measure.addHaarProbMeasure (AddCircle (2 : ℝ)))).toReal := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  refine ⟨quarterUniformDensity 2, measurable_quarterUniformDensity 2,
    quarterUniformDensity_nonneg 2, integral_quarterUniformDensity 2, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y ∈ circleQuarterBall 2
    · have hx : x ∈ circleQuarterBall 2 :=
        mem_circleQuarterBall.mpr (hxy.trans (mem_circleQuarterBall.mp hy))
      rw [quarterUniformDensity_of_mem hx, quarterUniformDensity_of_mem hy]
    · rw [quarterUniformDensity_of_notMem hy]
      exact quarterUniformDensity_nonneg 2 x
  · change klDiv (quarterUniformMeasure 2) (μT 2) ≠ ⊤
    rw [klDiv_quarterUniformMeasure]; exact ENNReal.ofReal_ne_top
  · change (1 / 4 : ℝ) ≤ (klDiv (quarterUniformMeasure 2) (μT 2)).toReal
    rw [klDiv_quarterUniformMeasure, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
    linarith [Real.log_two_gt_d9]

end PaperLib.InformationTheory
