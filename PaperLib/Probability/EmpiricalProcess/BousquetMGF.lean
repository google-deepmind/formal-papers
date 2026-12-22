module

public import PaperLib.Probability.Concentration.Bennett
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.EmpiricalProcess.Bousquet
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Bousquet's Logarithmic Moment-Generating Function Bound

This module proves Bousquet's (2002) logarithmic moment-generating function bounds for suprema of
sums of independent, bounded, centered coordinate observables, including non-identically
distributed coordinate families `f : ι → Fin n → S → ℝ` on finite product probability spaces
`Measure.pi μ`, quadratic division-free upper bounds valid for all `B ≥ 0`, and specializations to
Rademacher multiplier sums:

1. Quadratic upper bound `bennettPhi u ≤ u ^ 2 * Real.exp u / 2` for `u ≥ 0` via the integral
   Taylor remainder identity `bennettPhi_eq_sq_mul_intervalIntegral`.
2. Non-identically distributed Bousquet logarithmic MGF bound
   `log_integral_exp_finset_sup'_sum_le_bousquet` (`0 < B`, `0 ≤ lam`) by lifting `(i, x i)` to
   the tagged product space `Fin n × S` and applying `gibbs_dual_mgf_finset_sup'_sum_pi`.
3. Division-free quadratic Bousquet logarithmic MGF bound
   `log_integral_exp_finset_sup'_sum_le_bousquet_quad` valid for all `0 ≤ B` (including `B = 0`)
   and `0 ≤ lam`.
4. Rademacher multiplier specializations `log_integral_exp_finset_sup'_rademacher_le_bousquet` and
   `log_integral_exp_finset_sup'_rademacher_le_bousquet_quad` on
   `Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)`.
5. Nontrivial two-coordinate Rademacher witness and zero-mean necessity counterexample.

## Main declarations

* `ProbabilityTheory.bennettPhi_le_sq_mul_exp_div_two`: quadratic exponential bound on
  `bennettPhi u` for `0 ≤ u`.
* `ProbabilityTheory.log_integral_exp_finset_sup'_sum_le_bousquet`: Bousquet's logarithmic MGF
  inequality for non-identically distributed coordinate functions (`0 < B`, `0 ≤ lam`).
* `ProbabilityTheory.log_integral_exp_finset_sup'_sum_le_bousquet_quad`: division-free quadratic
  Bousquet logarithmic MGF inequality (`0 ≤ B`, `0 ≤ lam`).
* `ProbabilityTheory.log_integral_exp_finset_sup'_rademacher_le_bousquet`,
  `ProbabilityTheory.log_integral_exp_finset_sup'_rademacher_le_bousquet_quad`: specializations to
  weighted Rademacher sums.
* `ProbabilityTheory.exists_nontrivial_bousquetMGF_rademacher_witness`,
  `ProbabilityTheory.not_bousquetMGF_without_zero_mean`: non-vacuity and sharpness witnesses.

## References

* Nikita Puchkin, Nikita Zhivotovskiy, *Exploring Local Norms in Exp-concave Statistical
  Learning*, arXiv:2302.10726 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Quadratic Exponential Upper Bound for `bennettPhi` -/

/-- For every `u ≥ 0`, Bennett's remainder `bennettPhi u = exp u - 1 - u` satisfies
`bennettPhi u ≤ u ^ 2 * exp u / 2`. -/
theorem bennettPhi_le_sq_mul_exp_div_two {u : ℝ} (hu : 0 ≤ u) :
    bennettPhi u ≤ u ^ 2 * Real.exp u / 2 := by
  rw [bennettPhi_eq_sq_mul_intervalIntegral u]
  have hint_le : (∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u)) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp u := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hsu : s * u ≤ u := mul_le_of_le_one_left hu hs.2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsu) hs1
  have hint_eval : (∫ s in (0 : ℝ)..1, (1 - s) * Real.exp u) = Real.exp u / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * Real.exp u) ((1 - s) * Real.exp u) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - s) s := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1
          ring
        exact (hasDerivAt_id s).sub hsq
      exact h1.mul_const (Real.exp u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    ring
  calc
    u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u)
      ≤ u ^ 2 * (Real.exp u / 2) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (sq_nonneg u)
    _ = u ^ 2 * Real.exp u / 2 := by ring

/-! ### 2. Measurability, Boundedness, and One-Step Helpers -/

section Helpers

private lemma measurable_finset_sup'_aux {Ω ι : Type*} [MeasurableSpace Ω]
    (J : Finset ι) (hJ : J.Nonempty) {h : ι → Ω → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    Measurable (fun ω ↦ J.sup' hJ (fun j ↦ h j ω)) := by
  convert Finset.measurable_sup' (s := J) hJ (f := h) hh using 1
  ext ω
  simp [Finset.sup'_apply]

private lemma measurable_piecewise_finset_aux {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) {k : S → ι} (hk_mem : ∀ x, k x ∈ J)
    (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j})
    {g : ι → S → ℝ} (hg : ∀ j ∈ J, Measurable (g j)) :
    Measurable (fun x ↦ g (k x) x) := by
  classical
  have heq : (fun x ↦ g (k x) x) =
      fun x ↦ ∑ j ∈ J, Set.indicator {y | k y = j} (g j) x := by
    ext x
    rw [Finset.sum_eq_single (k x)]
    · simp
    · intro j _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h
      exact absurd (hk_mem x) h
  rw [heq]
  exact Finset.measurable_sum J fun j hj ↦ (hg j hj).indicator (hk_meas j hj)

private lemma abs_finset_sup'_le_aux {Ω ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {h : ι → Ω → ℝ} {b : ι → ℝ} (hb : ∀ j ∈ J, ∀ ω, |h j ω| ≤ b j) (ω : Ω) :
    |J.sup' hJ (fun j ↦ h j ω)| ≤ J.sup' hJ b := by
  obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ h j ω)
  rw [h_eq]
  exact (hb j₀ hj₀ ω).trans (Finset.le_sup' b hj₀)

private lemma abs_finset_sup'_le_const_aux {Ω ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {h : ι → Ω → ℝ} {C : ℝ} (hb : ∀ j ∈ J, ∀ ω, |h j ω| ≤ C) (ω : Ω) :
    |J.sup' hJ (fun j ↦ h j ω)| ≤ C := by
  obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ h j ω)
  rw [h_eq]
  exact hb j₀ hj₀ ω

private lemma integrable_of_abs_le_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma mul_finset_sup'_aux {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (g : ι → ℝ) : c * J.sup' hJ g = J.sup' hJ (fun j ↦ c * g j) :=
  le_antisymm
    (by
      obtain ⟨j₀, hj₀, h⟩ := Finset.exists_mem_eq_sup' hJ g
      rw [h]
      exact Finset.le_sup' (fun j ↦ c * g j) hj₀)
    (Finset.sup'_le hJ _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' g hj) hc)

private lemma sup'_sub_integral_le_one_aux {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0) (x : S) :
    J.sup' hJ (fun j ↦ s j + f j x) - ∫ y, J.sup' hJ (fun j ↦ s j + f j y) ∂μ ≤ 1 := by
  obtain ⟨j₀, hj₀, hY_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ s j + f j x)
  have hf_int := integrable_of_abs_le_aux (μ := μ) (hf j₀ hj₀) (hbound j₀ hj₀)
  have hY_meas : Measurable (fun y ↦ J.sup' hJ (fun j ↦ s j + f j y)) :=
    measurable_finset_sup'_aux J hJ fun j hj ↦ measurable_const.add (hf j hj)
  have hY_bdd : ∀ y, |J.sup' hJ (fun j ↦ s j + f j y)| ≤ J.sup' hJ (fun j ↦ |s j| + 1) :=
    abs_finset_sup'_le_aux J hJ (b := fun j ↦ |s j| + 1) fun j hj y ↦ by
      linarith [abs_add_le (s j) (f j y), hbound j hj y]
  have hY_int := integrable_of_abs_le_aux (μ := μ) hY_meas hY_bdd
  have h1 : ∫ y, (s j₀ + f j₀ y) ∂μ ≤ ∫ y, J.sup' hJ (fun j ↦ s j + f j y) ∂μ :=
    integral_mono ((integrable_const (s j₀)).add hf_int) hY_int
      fun y ↦ Finset.le_sup' (fun j ↦ s j + f j y) hj₀
  rw [integral_add (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
    hmean j₀ hj₀, add_zero] at h1
  rw [hY_eq]
  linarith [(abs_le.mp (hbound j₀ hj₀ x)).2]

private lemma one_step_upper_mgf_aux {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0)
    {γ : ℝ} (hγ : 0 < γ) :
    Real.log (∫ x, Real.exp (γ * J.sup' hJ (fun j ↦ s j + f j x)) ∂μ) ≤
      γ * ∫ x, J.sup' hJ (fun j ↦ s j + (bennettPhi γ / γ) * (∫ z, (f j z) ^ 2 ∂μ) +
        (1 + 2 * (bennettPhi γ / γ)) * f j x) ∂μ := by
  classical
  let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
  let c₁ : ℝ := bennettPhi γ / γ
  let c₂ : ℝ := 1 + 2 * c₁
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let W : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x)
  obtain ⟨k, hk_mem, hk_meas, hk_eq⟩ := exists_measurable_finset_argmax J hJ
    (h := fun j x ↦ s j + f j x) (fun j hj ↦ measurable_const.add (hf j hj))
  let M : ℝ := J.sup' hJ (fun j ↦ |s j| + 1)
  have hY_meas : Measurable Y :=
    measurable_finset_sup'_aux J hJ fun j hj ↦ measurable_const.add (hf j hj)
  have hY_bdd : ∀ x, |Y x| ≤ M :=
    abs_finset_sup'_le_aux J hJ (b := fun j ↦ |s j| + 1) fun j hj x ↦ by
      linarith [abs_add_le (s j) (f j x), hbound j hj x]
  have hY_int : Integrable Y μ := integrable_of_abs_le_aux hY_meas hY_bdd
  have hW_meas : Measurable W :=
    measurable_finset_sup'_aux J hJ fun j hj ↦
      measurable_const.add (measurable_const.mul (hf j hj))
  have hW_int : Integrable W μ := integrable_of_abs_le_aux hW_meas <|
    abs_finset_sup'_le_aux J hJ (b := fun j ↦ |s j + c₁ * v j| + |c₂| * 1) fun j hj x ↦ by
      have h1 := abs_add_le (s j + c₁ * v j) (c₂ * f j x)
      rw [abs_mul] at h1
      nlinarith [hbound j hj x, abs_nonneg c₂]
  let c : ℝ := ∫ y, Y y ∂μ
  let D : S → ℝ := fun x ↦ Y x - c
  have hvar : ∫ x, D x ^ 2 ∂μ ≤ ∫ x, (v (k x) + 2 * f (k x) x) ∂μ := by
    have h0 := integral_sq_finset_sup'_sub_le (s := s) J hJ hf hbound hmean hk_mem hk_meas
    have hΔ0 : (fun x ↦ J.sup' hJ (fun j ↦ s j + f j x) - (s (k x) + f (k x) x)) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [hk_eq x, sub_self]
    rw [hΔ0, integral_zero, mul_zero, add_zero] at h0
    exact h0
  have hD0 : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hlogD : Real.log (∫ x, Real.exp (γ * D x) ∂μ) ≤ bennettPhi γ * ∫ x, D x ^ 2 ∂μ := by
    simpa [D] using log_integral_exp_centered_le_bennettPhi (μ := μ) (D := D)
      (hY_meas.sub measurable_const) (B := M + |c|)
      (fun x ↦ by dsimp only [D]; linarith [abs_sub (Y x) c, hY_bdd x]) hD0
      zero_lt_one hγ.le (sup'_sub_integral_le_one_aux J hJ hf hbound hmean)
  have hlog_le := hlogD.trans (mul_le_mul_of_nonneg_left hvar (bennettPhi_nonneg γ))
  have hlogY := log_integral_exp_sub_const (μ := μ) hY_meas hY_bdd γ c
  have hvk_int : Integrable (fun x ↦ v (k x)) μ :=
    integrable_of_abs_le_aux
      (measurable_piecewise_finset_aux J hk_mem hk_meas (g := fun j _ ↦ v j)
        fun _ _ ↦ measurable_const) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hf2 : Integrable (fun y ↦ (f (k x) y) ^ 2) μ :=
        integrable_of_abs_le_aux ((hf _ (hk_mem x)).pow_const 2) (C := 1) fun y ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
      simpa [v] using integral_mono hf2 (integrable_const (1 : ℝ)) fun y ↦ by
        nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
  have hfk_int : Integrable (fun x ↦ f (k x) x) μ :=
    integrable_of_abs_le_aux (measurable_piecewise_finset_aux J hk_mem hk_meas hf)
      fun x ↦ hbound (k x) (hk_mem x) x
  have hvf_int : Integrable (fun x ↦ v (k x) + 2 * f (k x) x) μ :=
    hvk_int.add (hfk_int.const_mul 2)
  have hYW : ∫ x, (Y x + c₁ * (v (k x) + 2 * f (k x) x)) ∂μ ≤ ∫ x, W x ∂μ :=
    integral_mono (hY_int.add (hvf_int.const_mul c₁)) hW_int fun x ↦ by
      have heq : Y x + c₁ * (v (k x) + 2 * f (k x) x) =
          s (k x) + c₁ * v (k x) + c₂ * f (k x) x := by
        dsimp only [Y, c₂]
        rw [← hk_eq x]
        ring
      rw [heq]
      exact Finset.le_sup' (fun j ↦ s j + c₁ * v j + c₂ * f j x) (hk_mem x)
  rw [integral_add hY_int (hvf_int.const_mul c₁), integral_const_mul] at hYW
  have hstep := mul_le_mul_of_nonneg_left hYW hγ.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at hstep
  change Real.log (∫ x, Real.exp (γ * Y x) ∂μ) ≤ γ * ∫ x, W x ∂μ
  dsimp only [D, c] at hlog_le hlogY hstep ⊢
  linarith

private lemma log_integral_exp_finset_sup'_sum_le_unit {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {n : ℕ} (μ : Fin n → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] {g : ι → Fin n → S → ℝ}
    (hg : ∀ j ∈ J, ∀ i, Measurable (g j i))
    (hbound : ∀ j ∈ J, ∀ i x, |g j i x| ≤ 1)
    (hmean : ∀ j ∈ J, ∀ i, ∫ y, g j i y ∂(μ i) = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, g j i (x i))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (g j i y) ^ 2 ∂(μ i))
    Real.log (∫ x, Real.exp (γ * Z x) ∂(Measure.pi μ)) ≤
      γ * (∫ x, Z x ∂(Measure.pi μ)) +
        (2 * (∫ x, Z x ∂(Measure.pi μ)) + σsq) * bennettPhi γ := by
  intro Z σsq
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  let μ' : Fin n → Measure (Fin n × S) := fun i ↦ (Measure.dirac i).prod (μ i)
  have hprob' : ∀ i, IsProbabilityMeasure (μ' i) := fun _ ↦ inferInstance
  let g' : ι → Fin n × S → ℝ := fun j p ↦ g j p.1 p.2
  have hg'_meas : ∀ j ∈ J, Measurable (g' j) := fun j hj ↦ by
    have heq : g' j = fun p : Fin n × S ↦ ∑ i : Fin n,
        Set.indicator ({i} ×ˢ Set.univ) (fun q : Fin n × S ↦ g j i q.2) p := by
      ext ⟨i₀, y⟩
      rw [Finset.sum_eq_single i₀]
      · simp [g']
      · intro i _ hne
        simp [Set.indicator_of_notMem, hne.symm]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((hg j hj i).comp measurable_snd).indicator
        ((MeasurableSet.singleton i).prod MeasurableSet.univ)
  have hg'_bound : ∀ j ∈ J, ∀ p, |g' j p| ≤ 1 := fun j hj p ↦ hbound j hj p.1 p.2
  have hg'_int_mean : ∀ j ∈ J, ∀ i, ∫ p, g' j p ∂(μ' i) = 0 := fun j hj i ↦ by
    have hint : Integrable (g' j) (μ' i) :=
      integrable_of_abs_le_aux (hg'_meas j hj) (hg'_bound j hj)
    rw [integral_prod _ hint]
    simp [g', hmean j hj i]
  have hg'_int_sq : ∀ j ∈ J, ∀ i, ∫ p, (g' j p) ^ 2 ∂(μ' i) = ∫ y, (g j i y) ^ 2 ∂(μ i) :=
    fun j hj i ↦ by
      have hint : Integrable (fun p ↦ (g' j p) ^ 2) (μ' i) :=
        integrable_of_abs_le_aux ((hg'_meas j hj).pow_const 2) (C := 1) fun p ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (hg'_bound j hj p)]
      rw [integral_prod _ hint]
      simp [g']
  let c₁ : ℝ := bennettPhi γ / γ
  let c₂ : ℝ := 1 + 2 * c₁
  have hc₁0 : 0 ≤ c₁ := div_nonneg (bennettPhi_nonneg γ) hγ_pos.le
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hdual := gibbs_dual_mgf_finset_sup'_sum_pi J hJ hg'_meas hg'_bound μ'
    (γ := γ) (α := c₁) (β := c₂) fun i s ↦
      one_step_upper_mgf_aux J hJ hg'_meas hg'_bound (fun j hj ↦ hg'_int_mean j hj i) hγ_pos
  let Φ : (Fin n → S) → (Fin n → Fin n × S) := fun x i ↦ (i, x i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hΦ_mp : MeasurePreserving Φ (Measure.pi μ) (Measure.pi μ') := by
    refine ⟨hΦ_meas, ?_⟩
    have hcoord : ∀ i : Fin n, Measure.map (fun x : Fin n → S ↦ (i, x i)) (Measure.pi μ) = μ' i :=
      fun i ↦ by
        have heval : Measure.map (fun x : Fin n → S ↦ x i) (Measure.pi μ) = μ i :=
          (measurePreserving_eval μ i).map_eq
        have hmeas_eval : Measurable (fun x : Fin n → S ↦ x i) := measurable_pi_apply i
        have hmeas_tag : Measurable (Prod.mk i : S → Fin n × S) := measurable_prodMk_left
        have hmap_comp := Measure.map_map hmeas_tag hmeas_eval (μ := Measure.pi μ)
        rw [show ((Prod.mk i : S → Fin n × S) ∘ fun x : Fin n → S ↦ x i) = fun x ↦ (i, x i)
          from rfl, heval] at hmap_comp
        simpa only [μ', Measure.dirac_prod] using hmap_comp.symm
    have hind : iIndepFun (fun i (x : Fin n → S) ↦ (i, x i)) (Measure.pi μ) :=
      (iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id).comp
        (fun i y ↦ (i, y)) (fun i ↦ (measurable_const (a := i)).prodMk measurable_id)
    simpa [Φ, hcoord] using
      (iIndepFun_iff_map_fun_eq_pi_map
        (fun i ↦ ((measurable_const (a := i)).prodMk (measurable_pi_apply i)).aemeasurable)).mp
        hind
  let Z' : (Fin n → Fin n × S) → ℝ := fun q ↦ J.sup' hJ (fun j ↦ ∑ i, g' j (q i))
  have hZ'_meas : Measurable Z' :=
    measurable_finset_sup'_aux J hJ fun j hj ↦
      Finset.measurable_sum _ fun i _ ↦ (hg'_meas j hj).comp (measurable_pi_apply i)
  have hlhs_eq : ∫ q, Real.exp (γ * Z' q) ∂(Measure.pi μ') =
      ∫ x, Real.exp (γ * Z x) ∂(Measure.pi μ) := by
    rw [← hΦ_mp.map_eq, integral_map hΦ_meas.aemeasurable
      ((hZ'_meas.const_mul γ).exp).aestronglyMeasurable]
  let R' : (Fin n → Fin n × S) → ℝ := fun q ↦
    J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ p, (g' j p) ^ 2 ∂(μ' i)) + c₂ * ∑ i, g' j (q i))
  have hR'_meas : Measurable R' :=
    measurable_finset_sup'_aux J hJ fun j hj ↦
      measurable_const.add <| measurable_const.mul <|
        Finset.measurable_sum _ fun i _ ↦ (hg'_meas j hj).comp (measurable_pi_apply i)
  have hR'_comp : ∀ x, R' (Φ x) = J.sup' hJ
      (fun j ↦ c₁ * (∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) + c₂ * ∑ i, g j i (x i)) := fun x ↦ by
    refine Finset.sup'_congr hJ rfl fun j hj ↦ ?_
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hg'_int_sq j hj i
  have hrhs_eq : ∫ q, R' q ∂(Measure.pi μ') =
      ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) +
        c₂ * ∑ i, g j i (x i)) ∂(Measure.pi μ) := by
    rw [← hΦ_mp.map_eq, integral_map hΦ_meas.aemeasurable hR'_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hR'_comp)
  have hZ_meas : Measurable Z :=
    measurable_finset_sup'_aux J hJ fun j hj ↦
      Finset.measurable_sum _ fun i _ ↦ (hg j hj i).comp (measurable_pi_apply i)
  have hZ_bdd : ∀ x, |Z x| ≤ n :=
    abs_finset_sup'_le_const_aux J hJ fun j hj y ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hbound j hj i (y i)).trans (by simp)
  have hZ_int : Integrable Z (Measure.pi μ) := integrable_of_abs_le_aux hZ_meas hZ_bdd
  have hR_int : Integrable (fun x ↦ J.sup' hJ
      (fun j ↦ c₁ * (∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) +
        c₂ * ∑ i, g j i (x i))) (Measure.pi μ) := by
    refine integrable_of_abs_le_aux
      (measurable_finset_sup'_aux J hJ fun j hj ↦ measurable_const.add <|
        measurable_const.mul <| Finset.measurable_sum _ fun i _ ↦
          (hg j hj i).comp (measurable_pi_apply i))
      (abs_finset_sup'_le_aux J hJ
        (b := fun j ↦ |c₁ * ∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)| + |c₂| * n) fun j hj x ↦ ?_)
    have hsum_abs : |∑ i, g j i (x i)| ≤ n :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hbound j hj i (x i)).trans (by simp)
    have h1 := abs_add_le (c₁ * ∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) (c₂ * ∑ i, g j i (x i))
    rw [abs_mul c₂] at h1
    nlinarith [abs_nonneg c₂]
  have hrhs_le : ∫ x, J.sup' hJ
      (fun j ↦ c₁ * (∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) + c₂ * ∑ i, g j i (x i)) ∂(Measure.pi μ) ≤
      c₁ * σsq + c₂ * ∫ x, Z x ∂(Measure.pi μ) := by
    have hmono : ∫ x, J.sup' hJ
        (fun j ↦ c₁ * (∑ i, ∫ y, (g j i y) ^ 2 ∂(μ i)) + c₂ * ∑ i, g j i (x i)) ∂(Measure.pi μ) ≤
        ∫ x, (c₁ * σsq + c₂ * Z x) ∂(Measure.pi μ) :=
      integral_mono hR_int ((integrable_const (c₁ * σsq)).add (hZ_int.const_mul c₂)) fun x ↦
        Finset.sup'_le hJ _ fun j hj ↦ add_le_add
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ ∑ i, ∫ y, (g k i y) ^ 2 ∂(μ i)) hj) hc₁0)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, g k i (x i)) hj) hc₂0)
    rwa [integral_add (integrable_const _) (hZ_int.const_mul c₂), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hmono
  change Real.log (∫ q, Real.exp (γ * Z' q) ∂(Measure.pi μ')) ≤ γ * ∫ q, R' q ∂(Measure.pi μ')
    at hdual
  rw [hlhs_eq, hrhs_eq] at hdual
  have hmul := mul_le_mul_of_nonneg_left hrhs_le hγ_pos.le
  have halg : γ * (c₁ * σsq + c₂ * ∫ x, Z x ∂(Measure.pi μ)) =
      γ * (∫ x, Z x ∂(Measure.pi μ)) +
        (2 * (∫ x, Z x ∂(Measure.pi μ)) + σsq) * bennettPhi γ := by
    dsimp only [c₁, c₂]
    calc
      γ * ((bennettPhi γ / γ) * σsq + (1 + 2 * (bennettPhi γ / γ)) * ∫ x, Z x ∂(Measure.pi μ))
        = γ * (∫ x, Z x ∂(Measure.pi μ)) +
            (2 * (∫ x, Z x ∂(Measure.pi μ)) + σsq) * (γ * (bennettPhi γ / γ)) := by ring
      _ = γ * (∫ x, Z x ∂(Measure.pi μ)) +
            (2 * (∫ x, Z x ∂(Measure.pi μ)) + σsq) * bennettPhi γ := by
          rw [mul_div_cancel₀ _ hγ_pos.ne']
  linarith

end Helpers

/-! ### 3. Bousquet's Logarithmic MGF Bound for Non-Identically Distributed Sums -/

/-- **Bousquet's logarithmic moment-generating function bound** for non-identically distributed
coordinate observables `f : ι → Fin n → S → ℝ` on `Measure.pi μ`: if each `f j i` is measurable,
mean-zero under `μ i`, and uniformly bounded by `B > 0`, then for every `lam ≥ 0`,
`log (∫ x, exp (lam * Z x) ∂Measure.pi μ) ≤ lam * E[Z] + ((2 / B) * E[Z] + σsq / B ^ 2) *
bennettPhi (B * lam)`. -/
theorem log_integral_exp_finset_sup'_sum_le_bousquet {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {n : ℕ} (μ : Fin n → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] {f : ι → Fin n → S → ℝ}
    (hf : ∀ j ∈ J, ∀ i, Measurable (f j i)) {B lam : ℝ} (hB : 0 < B) (hlam : 0 ≤ lam)
    (hbound : ∀ j ∈ J, ∀ i x, |f j i x| ≤ B)
    (hmean : ∀ j ∈ J, ∀ i, ∫ y, f j i y ∂(μ i) = 0) :
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, f j i (x i))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (f j i y) ^ 2 ∂(μ i))
    Real.log (∫ x, Real.exp (lam * Z x) ∂(Measure.pi μ)) ≤
      lam * (∫ x, Z x ∂(Measure.pi μ)) +
        ((2 / B) * (∫ x, Z x ∂(Measure.pi μ)) + σsq / B ^ 2) * bennettPhi (B * lam) := by
  intro Z σsq
  let g : ι → Fin n → S → ℝ := fun j i y ↦ f j i y / B
  have hg_meas : ∀ j ∈ J, ∀ i, Measurable (g j i) := fun j hj i ↦ (hf j hj i).div_const B
  have hg_bound : ∀ j ∈ J, ∀ i y, |g j i y| ≤ 1 := fun j hj i y ↦ by
    dsimp only [g]
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hbound j hj i y
  have hg_mean : ∀ j ∈ J, ∀ i, ∫ y, g j i y ∂(μ i) = 0 := fun j hj i ↦ by
    dsimp only [g]
    rw [integral_div, hmean j hj i, zero_div]
  let Zg : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, g j i (x i))
  let σg : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (g j i y) ^ 2 ∂(μ i))
  have hunit := log_integral_exp_finset_sup'_sum_le_unit J hJ μ hg_meas hg_bound hg_mean
    (γ := B * lam) (mul_nonneg hB.le hlam)
  have hZ_eq : ∀ x, Z x = B * Zg x := fun x ↦ by
    dsimp only [Z, Zg, g]
    rw [mul_finset_sup'_aux J hJ hB.le]
    refine Finset.sup'_congr hJ rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ hB.ne').symm
  have hEZ_eq : ∫ x, Z x ∂(Measure.pi μ) = B * ∫ x, Zg x ∂(Measure.pi μ) := by
    simp_rw [hZ_eq, integral_const_mul]
  have hσ_eq : σsq = B ^ 2 * σg := by
    dsimp only [σsq, σg, g]
    rw [mul_finset_sup'_aux J hJ (sq_nonneg B)]
    refine Finset.sup'_congr hJ rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : (fun y ↦ (f j i y / B) ^ 2) = fun y ↦ (f j i y) ^ 2 / B ^ 2 :=
      funext fun y ↦ div_pow _ _ 2
    rw [hsq, integral_div, mul_div_cancel₀ _ (pow_ne_zero 2 hB.ne')]
  have hexp_eq : ∀ x, lam * Z x = (B * lam) * Zg x := fun x ↦ by rw [hZ_eq x]; ring
  simp_rw [hexp_eq]
  refine hunit.trans_eq ?_
  dsimp only [Zg, σg] at hEZ_eq hσ_eq ⊢
  rw [hEZ_eq, hσ_eq]
  have hB_ne : B ≠ 0 := hB.ne'
  field_simp [hB_ne]

/-- **Division-free quadratic Bousquet logarithmic MGF bound**: valid for all `B ≥ 0` (including
`B = 0`) and all `lam ≥ 0`, obtained from `log_integral_exp_finset_sup'_sum_le_bousquet` via
`bennettPhi u ≤ u ^ 2 * exp u / 2`. -/
theorem log_integral_exp_finset_sup'_sum_le_bousquet_quad {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {n : ℕ} (μ : Fin n → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] {f : ι → Fin n → S → ℝ}
    (hf : ∀ j ∈ J, ∀ i, Measurable (f j i)) {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam)
    (hbound : ∀ j ∈ J, ∀ i x, |f j i x| ≤ B)
    (hmean : ∀ j ∈ J, ∀ i, ∫ y, f j i y ∂(μ i) = 0) :
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, f j i (x i))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (f j i y) ^ 2 ∂(μ i))
    Real.log (∫ x, Real.exp (lam * Z x) ∂(Measure.pi μ)) ≤
      lam * (∫ x, Z x ∂(Measure.pi μ)) +
        (lam ^ 2 * Real.exp (B * lam) / 2) * (2 * B * (∫ x, Z x ∂(Measure.pi μ)) + σsq) := by
  intro Z σsq
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hf0 : ∀ j ∈ J, ∀ i y, f j i y = 0 := fun j hj i y ↦
      abs_nonpos_iff.mp (hbound j hj i y)
    have hZ0 : ∀ x, Z x = 0 := fun x ↦ le_antisymm
      (Finset.sup'_le hJ _ fun j hj ↦ by simp [hf0 j hj])
      (by
        obtain ⟨j₀, hj₀⟩ := hJ
        exact (by simp [hf0 j₀ hj₀] : (0 : ℝ) ≤ ∑ i, f j₀ i (x i)).trans
          (Finset.le_sup' (fun j ↦ ∑ i, f j i (x i)) hj₀))
    have hσ0 : σsq = 0 := le_antisymm
      (Finset.sup'_le hJ _ fun j hj ↦ by simp [hf0 j hj])
      (by
        obtain ⟨j₀, hj₀⟩ := hJ
        exact (by simp [hf0 j₀ hj₀] : (0 : ℝ) ≤ ∑ i, ∫ y, (f j₀ i y) ^ 2 ∂(μ i)).trans
          (Finset.le_sup' (fun j ↦ ∑ i, ∫ y, (f j i y) ^ 2 ∂(μ i)) hj₀))
    simp [hZ0, hσ0]
  · have hbous := log_integral_exp_finset_sup'_sum_le_bousquet J hJ μ hf hB_pos hlam hbound hmean
    dsimp only at hbous
    have hEZ_nn : 0 ≤ ∫ x, Z x ∂(Measure.pi μ) := by
      rcases hJ with ⟨j₀, hj₀⟩
      have hJ' : J.Nonempty := ⟨j₀, hj₀⟩
      have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → S ↦ f j₀ i (x i)) (Measure.pi μ) :=
        fun i ↦ integrable_of_abs_le_aux ((hf j₀ hj₀ i).comp (measurable_pi_apply i))
          fun x ↦ hbound j₀ hj₀ i (x i)
      have hZ_int : Integrable Z (Measure.pi μ) :=
        integrable_of_abs_le_aux
          (measurable_finset_sup'_aux J hJ' fun j hj ↦
            Finset.measurable_sum _ fun i _ ↦ (hf j hj i).comp (measurable_pi_apply i))
          (C := (n : ℝ) * B) <| abs_finset_sup'_le_const_aux J hJ' fun j hj y ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun i _ ↦ hbound j hj i (y i)).trans (by simp)
      have h0 : ∫ x, (∑ i, f j₀ i (x i)) ∂(Measure.pi μ) = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ hcoord i]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmp := measurePreserving_eval μ i
        rw [← hmean j₀ hj₀ i, ← hmp.map_eq,
          integral_map hmp.measurable.aemeasurable (hf j₀ hj₀ i).aestronglyMeasurable]
      rw [← h0]
      exact integral_mono (integrable_finsetSum _ fun i _ ↦ hcoord i) hZ_int
        fun x ↦ Finset.le_sup' (fun j ↦ ∑ i, f j i (x i)) hj₀
    have hσ_nn : 0 ≤ σsq := by
      rcases hJ with ⟨j₀, hj₀⟩
      exact (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
        (Finset.le_sup' (fun j ↦ ∑ i, ∫ y, (f j i y) ^ 2 ∂(μ i)) hj₀)
    have hcoef_nn : 0 ≤ (2 / B) * (∫ x, Z x ∂(Measure.pi μ)) + σsq / B ^ 2 := by positivity
    have hphi := bennettPhi_le_sq_mul_exp_div_two (mul_nonneg hB_pos.le hlam)
    refine hbous.trans ?_
    calc
      lam * (∫ x, Z x ∂(Measure.pi μ)) +
          ((2 / B) * (∫ x, Z x ∂(Measure.pi μ)) + σsq / B ^ 2) * bennettPhi (B * lam)
        ≤ lam * (∫ x, Z x ∂(Measure.pi μ)) +
            ((2 / B) * (∫ x, Z x ∂(Measure.pi μ)) + σsq / B ^ 2) *
              ((B * lam) ^ 2 * Real.exp (B * lam) / 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hphi hcoef_nn) _
      _ = lam * (∫ x, Z x ∂(Measure.pi μ)) +
            (lam ^ 2 * Real.exp (B * lam) / 2) *
              (2 * B * (∫ x, Z x ∂(Measure.pi μ)) + σsq) := by
          have hB_ne : B ≠ 0 := hB_pos.ne'
          field_simp [hB_ne]

/-! ### 4. Specializations to Rademacher Multiplier Sums -/

section RademacherSpecialization

private lemma rademacher_coord_props {ι : Type*} (J : Finset ι) {n : ℕ} {a : ι → Fin n → ℝ}
    {B : ℝ} (hbound : ∀ j ∈ J, ∀ i, |a j i| ≤ B) :
    let clip : ℝ → ℝ := fun ε ↦ max (-1) (min 1 ε)
    let f : ι → Fin n → ℝ → ℝ := fun j i ε ↦ clip ε * a j i
    let μ : Fin n → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    (∀ j ∈ J, ∀ i, Measurable (f j i)) ∧
    (∀ j ∈ J, ∀ i ε, |f j i ε| ≤ B) ∧
    (∀ j ∈ J, ∀ i, ∫ ε, f j i ε ∂(μ i) = 0) ∧
    (∀ j ∈ J, ∀ i, ∫ ε, (f j i ε) ^ 2 ∂(μ i) = (a j i) ^ 2) ∧
    (∀ᵐ x ∂(Measure.pi μ), ∀ j ∈ J, ∀ i, f j i (x i) = x i * a j i) := by
  intro clip f μ
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hclip_abs : ∀ ε, |clip ε| ≤ 1 := fun ε ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun j _ i ↦ hclip_meas.mul measurable_const, fun j hj i ε ↦ ?_, fun j _ i ↦ ?_,
    fun j _ i ↦ ?_, ?_⟩
  · rw [abs_mul]
    calc
      |clip ε| * |a j i| ≤ 1 * B :=
        mul_le_mul (hclip_abs ε) (hbound j hj i) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  · dsimp only [f, μ]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num [clip]
  · dsimp only [f, μ]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num [clip]
    ring
  · have hae_all : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi μ), ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
      rw [eventually_all]
      intro i
      exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measurePreserving_eval μ i).map_eq
    filter_upwards [hae_all] with x hx j _ i
    rcases hx i with h1 | hneg1
    · simp [f, clip, h1]
    · simp [f, clip, hneg1]

/-- **Bousquet's logarithmic MGF bound for Rademacher multiplier sums** (`0 < B`, `0 ≤ lam`):
for deterministic weights `a : ι → Fin n → ℝ` with `|a j i| ≤ B` on `j ∈ J`, the Rademacher
supremum `Z ε = J.sup' hJ (fun j ↦ ∑ i, ε i * a j i)` under
`Measure.pi (fun _ ↦ rademacherMeasure)` satisfies Bousquet's logarithmic MGF inequality with weak
variance `J.sup' hJ (fun j ↦ ∑ i, a j i ^ 2)`. -/
theorem log_integral_exp_finset_sup'_rademacher_le_bousquet {ι : Type*}
    (J : Finset ι) (hJ : J.Nonempty) {n : ℕ} {a : ι → Fin n → ℝ}
    {B lam : ℝ} (hB : 0 < B) (hlam : 0 ≤ lam) (hbound : ∀ j ∈ J, ∀ i, |a j i| ≤ B) :
    let μ : Fin n → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    let Z : (Fin n → ℝ) → ℝ := fun ε ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, ε i * a j i)
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, (a j i) ^ 2)
    Real.log (∫ ε, Real.exp (lam * Z ε) ∂(Measure.pi μ)) ≤
      lam * (∫ ε, Z ε ∂(Measure.pi μ)) +
        ((2 / B) * (∫ ε, Z ε ∂(Measure.pi μ)) + σsq / B ^ 2) * bennettPhi (B * lam) := by
  intro μ Z σsq
  obtain ⟨hf_meas, hf_bdd, hf_mean, hf_sq, hae_eq⟩ := rademacher_coord_props J hbound
  let f : ι → Fin n → ℝ → ℝ := fun j i ε ↦ max (-1) (min 1 ε) * a j i
  let Zf : (Fin n → ℝ) → ℝ := fun ε ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, f j i (ε i))
  have hZ_ae : Zf =ᵐ[Measure.pi μ] Z := by
    filter_upwards [hae_eq] with ε hε
    exact Finset.sup'_congr hJ rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ hε j hj i
  have hexp_ae : (fun ε ↦ Real.exp (lam * Zf ε)) =ᵐ[Measure.pi μ] fun ε ↦ Real.exp (lam * Z ε) :=
    hZ_ae.mono fun ε hε ↦ congrArg (fun t ↦ Real.exp (lam * t)) hε
  have hσ_eq : J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (f j i y) ^ 2 ∂(μ i)) = σsq :=
    Finset.sup'_congr hJ rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ hf_sq j hj i
  have hb := log_integral_exp_finset_sup'_sum_le_bousquet J hJ μ hf_meas hB hlam hf_bdd hf_mean
  dsimp only at hb
  rwa [integral_congr_ae hexp_ae, integral_congr_ae hZ_ae, hσ_eq] at hb

/-- **Division-free quadratic Bousquet logarithmic MGF bound for Rademacher multiplier sums**:
valid for all `B ≥ 0` (including `B = 0`) and all `lam ≥ 0`. -/
theorem log_integral_exp_finset_sup'_rademacher_le_bousquet_quad {ι : Type*}
    (J : Finset ι) (hJ : J.Nonempty) {n : ℕ} {a : ι → Fin n → ℝ}
    {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hbound : ∀ j ∈ J, ∀ i, |a j i| ≤ B) :
    let μ : Fin n → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    let Z : (Fin n → ℝ) → ℝ := fun ε ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, ε i * a j i)
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, (a j i) ^ 2)
    Real.log (∫ ε, Real.exp (lam * Z ε) ∂(Measure.pi μ)) ≤
      lam * (∫ ε, Z ε ∂(Measure.pi μ)) +
        (lam ^ 2 * Real.exp (B * lam) / 2) * (2 * B * (∫ ε, Z ε ∂(Measure.pi μ)) + σsq) := by
  intro μ Z σsq
  obtain ⟨hf_meas, hf_bdd, hf_mean, hf_sq, hae_eq⟩ := rademacher_coord_props J hbound
  let f : ι → Fin n → ℝ → ℝ := fun j i ε ↦ max (-1) (min 1 ε) * a j i
  let Zf : (Fin n → ℝ) → ℝ := fun ε ↦ J.sup' hJ (fun j ↦ ∑ i : Fin n, f j i (ε i))
  have hZ_ae : Zf =ᵐ[Measure.pi μ] Z := by
    filter_upwards [hae_eq] with ε hε
    exact Finset.sup'_congr hJ rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ hε j hj i
  have hexp_ae : (fun ε ↦ Real.exp (lam * Zf ε)) =ᵐ[Measure.pi μ] fun ε ↦ Real.exp (lam * Z ε) :=
    hZ_ae.mono fun ε hε ↦ congrArg (fun t ↦ Real.exp (lam * t)) hε
  have hσ_eq : J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ y, (f j i y) ^ 2 ∂(μ i)) = σsq :=
    Finset.sup'_congr hJ rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ hf_sq j hj i
  have hb :=
    log_integral_exp_finset_sup'_sum_le_bousquet_quad J hJ μ hf_meas hB hlam hf_bdd hf_mean
  dsimp only at hb
  rwa [integral_congr_ae hexp_ae, integral_congr_ae hZ_ae, hσ_eq] at hb

end RademacherSpecialization

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: on the two-coordinate Rademacher space with non-identical coordinate
weights `a b 0 = ±1`, `a b 1 = ±(1 / 2)` (`b : Bool`), the variance proxy `σsq = 5 / 4` and the
expected supremum `E[Z]` are strictly positive, and Bousquet's logarithmic MGF bound holds at
`B = 1` and `lam = 1`. -/
theorem exists_nontrivial_bousquetMGF_rademacher_witness :
    ∃ (J : Finset Bool) (hJ : J.Nonempty) (a : Bool → Fin 2 → ℝ),
      (∀ j ∈ J, ∀ i, |a j i| ≤ (1 : ℝ)) ∧
      J.sup' hJ (fun j ↦ ∑ i : Fin 2, (a j i) ^ 2) = 5 / 4 ∧
      0 < ∫ ε, J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i)
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      Real.log (∫ ε, Real.exp (J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i))
          ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) ≤
        (∫ ε, J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i)
          ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) +
          (2 * (∫ ε, J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i)
            ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) + 5 / 4) *
            bennettPhi 1 := by
  let J : Finset Bool := Finset.univ
  have hJ : J.Nonempty := Finset.univ_nonempty
  let a : Bool → Fin 2 → ℝ := fun b i ↦
    if b then (if i = 0 then 1 else 1 / 2) else (if i = 0 then -1 else -(1 / 2))
  have hbound : ∀ j ∈ J, ∀ i, |a j i| ≤ (1 : ℝ) := fun j _ i ↦ by
    fin_cases i <;> cases j <;> norm_num [a]
  have hσ : J.sup' hJ (fun j ↦ ∑ i : Fin 2, (a j i) ^ 2) = 5 / 4 := by
    have hval : ∀ j : Bool, ∑ i : Fin 2, (a j i) ^ 2 = 5 / 4 := fun j ↦ by
      rw [Fin.sum_univ_two]
      cases j <;> norm_num [a]
    simp [hval]
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hZ_pos : 0 < ∫ ε, J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i) ∂μ := by
    have hae0 : ∀ᵐ ε : Fin 2 → ℝ ∂μ, ε 0 = 1 ∨ ε 0 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measurePreserving_eval ν 0).map_eq
    have hae1 : ∀ᵐ ε : Fin 2 → ℝ ∂μ, ε 1 = 1 ∨ ε 1 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measurePreserving_eval ν 1).map_eq
    have hge_half : ∀ᵐ ε : Fin 2 → ℝ ∂μ,
        (1 / 2 : ℝ) ≤ J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i) := by
      filter_upwards [hae0, hae1] with ε h0 h1
      have hsup : J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i) =
          max (∑ i : Fin 2, ε i * a false i) (∑ i : Fin 2, ε i * a true i) := by
        apply le_antisymm
        · refine Finset.sup'_le hJ _ fun j _ ↦ ?_
          cases j
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le
            (Finset.le_sup' (fun j ↦ ∑ i : Fin 2, ε i * a j i) (Finset.mem_univ false))
            (Finset.le_sup' (fun j ↦ ∑ i : Fin 2, ε i * a j i) (Finset.mem_univ true))
      rw [hsup, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> norm_num [a, h0, h1]
    have hZ_int : Integrable
        (fun ε : Fin 2 → ℝ ↦ J.sup' hJ (fun j ↦ ∑ i : Fin 2, ε i * a j i)) μ := by
      let clip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
      have hclip_meas : Measurable clip :=
        measurable_const.max (measurable_const.min measurable_id)
      let Zc : (Fin 2 → ℝ) → ℝ := fun ε ↦
        J.sup' hJ (fun j ↦ ∑ i : Fin 2, clip (ε i) * a j i)
      have hZc_int : Integrable Zc μ :=
        integrable_of_abs_le_aux
          (measurable_finset_sup'_aux J hJ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
            (hclip_meas.comp (measurable_pi_apply i)).mul measurable_const)
          (C := 2) <| abs_finset_sup'_le_const_aux J hJ fun j hj y ↦ by
            rw [Fin.sum_univ_two]
            have hc0 : |clip (y 0)| ≤ 1 :=
              abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
            have hc1 : |clip (y 1)| ≤ 1 :=
              abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
            have hb0 := hbound j hj 0
            have hb1 := hbound j hj 1
            have hp0 : |clip (y 0) * a j 0| ≤ 1 := by
              rw [abs_mul]; nlinarith [abs_nonneg (clip (y 0)), abs_nonneg (a j 0)]
            have hp1 : |clip (y 1) * a j 1| ≤ 1 := by
              rw [abs_mul]; nlinarith [abs_nonneg (clip (y 1)), abs_nonneg (a j 1)]
            linarith [abs_add_le (clip (y 0) * a j 0) (clip (y 1) * a j 1)]
      refine hZc_int.congr ?_
      filter_upwards [hae0, hae1] with ε h0 h1
      refine Finset.sup'_congr hJ rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [clip, h0, h1]
    have hle := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hZ_int hge_half
    rw [integral_const, probReal_univ, one_smul] at hle
    linarith
  refine ⟨J, hJ, a, hbound, hσ, hZ_pos, ?_⟩
  have hb :=
    log_integral_exp_finset_sup'_rademacher_le_bousquet J hJ zero_lt_one zero_le_one hbound
  dsimp only at hb
  rw [hσ] at hb
  simpa only [one_mul, mul_one, div_one, one_pow] using hb

/-- **Sharpness witness (necessity of the zero-mean hypothesis)**: if the centeredness assumption
`hmean` is omitted, Bousquet's logarithmic MGF bound fails even for `n = 1`, `|J| = 1`, `B = 1`,
and `lam = 1` (taking the constant non-centered function `f false 0 _ = -1` under `dirac 1`). -/
theorem not_bousquetMGF_without_zero_mean :
    ∃ (J : Finset Bool) (hJ : J.Nonempty) (μ : Fin 1 → Measure ℝ)
      (_ : ∀ i, IsProbabilityMeasure (μ i)) (f : Bool → Fin 1 → ℝ → ℝ) (B lam : ℝ),
      0 < B ∧ 0 < lam ∧
      (∀ j ∈ J, ∀ i, Measurable (f j i)) ∧
      (∀ j ∈ J, ∀ i x, |f j i x| ≤ B) ∧
      Real.log (∫ x, Real.exp (lam * J.sup' hJ (fun j ↦ ∑ i : Fin 1, f j i (x i)))
          ∂(Measure.pi μ)) >
        lam * (∫ x, J.sup' hJ (fun j ↦ ∑ i : Fin 1, f j i (x i)) ∂(Measure.pi μ)) +
          ((2 / B) * (∫ x, J.sup' hJ (fun j ↦ ∑ i : Fin 1, f j i (x i)) ∂(Measure.pi μ)) +
            (J.sup' hJ (fun j ↦ ∑ i : Fin 1, ∫ y, (f j i y) ^ 2 ∂(μ i))) / B ^ 2) *
            bennettPhi (B * lam) := by
  let J : Finset Bool := {false}
  have hJ : J.Nonempty := Finset.singleton_nonempty false
  let μ : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac (1 : ℝ)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ inferInstance
  let f : Bool → Fin 1 → ℝ → ℝ := fun _ _ _ ↦ -1
  refine ⟨J, hJ, μ, hprob, f, 1, 1, zero_lt_one, zero_lt_one,
    fun _ _ _ ↦ measurable_const, fun _ _ _ _ ↦ by norm_num [f], ?_⟩
  have hZ : ∀ x : Fin 1 → ℝ, J.sup' hJ (fun j ↦ ∑ i : Fin 1, f j i (x i)) = -1 := fun x ↦ by
    simp [J, f]
  have hσ : J.sup' hJ (fun j ↦ ∑ i : Fin 1, ∫ y, (f j i y) ^ 2 ∂(μ i)) = 1 := by
    simp [J, f, μ]
  simp_rw [hZ, hσ]
  simp only [mul_neg, mul_one, integral_const, probReal_univ, one_smul, Real.log_exp,
    div_one, one_pow]
  have hphi_pos : 0 < bennettPhi 1 := bennettPhi_pos one_ne_zero
  linarith

end Witnesses

end ProbabilityTheory

end
