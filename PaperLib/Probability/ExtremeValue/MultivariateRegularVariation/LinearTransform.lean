module

public import PaperLib.Probability.ExtremeValue.MultivariateRegularVariation.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib

import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Multivariate Regular Variation for Linear Transformations of I.I.D. Heavy-Tailed Vectors

Multivariate regular variation, exact atomic spectral measure, and finite linear-combination tail
equivalence for linear images `Z ω i = ∑ u, A i u * ξ u ω` of finite i.i.d. regularly varying
random variables on sup-norm space `ι → ℝ`.

## Main declarations

- `ProbabilityTheory.linearSpectralMeasure`, `ProbabilityTheory.linearSpectralMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_linearSpectralMeasure`,
  `ProbabilityTheory.integral_linearSpectralMeasure`: atomic spectral measure on
  `Metric.sphere (0 : ι → ℝ) 1` associated to a matrix `A : ι → κ → ℝ`, index `α`, and upper
  tail weight `p ∈ [0, 1]`.
- `ProbabilityTheory.tendsto_prob_norm_linear_iid_div`,
  `ProbabilityTheory.isPiMultivariateRegularlyVarying_linear_iid`,
  `ProbabilityTheory.tendsto_prob_linear_sum_iid_div`: norm tail equivalence, multivariate regular
  variation with spectral measure `linearSpectralMeasure A α p`, and one-dimensional finite
  linear-combination tail equivalence.
- `ProbabilityTheory.isPiMultivariateRegularlyVarying_pareto_pi`: explicit two-dimensional
  independent Pareto witness with spectral measure `(1 / 2) δ_{(1, 0)} + (1 / 2) δ_{(0, 1)}`.

## Source correspondence

- S. I. Resnick, *Extreme Values, Regular Variation and Point Processes*, Springer, 1987, Ch. 5.
- P. Embrechts, C. Klüppelberg, T. Mikosch, *Modelling Extremal Events*, Springer, 1997,
  Appendix A3.3 (Lemma A3.26).

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Linear Transformations of I.I.D. Regularly Varying Vectors -/

section LinearIID

private lemma ae_eq_set_of_ae_eq_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (h_ae : X₁ =ᵐ[P] X₂) (s : ℝ) :
    {ω | s < X₁ ω} =ᵐ[P] {ω | s < X₂ ω} :=
  h_ae.mono fun _ hω ↦ by simp [hω]

/-- Explicit atomic spectral measure on `Metric.sphere (0 : ι → ℝ) 1` associated to a matrix
`A : ι → κ → ℝ`, tail index `α` (intended for `0 < α`, where zero columns carry weight `0`),
and positive tail weight `p ∈ [0, 1]`. -/
def linearSpectralMeasure {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (α p : ℝ) : Measure (Metric.sphere (0 : ι → ℝ) 1) :=
  let c : κ → ι → ℝ := fun u i ↦ A i u
  let W : ℝ := ∑ u : κ, ‖c u‖ ^ α
  (ENNReal.ofReal W)⁻¹ • ∑ u : κ, ENNReal.ofReal (‖c u‖ ^ α) •
    (ENNReal.ofReal p • Measure.dirac (unitSphereProj ι (c u)) +
      ENNReal.ofReal (1 - p) • Measure.dirac (unitSphereProj ι (-c u)))

/-- Definitional unfolding of `linearSpectralMeasure`. -/
lemma linearSpectralMeasure_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (α p : ℝ) :
    linearSpectralMeasure A α p =
      (ENNReal.ofReal (∑ u : κ, ‖fun i ↦ A i u‖ ^ α))⁻¹ •
        ∑ u : κ, ENNReal.ofReal (‖fun i ↦ A i u‖ ^ α) •
          (ENNReal.ofReal p • Measure.dirac (unitSphereProj ι (fun i ↦ A i u)) +
            ENNReal.ofReal (1 - p) • Measure.dirac (unitSphereProj ι (-fun i ↦ A i u))) := rfl

private lemma linearSpectralMeasure_total_pos {ι κ : Type*} [Fintype ι]
    [Fintype κ] {A : ι → κ → ℝ} (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0) (α : ℝ) :
    0 < ∑ u : κ, ‖fun i ↦ A i u‖ ^ α := by
  obtain ⟨u, hu⟩ := hA
  exact Finset.sum_pos' (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) α)
    ⟨u, Finset.mem_univ u, Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) α⟩

/-- When `A` has a nonzero column and `p ∈ [0, 1]`, `linearSpectralMeasure A α p` is a
probability measure on the unit sphere. -/
theorem isProbabilityMeasure_linearSpectralMeasure {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {A : ι → κ → ℝ} (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0)
    (α : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (linearSpectralMeasure A α p) := by
  refine ⟨?_⟩
  rw [linearSpectralMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  have hW_pos : 0 < ∑ u : κ, ‖fun i ↦ A i u‖ ^ α := linearSpectralMeasure_total_pos hA α
  have hp_sum : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
  simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
    mul_one, hp_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Real.rpow_nonneg (norm_nonneg _) α)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hW_pos).ne' ENNReal.ofReal_ne_top

/-- Exact integral formula for `linearSpectralMeasure A α p`. -/
theorem integral_linearSpectralMeasure {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : ι → κ → ℝ} (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0)
    (α : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : Metric.sphere (0 : ι → ℝ) 1 → ℝ) :
    ∫ θ, f θ ∂(linearSpectralMeasure A α p) =
      (∑ u : κ, ‖fun i ↦ A i u‖ ^ α)⁻¹ *
        ∑ u : κ, ‖fun i ↦ A i u‖ ^ α *
          (p * f (unitSphereProj ι (fun i ↦ A i u)) +
            (1 - p) * f (unitSphereProj ι (-fun i ↦ A i u))) := by
  have hW_pos : 0 < ∑ u : κ, ‖fun i ↦ A i u‖ ^ α := linearSpectralMeasure_total_pos hA α
  have h_int_u : ∀ u : κ, Integrable f
      (ENNReal.ofReal (‖fun i ↦ A i u‖ ^ α) •
        (ENNReal.ofReal p • Measure.dirac (unitSphereProj ι (fun i ↦ A i u)) +
          ENNReal.ofReal (1 - p) • Measure.dirac (unitSphereProj ι (-fun i ↦ A i u)))) :=
    fun u ↦ (Integrable.add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).smul_measure
        ENNReal.ofReal_ne_top
  rw [linearSpectralMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hW_pos.le, smul_eq_mul,
    integral_finsetSum_measure (fun u _ ↦ h_int_u u)]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) α),
    smul_eq_mul, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    smul_eq_mul, smul_eq_mul]

private lemma tendsto_measureReal_abs_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    Tendsto (fun t : ℝ ↦ P.real {ω | t < |X ω|}) atTop (𝓝 0) := by
  have h_abs_meas : Measurable (fun ω ↦ |X ω|) := continuous_abs.measurable.comp hX
  have h_inter : (⋂ n : ℕ, {ω | (n : ℝ) < |X ω|}) = ∅ := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge |X ω|
  have h_empty_meas : P (⋂ n : ℕ, {ω | (n : ℝ) < |X ω|}) = 0 := by rw [h_inter, measure_empty]
  have h_nat : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ) < |X ω|}) atTop (𝓝 0) := by
    rw [← h_empty_meas]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_lt measurable_const h_abs_meas).nullMeasurableSet)
      (fun m n hmn ω (hω : (n : ℝ) < |X ω|) ↦
        lt_of_le_of_lt (by exact_mod_cast hmn) hω) ⟨0, measure_ne_top P _⟩
  have h_nat_real : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|}) atTop (𝓝 0) := by
    have h_comp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_nat
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] using h_comp
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_nat_real ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have h_mono : P.real {ω | t < |X ω|} ≤ P.real {ω | (N : ℝ) < |X ω|} :=
    measureReal_mono fun ω hω ↦ ht.trans_lt hω
  have hN_bd := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN_bd ⊢
  exact h_mono.trans_lt hN_bd

private lemma tendsto_pair_abs_gt_div_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {α : ℝ}
    (hXY : IndepFun X Y P) (hX : Measurable X) (h_id : IdentDistrib X Y P P)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |X ω|}) (-α))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun t ↦ P.real {ω | c₁ * t < |X ω| ∧ c₂ * t < |Y ω|} / P.real {ω | t < |X ω|})
      atTop (𝓝 0) := by
  have h_eq : ∀ t : ℝ, P.real {ω | c₁ * t < |X ω| ∧ c₂ * t < |Y ω|} =
      P.real {ω | c₁ * t < |X ω|} * P.real {ω | c₂ * t < |X ω|} := fun t ↦ by
    let S₁ : Set ℝ := {z | c₁ * t < |z|}
    let S₂ : Set ℝ := {z | c₂ * t < |z|}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_const continuous_abs.measurable
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_const continuous_abs.measurable
    have h_inter : {ω | c₁ * t < |X ω| ∧ c₂ * t < |Y ω|} = X ⁻¹' S₁ ∩ Y ⁻¹' S₂ := rfl
    have h_meas_eq : P (Y ⁻¹' S₂) = P (X ⁻¹' S₂) := h_id.symm.measure_mem_eq hS₂
    rw [h_inter, measureReal_def, hXY.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂,
      ENNReal.toReal_mul, h_meas_eq, ← measureReal_def, ← measureReal_def]; rfl
  simp_rw [h_eq]
  have h1 := h_rv.tendsto_div hc₁
  have h2 := (tendsto_measureReal_abs_gt_zero (P := P) hX).comp (tendsto_id.const_mul_atTop hc₂)
  have h_prod : Tendsto (fun t : ℝ ↦
      (P.real {ω | c₁ * t < |X ω|} / P.real {ω | t < |X ω|}) * P.real {ω | c₂ * t < |X ω|})
      atTop (𝓝 0) := by simpa only [Function.comp_apply, id_eq, mul_zero] using h1.mul h2
  exact h_prod.congr fun t ↦ by ring

private lemma tendsto_union_pair_abs_gt_div_zero {Ω κ : Type*} [MeasurableSpace Ω] [Finite κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : κ → Ω → ℝ} {u₀ : κ} {α : ℝ}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ u, Measurable (ξ u))
    (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t ↦ P.real {ω | ∃ u v : κ, u ≠ v ∧ η * t < |ξ u ω| ∧ η * t < |ξ v ω|} /
        P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 0) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let pairs : Finset (κ × κ) := Finset.univ.filter fun p : κ × κ ↦ p.1 ≠ p.2
  have h_eq : ∀ t : ℝ, {ω | ∃ u v : κ, u ≠ v ∧ η * t < |ξ u ω| ∧ η * t < |ξ v ω|} =
      ⋃ p ∈ pairs, {ω | η * t < |ξ p.1 ω| ∧ η * t < |ξ p.2 ω|} := by
    intro t; ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ,
      true_and, pairs]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨(u, v), huv, hu, hv⟩,
      fun ⟨p, hp, h1, h2⟩ ↦ ⟨p.1, p.2, hp, h1, h2⟩⟩
  simp_rw [h_eq]
  have h_sum_zero : Tendsto (fun t ↦ ∑ p ∈ pairs,
      P.real {ω | η * t < |ξ p.1 ω| ∧ η * t < |ξ p.2 ω|} / P.real {ω | t < |ξ u₀ ω|})
      atTop (𝓝 0) := by
    have h_term : ∀ p ∈ pairs, Tendsto (fun t ↦
        P.real {ω | η * t < |ξ p.1 ω| ∧ η * t < |ξ p.2 ω|} / P.real {ω | t < |ξ u₀ ω|})
        atTop (𝓝 0) := fun p hp ↦ by
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have h_eq_u₀ : ∀ t : ℝ, P.real {ω | t < |ξ u₀ ω|} = P.real {ω | t < |ξ p.1 ω|} := fun t ↦ by
        have hs : MeasurableSet {z : ℝ | t < |z|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have hm : P {ω | t < |ξ u₀ ω|} = P {ω | t < |ξ p.1 ω|} :=
          (h_ident u₀ p.1).measure_mem_eq hs
        simp [Measure.real, hm]
      have h_rv_p1 : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ p.1 ω|}) (-α) :=
        h_rv.congr (Eventually.of_forall h_eq_u₀)
      simpa only [h_eq_u₀] using tendsto_pair_abs_gt_div_zero (h_indep.indepFun hp_ne)
        (h_meas p.1) (h_ident p.1 p.2) h_rv_p1 hη hη
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum pairs h_term
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_zero ?_ ?_
  · exact Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
  · filter_upwards [h_rv.eventually_pos] with t ht
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le _ _) (LT.lt.le ht)

private lemma tendsto_signed_tail_scaled {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : κ → Ω → ℝ} {u₀ : κ} {α q : ℝ} (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {s : ℝ → Set ℝ} (hs : ∀ r : ℝ, MeasurableSet (s r))
    (h_lim : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω ∈ s t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 q)) (u : κ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t ↦ P.real {ω | ξ u ω ∈ s (a * t)} / P.real {ω | t < |ξ u₀ ω|})
      atTop (𝓝 (a ^ (-α) * q)) := by
  have h_id_eq : ∀ r : ℝ, P.real {ω | ξ u ω ∈ s r} = P.real {ω | ξ u₀ ω ∈ s r} := fun r ↦ by
    have hm : P {ω | ξ u ω ∈ s r} = P {ω | ξ u₀ ω ∈ s r} := (h_ident u u₀).measure_mem_eq (hs r)
    simp [Measure.real, hm]
  simp_rw [h_id_eq]
  have h_prod := (h_lim.comp (tendsto_id.const_mul_atTop ha)).mul (h_rv.tendsto_div ha)
  rw [mul_comm q (a ^ (-α))] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually h_rv.eventually_pos] with t ht
  dsimp only [Function.comp_apply, id_eq] at ht ⊢; field_simp [ht.ne']

private lemma abs_setIntegral_sub_target_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ} {E A B C : Set Ω} (hE : MeasurableSet E)
    (hF_int : IntegrableOn F E P) {L C_f ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hL_bd : |L| ≤ C_f) (h_bd : ∀ ω ∈ E, |F ω - L| ≤ ε₁)
    (h_sub₁ : A \ B ⊆ E) (h_sub₂ : E ⊆ C) (h_sub₃ : A ⊆ C) :
    |∫ ω in E, F ω ∂P - L * P.real A| ≤
      ε₁ * P.real C + C_f * ((P.real C - P.real A) + P.real B) := by
  have hL_int : IntegrableOn (fun _ : Ω ↦ L) E P := integrableOn_const
  have h_diff_int : |∫ ω in E, F ω ∂P - L * P.real E| ≤ ε₁ * P.real E := by
    rw [show ∫ ω in E, F ω ∂P - L * P.real E = ∫ ω in E, (F ω - L) ∂P by
      rw [integral_sub hF_int hL_int, setIntegral_const, smul_eq_mul, mul_comm]]
    calc |∫ ω in E, (F ω - L) ∂P|
        ≤ ∫ ω in E, |F ω - L| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ F ω - L)
      _ ≤ ∫ _ in E, ε₁ ∂P :=
          setIntegral_mono_on (hF_int.sub hL_int).norm integrableOn_const hE h_bd
      _ = ε₁ * P.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h_EA : |P.real E - P.real A| ≤ (P.real C - P.real A) + P.real B := by
    have hE_le_C : P.real E ≤ P.real C := measureReal_mono h_sub₂
    have hA_le_C : P.real A ≤ P.real C := measureReal_mono h_sub₃
    have hA_sub_B : P.real A - P.real B ≤ P.real E := by
      have h1 : P.real A ≤ P.real (A \ B) + P.real B := by
        calc P.real A ≤ P.real ((A \ B) ∪ B) := measureReal_mono (fun ω hω ↦ by
              by_cases hB : ω ∈ B; · exact Or.inr hB
              · exact Or.inl ⟨hω, hB⟩)
          _ ≤ P.real (A \ B) + P.real B := measureReal_union_le (μ := P) _ _
      linarith [measureReal_mono (μ := P) h_sub₁]
    rw [abs_le]
    exact ⟨by linarith [measureReal_nonneg (μ := P) (s := B)],
      by linarith [measureReal_nonneg (μ := P) (s := B)]⟩
  calc |∫ ω in E, F ω ∂P - L * P.real A|
      = |(∫ ω in E, F ω ∂P - L * P.real E) + L * (P.real E - P.real A)| := by congr 1; ring
    _ ≤ |∫ ω in E, F ω ∂P - L * P.real E| + |L * (P.real E - P.real A)| := abs_add_le _ _
    _ ≤ ε₁ * P.real E + |L| * |P.real E - P.real A| := by
        rw [abs_mul]; exact add_le_add h_diff_int le_rfl
    _ ≤ ε₁ * P.real C + C_f * ((P.real C - P.real A) + P.real B) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (measureReal_mono h_sub₂) hε₁) ?_
        exact mul_le_mul hL_bd h_EA (abs_nonneg _) ((abs_nonneg L).trans hL_bd)

private lemma setIntegral_linear_iid_coord_approx {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (c : κ → ι → ℝ) (u : κ) (hu : c u ≠ 0) (f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ δ > 0, ∀ (s : ℝ) (r : ι → ℝ), ‖r‖ < δ * |s| → s ≠ 0 →
      (0 < s → |f (unitSphereProj ι (s • c u + r)) - f (unitSphereProj ι (c u))| ≤ ε₁) ∧
      (s < 0 → |f (unitSphereProj ι (s • c u + r)) - f (unitSphereProj ι (-c u))| ≤ ε₁) := by
  have hf_cont : ContinuousOn (fun v : ι → ℝ ↦ f (unitSphereProj ι v)) ({0}ᶜ) :=
    f.continuous.comp_continuousOn (continuousOn_unitSphereProj ι)
  have hstep : ∀ v : ι → ℝ, v ≠ 0 → ∃ δ > 0, ∀ (a : ℝ) (r : ι → ℝ), 0 < a → ‖r‖ < δ * a →
      |f (unitSphereProj ι (a • v + r)) - f (unitSphereProj ι v)| ≤ ε₁ := fun v hv ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hf_cont.continuousAt (isOpen_compl_singleton.mem_nhds hv)) ε₁ hε₁
    refine ⟨δ, hδ_pos, fun a r ha hr ↦ ?_⟩
    have h_unit : unitSphereProj ι (a • v + r) = unitSphereProj ι (v + a⁻¹ • r) := by
      rw [show a • v + r = a • (v + a⁻¹ • r) by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul], unitSphereProj_smul_of_pos ha]
    have h_dist : dist (v + a⁻¹ • r) v < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha,
        inv_mul_lt_iff₀ ha, mul_comm]; exact hr
    rw [h_unit, ← Real.dist_eq]; exact (hδ h_dist).le
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hstep (c u) hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hstep (-c u) (neg_ne_zero.mpr hu)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s r hr _ ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · exact hδ₁ s r hs (hr.trans_le <| by
      rw [abs_of_pos hs]; exact mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) hs.le)
  · have h_eq : s • c u + r = (-s) • (-c u) + r := by rw [smul_neg, neg_smul, neg_neg]
    rw [h_eq]; exact hδ₂ (-s) r (neg_pos.mpr hs) (hr.trans_le <| by
      rw [abs_of_neg hs]; exact mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) (neg_pos.mpr hs).le)

private lemma linear_iid_term_error_bound
    {F_bar p q₁ q₂ q₃ q₄ qB I_pos I_neg rpow_x C_f ε₁ K ε c₁ c₂ a_lo a_hi α δ_lim δ_B : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (hε₁_pos : 0 < ε₁) (hCf_pos : 0 < C_f)
    (hK_pos : 0 < K) (ht_Fpos : 0 < F_bar) (ht_B : qB ≤ δ_B)
    (h_pos_int : |I_pos - c₁ * q₂| ≤ ε₁ * q₁ + C_f * ((q₁ - q₂) + qB * F_bar))
    (h_neg_int : |I_neg - c₂ * q₄| ≤ ε₁ * q₃ + C_f * ((q₃ - q₄) + qB * F_bar))
    (hc₁ : |c₁| ≤ C_f) (hc₂ : |c₂| ≤ C_f)
    (hp_lo : |q₁ / F_bar - a_lo ^ (-α) * p| < δ_lim)
    (hp_hi : |q₂ / F_bar - a_hi ^ (-α) * p| < δ_lim)
    (hn_lo : |q₃ / F_bar - a_lo ^ (-α) * (1 - p)| < δ_lim)
    (hn_hi : |q₄ / F_bar - a_hi ^ (-α) * (1 - p)| < δ_lim)
    (h_diff_rpow : |a_lo ^ (-α) - a_hi ^ (-α)| ≤ ε / (8 * K * C_f))
    (h_ahi_rpow : |a_hi ^ (-α) - rpow_x| ≤ ε / (16 * K * C_f)) :
    |(I_pos + I_neg) / F_bar - (c₁ * (p * rpow_x) + c₂ * ((1 - p) * rpow_x))| ≤
      ε₁ * a_lo ^ (-α) + 2 * ε₁ * δ_lim +
        C_f * (2 * (ε / (8 * K * C_f)) + 4 * δ_lim + 2 * δ_B) +
        C_f * (2 * δ_lim + 2 * (ε / (16 * K * C_f))) := by
  have h_half : ∀ {I q_lo q_hi c w : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 →
      |I - c * q_hi| ≤ ε₁ * q_lo + C_f * ((q_lo - q_hi) + qB * F_bar) → |c| ≤ C_f →
      |q_lo / F_bar - a_lo ^ (-α) * w| < δ_lim → |q_hi / F_bar - a_hi ^ (-α) * w| < δ_lim →
      |I / F_bar - c * (w * rpow_x)| ≤
        ε₁ * (a_lo ^ (-α) * w + δ_lim) + C_f * (w * (ε / (8 * K * C_f)) + 2 * δ_lim + δ_B) +
          C_f * (δ_lim + ε / (16 * K * C_f)) := by
    intro I q_lo q_hi c w hw hint hc hlo hhi
    have hdiv : |I / F_bar - c * (q_hi / F_bar)| ≤
        ε₁ * (q_lo / F_bar) + C_f * ((q_lo / F_bar - q_hi / F_bar) + qB) := by
      rw [show I / F_bar - c * (q_hi / F_bar) = (I - c * q_hi) / F_bar by ring,
        abs_div, abs_of_pos ht_Fpos]
      calc |I - c * q_hi| / F_bar
          ≤ (ε₁ * q_lo + C_f * ((q_lo - q_hi) + qB * F_bar)) / F_bar :=
            div_le_div_of_nonneg_right hint ht_Fpos.le
        _ = ε₁ * (q_lo / F_bar) + C_f * ((q_lo / F_bar - q_hi / F_bar) + qB) := by
            field_simp [ht_Fpos.ne']
    have htail : |q_hi / F_bar - w * rpow_x| ≤ δ_lim + ε / (16 * K * C_f) := by
      calc |q_hi / F_bar - w * rpow_x|
          = |(q_hi / F_bar - a_hi ^ (-α) * w) + w * (a_hi ^ (-α) - rpow_x)| := by congr 1; ring
        _ ≤ |q_hi / F_bar - a_hi ^ (-α) * w| + |w * (a_hi ^ (-α) - rpow_x)| := abs_add_le _ _
        _ ≤ δ_lim + 1 * (ε / (16 * K * C_f)) := by
            refine add_le_add hhi.le ?_
            rw [abs_mul, abs_of_nonneg hw.1]
            exact mul_le_mul hw.2 h_ahi_rpow (abs_nonneg _) zero_le_one
        _ = δ_lim + ε / (16 * K * C_f) := by rw [one_mul]
    have hgap : q_lo / F_bar - q_hi / F_bar ≤ w * (ε / (8 * K * C_f)) + 2 * δ_lim := by
      have h_mul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h_diff_rpow) hw.1
      linarith [(abs_lt.mp hlo).2, (abs_lt.mp hhi).1]
    have hsplit : I / F_bar - c * (w * rpow_x) =
        (I / F_bar - c * (q_hi / F_bar)) + c * (q_hi / F_bar - w * rpow_x) := by ring
    rw [hsplit]
    calc |(I / F_bar - c * (q_hi / F_bar)) + c * (q_hi / F_bar - w * rpow_x)|
        ≤ |I / F_bar - c * (q_hi / F_bar)| + |c| * |q_hi / F_bar - w * rpow_x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add
          (hdiv.trans (add_le_add
            (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hlo).2]) hε₁_pos.le)
            (mul_le_mul_of_nonneg_left (add_le_add hgap ht_B) hCf_pos.le)))
          (mul_le_mul hc htail (abs_nonneg _) hCf_pos.le)
  have h1 := h_half hp h_pos_int hc₁ hp_lo hp_hi
  have h2 := h_half ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩ h_neg_int hc₂ hn_lo hn_hi
  have hsplit : (I_pos + I_neg) / F_bar - (c₁ * (p * rpow_x) + c₂ * ((1 - p) * rpow_x)) =
      (I_pos / F_bar - c₁ * (p * rpow_x)) + (I_neg / F_bar - c₂ * ((1 - p) * rpow_x)) := by ring
  have h_p_le1 : p * (ε / (8 * K * C_f)) ≤ ε / (8 * K * C_f) :=
    mul_le_of_le_one_left (div_nonneg hε.le (by positivity)) hp.2
  have h_1mp_le1 : (1 - p) * (ε / (8 * K * C_f)) ≤ ε / (8 * K * C_f) :=
    mul_le_of_le_one_left (div_nonneg hε.le (by positivity)) (by linarith [hp.1])
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  nlinarith [hCf_pos]

private lemma tendsto_integral_linear_iid_div_measurable {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : κ → Ω → ℝ} (h_meas : ∀ u, Measurable (ξ u)) {u₀ : κ} {α p : ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto (fun t ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    (h_neg : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω < -t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 (1 - p)))
    {A : ι → κ → ℝ} (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0) {x : ℝ} (hx : 0 < x)
    (f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ)) :
    Tendsto (fun t : ℝ ↦
        (∫ ω in {ω | x * t < ‖fun i ↦ ∑ u : κ, A i u * ξ u ω‖},
          f (unitSphereProj ι (fun i ↦ ∑ u : κ, A i u * ξ u ω)) ∂P) /
          P.real {ω | t < |ξ u₀ ω|})
      atTop
      (𝓝 (x ^ (-α) * ∑ u : κ, ‖fun i ↦ A i u‖ ^ α *
        (p * f (unitSphereProj ι (fun i ↦ A i u)) +
          (1 - p) * f (unitSphereProj ι (-fun i ↦ A i u))))) := by
  classical
  let c : κ → ι → ℝ := fun u i ↦ A i u
  let Z : Ω → ι → ℝ := fun ω i ↦ ∑ u : κ, A i u * ξ u ω
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun u _ ↦ measurable_const.mul (h_meas u)
  have hZ_eq : ∀ ω : Ω, Z ω = ∑ u : κ, ξ u ω • c u := fun ω ↦ by
    ext i; simp [Z, c, Finset.sum_apply, mul_comm]
  let S := Metric.sphere (0 : ι → ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let C_f : ℝ := ‖ContinuousMap.equivBoundedOfCompact S ℝ f‖ + 1
  have hCf_pos : 0 < C_f := by positivity
  have hf_bound : ∀ θ : S, |f θ| ≤ C_f := fun θ ↦ by
    have h1 : |f θ| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f θ
    have h2 : ‖ContinuousMap.equivBoundedOfCompact S ℝ f‖ = ‖f‖ := rfl
    exact h1.trans (by dsimp [C_f]; linarith)
  let U_nz : Finset κ := Finset.univ.filter fun u ↦ c u ≠ 0
  have hU_ne : U_nz.Nonempty := by
    obtain ⟨u, hu⟩ := hA; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hc_pos : ∀ u ∈ U_nz, 0 < ‖c u‖ := fun u hu ↦
    norm_pos_iff.mpr (Finset.mem_filter.mp hu).2
  let K : ℝ := (U_nz.card : ℝ); have hK_pos : 0 < K := Nat.cast_pos.mpr hU_ne.card_pos
  let M_A : ℝ := ∑ u : κ, ‖c u‖
  have hMA_pos : 0 < M_A := Finset.sum_pos' (fun u _ ↦ norm_nonneg _)
    ⟨hU_ne.choose, Finset.mem_univ _, hc_pos _ hU_ne.choose_spec⟩
  let W₂ : ℝ := ∑ u ∈ U_nz, (2 * ‖c u‖ / x) ^ α
  have hW₂_pos : 0 < W₂ := Finset.sum_pos
    (fun u hu ↦ Real.rpow_pos_of_pos (div_pos (mul_pos two_pos (hc_pos u hu)) hx) α) hU_ne
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₁ : ℝ := ε / (16 * W₂); have hε₁_pos : 0 < ε₁ := div_pos hε (mul_pos (by norm_num) hW₂_pos)
  have h_δ_u : ∀ u : κ, ∃ δ > 0, u ∈ U_nz → ∀ (s : ℝ) (r : ι → ℝ),
      ‖r‖ < δ * |s| → s ≠ 0 →
      (0 < s → |f (unitSphereProj ι (s • c u + r)) - f (unitSphereProj ι (c u))| ≤ ε₁) ∧
      (s < 0 → |f (unitSphereProj ι (s • c u + r)) - f (unitSphereProj ι (-c u))| ≤ ε₁) := by
    intro u; by_cases hu : u ∈ U_nz
    · obtain ⟨δ, hδ_pos, hδ⟩ :=
        setIntegral_linear_iid_coord_approx c u (Finset.mem_filter.mp hu).2 f hε₁_pos
      exact ⟨δ, hδ_pos, fun _ ↦ hδ⟩
    · exact ⟨1, one_pos, fun hmem ↦ False.elim (hu hmem)⟩
  choose δ_u hδ_u_pos hδ_u using h_δ_u
  have h_rpow_cont : ∀ u : κ, ∃ ρ > 0, u ∈ U_nz →
      ∀ r : ℝ, |r - x| < ρ → |(r / ‖c u‖) ^ (-α) - (x / ‖c u‖) ^ (-α)| ≤ ε / (16 * K * C_f) := by
    intro u; by_cases hu : u ∈ U_nz
    · have hcu_pos : 0 < ‖c u‖ := hc_pos u hu
      have h_cont : ContinuousAt (fun r : ℝ ↦ (r / ‖c u‖) ^ (-α)) x :=
        ((continuousAt_id.div_const ‖c u‖).rpow_const (Or.inl (div_pos hx hcu_pos).ne'))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp h_cont
        (ε / (16 * K * C_f)) (div_pos hε (mul_pos (mul_pos (by norm_num) hK_pos) hCf_pos))
      refine ⟨ρ, hρ_pos, fun _ r hr ↦ ?_⟩
      have h_res : dist ((r / ‖c u‖) ^ (-α)) ((x / ‖c u‖) ^ (-α)) < ε / (16 * K * C_f) :=
        hρ (by simpa [Real.dist_eq] using hr)
      rw [Real.dist_eq] at h_res; exact h_res.le
    · exact ⟨1, one_pos, fun hmem ↦ False.elim (hu hmem)⟩
  choose ρ_u hρ_u_pos hρ_u using h_rpow_cont
  let δ₀ : ℝ := U_nz.inf' hU_ne δ_u
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hU_ne).mpr fun u _ ↦ hδ_u_pos u
  let ρ₀ : ℝ := U_nz.inf' hU_ne ρ_u
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff hU_ne).mpr fun u _ ↦ hρ_u_pos u
  let c_max : ℝ := U_nz.sup' hU_ne fun u ↦ ‖c u‖
  have hc_max_pos : 0 < c_max := by
    obtain ⟨u, hu⟩ := hU_ne; exact (hc_pos u hu).trans_le (Finset.le_sup' (fun v ↦ ‖c v‖) hu)
  let η_bound : ℝ := min (x / (2 * M_A)) (min (ρ₀ / (2 * M_A)) (δ₀ * x / (4 * M_A * c_max)))
  have hη_bound_pos : 0 < η_bound := lt_min (div_pos hx (mul_pos two_pos hMA_pos))
    (lt_min (div_pos hρ₀_pos (mul_pos two_pos hMA_pos))
      (div_pos (mul_pos hδ₀_pos hx) (mul_pos (mul_pos (by norm_num) hMA_pos) hc_max_pos)))
  let η : ℝ := η_bound / 2; have hη_pos : 0 < η := half_pos hη_bound_pos
  have hη_lt_x2 : η * M_A < x / 2 := by
    have h1 : η < x / (2 * M_A) := (half_lt_self hη_bound_pos).trans_le (min_le_left _ _)
    calc η * M_A < (x / (2 * M_A)) * M_A := mul_lt_mul_of_pos_right h1 hMA_pos
      _ = x / 2 := by field_simp [hMA_pos.ne']
  have hη_lt_ρ₀ : η * M_A < ρ₀ := by
    have h1 : η < ρ₀ / (2 * M_A) :=
      (half_lt_self hη_bound_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc η * M_A < (ρ₀ / (2 * M_A)) * M_A := mul_lt_mul_of_pos_right h1 hMA_pos
      _ = ρ₀ / 2 := by field_simp [hMA_pos.ne']
      _ < ρ₀ := half_lt_self hρ₀_pos
  have hη_lt_δ₀ : ∀ u ∈ U_nz, η * M_A * (2 * ‖c u‖ / x) < δ₀ := fun u hu ↦ by
    have h1 : η < δ₀ * x / (4 * M_A * c_max) :=
      (half_lt_self hη_bound_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hcu_le : ‖c u‖ ≤ c_max := Finset.le_sup' (fun v ↦ ‖c v‖) hu
    calc η * M_A * (2 * ‖c u‖ / x) ≤ η * M_A * (2 * c_max / x) := by gcongr
      _ < (δ₀ * x / (4 * M_A * c_max)) * M_A * (2 * c_max / x) := by gcongr
      _ = δ₀ / 2 := by field_simp [hMA_pos.ne', hc_max_pos.ne', hx.ne']; ring
      _ < δ₀ := half_lt_self hδ₀_pos
  let a_lo : κ → ℝ := fun u ↦ (x - η * M_A) / ‖c u‖
  let a_hi : κ → ℝ := fun u ↦ (x + η * M_A) / ‖c u‖
  have ha_lo_pos : ∀ u ∈ U_nz, 0 < a_lo u := fun u hu ↦ div_pos (by linarith) (hc_pos u hu)
  have ha_hi_pos : ∀ u ∈ U_nz, 0 < a_hi u := fun u hu ↦
    div_pos (by linarith [mul_pos hη_pos hMA_pos]) (hc_pos u hu)
  have ha_lo_ge : ∀ u ∈ U_nz, x / (2 * ‖c u‖) ≤ a_lo u := fun u hu ↦ by
    dsimp [a_lo]; rw [div_le_div_iff₀ (mul_pos two_pos (hc_pos u hu)) (hc_pos u hu)]
    nlinarith [hc_pos u hu]
  have ha_lo_rpow_le : ∀ u ∈ U_nz, (a_lo u) ^ (-α) ≤ (2 * ‖c u‖ / x) ^ α := fun u hu ↦ by
    have h_pos_base : 0 < x / (2 * ‖c u‖) := div_pos hx (mul_pos two_pos (hc_pos u hu))
    have h1 : (a_lo u) ^ (-α) ≤ (x / (2 * ‖c u‖)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos h_pos_base (ha_lo_ge u hu) (neg_nonpos.mpr hα.le)
    exact h1.trans_eq (by rw [Real.rpow_neg h_pos_base.le, ← Real.inv_rpow h_pos_base.le, inv_div])
  have h_diff_rpow : ∀ u ∈ U_nz, |(a_lo u) ^ (-α) - (a_hi u) ^ (-α)| ≤ ε / (8 * K * C_f) := by
    intro u hu
    have h_ρ_lt : η * M_A < ρ_u u := hη_lt_ρ₀.trans_le (Finset.inf'_le ρ_u hu)
    have h_lo_d := hρ_u u hu (x - η * M_A)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (mul_pos hη_pos hMA_pos)]; exact h_ρ_lt)
    have h_hi_d := hρ_u u hu (x + η * M_A)
      (by rw [add_sub_cancel_left, abs_of_pos (mul_pos hη_pos hMA_pos)]; exact h_ρ_lt)
    have h_lo_eq : (x - η * M_A) / ‖c u‖ = a_lo u := rfl
    have h_hi_eq : (x + η * M_A) / ‖c u‖ = a_hi u := rfl
    rw [h_lo_eq] at h_lo_d; rw [h_hi_eq] at h_hi_d
    calc |(a_lo u) ^ (-α) - (a_hi u) ^ (-α)|
        = |((a_lo u) ^ (-α) - (x / ‖c u‖) ^ (-α)) -
            ((a_hi u) ^ (-α) - (x / ‖c u‖) ^ (-α))| := by ring_nf
      _ ≤ |(a_lo u) ^ (-α) - (x / ‖c u‖) ^ (-α)| +
            |(a_hi u) ^ (-α) - (x / ‖c u‖) ^ (-α)| := abs_sub _ _
      _ ≤ ε / (16 * K * C_f) + ε / (16 * K * C_f) := add_le_add h_lo_d h_hi_d
      _ = ε / (8 * K * C_f) := by ring_nf
  let target : ℝ := x ^ (-α) * ∑ u : κ, ‖c u‖ ^ α *
    (p * f (unitSphereProj ι (c u)) + (1 - p) * f (unitSphereProj ι (-c u)))
  have h_target_eq : target = ∑ u ∈ U_nz,
      (f (unitSphereProj ι (c u)) * (p * (x / ‖c u‖) ^ (-α)) +
        f (unitSphereProj ι (-c u)) * ((1 - p) * (x / ‖c u‖) ^ (-α))) := by
    dsimp [target]
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ c u ≠ 0)]
    have h_zero_sum : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬c u ≠ 0),
        x ^ (-α) * (‖c u‖ ^ α * (p * f (unitSphereProj ι (c u)) +
          (1 - p) * f (unitSphereProj ι (-c u)))) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        simp [not_not.mp (Finset.mem_filter.mp hu).2, Real.zero_rpow hα.ne']
    rw [h_zero_sum, add_zero]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hcu_pos : 0 < ‖c u‖ := hc_pos u hu
    have hrpow : x ^ (-α) * ‖c u‖ ^ α = (x / ‖c u‖) ^ (-α) := by
      rw [Real.div_rpow hx.le hcu_pos.le, Real.rpow_neg hcu_pos.le, div_inv_eq_mul]
    rw [← hrpow]; ring
  let B : ℝ → Set Ω := fun t ↦ {ω | ∃ u v : κ, u ≠ v ∧ η * t < |ξ u ω| ∧ η * t < |ξ v ω|}
  let F_bar : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
  have hB_lim : Tendsto (fun t ↦ P.real (B t) / F_bar t) atTop (𝓝 0) :=
    tendsto_union_pair_abs_gt_div_zero h_indep h_meas h_ident h_rv hη_pos
  let δ_lim : ℝ := min (ε / (32 * K * C_f)) (ε / (32 * K * max ε₁ 1))
  have hδ_lim_pos : 0 < δ_lim := lt_min
    (div_pos hε (mul_pos (mul_pos (by norm_num) hK_pos) hCf_pos))
    (div_pos hε (mul_pos (mul_pos (by norm_num) hK_pos)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))
  let δ_B : ℝ := ε / (16 * (2 * K + 1) * C_f)
  have hδ_B_pos : 0 < δ_B := div_pos hε (mul_pos (mul_pos (by norm_num) (by positivity)) hCf_pos)
  have h_ev_all : ∀ᶠ t : ℝ in atTop, 0 < t ∧ 0 < F_bar t ∧ P.real (B t) / F_bar t < δ_B ∧
      ∀ u ∈ U_nz,
        |P.real {ω | a_lo u * t < ξ u ω} / F_bar t - (a_lo u) ^ (-α) * p| < δ_lim ∧
        |P.real {ω | a_hi u * t < ξ u ω} / F_bar t - (a_hi u) ^ (-α) * p| < δ_lim ∧
        |P.real {ω | ξ u ω < -(a_lo u * t)} / F_bar t - (a_lo u) ^ (-α) * (1 - p)| < δ_lim ∧
        |P.real {ω | ξ u ω < -(a_hi u * t)} / F_bar t - (a_hi u) ^ (-α) * (1 - p)| < δ_lim := by
    have h_ev_u : ∀ u ∈ U_nz, ∀ᶠ t : ℝ in atTop,
        |P.real {ω | a_lo u * t < ξ u ω} / F_bar t - (a_lo u) ^ (-α) * p| < δ_lim ∧
        |P.real {ω | a_hi u * t < ξ u ω} / F_bar t - (a_hi u) ^ (-α) * p| < δ_lim ∧
        |P.real {ω | ξ u ω < -(a_lo u * t)} / F_bar t - (a_lo u) ^ (-α) * (1 - p)| < δ_lim ∧
        |P.real {ω | ξ u ω < -(a_hi u * t)} / F_bar t - (a_hi u) ^ (-α) * (1 - p)| < δ_lim := by
      intro u hu
      have h_pos_s : ∀ r : ℝ, MeasurableSet (Set.Ioi r) := fun _ ↦ measurableSet_Ioi
      have h_neg_s : ∀ r : ℝ, MeasurableSet (Set.Iio (-r)) := fun _ ↦ measurableSet_Iio
      have h_pos_lim' : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω ∈ Ioi t} / P.real {ω | t < |ξ u₀ ω|})
          atTop (𝓝 p) := h_pos
      have h_neg_lim' : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω ∈ Iio (-t)} / P.real {ω | t < |ξ u₀ ω|})
          atTop (𝓝 (1 - p)) := h_neg
      have h1 := (tendsto_signed_tail_scaled h_ident h_rv h_pos_s h_pos_lim' u
        (ha_lo_pos u hu)).eventually (Metric.ball_mem_nhds _ hδ_lim_pos)
      have h2 := (tendsto_signed_tail_scaled h_ident h_rv h_pos_s h_pos_lim' u
        (ha_hi_pos u hu)).eventually (Metric.ball_mem_nhds _ hδ_lim_pos)
      have h3 := (tendsto_signed_tail_scaled h_ident h_rv h_neg_s h_neg_lim' u
        (ha_lo_pos u hu)).eventually (Metric.ball_mem_nhds _ hδ_lim_pos)
      have h4 := (tendsto_signed_tail_scaled h_ident h_rv h_neg_s h_neg_lim' u
        (ha_hi_pos u hu)).eventually (Metric.ball_mem_nhds _ hδ_lim_pos)
      filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
      simpa only [Metric.mem_ball, Real.dist_eq, mem_Ioi, mem_Iio] using ⟨ht1, ht2, ht3, ht4⟩
    have h_ev_fin := (eventually_all_finset U_nz).mpr h_ev_u
    have hB_ev := hB_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ_B_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_rv.eventually_pos, hB_ev, h_ev_fin]
      with t ht ht_pos htB ht_u
    have htB' : dist (P.real (B t) / F_bar t) 0 < δ_B := htB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg
      (LT.lt.le ht_pos))] at htB'
    exact ⟨ht, ht_pos, htB', ht_u⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h_ev_all
  refine ⟨T₀, fun t ht_T ↦ ?_⟩
  obtain ⟨ht, ht_Fpos, ht_B, ht_u⟩ := hT₀ t ht_T
  let E_t : Set Ω := {ω | x * t < ‖Z ω‖}
  have hEt_meas : MeasurableSet E_t := measurableSet_lt measurable_const hZ_meas.norm
  let A_u : κ → Set Ω := fun u ↦ {ω | (∀ v : κ, v ≠ u → |ξ v ω| ≤ η * t) ∧ η * t < |ξ u ω|}
  have hAu_meas : ∀ u, MeasurableSet (A_u u) := fun u ↦ by
    have h_eq_Au : A_u u = (⋂ v : κ, ⋂ (_ : v ≠ u), {ω | |ξ v ω| ≤ η * t}) ∩
        {ω | η * t < |ξ u ω|} := by ext ω; simp [A_u]
    rw [h_eq_Au]
    exact (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (continuous_abs.measurable.comp (h_meas v)) measurable_const).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (h_meas u)))
  have hAu_disj : (U_nz : Set κ).PairwiseDisjoint A_u := fun u _ v _ huv ↦
    Set.disjoint_left.mpr fun ω hωu hωv ↦ not_lt.mpr (hωu.1 v huv.symm) hωv.2
  let E_pos : κ → Set Ω := fun u ↦ E_t ∩ A_u u ∩ {ω | 0 < ξ u ω}
  let E_neg : κ → Set Ω := fun u ↦ E_t ∩ A_u u ∩ {ω | ξ u ω < 0}
  let R_t : Set Ω := E_t \ ⋃ u ∈ U_nz, A_u u
  have hE_pos_meas : ∀ u, MeasurableSet (E_pos u) := fun u ↦
    (hEt_meas.inter (hAu_meas u)).inter (measurableSet_lt measurable_const (h_meas u))
  have hE_neg_meas : ∀ u, MeasurableSet (E_neg u) := fun u ↦
    (hEt_meas.inter (hAu_meas u)).inter (measurableSet_lt (h_meas u) measurable_const)
  have hRt_meas : MeasurableSet R_t :=
    hEt_meas.diff (MeasurableSet.biUnion U_nz.countable_toSet fun u _ ↦ hAu_meas u)
  have hfZ_int : ∀ s : Set Ω, IntegrableOn (fun ω ↦ f (unitSphereProj ι (Z ω))) s P := fun s ↦ by
    refine (Integrable.of_bound ?_ C_f ?_).integrableOn
    · exact (f.continuous.measurable.comp
        ((measurable_unitSphereProj ι).comp hZ_meas)).aestronglyMeasurable
    · exact ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bound _
  have hRt_sub_Bt : R_t ⊆ B t := by
    intro ω ⟨hωE, hω_not⟩
    rw [mem_iUnion₂] at hω_not; push Not at hω_not
    have h_exists_big : ∃ u ∈ U_nz, η * t < |ξ u ω| := by
      by_contra h_all_le; push Not at h_all_le
      have h_norm_le : ‖Z ω‖ ≤ η * M_A * t := by
        rw [hZ_eq]
        calc ‖∑ u : κ, ξ u ω • c u‖
            ≤ ∑ u : κ, ‖ξ u ω • c u‖ := norm_sum_le _ _
          _ = ∑ u ∈ U_nz, |ξ u ω| * ‖c u‖ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ c u ≠ 0)]
              have h0 : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬c u ≠ 0), ‖ξ u ω • c u‖ = 0 :=
                Finset.sum_eq_zero fun u hu ↦ by simp [not_not.mp (Finset.mem_filter.mp hu).2]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun u _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ u ∈ U_nz, (η * t) * ‖c u‖ := Finset.sum_le_sum fun u hu ↦
              mul_le_mul_of_nonneg_right (h_all_le u hu) (norm_nonneg _)
          _ ≤ (η * t) * M_A := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ norm_nonneg _) (mul_pos hη_pos ht).le
          _ = η * M_A * t := by ring
      have h_xt : x * t < ‖Z ω‖ := hωE
      have : η * M_A * t < x * t := mul_lt_mul_of_pos_right (by linarith) ht
      linarith
    obtain ⟨u, hu, hu_gt⟩ := h_exists_big
    have hω_not_Au : ω ∉ A_u u := hω_not u hu
    simp only [A_u, mem_ofPred_eq, not_and] at hω_not_Au
    by_contra h_notB
    have h_all_v : ∀ v : κ, v ≠ u → |ξ v ω| ≤ η * t := fun v hv ↦ by
      by_contra hlt; push Not at hlt; exact h_notB ⟨u, v, hv.symm, hu_gt, hlt⟩
    exact hω_not_Au h_all_v hu_gt
  have hEt_union_eq : E_t = (⋃ u ∈ U_nz, E_t ∩ A_u u) ∪ R_t := by
    ext ω; constructor
    · intro hωE
      by_cases hωU : ω ∈ ⋃ u ∈ U_nz, A_u u
      · obtain ⟨u, hu, hAu⟩ := mem_iUnion₂.mp hωU; exact Or.inl (mem_biUnion hu ⟨hωE, hAu⟩)
      · exact Or.inr ⟨hωE, hωU⟩
    · rintro (h | h)
      · obtain ⟨_, _, hωE, _⟩ := mem_iUnion₂.mp h; exact hωE
      · exact h.1
  have h_decomp_Et : ∫ ω in E_t, f (unitSphereProj ι (Z ω)) ∂P =
      (∑ u ∈ U_nz, (∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
        ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P)) +
        ∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P := by
    have h_disj_R : Disjoint (⋃ u ∈ U_nz, E_t ∩ A_u u) R_t := Set.disjoint_left.mpr fun ω h1 h2 ↦
      let ⟨u, hu, _, hAu⟩ := mem_iUnion₂.mp h1; h2.2 (mem_biUnion hu hAu)
    have h_disj_Et : (U_nz : Set κ).PairwiseDisjoint (fun u ↦ E_t ∩ A_u u) := fun u hu v hv huv ↦
      (hAu_disj hu hv huv).mono Set.inter_subset_right Set.inter_subset_right
    have h_biU : ∫ ω in ⋃ u ∈ U_nz, E_t ∩ A_u u, f (unitSphereProj ι (Z ω)) ∂P =
        ∑ u ∈ U_nz, ∫ ω in E_t ∩ A_u u, f (unitSphereProj ι (Z ω)) ∂P :=
      integral_biUnion_finset U_nz (fun u _ ↦ hEt_meas.inter (hAu_meas u)) h_disj_Et
        (fun u _ ↦ hfZ_int _)
    rw [hEt_union_eq, setIntegral_union h_disj_R hRt_meas
        (hfZ_int (⋃ u ∈ U_nz, E_t ∩ A_u u)) (hfZ_int R_t), h_biU]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h_split_u : E_t ∩ A_u u = E_pos u ∪ E_neg u := by
      ext ω; simp only [E_pos, E_neg, mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
      · rintro ⟨hE, hAω⟩; rcases lt_trichotomy (ξ u ω) 0 with hlt | heq | hgt
        · exact Or.inr ⟨⟨hE, hAω⟩, hlt⟩
        · have h_abs0 := hAω.2; rw [heq, abs_zero] at h_abs0
          exact False.elim (not_lt.mpr (mul_pos hη_pos ht).le h_abs0)
        · exact Or.inl ⟨⟨hE, hAω⟩, hgt⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    have h_disj_pm : Disjoint (E_pos u) (E_neg u) :=
      Set.disjoint_left.mpr fun ω ⟨_, (h1 : 0 < ξ u ω)⟩ ⟨_, (h2 : ξ u ω < 0)⟩ ↦ lt_asymm h1 h2
    rw [h_split_u, setIntegral_union h_disj_pm (hE_neg_meas u) (hfZ_int _) (hfZ_int _)]
  have h_core_u : ∀ u ∈ U_nz,
      |∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P -
          f (unitSphereProj ι (c u)) * P.real {ω | a_hi u * t < ξ u ω}| ≤
        ε₁ * P.real {ω | a_lo u * t < ξ u ω} +
          C_f * ((P.real {ω | a_lo u * t < ξ u ω} - P.real {ω | a_hi u * t < ξ u ω}) +
            P.real (B t)) ∧
      |∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P -
          f (unitSphereProj ι (-c u)) * P.real {ω | ξ u ω < -(a_hi u * t)}| ≤
        ε₁ * P.real {ω | ξ u ω < -(a_lo u * t)} +
          C_f * ((P.real {ω | ξ u ω < -(a_lo u * t)} - P.real {ω | ξ u ω < -(a_hi u * t)}) +
            P.real (B t)) := by
    intro u hu; have hcu_pos : 0 < ‖c u‖ := hc_pos u hu
    have h_rem_norm : ∀ ω ∈ A_u u, ‖∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖ ≤ η * M_A * t := by
      intro ω hωA
      calc ‖∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖
          ≤ ∑ v ∈ Finset.univ.erase u, ‖ξ v ω • c v‖ := norm_sum_le _ _
        _ = ∑ v ∈ Finset.univ.erase u, |ξ v ω| * ‖c v‖ :=
            Finset.sum_congr rfl fun v _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ v ∈ Finset.univ.erase u, (η * t) * ‖c v‖ := Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_right (hωA.1 v (Finset.ne_of_mem_erase hv)) (norm_nonneg _)
        _ ≤ (η * t) * M_A := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ norm_nonneg _) (mul_pos hη_pos ht).le
        _ = η * M_A * t := by ring
    have h_Z_split : ∀ ω : Ω, Z ω = ξ u ω • c u + ∑ v ∈ Finset.univ.erase u, ξ v ω • c v := fun ω ↦
      by rw [hZ_eq, ← Finset.add_sum_erase Finset.univ (fun v ↦ ξ v ω • c v) (Finset.mem_univ u)]
    have h_abs_lo : ∀ ω ∈ E_t ∩ A_u u, a_lo u * t < |ξ u ω| := fun ω ⟨hωE, hωA⟩ ↦ by
      have h1 : x * t < ‖Z ω‖ := hωE
      have h_norm_le : ‖Z ω‖ ≤ |ξ u ω| * ‖c u‖ + η * M_A * t := by
        rw [h_Z_split]
        calc ‖ξ u ω • c u + ∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖
            ≤ ‖ξ u ω • c u‖ + ‖∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖ := norm_add_le _ _
          _ ≤ |ξ u ω| * ‖c u‖ + η * M_A * t := by
              rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (h_rem_norm ω hωA)
      change ((x - η * M_A) / ‖c u‖) * t < |ξ u ω|
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcu_pos]; linarith
    have h_hi_imp_Z : ∀ ω : Ω, a_hi u * t < |ξ u ω| → ω ∉ B t → ω ∈ E_t ∧ ω ∈ A_u u := by
      intro ω hω_hi hω_notB
      have h_eta_le_ahi : η ≤ a_hi u := by
        have h_norm_le : ‖c u‖ ≤ M_A :=
          Finset.single_le_sum (fun v _ ↦ norm_nonneg (c v)) (Finset.mem_univ u)
        dsimp [a_hi]; rw [le_div_iff₀ hcu_pos]
        have h1 : η * ‖c u‖ ≤ η * M_A := mul_le_mul_of_nonneg_left h_norm_le hη_pos.le
        linarith [mul_pos hη_pos hMA_pos]
      have hω_eta : η * t < |ξ u ω| :=
        (mul_le_mul_of_nonneg_right h_eta_le_ahi ht.le).trans_lt hω_hi
      have hωA : ω ∈ A_u u := ⟨fun v hv ↦ by
        by_contra hlt; push Not at hlt; exact hω_notB ⟨u, v, hv.symm, hω_eta, hlt⟩, hω_eta⟩
      have hZ_gt : x * t < ‖Z ω‖ := by
        rw [h_Z_split]
        have htri2 : ‖ξ u ω • c u‖ - ‖∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖ ≤
            ‖ξ u ω • c u + ∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖ := by
          have htri_raw := norm_add_le (ξ u ω • c u + ∑ v ∈ Finset.univ.erase u, ξ v ω • c v)
            (-∑ v ∈ Finset.univ.erase u, ξ v ω • c v)
          have h_id : (ξ u ω • c u + ∑ v ∈ Finset.univ.erase u, ξ v ω • c v) +
              (-∑ v ∈ Finset.univ.erase u, ξ v ω • c v) = ξ u ω • c u := by simp
          rw [h_id, norm_neg] at htri_raw
          linarith
        rw [norm_smul, Real.norm_eq_abs] at htri2
        have h_mul_hi : (x + η * M_A) * t < |ξ u ω| * ‖c u‖ := by
          change ((x + η * M_A) / ‖c u‖) * t < |ξ u ω| at hω_hi
          rwa [div_mul_eq_mul_div, div_lt_iff₀ hcu_pos] at hω_hi
        linarith [h_rem_norm ω hωA]
      exact ⟨hZ_gt, hωA⟩
    have h_dir_bd : ∀ ω ∈ E_t ∩ A_u u,
        (0 < ξ u ω → |f (unitSphereProj ι (Z ω)) - f (unitSphereProj ι (c u))| ≤ ε₁) ∧
        (ξ u ω < 0 → |f (unitSphereProj ι (Z ω)) - f (unitSphereProj ι (-c u))| ≤ ε₁) := by
      intro ω hω
      have h_xi_gt : (x / (2 * ‖c u‖)) * t < |ξ u ω| :=
        (mul_le_mul_of_nonneg_right (ha_lo_ge u hu) ht.le).trans_lt (h_abs_lo ω hω)
      have h_xi_ne : ξ u ω ≠ 0 := fun h0 ↦ by
        have h_lt0 : (x / (2 * ‖c u‖)) * t < 0 := by simpa [h0] using h_xi_gt
        linarith [mul_pos (div_pos hx (mul_pos two_pos hcu_pos)) ht]
      have hr_lt : ‖∑ v ∈ Finset.univ.erase u, ξ v ω • c v‖ < δ_u u * |ξ u ω| := by
        have h1 : η * M_A * t < η * M_A * ((2 * ‖c u‖ / x) * |ξ u ω|) := by
          have h_t_lt : t < (2 * ‖c u‖ / x) * |ξ u ω| := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hx]
            have h2 := (div_mul_eq_mul_div x (2 * ‖c u‖) t).symm ▸ h_xi_gt
            rw [div_lt_iff₀ (mul_pos two_pos hcu_pos)] at h2; linarith
          exact mul_lt_mul_of_pos_left h_t_lt (mul_pos hη_pos hMA_pos)
        have h2 : η * M_A * ((2 * ‖c u‖ / x) * |ξ u ω|) =
            (η * M_A * (2 * ‖c u‖ / x)) * |ξ u ω| := by ring
        have h3 : (η * M_A * (2 * ‖c u‖ / x)) * |ξ u ω| < δ₀ * |ξ u ω| :=
          mul_lt_mul_of_pos_right (hη_lt_δ₀ u hu) (abs_pos.mpr h_xi_ne)
        have h4 : δ₀ * |ξ u ω| ≤ δ_u u * |ξ u ω| :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le δ_u hu) (abs_nonneg _)
        exact (h_rem_norm ω hω.2).trans_lt (h1.trans (h2 ▸ h3.trans_le h4))
      rw [h_Z_split]; exact hδ_u u hu (ξ u ω) _ hr_lt h_xi_ne
    have h_le_alo_ahi : a_lo u * t ≤ a_hi u * t := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [mul_pos hη_pos hMA_pos]) hcu_pos.le) ht.le
    refine ⟨abs_setIntegral_sub_target_le (hE_pos_meas u) (hfZ_int _) hε₁_pos.le
        (hf_bound _) (fun ω hω ↦ (h_dir_bd ω hω.1).1 hω.2)
        (fun ω ⟨hω_hi, hω_notB⟩ ↦ by
          have hω_pos : 0 < ξ u ω := (mul_pos (ha_hi_pos u hu) ht).trans hω_hi
          exact ⟨⟨(h_hi_imp_Z ω (by rwa [abs_of_pos hω_pos]) hω_notB).1,
            (h_hi_imp_Z ω (by rwa [abs_of_pos hω_pos]) hω_notB).2⟩, hω_pos⟩)
        (fun ω ⟨hωEA, hω_pos⟩ ↦ by have h_abs := h_abs_lo ω hωEA; rwa [abs_of_pos hω_pos] at h_abs)
        (fun ω hω ↦ h_le_alo_ahi.trans_lt hω),
      abs_setIntegral_sub_target_le (hE_neg_meas u) (hfZ_int _) hε₁_pos.le
        (hf_bound _) (fun ω hω ↦ (h_dir_bd ω hω.1).2 hω.2)
        (fun ω ⟨hω_hi, hω_notB⟩ ↦ by
          have hω_neg : ξ u ω < 0 := by
            have h_pos_prod : 0 < a_hi u * t := mul_pos (ha_hi_pos u hu) ht
            change ξ u ω < -(a_hi u * t) at hω_hi; linarith
          have hω_abs : a_hi u * t < |ξ u ω| := by
            rw [abs_of_neg hω_neg]; change ξ u ω < -(a_hi u * t) at hω_hi; linarith
          exact ⟨⟨(h_hi_imp_Z ω hω_abs hω_notB).1, (h_hi_imp_Z ω hω_abs hω_notB).2⟩, hω_neg⟩)
        (fun ω ⟨hωEA, hω_neg⟩ ↦ by
          have h_abs := h_abs_lo ω hωEA; rw [abs_of_neg hω_neg] at h_abs
          change ξ u ω < -(a_lo u * t); linarith)
        (fun ω hω ↦ by change ξ u ω < -(a_hi u * t) at hω; change ξ u ω < -(a_lo u * t); linarith)⟩
  have hRt_int_bd : |∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P| ≤ C_f * P.real (B t) := by
    calc |∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P|
        = ‖∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω in R_t, ‖f (unitSphereProj ι (Z ω))‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω in R_t, |f (unitSphereProj ι (Z ω))| ∂P := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ _ in R_t, C_f ∂P :=
          setIntegral_mono_on (hfZ_int R_t).norm integrableOn_const hRt_meas fun ω _ ↦ hf_bound _
      _ = C_f * P.real R_t := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ C_f * P.real (B t) := mul_le_mul_of_nonneg_left (measureReal_mono hRt_sub_Bt) hCf_pos.le
  rw [Real.dist_eq, h_decomp_Et]
  change |(∑ u ∈ U_nz, (∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
      ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P) +
      ∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t - target| < ε
  rw [h_target_eq, add_div, Finset.sum_div]
  have h_main_bound : ∀ u ∈ U_nz,
      |((∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
          ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t) -
        (f (unitSphereProj ι (c u)) * (p * (x / ‖c u‖) ^ (-α)) +
          f (unitSphereProj ι (-c u)) * ((1 - p) * (x / ‖c u‖) ^ (-α)))| ≤
      ε₁ * (a_lo u) ^ (-α) + 2 * ε₁ * δ_lim +
        C_f * (2 * (ε / (8 * K * C_f)) + 4 * δ_lim + 2 * δ_B) +
        C_f * (2 * δ_lim + 2 * (ε / (16 * K * C_f))) := fun u hu ↦ by
    have h_ρ_lt : η * M_A < ρ_u u := hη_lt_ρ₀.trans_le (Finset.inf'_le ρ_u hu)
    have h_ahi_rpow : |(a_hi u) ^ (-α) - (x / ‖c u‖) ^ (-α)| ≤ ε / (16 * K * C_f) :=
      hρ_u u hu (x + η * M_A)
        (by rw [add_sub_cancel_left, abs_of_pos (mul_pos hη_pos hMA_pos)]; exact h_ρ_lt)
    exact linear_iid_term_error_bound hp hε hε₁_pos hCf_pos hK_pos ht_Fpos ht_B.le
      (by have h := (h_core_u u hu).1; rwa [div_mul_cancel₀ _ ht_Fpos.ne'])
      (by have h := (h_core_u u hu).2; rwa [div_mul_cancel₀ _ ht_Fpos.ne'])
      (hf_bound _) (hf_bound _)
      (ht_u u hu).1 (ht_u u hu).2.1 (ht_u u hu).2.2.1 (ht_u u hu).2.2.2
      (h_diff_rpow u hu) h_ahi_rpow
  calc |((∑ u ∈ U_nz, (∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
            ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t) +
          (∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t) -
          ∑ u ∈ U_nz, (f (unitSphereProj ι (c u)) * (p * (x / ‖c u‖) ^ (-α)) +
            f (unitSphereProj ι (-c u)) * ((1 - p) * (x / ‖c u‖) ^ (-α)))|
      = |(∑ u ∈ U_nz, (((∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
            ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t) -
          (f (unitSphereProj ι (c u)) * (p * (x / ‖c u‖) ^ (-α)) +
            f (unitSphereProj ι (-c u)) * ((1 - p) * (x / ‖c u‖) ^ (-α))))) +
          (∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t| := by
        rw [Finset.sum_sub_distrib]; congr 1; ring
    _ ≤ ∑ u ∈ U_nz, |((∫ ω in E_pos u, f (unitSphereProj ι (Z ω)) ∂P +
            ∫ ω in E_neg u, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t) -
          (f (unitSphereProj ι (c u)) * (p * (x / ‖c u‖) ^ (-α)) +
            f (unitSphereProj ι (-c u)) * ((1 - p) * (x / ‖c u‖) ^ (-α)))| +
        |(∫ ω in R_t, f (unitSphereProj ι (Z ω)) ∂P) / F_bar t| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ ∑ u ∈ U_nz, (ε₁ * (a_lo u) ^ (-α) + 2 * ε₁ * δ_lim +
          C_f * (2 * (ε / (8 * K * C_f)) + 4 * δ_lim + 2 * δ_B) +
          C_f * (2 * δ_lim + 2 * (ε / (16 * K * C_f)))) + C_f * δ_B := by
        refine add_le_add (Finset.sum_le_sum h_main_bound) ?_
        rw [abs_div, abs_of_pos ht_Fpos]
        exact (div_le_div_of_nonneg_right hRt_int_bd ht_Fpos.le).trans
          (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ht_B.le hCf_pos.le)
    _ < ε := by
        have h_sum_alo : ∑ u ∈ U_nz, ε₁ * (a_lo u) ^ (-α) ≤ ε / 16 := by
          rw [← Finset.mul_sum]
          have h_W2 : ∑ u ∈ U_nz, (a_lo u) ^ (-α) ≤ W₂ := Finset.sum_le_sum ha_lo_rpow_le
          have h_e1 : ε₁ * W₂ = ε / 16 := by dsimp [ε₁]; field_simp [hW₂_pos.ne']
          linarith [mul_le_mul_of_nonneg_left h_W2 hε₁_pos.le]
        have h_sum_split : ∑ u ∈ U_nz, (ε₁ * (a_lo u) ^ (-α) + 2 * ε₁ * δ_lim +
              C_f * (2 * (ε / (8 * K * C_f)) + 4 * δ_lim + 2 * δ_B) +
              C_f * (2 * δ_lim + 2 * (ε / (16 * K * C_f)))) =
            (∑ u ∈ U_nz, ε₁ * (a_lo u) ^ (-α)) +
              K * (2 * ε₁ * δ_lim + C_f * (2 * (ε / (8 * K * C_f)) + 4 * δ_lim + 2 * δ_B) +
                C_f * (2 * δ_lim + 2 * (ε / (16 * K * C_f)))) := by
          simp_rw [add_assoc]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h_e1_d : 2 * K * ε₁ * δ_lim ≤ ε / 16 := by
          have h_δ_le : δ_lim ≤ ε / (32 * K * max ε₁ 1) := min_le_right _ _
          have h_max_pos : 0 < max ε₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          have h_lhs_le : 2 * K * ε₁ ≤ 2 * K * max ε₁ 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_pos two_pos hK_pos).le
          calc 2 * K * ε₁ * δ_lim
              ≤ 2 * K * max ε₁ 1 * (ε / (32 * K * max ε₁ 1)) :=
                mul_le_mul h_lhs_le h_δ_le hδ_lim_pos.le
                  (mul_pos (mul_pos two_pos hK_pos) h_max_pos).le
            _ = ε / 16 := by field_simp [hK_pos.ne', h_max_pos.ne']; ring
        have h_k1 : K * (C_f * (2 * (ε / (8 * K * C_f)) + 2 * (ε / (16 * K * C_f)))) =
            3 * ε / 8 := by field_simp [hK_pos.ne', hCf_pos.ne']; ring
        have h_k2 : K * (C_f * (6 * δ_lim)) ≤ 3 * ε / 16 := by
          have h_δ_le : δ_lim ≤ ε / (32 * K * C_f) := min_le_left _ _
          calc K * (C_f * (6 * δ_lim))
              ≤ K * (C_f * (6 * (ε / (32 * K * C_f)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h_δ_le (by norm_num)) hCf_pos.le) hK_pos.le
            _ = 3 * ε / 16 := by field_simp [hK_pos.ne', hCf_pos.ne']; ring
        have h_k3 : C_f * (2 * K + 1) * δ_B = ε / 16 := by
          dsimp [δ_B]; field_simp [hCf_pos.ne']
        rw [h_sum_split]; linarith

private lemma exists_measurable_iid_rv_ae_eq {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : κ → Ω → ℝ} {u₀ : κ} {α p : ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto (fun t ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    (h_neg : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω < -t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 (1 - p))) :
    ∃ ξ' : κ → Ω → ℝ, (∀ u, ξ u =ᵐ[P] ξ' u) ∧ (∀ u, Measurable (ξ' u)) ∧ iIndepFun ξ' P ∧
      (∀ u v, IdentDistrib (ξ' u) (ξ' v) P P) ∧
      (∀ s : ℝ, P.real {ω | s < |ξ u₀ ω|} = P.real {ω | s < |ξ' u₀ ω|}) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ' u₀ ω|}) (-α) ∧
      Tendsto (fun t ↦ P.real {ω | t < ξ' u₀ ω} / P.real {ω | t < |ξ' u₀ ω|}) atTop (𝓝 p) ∧
      Tendsto (fun t ↦ P.real {ω | ξ' u₀ ω < -t} / P.real {ω | t < |ξ' u₀ ω|})
        atTop (𝓝 (1 - p)) := by
  let ξ' : κ → Ω → ℝ := fun u ↦ (h_ident u u₀).aemeasurable_fst.mk (ξ u)
  have h_ae : ∀ u : κ, ξ u =ᵐ[P] ξ' u := fun u ↦ (h_ident u u₀).aemeasurable_fst.ae_eq_mk
  have h_ae_u₀ : ∀ s : ℝ, P.real {ω | s < |ξ u₀ ω|} = P.real {ω | s < |ξ' u₀ ω|} := fun s ↦
    measureReal_congr (ae_eq_set_of_ae_eq_fun ((h_ae u₀).mono fun _ hω ↦ by simp [hω]) s)
  refine ⟨ξ', h_ae, fun u ↦ (h_ident u u₀).aemeasurable_fst.measurable_mk, h_indep.congr h_ae,
    fun u v ↦ ((IdentDistrib.of_ae_eq (h_ident u u₀).aemeasurable_fst (h_ae u)).symm.trans
      (h_ident u v)).trans (IdentDistrib.of_ae_eq (h_ident v u₀).aemeasurable_fst (h_ae v)),
    h_ae_u₀, h_rv.congr (Eventually.of_forall h_ae_u₀),
    h_pos.congr fun t ↦ by rw [measureReal_congr (ae_eq_set_of_ae_eq_fun (h_ae u₀) t), h_ae_u₀],
    h_neg.congr fun t ↦ ?_⟩
  have hneg_ae : (fun ω ↦ -ξ u₀ ω) =ᵐ[P] (fun ω ↦ -ξ' u₀ ω) :=
    (h_ae u₀).mono fun _ hω ↦ by simp [hω]
  have h_eq : P.real {ω | ξ u₀ ω < -t} = P.real {ω | ξ' u₀ ω < -t} := by
    have h_s : {ω | ξ u₀ ω < -t} = {ω | t < -ξ u₀ ω} := by ext ω; simp [lt_neg]
    have h_s' : {ω | ξ' u₀ ω < -t} = {ω | t < -ξ' u₀ ω} := by ext ω; simp [lt_neg]
    rw [h_s, h_s']; exact measureReal_congr (ae_eq_set_of_ae_eq_fun hneg_ae t)
  rw [h_eq, h_ae_u₀]

/-- Tail asymptotic equivalence of the norm `‖Z‖` of a linear transformation
`Z ω i = ∑ u, A i u * ξ u ω` of i.i.d. regularly varying variables. -/
theorem tendsto_prob_norm_linear_iid_div {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : κ → Ω → ℝ} {u₀ : κ}
    {α p : ℝ} (h_indep : iIndepFun ξ P) (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto (fun t ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    (h_neg : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω < -t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 (1 - p)))
    (A : ι → κ → ℝ) (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0) :
    Tendsto (fun t : ℝ ↦
        P.real {ω | t < ‖fun i ↦ ∑ u : κ, A i u * ξ u ω‖} / P.real {ω | t < |ξ u₀ ω|})
      atTop (𝓝 (∑ u : κ, ‖fun i ↦ A i u‖ ^ α)) := by
  obtain ⟨ξ', h_ae, h_meas', h_indep', h_ident', h_ae_u₀, h_rv', h_pos', h_neg'⟩ :=
    exists_measurable_iid_rv_ae_eq h_indep h_ident h_rv h_pos h_neg
  have h_lim := tendsto_integral_linear_iid_div_measurable h_meas' h_indep' h_ident' hα hp h_rv'
    h_pos' h_neg' hA one_pos (1 : C(Metric.sphere (0 : ι → ℝ) 1, ℝ))
  simp only [Real.one_rpow, one_mul, FunLike.coe_one, Pi.one_apply, mul_one,
    add_sub_cancel] at h_lim
  refine h_lim.congr fun t ↦ ?_
  have hZ_ae : (fun ω ↦ ‖fun i ↦ ∑ u : κ, A i u * ξ u ω‖) =ᵐ[P]
      (fun ω ↦ ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖) := by
    have h_all : ∀ᵐ ω ∂P, ∀ u : κ, ξ u ω = ξ' u ω := ae_all_iff.mpr h_ae
    exact h_all.mono fun ω hω ↦ by
      have h_vec : (fun i ↦ ∑ u : κ, A i u * ξ u ω) = (fun i ↦ ∑ u : κ, A i u * ξ' u ω) := by
        ext i; refine Finset.sum_congr rfl fun u _ ↦ by rw [hω u]
      dsimp only; rw [h_vec]
  rw [measureReal_congr (ae_eq_set_of_ae_eq_fun hZ_ae t), h_ae_u₀ t]
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Multivariate regular variation for linear transformations `Z ω i = ∑ u, A i u * ξ u ω` of
i.i.d. regularly varying random variables, with explicit atomic spectral measure
`linearSpectralMeasure A α p`. -/
theorem isPiMultivariateRegularlyVarying_linear_iid {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : κ → Ω → ℝ} {u₀ : κ}
    {α p : ℝ} (h_indep : iIndepFun ξ P) (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto (fun t ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    (h_neg : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω < -t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 (1 - p)))
    (A : ι → κ → ℝ) (hA : ∃ u : κ, (fun i ↦ A i u) ≠ 0) :
    IsPiMultivariateRegularlyVarying P (fun ω i ↦ ∑ u : κ, A i u * ξ u ω) α
      (linearSpectralMeasure A α p) := by
  obtain ⟨ξ', h_ae, h_meas', h_indep', h_ident', _, h_rv', h_pos', h_neg'⟩ :=
    exists_measurable_iid_rv_ae_eq h_indep h_ident h_rv h_pos h_neg
  have hZ_ae : (fun ω i ↦ ∑ u : κ, A i u * ξ' u ω) =ᵐ[P]
      (fun ω i ↦ ∑ u : κ, A i u * ξ u ω) := by
    have h_all : ∀ᵐ ω ∂P, ∀ u : κ, ξ' u ω = ξ u ω := ae_all_iff.mpr fun u ↦ (h_ae u).symm
    exact h_all.mono fun ω hω ↦ by ext i; refine Finset.sum_congr rfl fun u _ ↦ by rw [hω u]
  have hZ'_meas : Measurable (fun ω i ↦ ∑ u : κ, A i u * ξ' u ω) :=
    measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun u _ ↦ measurable_const.mul (h_meas' u)
  have hW_pos : 0 < ∑ u : κ, ‖fun i ↦ A i u‖ ^ α := linearSpectralMeasure_total_pos hA α
  have h_norm_lim := tendsto_prob_norm_linear_iid_div h_indep' h_ident' hα hp h_rv' h_pos' h_neg'
    A hA
  have h_ev_norm : ∀ᶠ t : ℝ in atTop,
      0 < P.real {ω | t < ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖} := by
    filter_upwards [h_rv'.eventually_pos, h_norm_lim.eventually (lt_mem_nhds hW_pos)]
      with t ht_abs ht_div
    exact (div_pos_iff_of_pos_right ht_abs).mp ht_div
  refine IsPiMultivariateRegularlyVarying.congr_ae ?_ hZ_ae
  refine isPiMultivariateRegularlyVarying_iff.mpr
    ⟨hα, hZ'_meas.aemeasurable, isProbabilityMeasure_linearSpectralMeasure hA α hp,
      h_ev_norm, fun x hx f ↦ ?_⟩
  have h_num := tendsto_integral_linear_iid_div_measurable h_meas' h_indep' h_ident' hα hp h_rv'
    h_pos' h_neg' hA hx f
  have h_div := h_num.div h_norm_lim hW_pos.ne'
  rw [integral_linearSpectralMeasure hA α hp f]
  have h_rhs : x ^ (-α) * (∑ u : κ, ‖fun i ↦ A i u‖ ^ α *
      (p * f (unitSphereProj ι (fun i ↦ A i u)) +
        (1 - p) * f (unitSphereProj ι (-fun i ↦ A i u)))) /
      (∑ u : κ, ‖fun i ↦ A i u‖ ^ α) =
      x ^ (-α) * ((∑ u : κ, ‖fun i ↦ A i u‖ ^ α)⁻¹ *
        ∑ u : κ, ‖fun i ↦ A i u‖ ^ α *
          (p * f (unitSphereProj ι (fun i ↦ A i u)) +
            (1 - p) * f (unitSphereProj ι (-fun i ↦ A i u)))) := by
    rw [mul_div_assoc, div_eq_inv_mul, mul_comm (∑ u : κ, ‖fun i ↦ A i u‖ ^ α)⁻¹]
  rw [← h_rhs]
  refine h_div.congr' ?_
  filter_upwards [h_rv'.eventually_pos, h_ev_norm] with t ht_abs ht_Z
  change ((∫ ω in {ω | x * t < ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖},
      f (unitSphereProj ι (fun i ↦ ∑ u : κ, A i u * ξ' u ω)) ∂P) / P.real {ω | t < |ξ' u₀ ω|}) /
    (P.real {ω | t < ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖} / P.real {ω | t < |ξ' u₀ ω|}) =
    (∫ ω in {ω | x * t < ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖},
      f (unitSphereProj ι (fun i ↦ ∑ u : κ, A i u * ξ' u ω)) ∂P) /
      P.real {ω | t < ‖fun i ↦ ∑ u : κ, A i u * ξ' u ω‖}
  field_simp [ht_abs.ne', ht_Z.ne']

/-- One-dimensional finite linear-combination tail equivalence (Embrechts–Klüppelberg–Mikosch
Lemma A3.26 for finite sums of i.i.d. regularly varying random variables). -/
theorem tendsto_prob_linear_sum_iid_div {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : κ → Ω → ℝ} {u₀ : κ} {α p : ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ u v, IdentDistrib (ξ u) (ξ v) P P)
    (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    (h_pos : Tendsto (fun t ↦ P.real {ω | t < ξ u₀ ω} / P.real {ω | t < |ξ u₀ ω|}) atTop (𝓝 p))
    (h_neg : Tendsto (fun t ↦ P.real {ω | ξ u₀ ω < -t} / P.real {ω | t < |ξ u₀ ω|}) atTop
      (𝓝 (1 - p)))
    (ψ : κ → ℝ) :
    Tendsto (fun t : ℝ ↦
        P.real {ω | t < ∑ u : κ, ψ u * ξ u ω} / P.real {ω | t < |ξ u₀ ω|})
      atTop
      (𝓝 (∑ u : κ, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α))) := by
  by_cases hψ : ∃ u : κ, ψ u ≠ 0
  · let A : Fin 1 → κ → ℝ := fun _ u ↦ ψ u
    have hA : ∃ u : κ, (fun i : Fin 1 ↦ A i u) ≠ 0 := by
      obtain ⟨u, hu⟩ := hψ; exact ⟨u, fun h0 ↦ hu (congrFun h0 0)⟩
    have hZ_mrv := isPiMultivariateRegularlyVarying_linear_iid h_indep h_ident hα hp
      h_rv h_pos h_neg
      A hA
    have h_coord := hZ_mrv.tendsto_prob_coord_gt_div_norm (0 : Fin 1) one_pos
    have h_norm := tendsto_prob_norm_linear_iid_div h_indep h_ident hα hp h_rv h_pos h_neg A hA
    have h_prod := h_coord.mul h_norm
    have h_lim_eq : (1 : ℝ) ^ (-α) *
        (∫ θ : Metric.sphere (0 : Fin 1 → ℝ) 1, (max (θ.val 0) 0) ^ α
          ∂(linearSpectralMeasure A α p)) * (∑ u : κ, ‖fun _ : Fin 1 ↦ ψ u‖ ^ α) =
        ∑ u : κ, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α) := by
      rw [Real.one_rpow, one_mul, integral_linearSpectralMeasure hA α hp]
      have hW_pos : 0 < ∑ u : κ, ‖fun _ : Fin 1 ↦ ψ u‖ ^ α :=
        linearSpectralMeasure_total_pos hA α
      let S_int : ℝ := ∑ u : κ, ‖fun _ : Fin 1 ↦ ψ u‖ ^ α *
        (p * (max ((unitSphereProj (Fin 1) (fun _ ↦ ψ u)).val 0) 0) ^ α +
          (1 - p) * (max ((unitSphereProj (Fin 1) (-fun _ ↦ ψ u)).val 0) 0) ^ α)
      change (∑ u : κ, ‖fun _ : Fin 1 ↦ ψ u‖ ^ α)⁻¹ * S_int *
        (∑ u : κ, ‖fun _ : Fin 1 ↦ ψ u‖ ^ α) =
        ∑ u : κ, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α)
      rw [mul_right_comm, inv_mul_cancel₀ hW_pos.ne', one_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h_norm_u : ‖fun _ : Fin 1 ↦ ψ u‖ = |ψ u| := by simp [Real.norm_eq_abs]
      have h_proj : ∀ a : ℝ, a ≠ 0 →
          (unitSphereProj (Fin 1) (fun _ ↦ a)).val 0 = if 0 < a then 1 else -1 := fun a ha ↦ by
        have hne : (fun _ : Fin 1 ↦ a) ≠ 0 := fun h0 ↦ ha (congrFun h0 0)
        rw [unitSphereProj_of_ne_zero hne, Pi.smul_apply, smul_eq_mul,
          show ‖fun _ : Fin 1 ↦ a‖ = |a| by simp [Real.norm_eq_abs]]
        split_ifs with hpos
        · rw [abs_of_pos hpos, inv_mul_cancel₀ ha]
        · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
          rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ ha]
      rcases lt_trichotomy (ψ u) 0 with hu_neg | hu0 | hu_pos
      · have h1 := h_proj (ψ u) hu_neg.ne
        have h2 := h_proj (-ψ u) (neg_pos.mpr hu_neg).ne'
        rw [ite_eq_right hu_neg.not_gt] at h1; rw [ite_eq_left (neg_pos.mpr hu_neg)] at h2
        rw [show -(fun _ : Fin 1 ↦ ψ u) = fun _ ↦ -ψ u from rfl, h1, h2, h_norm_u,
          abs_of_neg hu_neg]
        simp [max_eq_right hu_neg.le, max_eq_left (neg_pos.mpr hu_neg).le, Real.zero_rpow hα.ne']
        ring
      · simp [hu0, Real.zero_rpow hα.ne']
      · have h1 := h_proj (ψ u) hu_pos.ne'
        have h2 := h_proj (-ψ u) (neg_lt_zero.mpr hu_pos).ne
        rw [ite_eq_left hu_pos] at h1; rw [ite_eq_right (neg_lt_zero.mpr hu_pos).not_gt] at h2
        rw [show -(fun _ : Fin 1 ↦ ψ u) = fun _ ↦ -ψ u from rfl, h1, h2, h_norm_u,
          abs_of_pos hu_pos]
        simp [max_eq_left hu_pos.le, max_eq_right (neg_nonpos.mpr hu_pos.le), Real.zero_rpow hα.ne']
        ring
    rw [h_lim_eq] at h_prod; refine h_prod.congr' ?_
    filter_upwards [hZ_mrv.eventually_pos_norm] with t ht_Z
    simp only [one_mul, A]; rw [div_mul_div_cancel₀ ht_Z.ne']
  · push Not at hψ
    have h_rhs0 : ∑ u : κ, (p * (max (ψ u) 0) ^ α + (1 - p) * (max (-ψ u) 0) ^ α) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_; simp [hψ u, Real.zero_rpow hα.ne']
    rw [h_rhs0]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h_empty : {ω | t < ∑ u : κ, ψ u * ξ u ω} = ∅ := by
      ext ω; simp [hψ, not_lt.mpr ht.le]
    rw [h_empty, measureReal_empty, zero_div]

end LinearIID

/-! ### 2. Two-Dimensional Independent Pareto Witness -/

section ParetoWitness

private lemma norm_fin2_basis0 : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
  rw [Pi.norm_def, Finset.univ_fin2]; simp

private lemma norm_fin2_basis1 : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := by
  rw [Pi.norm_def, Finset.univ_fin2]; simp

/-- Explicit two-dimensional independent Pareto witness on `Fin 2 → ℝ`: for any `α > 0`,
independent `paretoMeasure 1 α` coordinates are multivariate regularly varying of index `α` with
spectral measure `(1 / 2) δ_{(1, 0)} + (1 / 2) δ_{(0, 1)}`. -/
theorem isPiMultivariateRegularlyVarying_pareto_pi {α : ℝ} (hα : 0 < α) :
    IsPiMultivariateRegularlyVarying
      (Measure.pi (fun _ : Fin 2 ↦ paretoMeasure 1 α))
      (id : (Fin 2 → ℝ) → Fin 2 → ℝ) α
      ((1 / 2 : ℝ≥0∞) • Measure.dirac ⟨![1, 0], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis0⟩ +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨![0, 1], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis1⟩) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ paretoMeasure 1 α)
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let _ : IsProbabilityMeasure P := inferInstance
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun u ω ↦ ω u
  have h_indep : iIndepFun ξ P := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h_ident : ∀ u v : Fin 2, IdentDistrib (ξ u) (ξ v) P P := fun u v ↦
    ⟨(measurable_pi_apply u).aemeasurable, (measurable_pi_apply v).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 2 ↦ paretoMeasure 1 α) u).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ paretoMeasure 1 α) v).map_eq]⟩
  have h_map0 : ∀ s : Set ℝ, MeasurableSet s →
      P.real (ξ 0 ⁻¹' s) = (paretoMeasure 1 α).real s := fun s hs ↦ by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) hs,
      (measurePreserving_eval (fun _ : Fin 2 ↦ paretoMeasure 1 α) 0).map_eq]
  have h_ae_ge1 : ∀ᵐ z ∂(paretoMeasure 1 α), 1 ≤ z :=
    TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have h_par_Ioi : ∀ t : ℝ, 1 ≤ t → (paretoMeasure 1 α).real (Ioi t) = t ^ (-α) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [show (Ioi t : Set ℝ) = (Iic t)ᶜ by ext z; simp, measureReal_compl measurableSet_Iic,
      show (paretoMeasure 1 α).real univ = 1 by simp [measureReal_def], ← cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα, ite_eq_right (not_lt.mpr ht),
      sub_sub_cancel, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  have h_abs_eq : ∀ t : ℝ, 1 ≤ t → P.real {ω | t < |ξ 0 ω|} = t ^ (-α) := fun t ht ↦ by
    have h_meas_abs : MeasurableSet {z : ℝ | t < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h_set_ae : {z : ℝ | t < |z|} =ᵐ[paretoMeasure 1 α] Ioi t :=
      h_ae_ge1.mono fun z hz ↦ by
        change t < |z| ↔ t < z; rw [abs_of_nonneg (zero_le_one.trans hz)]
    rw [show {ω : Fin 2 → ℝ | t < |ξ 0 ω|} = ξ 0 ⁻¹' {z | t < |z|} from rfl,
      h_map0 _ h_meas_abs, measureReal_congr h_set_ae, h_par_Ioi t ht]
  have h_rv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < |ξ 0 ω|}) (-α) :=
    (Asymptotics.isRegularlyVarying_rpow (-α)).congr
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ (h_abs_eq t ht).symm)
  have h_pos_lim : Tendsto (fun t ↦ P.real {ω | t < ξ 0 ω} / P.real {ω | t < |ξ 0 ω|})
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have h_eq : P.real {ω | t < ξ 0 ω} = t ^ (-α) := by
      rw [show {ω : Fin 2 → ℝ | t < ξ 0 ω} = ξ 0 ⁻¹' Ioi t from rfl,
        h_map0 (Ioi t) measurableSet_Ioi, h_par_Ioi t ht]
    dsimp only
    rw [h_eq, h_abs_eq t ht, div_self (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) (-α)).ne']
  have h_neg_lim : Tendsto (fun t ↦ P.real {ω | ξ 0 ω < -t} / P.real {ω | t < |ξ 0 ω|})
      atTop (𝓝 (1 - 1)) := by
    rw [sub_self]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have h_ae0 : (Iio (-t) : Set ℝ) =ᵐ[paretoMeasure 1 α] (∅ : Set ℝ) :=
      h_ae_ge1.mono fun z hz ↦ by
        change z < -t ↔ False; simp only [iff_false, not_lt]; linarith
    have h_eq0 : P.real {ω | ξ 0 ω < -t} = 0 := by
      rw [show {ω : Fin 2 → ℝ | ξ 0 ω < -t} = ξ 0 ⁻¹' Iio (-t) from rfl,
        h_map0 (Iio (-t)) measurableSet_Iio, measureReal_congr h_ae0, measureReal_empty]
    dsimp only; rw [h_eq0, zero_div]
  let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hA : ∃ u : Fin 2, (fun i ↦ A i u) ≠ 0 :=
    ⟨0, fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [A] using congrFun h0 0)⟩
  have hmrv := isPiMultivariateRegularlyVarying_linear_iid h_indep h_ident hα
    (Set.right_mem_Icc.mpr zero_le_one) h_rv h_pos_lim h_neg_lim A hA
  have hZ_eq : (fun ω i ↦ ∑ u : Fin 2, A i u * ξ u ω) = (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
    ext ω i; simp [A, ξ]
  have h_spec_eq : linearSpectralMeasure A α 1 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨![1, 0], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis0⟩ +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨![0, 1], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis1⟩ := by
    have hc0 : (fun i : Fin 2 ↦ A i 0) = ![1, 0] := by ext i; fin_cases i <;> simp [A]
    have hc1 : (fun i : Fin 2 ↦ A i 1) = ![0, 1] := by ext i; fin_cases i <;> simp [A]
    have h_norm0 : ‖(fun i : Fin 2 ↦ A i 0)‖ = 1 := by rw [hc0]; exact norm_fin2_basis0
    have h_norm1 : ‖(fun i : Fin 2 ↦ A i 1)‖ = 1 := by rw [hc1]; exact norm_fin2_basis1
    have hu0 : unitSphereProj (Fin 2) (fun i ↦ A i 0) = ⟨![1, 0], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis0⟩ := by
      ext i; rw [unitSphereProj_of_ne_zero (fun h0 ↦ (one_ne_zero (α := ℝ))
        (by simpa [A] using congrFun h0 0)), h_norm0, inv_one, one_smul]; exact congrFun hc0 i
    have hu1 : unitSphereProj (Fin 2) (fun i ↦ A i 1) = ⟨![0, 1], by
        rw [mem_sphere_zero_iff_norm]; exact norm_fin2_basis1⟩ := by
      ext i; rw [unitSphereProj_of_ne_zero (fun h0 ↦ (one_ne_zero (α := ℝ))
        (by simpa [A] using congrFun h0 1)), h_norm1, inv_one, one_smul]; exact congrFun hc1 i
    rw [linearSpectralMeasure_def, Fin.sum_univ_two, Fin.sum_univ_two, h_norm0, h_norm1,
      Real.one_rpow, ENNReal.ofReal_one, one_smul, sub_self, ENNReal.ofReal_zero, zero_smul,
      add_zero, hu0, hu1, one_add_one_eq_two, ENNReal.ofReal_ofNat, smul_add,
      show ((2 : ℝ≥0∞)⁻¹) = (1 / 2 : ℝ≥0∞) by rw [one_div]]
    simp only [one_smul, zero_smul, add_zero]
  change IsPiMultivariateRegularlyVarying P (fun ω i ↦ ∑ u : Fin 2, A i u * ξ u ω) α
    (linearSpectralMeasure A α 1) at hmrv
  rwa [hZ_eq, h_spec_eq] at hmrv

end ParetoWitness

end ProbabilityTheory
