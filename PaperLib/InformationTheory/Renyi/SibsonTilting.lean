module

public import PaperLib.InformationTheory.Renyi.Divergence

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# General-Space Sibson Tilting and Kullback–Leibler Variational Identity

This module develops the general-space Sibson marginal and joint tilting construction
$(Q_U^*, P_{U,V}^*)$ for a probability measure $P$ on $U \times V$ at subcritical Rényi orders
$\alpha \in (0, 1)$, proves global optimality and unique attainment of $Q_U^*$ over product
references $Q \times P_V$, establishes the Kullback–Leibler variational identity, and derives
dominating-product density formulas whenever $P \ll \mu_U \times \mu_V$.

## Main declarations

* `InformationTheory.sibsonJointDensity`, `InformationTheory.sibsonJointPartition`,
  `InformationTheory.sibsonJointPartition_le_one`,
  `InformationTheory.sibsonJointPartition_ne_top`,
  `InformationTheory.sibsonJointPartition_ne_zero_of_ac`,
  `InformationTheory.ac_prod_marginals_of_ac_prod`: Sibson density, partition bound
  $Z_\alpha(P) \le 1$, nonvanishing under $P \ll P_U \times P_V$, and marginal-product domination.
* `InformationTheory.sibsonTiltedFst`, `InformationTheory.isProbabilityMeasure_sibsonTiltedFst`,
  `InformationTheory.renyiDiv_eq_of_sibsonTiltedFst`,
  `InformationTheory.renyiDiv_prod_ge_sibsonTiltedFst`,
  `InformationTheory.renyiDiv_prod_eq_sibsonTiltedFst_iff`: tilted marginal $Q_U^*$, exact
  evaluation, global product optimality, and unique attainment.
* `InformationTheory.sibsonTiltedJoint`,
  `InformationTheory.isProbabilityMeasure_sibsonTiltedJoint`,
  `InformationTheory.fst_sibsonTiltedJoint`, `InformationTheory.sibsonTiltedJoint_ac_self`,
  `InformationTheory.sibsonTiltedJoint_ac_prod`,
  `InformationTheory.klDiv_sibsonTiltedJoint_ne_top`,
  `InformationTheory.klDiv_sibsonTiltedJoint_prod_ne_top`,
  `InformationTheory.toReal_sibson_kl_variational_identity`,
  `InformationTheory.sibson_kl_variational_identity`: tilted joint law $P_{U,V}^*$ and the Sibson
  Kullback–Leibler variational identity.
* `InformationTheory.sibsonJointDensity_ae_eq_of_ac`,
  `InformationTheory.sibsonJointPartition_eq_of_ac`,
  `InformationTheory.sibsonTiltedFst_eq_withDensity_of_ac`: dominating-product representations.

## References

* Ananya Omanwar, Fady Alajaji, Tamás Linder, *Bounds on the Excess Minimum Risk via Generalized
  Information Divergence Measures*, arXiv:2505.24117 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section SibsonJointTilting

private lemma ennreal_rpow_mul_rpow_one_sub (x : ℝ≥0∞) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    x ^ α * x ^ (1 - α) = x := by
  rcases eq_or_ne x 0 with rfl | hx0; · simp [ENNReal.zero_rpow_of_pos hα₀]
  rcases eq_or_ne x ∞ with rfl | hxtop
  · simp [ENNReal.top_rpow_of_pos hα₀, ENNReal.top_rpow_of_pos (sub_pos.2 hα₁)]
  · rw [← ENNReal.rpow_add _ _ hx0 hxtop, add_sub_cancel, ENNReal.rpow_one]

private lemma ennreal_rpow_sub_one_mul {x : ℝ≥0∞} (hx : x ≠ ∞) {β : ℝ} (hβ : 0 < β) :
    x ^ (β - 1) * x = x ^ β := by
  rcases eq_or_ne x 0 with rfl | hx0; · simp [ENNReal.zero_rpow_of_pos hβ]
  nth_rw 2 [← ENNReal.rpow_one x]; rw [← ENNReal.rpow_add _ _ hx0 hx, sub_add_cancel]

private lemma lintegral_prod_indicator_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [SFinite ν] {A : Set U} (hA : MeasurableSet A)
    {f : U × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, (Prod.fst ⁻¹' A).indicator f p ∂(μ.prod ν) = ∫⁻ u in A, ∫⁻ v, f (u, v) ∂ν ∂μ := by
  rw [lintegral_prod _ (hf.indicator (hA.preimage measurable_fst)).aemeasurable,
    ← lintegral_indicator hA]
  exact lintegral_congr fun u ↦ by by_cases hu : u ∈ A <;> simp [hu]

private lemma lintegral_prod_indicator_snd {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [SFinite μ] [SFinite ν] {B : Set V} (hB : MeasurableSet B)
    {f : U × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, (Prod.snd ⁻¹' B).indicator f p ∂(μ.prod ν) = ∫⁻ v in B, ∫⁻ u, f (u, v) ∂μ ∂ν := by
  rw [lintegral_prod_symm _ (hf.indicator (hB.preimage measurable_snd)).aemeasurable,
    ← lintegral_indicator hB]
  exact lintegral_congr fun v ↦ by by_cases hv : v ∈ B <;> simp [hv]

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

/-- **Unnormalized Sibson joint density** $g_\alpha(u)$ on $U$ for a joint measure $P$. -/
noncomputable def sibsonJointDensity (α : ℝ) (P : Measure (U × V)) (u : U) : ℝ≥0∞ :=
  (∫⁻ v, P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α ∂P.snd) ^ α⁻¹

/-- Definitional unfolding of `sibsonJointDensity`. -/
theorem sibsonJointDensity_def (α : ℝ) (P : Measure (U × V)) (u : U) :
    sibsonJointDensity α P u =
      (∫⁻ v, P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α ∂P.snd) ^ α⁻¹ := (rfl)

/-- **Sibson joint partition function** $Z_\alpha(P) = \int g_\alpha(u) \, dP_U(u)$. -/
noncomputable def sibsonJointPartition (α : ℝ) (P : Measure (U × V)) : ℝ≥0∞ :=
  ∫⁻ u, sibsonJointDensity α P u ∂P.fst

/-- Definitional unfolding of `sibsonJointPartition`. -/
theorem sibsonJointPartition_def (α : ℝ) (P : Measure (U × V)) :
    sibsonJointPartition α P = ∫⁻ u, sibsonJointDensity α P u ∂P.fst := (rfl)

private lemma measurable_sibsonJointDensity (α : ℝ) (P : Measure (U × V)) [SFinite P.snd] :
    Measurable (sibsonJointDensity α P) :=
  ((Measure.measurable_rnDeriv P (P.fst.prod P.snd)).pow_const
    α).lintegral_prod_right'.pow_const α⁻¹

private lemma sibsonJointDensity_rpow (α : ℝ) (hα₀ : 0 < α) (P : Measure (U × V)) (u : U) :
    sibsonJointDensity α P u ^ α = ∫⁻ v, P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α ∂P.snd := by
  rw [sibsonJointDensity_def, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα₀.ne', ENNReal.rpow_one]

/-- For a probability measure $P$ on $U \times V$ and $\alpha \in (0, 1)$, $Z_\alpha(P) \le 1$. -/
theorem sibsonJointPartition_le_one (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : sibsonJointPartition α P ≤ 1 := by
  let f : U × V → ℝ≥0∞ := P.rnDeriv (P.fst.prod P.snd)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv P (P.fst.prod P.snd)
  have hpt : ∀ u : U, sibsonJointDensity α P u ≤ ∫⁻ v, f (u, v) ∂P.snd := fun u ↦ by
    have hhold : ∫⁻ v, f (u, v) ^ α ∂P.snd ≤ (∫⁻ v, f (u, v) ∂P.snd) ^ α := by
      simpa using ENNReal.lintegral_mul_norm_pow_le (μ := P.snd) (f := fun v ↦ f (u, v))
        (g := fun _ ↦ (1 : ℝ≥0∞)) (hf_meas.comp (measurable_prodMk_left (x := u))).aemeasurable
        aemeasurable_const hα₀.le (sub_pos.2 hα₁).le (add_sub_cancel α 1)
    exact (ENNReal.rpow_le_rpow hhold (inv_nonneg.2 hα₀.le)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one])
  exact (lintegral_mono hpt).trans (((lintegral_prod f hf_meas.aemeasurable).symm.trans_le
    Measure.lintegral_rnDeriv_le).trans_eq measure_univ)

/-- For a probability measure $P$ and $\alpha \in (0, 1)$, $Z_\alpha(P) \ne \infty$. -/
theorem sibsonJointPartition_ne_top (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : sibsonJointPartition α P ≠ ∞ :=
  ((sibsonJointPartition_le_one P hα₀ hα₁).trans_lt ENNReal.one_lt_top).ne

private lemma sibson_log_partition_nonneg (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    0 ≤ α / (α - 1) * Real.log (sibsonJointPartition α P).toReal :=
  mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hα₁.le))
    (Real.log_nonpos (ENNReal.toReal_pos hZ0 (sibsonJointPartition_ne_top P hα₀ hα₁)).le
      (ENNReal.toReal_mono ENNReal.one_ne_top (sibsonJointPartition_le_one P hα₀ hα₁)))

/-- When a probability measure $P$ satisfies $P \ll P_U \times P_V$ and $\alpha > 0$,
$Z_\alpha(P) \ne 0$. -/
theorem sibsonJointPartition_ne_zero_of_ac (P : Measure (U × V)) [IsProbabilityMeasure P]
    (hP : P ≪ P.fst.prod P.snd) {α : ℝ} (hα₀ : 0 < α) : sibsonJointPartition α P ≠ 0 := by
  intro h0
  let f : U × V → ℝ≥0∞ := P.rnDeriv (P.fst.prod P.snd)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv P (P.fst.prod P.snd)
  have hu0 : ∀ᵐ u ∂P.fst, sibsonJointDensity α P u = 0 :=
    (lintegral_eq_zero_iff (measurable_sibsonJointDensity α P)).1 h0
  refine (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ?_
  rw [← measure_univ (μ := P), ← Measure.lintegral_rnDeriv hP,
    lintegral_prod f hf_meas.aemeasurable]
  refine (lintegral_eq_zero_iff hf_meas.lintegral_prod_right').2 (hu0.mono fun u hu ↦ ?_)
  have hvα : ∫⁻ v, f (u, v) ^ α ∂P.snd = 0 := by
    rw [← sibsonJointDensity_rpow α hα₀ P u, hu, ENNReal.zero_rpow_of_pos hα₀]
  have hv0 : ∀ᵐ v ∂P.snd, f (u, v) ^ α = 0 :=
    (lintegral_eq_zero_iff ((hf_meas.comp measurable_prodMk_left).pow_const α)).1 hvα
  refine (lintegral_eq_zero_iff (hf_meas.comp measurable_prodMk_left)).2 (hv0.mono fun v hv ↦ ?_)
  have hfv : (f (u, v) ^ α) ^ α⁻¹ = 0 := by rw [hv, ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀)]
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one] at hfv

/-- **Sibson tilted first marginal** $Q_U^*$ on $U$ with density $Z_\alpha(P)^{-1} g_\alpha$. -/
noncomputable def sibsonTiltedFst (α : ℝ) (P : Measure (U × V)) : Measure U :=
  P.fst.withDensity fun u ↦ (sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u

/-- Definitional unfolding of `sibsonTiltedFst`. -/
theorem sibsonTiltedFst_def (α : ℝ) (P : Measure (U × V)) :
    sibsonTiltedFst α P =
      P.fst.withDensity fun u ↦ (sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u := (rfl)

/-- When $\alpha \in (0, 1)$ and $Z_\alpha(P) \ne 0$, `sibsonTiltedFst α P` is a probability
measure. -/
theorem isProbabilityMeasure_sibsonTiltedFst (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    IsProbabilityMeasure (sibsonTiltedFst α P) := ⟨by
  rw [sibsonTiltedFst_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_const_mul _ (measurable_sibsonJointDensity α P), ← sibsonJointPartition_def]
  exact ENNReal.inv_mul_cancel hZ0 (sibsonJointPartition_ne_top P hα₀ hα₁)⟩

private lemma hellingerIntegral_prod_eq_sibson (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (Q : Measure U) [IsProbabilityMeasure Q] :
    hellingerIntegral α P (Q.prod P.snd) =
      hellingerIntegral α (P.fst.withDensity (sibsonJointDensity α P)) Q := by
  let ρ₀ : Measure (U × V) := P.fst.prod P.snd; let μ : Measure U := P.fst + Q
  let ρ : Measure (U × V) := μ.prod P.snd; let f : U × V → ℝ≥0∞ := P.rnDeriv ρ₀
  let g : U → ℝ≥0∞ := sibsonJointDensity α P
  let u₀ : U → ℝ≥0∞ := P.fst.rnDeriv μ; let q₀ : U → ℝ≥0∞ := Q.rnDeriv μ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv P ρ₀
  have hg_meas : Measurable g := measurable_sibsonJointDensity α P
  have hu₀_meas : Measurable u₀ := Measure.measurable_rnDeriv P.fst μ
  have hq₀_meas : Measurable q₀ := Measure.measurable_rnDeriv Q μ
  have hPfst_wd : P.fst = μ.withDensity u₀ :=
    (Measure.withDensity_rnDeriv_eq P.fst μ (Measure.AbsolutelyContinuous.rfl.add_right Q)).symm
  have hQ_ac : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P.fst
  have hρ₀_wd : ρ₀ = ρ.withDensity (fun p ↦ u₀ p.1) := by
    dsimp [ρ₀, ρ]; nth_rw 1 [hPfst_wd]; exact prod_withDensity_left hu₀_meas
  have hQprod_wd : Q.prod P.snd = ρ.withDensity (fun p ↦ q₀ p.1) := by
    dsimp [ρ]; nth_rw 1 [(Measure.withDensity_rnDeriv_eq Q μ hQ_ac).symm]
    exact prod_withDensity_left hq₀_meas
  have hQprod_ac : Q.prod P.snd ≪ ρ := hQprod_wd ▸ withDensity_absolutelyContinuous ρ _
  have hρ₀_ac : ρ₀ ≪ ρ := hρ₀_wd ▸ withDensity_absolutelyContinuous ρ _
  have hPs_sing : P.singularPart ρ₀ ⟂ₘ ρ := by
    obtain ⟨T, hT, hPsT, hρ₀Tc⟩ := Measure.mutuallySingular_singularPart P ρ₀
    have hmk_meas : Measurable fun u : U ↦ P.snd (Prod.mk u ⁻¹' Tᶜ) := by
      have heq : (fun u : U ↦ P.snd (Prod.mk u ⁻¹' Tᶜ)) =
          fun u ↦ ∫⁻ v, Tᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v) ∂P.snd := by
        ext u; rw [← lintegral_indicator_one (measurable_prodMk_left hT.compl)]
        exact lintegral_congr fun v ↦ by by_cases hv : (u, v) ∈ T <;> simp [hv]
      rw [heq]; exact (measurable_const.indicator hT.compl).lintegral_prod_right'
    rw [Measure.prod_apply hT.compl, lintegral_eq_zero_iff hmk_meas] at hρ₀Tc
    let N : Set U := {u : U | P.snd (Prod.mk u ⁻¹' Tᶜ) ≠ 0}
    have hN : MeasurableSet N := (measurableSet_eq_fun hmk_meas measurable_const).compl
    have hPsN : P.singularPart ρ₀ (Prod.fst ⁻¹' N) = 0 :=
      le_antisymm (((Measure.singularPart_le P ρ₀) _).trans_eq
        ((Measure.fst_apply hN).symm.trans (ae_iff.1 hρ₀Tc))) zero_le
    let B : Set (U × V) := Tᶜ ∩ (Prod.fst ⁻¹' N)ᶜ
    have hB : MeasurableSet B := hT.compl.inter (hN.preimage measurable_fst).compl
    refine ⟨Bᶜ, hB.compl, ?_, ?_⟩
    · simp only [B, compl_inter, compl_compl]; exact measure_union_null hPsT hPsN
    · rw [compl_compl, Measure.prod_apply hB]
      refine (lintegral_congr fun u ↦ ?_).trans lintegral_zero
      by_cases hu : u ∈ N
      · rw [show Prod.mk u ⁻¹' B = ∅ from by ext v; simp [B, hu], measure_empty]
      · exact measure_mono_null (fun v hv ↦ hv.1) (not_ne_iff.1 hu)
  have hP_rn : P.rnDeriv ρ =ᵐ[ρ] fun p ↦ f p * u₀ p.1 := by
    have hdec : P.rnDeriv ρ =ᵐ[ρ]
        (P.singularPart ρ₀).rnDeriv ρ + (ρ₀.withDensity f).rnDeriv ρ := by
      conv_lhs => rw [P.haveLebesgueDecomposition_add ρ₀]
      exact Measure.rnDeriv_add' (P.singularPart ρ₀) (ρ₀.withDensity f) ρ
    filter_upwards [hdec, Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hρ₀_ac
      hf_meas.aemeasurable, hρ₀_wd ▸ Measure.rnDeriv_withDensity ρ (hu₀_meas.comp measurable_fst),
      (Measure.rnDeriv_eq_zero _ ρ).2 hPs_sing] with p hp hwdp hρ₀p hPsp
    simp [hp, hPsp, hwdp, hρ₀p]
  have hQprod_rn : (Q.prod P.snd).rnDeriv ρ =ᵐ[ρ] fun p ↦ q₀ p.1 :=
    hQprod_wd ▸ Measure.rnDeriv_withDensity ρ (hq₀_meas.comp measurable_fst)
  have : IsFiniteMeasure (P.fst.withDensity g) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (sibsonJointPartition_le_one P hα₀ hα₁).trans_lt ENNReal.one_lt_top⟩
  have hν_rn : (P.fst.withDensity g).rnDeriv μ =ᵐ[μ] fun u ↦ g u * u₀ u := by
    have hν_wd : P.fst.withDensity g = μ.withDensity (fun u ↦ g u * u₀ u) := by
      rw [hPfst_wd, ← withDensity_mul μ hu₀_meas hg_meas]
      exact withDensity_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
    exact hν_wd ▸ Measure.rnDeriv_withDensity μ (hg_meas.mul hu₀_meas)
  have hL : ∫⁻ p, P.rnDeriv ρ p ^ α * (Q.prod P.snd).rnDeriv ρ p ^ (1 - α) ∂ρ =
      ∫⁻ p, (f p * u₀ p.1) ^ α * q₀ p.1 ^ (1 - α) ∂ρ :=
    lintegral_congr_ae (hP_rn.mp (hQprod_rn.mono fun p hq hp ↦ by dsimp only; rw [hp, hq]))
  have hR : ∫⁻ u, (P.fst.withDensity g).rnDeriv μ u ^ α * Q.rnDeriv μ u ^ (1 - α) ∂μ =
      ∫⁻ u, (g u * u₀ u) ^ α * q₀ u ^ (1 - α) ∂μ :=
    lintegral_congr_ae (hν_rn.mono fun u hu ↦ by dsimp only; rw [hu])
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hQprod_ac hα₀ hα₁,
    hellingerIntegral_eq_lintegral_rnDeriv_mul hQ_ac hα₀ hα₁, hL, hR,
    lintegral_prod (fun p ↦ (f p * u₀ p.1) ^ α * q₀ p.1 ^ (1 - α))
      (((hf_meas.mul (hu₀_meas.comp measurable_fst)).pow_const α).mul
        ((hq₀_meas.comp measurable_fst).pow_const (1 - α))).aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hfu : Measurable fun v ↦ f (u, v) := hf_meas.comp measurable_prodMk_left
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc]
  rw [lintegral_mul_const _ (hfu.pow_const α), ← sibsonJointDensity_rpow α hα₀ P u,
    ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hα₀.le]

private lemma hellingerIntegral_prod_eq_partition_mul (P : Measure (U × V))
    [IsProbabilityMeasure P] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hZ0 : sibsonJointPartition α P ≠ 0) (Q : Measure U) [IsProbabilityMeasure Q] :
    hellingerIntegral α P (Q.prod P.snd) =
      sibsonJointPartition α P ^ α * hellingerIntegral α (sibsonTiltedFst α P) Q := by
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  let Z : ℝ≥0∞ := sibsonJointPartition α P; let z : ℝ≥0 := Z.toNNReal
  have hZtop : Z ≠ ∞ := sibsonJointPartition_ne_top P hα₀ hα₁
  have hz_coe : (z : ℝ≥0∞) = Z := ENNReal.coe_toNNReal hZtop
  have hsmul : P.fst.withDensity (sibsonJointDensity α P) = z • sibsonTiltedFst α P := by
    refine Measure.ext fun A hA ↦ ?_
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hz_coe, sibsonTiltedFst_def,
      withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_const_mul Z (f := fun u ↦ Z⁻¹ * sibsonJointDensity α P u)
        (measurable_const.mul (measurable_sibsonJointDensity α P))]
    exact lintegral_congr fun u ↦ by rw [← mul_assoc, ENNReal.mul_inv_cancel hZ0 hZtop, one_mul]
  rw [hellingerIntegral_prod_eq_sibson P hα₀ hα₁ Q, hsmul]
  let μ : Measure U := z • sibsonTiltedFst α P + Q
  have h2_ac : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' (z • sibsonTiltedFst α P)
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul h2_ac hα₀ hα₁,
    hellingerIntegral_eq_lintegral_rnDeriv_mul h2_ac hα₀ hα₁,
    ← lintegral_const_mul (Z ^ α)
      (f := fun x ↦ (sibsonTiltedFst α P).rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α))
      (((Measure.measurable_rnDeriv (sibsonTiltedFst α P) μ).pow_const α).mul
        ((Measure.measurable_rnDeriv Q μ).pow_const (1 - α)))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_smul_left (sibsonTiltedFst α P) μ z] with u hu
  rw [hu, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, hz_coe,
    ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc]

/-- **Closed-form Rényi divergence at the Sibson tilted marginal** ($0 < \alpha < 1$). -/
theorem renyiDiv_eq_of_sibsonTiltedFst (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) =
      ENNReal.ofReal (α / (α - 1) * Real.log (sibsonJointPartition α P).toReal) := by
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  set Z : ℝ≥0∞ := sibsonJointPartition α P
  have hZtop : Z ≠ ∞ := sibsonJointPartition_ne_top P hα₀ hα₁
  have hz_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
  have hZ_eq : sibsonJointPartition α P ^ α = ENNReal.ofReal (Z.toReal ^ α) := by
    rw [← ENNReal.ofReal_rpow_of_pos hz_pos, ENNReal.ofReal_toReal hZtop]
  rw [renyiDiv_ofReal hα₀ hα₁.ne,
    hellingerIntegral_prod_eq_partition_mul P hα₀ hα₁ hZ0 (sibsonTiltedFst α P),
    hellingerIntegral_self (sibsonTiltedFst α P) hα₀.le, measure_univ, mul_one, hZ_eq,
    ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hz_pos α), Real.log_rpow hz_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]
  congr 1; ring

/-- **Global Sibson optimality over product references** ($0 < \alpha < 1$). -/
theorem renyiDiv_prod_ge_sibsonTiltedFst (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (Q : Measure U) [IsProbabilityMeasure Q] :
    renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) ≤
      renyiDiv (ENNReal.ofReal α) P (Q.prod P.snd) := by
  have hinv : ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) := by rw [← inv_neg, neg_sub]
  have hrew : ∀ R : Measure U, renyiDiv (ENNReal.ofReal α) P (R.prod P.snd) =
      ENNReal.ofReal (1 - α)⁻¹ *
        (-ENNReal.log (hellingerIntegral α P (R.prod P.snd))).toENNReal := fun R ↦ by
    rw [renyiDiv_ofReal hα₀ hα₁.ne, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
      EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_pos.2 (sub_pos.2 hα₁)).le),
      EReal.real_coe_toENNReal]
  rw [hrew (sibsonTiltedFst α P), hrew Q]
  refine mul_le_mul_right (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2
    (ENNReal.log_monotone ?_))) _
  by_cases hZ0 : sibsonJointPartition α P = 0
  · have : IsFiniteMeasure (P.fst.withDensity (sibsonJointDensity α P)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (sibsonJointPartition_le_one P hα₀ hα₁).trans_lt ENNReal.one_lt_top⟩
    have hle : hellingerIntegral α P (Q.prod P.snd) ≤ 0 := by
      rw [hellingerIntegral_prod_eq_sibson P hα₀ hα₁ Q]
      refine (hellingerIntegral_le_rpow_mul_rpow hα₀ hα₁).trans_eq ?_
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← sibsonJointPartition_def,
        hZ0, ENNReal.zero_rpow_of_pos hα₀, zero_mul]
    rw [le_antisymm hle zero_le]; exact zero_le
  · have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
    rw [hellingerIntegral_prod_eq_partition_mul P hα₀ hα₁ hZ0 Q,
      hellingerIntegral_prod_eq_partition_mul P hα₀ hα₁ hZ0 (sibsonTiltedFst α P),
      hellingerIntegral_self (sibsonTiltedFst α P) hα₀.le, measure_univ]
    exact mul_le_mul_of_nonneg_left (hellingerIntegral_le_one hα₁.le) zero_le

/-- **Unique attainment of the Sibson product infimum** ($0 < \alpha < 1$). -/
theorem renyiDiv_prod_eq_sibsonTiltedFst_iff (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0)
    (Q : Measure U) [IsProbabilityMeasure Q] :
    renyiDiv (ENNReal.ofReal α) P (Q.prod P.snd) =
        renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) ↔
      Q = sibsonTiltedFst α P := by
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  set Z : ℝ≥0∞ := sibsonJointPartition α P
  have hZtop : Z ≠ ∞ := sibsonJointPartition_ne_top P hα₀ hα₁
  have hz_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
  have hZ_eq : sibsonJointPartition α P ^ α = ENNReal.ofReal (Z.toReal ^ α) := by
    rw [← ENNReal.ofReal_rpow_of_pos hz_pos, ENNReal.ofReal_toReal hZtop]
  have hpyth : renyiDiv (ENNReal.ofReal α) P (Q.prod P.snd) =
      renyiDiv (ENNReal.ofReal α) (sibsonTiltedFst α P) Q +
        ENNReal.ofReal (α / (α - 1) * Real.log Z.toReal) := by
    rw [renyiDiv_ofReal hα₀ hα₁.ne, renyiDiv_ofReal hα₀ hα₁.ne,
      hellingerIntegral_prod_eq_partition_mul P hα₀ hα₁ hZ0 Q, hZ_eq, ENNReal.log_mul_add,
      ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hz_pos α), Real.log_rpow hz_pos]
    let c : ℝ := (α - 1)⁻¹; let r : ℝ := α * Real.log Z.toReal
    have hc_neg : c < 0 := inv_lt_zero.2 (sub_lt_zero.2 hα₁)
    have hL_le : ENNReal.log (hellingerIntegral α (sibsonTiltedFst α P) Q) ≤ 0 :=
      ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one hα₁.le)
    have hdistrib : 0 ≤ (c : EReal) * ENNReal.log (hellingerIntegral α (sibsonTiltedFst α P) Q) ∧
        (c : EReal) * ((r : EReal) + ENNReal.log (hellingerIntegral α (sibsonTiltedFst α P) Q)) =
          (c : EReal) * ENNReal.log (hellingerIntegral α (sibsonTiltedFst α P) Q) +
            ((c * r : ℝ) : EReal) := by
      generalize ENNReal.log (hellingerIntegral α (sibsonTiltedFst α P) Q) = L at hL_le ⊢
      induction L with
      | bot => rw [show (r : EReal) + ⊥ = ⊥ from rfl, EReal.coe_mul_bot_of_neg hc_neg]
               exact ⟨le_top, (EReal.top_add_coe (c * r)).symm⟩
      | coe x => refine ⟨by rw [← EReal.coe_mul, EReal.coe_nonneg]; exact
                   mul_nonneg_of_nonpos_of_nonpos hc_neg.le (EReal.coe_nonpos.1 hL_le), ?_⟩
                 rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1
                 ring
      | top => exact absurd hL_le (by simp)
    rw [hdistrib.2, show c * r = α / (α - 1) * Real.log Z.toReal by dsimp [c, r]; ring,
      EReal.toENNReal_add hdistrib.1
        (EReal.coe_nonneg.2 (sibson_log_partition_nonneg P hα₀ hα₁ hZ0)),
      EReal.real_coe_toENNReal]
  rw [hpyth, renyiDiv_eq_of_sibsonTiltedFst P hα₀ hα₁ hZ0]
  nth_rw 2 [← zero_add (ENNReal.ofReal (α / (α - 1) * Real.log Z.toReal))]
  rw [ENNReal.add_left_inj ENNReal.ofReal_ne_top,
    renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hα₀).ne', eq_comm]

/-- **Sibson tilted joint distribution** $P_{U,V}^*$ on $U \times V$. -/
noncomputable def sibsonTiltedJoint (α : ℝ) (P : Measure (U × V)) : Measure (U × V) :=
  (P.fst.prod P.snd).withDensity fun p ↦
    (sibsonJointPartition α P)⁻¹ * P.rnDeriv (P.fst.prod P.snd) p ^ α *
      sibsonJointDensity α P p.1 ^ (1 - α)

/-- Definitional unfolding of `sibsonTiltedJoint`. -/
theorem sibsonTiltedJoint_def (α : ℝ) (P : Measure (U × V)) :
    sibsonTiltedJoint α P = (P.fst.prod P.snd).withDensity fun p ↦
      (sibsonJointPartition α P)⁻¹ * P.rnDeriv (P.fst.prod P.snd) p ^ α *
        sibsonJointDensity α P p.1 ^ (1 - α) := (rfl)

private lemma measurable_sibsonTiltedJoint_density (α : ℝ) (P : Measure (U × V)) [SFinite P.snd] :
    Measurable fun p : U × V ↦ (sibsonJointPartition α P)⁻¹ * P.rnDeriv (P.fst.prod P.snd) p ^ α *
      sibsonJointDensity α P p.1 ^ (1 - α) :=
  (measurable_const.mul ((Measure.measurable_rnDeriv P (P.fst.prod P.snd)).pow_const α)).mul
    (((measurable_sibsonJointDensity α P).comp measurable_fst).pow_const (1 - α))

private lemma lintegral_sibsonTiltedJoint_density_snd (P : Measure (U × V))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (u : U) :
    ∫⁻ v, (sibsonJointPartition α P)⁻¹ * P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α *
        sibsonJointDensity α P u ^ (1 - α) ∂P.snd =
      (sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u := by
  have hcongr : ∫⁻ v, (sibsonJointPartition α P)⁻¹ * P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α *
        sibsonJointDensity α P u ^ (1 - α) ∂P.snd =
      ∫⁻ v, P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α *
        ((sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u ^ (1 - α)) ∂P.snd :=
    lintegral_congr fun _ ↦ by ring
  have hmeas : Measurable fun v ↦ P.rnDeriv (P.fst.prod P.snd) (u, v) :=
    (Measure.measurable_rnDeriv P (P.fst.prod P.snd)).comp measurable_prodMk_left
  rw [hcongr, lintegral_mul_const _ (hmeas.pow_const α), ← sibsonJointDensity_rpow α hα₀ P u,
    show sibsonJointDensity α P u ^ α * ((sibsonJointPartition α P)⁻¹ *
        sibsonJointDensity α P u ^ (1 - α)) = (sibsonJointPartition α P)⁻¹ *
      (sibsonJointDensity α P u ^ α * sibsonJointDensity α P u ^ (1 - α)) by ring,
    ennreal_rpow_mul_rpow_one_sub _ hα₀ hα₁]

/-- When $\alpha \in (0, 1)$ and $Z_\alpha(P) \ne 0$, `sibsonTiltedJoint α P` is a probability
measure. -/
theorem isProbabilityMeasure_sibsonTiltedJoint (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    IsProbabilityMeasure (sibsonTiltedJoint α P) := ⟨by
  rw [sibsonTiltedJoint_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod _ (measurable_sibsonTiltedJoint_density α P).aemeasurable]
  simp_rw [lintegral_sibsonTiltedJoint_density_snd P hα₀ hα₁]
  rw [lintegral_const_mul _ (measurable_sibsonJointDensity α P), ← sibsonJointPartition_def]
  exact ENNReal.inv_mul_cancel hZ0 (sibsonJointPartition_ne_top P hα₀ hα₁)⟩

/-- The first marginal of `sibsonTiltedJoint α P` coincides with `sibsonTiltedFst α P`. -/
@[simp, grind =]
theorem fst_sibsonTiltedJoint (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : (sibsonTiltedJoint α P).fst = sibsonTiltedFst α P := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.fst_apply hA, sibsonTiltedJoint_def,
    withDensity_apply _ (hA.preimage measurable_fst),
    ← lintegral_indicator (hA.preimage measurable_fst),
    lintegral_prod_indicator_fst P.fst P.snd hA (measurable_sibsonTiltedJoint_density α P)]
  simp_rw [lintegral_sibsonTiltedJoint_density_snd P hα₀ hα₁, ← withDensity_apply _ hA,
    ← sibsonTiltedFst_def]

/-- `sibsonTiltedJoint α P` is absolutely continuous with respect to $P$. -/
theorem sibsonTiltedJoint_ac_self (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) : sibsonTiltedJoint α P ≪ P := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ ?_
  have hwd0 : ∫⁻ p in E, P.rnDeriv (P.fst.prod P.snd) p ∂(P.fst.prod P.snd) = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le E).trans_eq hPE) zero_le
  rw [setLIntegral_eq_zero_iff hE (Measure.measurable_rnDeriv P (P.fst.prod P.snd))] at hwd0
  rw [sibsonTiltedJoint_def, withDensity_apply _ hE,
    setLIntegral_eq_zero_iff hE (measurable_sibsonTiltedJoint_density α P)]
  filter_upwards [hwd0] with p hp hpE
  rw [hp hpE, ENNReal.zero_rpow_of_pos hα₀, mul_zero, zero_mul]

/-- `sibsonTiltedJoint α P` is absolutely continuous with respect to $Q_U^* \times P_V$. -/
theorem sibsonTiltedJoint_ac_prod (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    sibsonTiltedJoint α P ≪ (sibsonTiltedFst α P).prod P.snd := by
  let φ : U → ℝ≥0∞ := fun u ↦ (sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u
  have hφ_meas : Measurable φ := measurable_const.mul (measurable_sibsonJointDensity α P)
  have hprod_wd : (sibsonTiltedFst α P).prod P.snd =
      (P.fst.prod P.snd).withDensity (fun p ↦ φ p.1) := by
    rw [sibsonTiltedFst_def]; exact prod_withDensity_left hφ_meas
  refine Measure.AbsolutelyContinuous.mk fun E hE hRE ↦ ?_
  rw [hprod_wd, withDensity_apply _ hE] at hRE
  rw [sibsonTiltedJoint_def, withDensity_apply _ hE,
    setLIntegral_eq_zero_iff hE (measurable_sibsonTiltedJoint_density α P)]
  filter_upwards [(setLIntegral_eq_zero_iff hE (hφ_meas.comp measurable_fst)).1 hRE] with p hp hpE
  rw [(mul_eq_zero.1 (hp hpE)).resolve_left
      (ENNReal.inv_ne_zero.2 (sibsonJointPartition_ne_top P hα₀ hα₁)),
    ENNReal.zero_rpow_of_pos (sub_pos.2 hα₁), mul_zero]

private lemma sibsonTiltedJoint_rnDeriv_and_llr (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    let Pstar := sibsonTiltedJoint α P; let R := (sibsonTiltedFst α P).prod P.snd
    let Z := sibsonJointPartition α P
    ∀ᵐ p ∂Pstar,
      Pstar.rnDeriv P p =
        Z⁻¹ * P.rnDeriv (P.fst.prod P.snd) p ^ (α - 1) * sibsonJointDensity α P p.1 ^ (1 - α) ∧
      Pstar.rnDeriv R p = P.rnDeriv (P.fst.prod P.snd) p ^ α * sibsonJointDensity α P p.1 ^ (-α) ∧
      α * llr Pstar P p + (1 - α) * llr Pstar R p = -α * Real.log Z.toReal := by
  intro Pstar R Z; have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let ρ₀ : Measure (U × V) := P.fst.prod P.snd; let f : U × V → ℝ≥0∞ := P.rnDeriv ρ₀
  let g : U → ℝ≥0∞ := sibsonJointDensity α P
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  have hz_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 (sibsonJointPartition_ne_top P hα₀ hα₁)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv P ρ₀
  have hg_meas : Measurable g := measurable_sibsonJointDensity α P
  let w : U × V → ℝ≥0∞ := fun p ↦ Z⁻¹ * f p ^ α * g p.1 ^ (1 - α)
  have hPstar_ac_ρ₀ : Pstar ≪ ρ₀ := by
    change sibsonTiltedJoint α P ≪ ρ₀; rw [sibsonTiltedJoint_def]
    exact withDensity_absolutelyContinuous ρ₀ _
  obtain ⟨T, hT, hPsT, hρ₀Tc⟩ := Measure.mutuallySingular_singularPart P ρ₀
  let φ : U × V → ℝ≥0∞ := fun p ↦ Z⁻¹ * f p ^ (α - 1) * g p.1 ^ (1 - α)
  have hφ₀_meas : Measurable (T.indicator φ) :=
    ((measurable_const.mul (hf_meas.pow_const (α - 1))).mul
      ((hg_meas.comp measurable_fst).pow_const (1 - α))).indicator hT
  have hP_eq : Pstar = P.withDensity (T.indicator φ) := by
    refine Measure.ext fun E hE ↦ ?_
    change sibsonTiltedJoint α P E = _; rw [sibsonTiltedJoint_def, withDensity_apply _ hE,
      withDensity_apply _ hE]
    conv_rhs =>
      rw [← lintegral_indicator hE, P.haveLebesgueDecomposition_add ρ₀, lintegral_add_measure]
    have hsing0 : ∫⁻ p, E.indicator (T.indicator φ) p ∂P.singularPart ρ₀ = 0 := by
      rw [lintegral_eq_zero_iff (hφ₀_meas.indicator hE)]
      exact ae_iff.2 (measure_mono_null
        (fun p hp ↦ by by_contra hpT; exact hp (by simp [hpT])) hPsT)
    rw [hsing0, zero_add, lintegral_withDensity_eq_lintegral_mul₀ hf_meas.aemeasurable
      (hφ₀_meas.indicator hE).aemeasurable, ← lintegral_indicator hE]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.2 hρ₀Tc, Measure.rnDeriv_lt_top P ρ₀] with p hpT hf_top
    by_cases hpE : p ∈ E
    · dsimp only [Pi.mul_apply, φ]
      rw [indicator_of_mem hpE, indicator_of_mem hpE, indicator_of_mem hpT]
      change Z⁻¹ * f p ^ α * g p.1 ^ (1 - α) = f p * (Z⁻¹ * f p ^ (α - 1) * g p.1 ^ (1 - α))
      rw [show f p * (Z⁻¹ * f p ^ (α - 1) * g p.1 ^ (1 - α)) =
        Z⁻¹ * (f p ^ (α - 1) * f p) * g p.1 ^ (1 - α) by ring,
        ennreal_rpow_sub_one_mul hf_top.ne hα₀]
    · simp [hpE]
  have hrn_P : Pstar.rnDeriv P =ᵐ[Pstar] φ := by
    filter_upwards [(sibsonTiltedJoint_ac_self P hα₀).ae_le
        (hP_eq ▸ Measure.rnDeriv_withDensity P hφ₀_meas),
      ae_iff.2 (hPstar_ac_ρ₀ hρ₀Tc)] with p hp2 hp3
    simpa [indicator_of_mem hp3] using hp2
  let ψ : U × V → ℝ≥0∞ := fun p ↦ f p ^ α * g p.1 ^ (-α)
  have hψ_meas : Measurable ψ :=
    (hf_meas.pow_const α).mul ((hg_meas.comp measurable_fst).pow_const (-α))
  have hg_lt_top : ∀ᵐ p ∂ρ₀, g p.1 < ∞ := QuasiMeasurePreserving.ae
    Measure.quasiMeasurePreserving_fst (ae_lt_top hg_meas (sibsonJointPartition_ne_top P hα₀ hα₁))
  have hR_eq : Pstar = R.withDensity ψ := by
    have hR_wd : R = ρ₀.withDensity (fun p ↦ Z⁻¹ * g p.1) := by
      change (sibsonTiltedFst α P).prod P.snd = _; rw [sibsonTiltedFst_def]
      exact prod_withDensity_left (measurable_const.mul hg_meas)
    change sibsonTiltedJoint α P = _; rw [sibsonTiltedJoint_def, hR_wd,
      ← withDensity_mul ρ₀ (f := fun p ↦ Z⁻¹ * g p.1) (g := ψ)
        (measurable_const.mul (hg_meas.comp measurable_fst)) hψ_meas]
    refine withDensity_congr_ae (hg_lt_top.mono fun p hg_top ↦ ?_)
    dsimp only [Pi.mul_apply, ψ]
    rw [show Z⁻¹ * g p.1 * (f p ^ α * g p.1 ^ (-α)) =
      Z⁻¹ * f p ^ α * (g p.1 ^ ((1 - α) - 1) * g p.1) by ring_nf,
      ennreal_rpow_sub_one_mul hg_top.ne h1α]
  have hrn_R : Pstar.rnDeriv R =ᵐ[Pstar] ψ :=
    (sibsonTiltedJoint_ac_prod P hα₀ hα₁).ae_le (hR_eq ▸ Measure.rnDeriv_withDensity R hψ_meas)
  have hw_ne0 : ∀ᵐ p ∂Pstar, w p ≠ 0 := by
    have h1 : ∀ᵐ p ∂ρ₀.withDensity w, w p ≠ 0 := (ae_withDensity_iff
      (measurable_sibsonTiltedJoint_density α P)).2 (Filter.Eventually.of_forall fun _ h ↦ h)
    rwa [← sibsonTiltedJoint_def] at h1
  filter_upwards [hrn_P, hrn_R, hw_ne0, hPstar_ac_ρ₀.ae_le (Measure.rnDeriv_lt_top P ρ₀),
    hPstar_ac_ρ₀.ae_le hg_lt_top] with p hpP hpR hwp hf_top hg_top
  refine ⟨hpP, hpR, ?_⟩
  have ha_pos : 0 < (f p).toReal := ENNReal.toReal_pos
    (fun hf0 ↦ hwp (by simp [w, hf0, ENNReal.zero_rpow_of_pos hα₀])) hf_top.ne
  have hb_pos : 0 < (g p.1).toReal := ENNReal.toReal_pos
    (fun hg0 ↦ hwp (by simp [w, hg0, ENNReal.zero_rpow_of_pos h1α])) hg_top.ne
  have hllrP : llr Pstar P p = -Real.log Z.toReal + (α - 1) * Real.log (f p).toReal +
      (1 - α) * Real.log (g p.1).toReal := by
    change Real.log (Pstar.rnDeriv P p).toReal = _; rw [hpP]; dsimp only [φ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, Real.log_mul
        (mul_pos (inv_pos.2 hz_pos) (Real.rpow_pos_of_pos ha_pos _)).ne'
        (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.log_mul (inv_pos.2 hz_pos).ne' (Real.rpow_pos_of_pos ha_pos _).ne',
      Real.log_inv, Real.log_rpow ha_pos, Real.log_rpow hb_pos]
  have hllrR : llr Pstar R p = α * Real.log (f p).toReal - α * Real.log (g p.1).toReal := by
    change Real.log (Pstar.rnDeriv R p).toReal = _; rw [hpR]; dsimp only [ψ]
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      Real.log_mul (Real.rpow_pos_of_pos ha_pos _).ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.log_rpow ha_pos, Real.log_rpow hb_pos]; ring
  rw [hllrP, hllrR]; ring

private lemma integrable_llr_sibsonTiltedJoint (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    let Pstar := sibsonTiltedJoint α P; let R := (sibsonTiltedFst α P).prod P.snd
    Integrable (llr Pstar P) Pstar ∧ Integrable (llr Pstar R) Pstar := by
  intro Pstar R; have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  have hPstar_ac_P : Pstar ≪ P := sibsonTiltedJoint_ac_self P hα₀
  have hPstar_ac_R : Pstar ≪ R := sibsonTiltedJoint_ac_prod P hα₀ hα₁
  have hlow : ∀ {ν : Measure (U × V)} [SigmaFinite ν], Pstar ≪ ν →
      ∀ᵐ p ∂Pstar, 1 - (ν.rnDeriv Pstar p).toReal ≤ llr Pstar ν p := fun {ν} _ hν ↦ by
    filter_upwards [Measure.inv_rnDeriv hν, Measure.rnDeriv_pos hν,
      hν.ae_le (Measure.rnDeriv_lt_top Pstar ν)] with p hx hpos hlt
    rw [← hx, Pi.inv_apply, ENNReal.toReal_inv]
    exact Real.one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)
  set C : ℝ := -α * Real.log (sibsonJointPartition α P).toReal
  have hid : ∀ᵐ p ∂Pstar, α * llr Pstar P p + (1 - α) * llr Pstar R p = C :=
    (sibsonTiltedJoint_rnDeriv_and_llr P hα₀ hα₁ hZ0).mono fun _ h ↦ h.2.2
  have hgP : Integrable (fun p ↦ (C - (1 - α) * (1 - (R.rnDeriv Pstar p).toReal)) / α) Pstar :=
    ((integrable_const C).sub (((integrable_const 1).sub
      (Measure.integrable_toReal_rnDeriv (μ := R) (ν := Pstar))).const_mul (1 - α))).div_const α
  have hgR : Integrable (fun p ↦ (C - α * (1 - (P.rnDeriv Pstar p).toReal)) / (1 - α)) Pstar :=
    ((integrable_const C).sub (((integrable_const 1).sub
      (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Pstar))).const_mul α)).div_const (1 - α)
  refine ⟨TauCeti.integrable_llr_of_ae_le hPstar_ac_P hgP ?_,
    TauCeti.integrable_llr_of_ae_le hPstar_ac_R hgR ?_⟩
  · filter_upwards [hid, hlow hPstar_ac_R] with p _ _; rw [le_div_iff₀ hα₀]; nlinarith
  · filter_upwards [hid, hlow hPstar_ac_P] with p _ _; rw [le_div_iff₀ h1α]; nlinarith

/-- Finiteness of $D_{\mathrm{KL}}(P_{U,V}^* \Vert P_{U,V})$. -/
theorem klDiv_sibsonTiltedJoint_ne_top (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    klDiv (sibsonTiltedJoint α P) P ≠ ⊤ := by
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  exact klDiv_ne_top_iff.2
    ⟨sibsonTiltedJoint_ac_self P hα₀, (integrable_llr_sibsonTiltedJoint P hα₀ hα₁ hZ0).1⟩

/-- Finiteness of $D_{\mathrm{KL}}(P_{U,V}^* \Vert Q_U^* \times P_V)$. -/
theorem klDiv_sibsonTiltedJoint_prod_ne_top (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd) ≠ ⊤ := by
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  exact klDiv_ne_top_iff.2
    ⟨sibsonTiltedJoint_ac_prod P hα₀ hα₁, (integrable_llr_sibsonTiltedJoint P hα₀ hα₁ hZ0).2⟩

/-- **Real-valued Sibson Kullback–Leibler variational identity** ($0 < \alpha < 1$). -/
theorem toReal_sibson_kl_variational_identity (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    α * (klDiv (sibsonTiltedJoint α P) P).toReal +
        (1 - α) * (klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd)).toReal =
      (1 - α) * (renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd)).toReal := by
  let Pstar := sibsonTiltedJoint α P; let R := (sibsonTiltedFst α P).prod P.snd
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  obtain ⟨hint_P, hint_R⟩ := integrable_llr_sibsonTiltedJoint P hα₀ hα₁ hZ0
  have hkl : ∀ {ν : Measure (U × V)} [IsProbabilityMeasure ν],
      Pstar ≪ ν → Integrable (llr Pstar ν) Pstar →
      (klDiv Pstar ν).toReal = ∫ p, llr Pstar ν p ∂Pstar := fun hν hint ↦ by
    have hnn := integral_llr_add_sub_measure_univ_nonneg hν hint
    simp only [probReal_univ, add_sub_cancel_right] at hnn
    rw [klDiv_of_ac_of_integrable hν hint]
    simp only [probReal_univ, add_sub_cancel_right]; exact ENNReal.toReal_ofReal hnn
  rw [hkl (sibsonTiltedJoint_ac_self P hα₀) hint_P,
    hkl (sibsonTiltedJoint_ac_prod P hα₀ hα₁) hint_R,
    renyiDiv_eq_of_sibsonTiltedFst P hα₀ hα₁ hZ0,
    ENNReal.toReal_ofReal (sibson_log_partition_nonneg P hα₀ hα₁ hZ0),
    ← integral_const_mul α, ← integral_const_mul (1 - α),
    ← integral_add (hint_P.const_mul α) (hint_R.const_mul (1 - α)),
    integral_congr_ae ((sibsonTiltedJoint_rnDeriv_and_llr P hα₀ hα₁ hZ0).mono fun _ h ↦ h.2.2),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp [sub_ne_zero.2 hα₁.ne]; ring

/-- **Sibson Kullback–Leibler variational identity** ($0 < \alpha < 1$). -/
theorem sibson_kl_variational_identity (P : Measure (U × V)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    ENNReal.ofReal α * klDiv (sibsonTiltedJoint α P) P +
        ENNReal.ofReal (1 - α) *
          klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd) =
      ENNReal.ofReal (1 - α) *
        renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hrenyi : renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) ≠ ⊤ := by
    rw [renyiDiv_eq_of_sibsonTiltedFst P hα₀ hα₁ hZ0]; exact ENNReal.ofReal_ne_top
  have hcongr := congrArg ENNReal.ofReal (toReal_sibson_kl_variational_identity P hα₀ hα₁ hZ0)
  rwa [ENNReal.ofReal_add (mul_nonneg hα₀.le ENNReal.toReal_nonneg)
      (mul_nonneg h1α.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hα₀.le, ENNReal.ofReal_mul h1α.le, ENNReal.ofReal_mul h1α.le,
    ENNReal.ofReal_toReal (klDiv_sibsonTiltedJoint_ne_top P hα₀ hα₁ hZ0),
    ENNReal.ofReal_toReal (klDiv_sibsonTiltedJoint_prod_ne_top P hα₀ hα₁ hZ0),
    ENNReal.ofReal_toReal hrenyi] at hcongr

private lemma fst_and_snd_eq_withDensity_of_ac (P : Measure (U × V)) [SigmaFinite P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV] (hP : P ≪ μU.prod μV) :
    P.fst = μU.withDensity (fun u ↦ ∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV) ∧
      P.snd = μV.withDensity (fun v ↦ ∫⁻ u, P.rnDeriv (μU.prod μV) (u, v) ∂μU) := by
  have hp_meas : Measurable (P.rnDeriv (μU.prod μV)) := Measure.measurable_rnDeriv P (μU.prod μV)
  refine ⟨Measure.ext fun A hA ↦ ?_, Measure.ext fun B hB ↦ ?_⟩
  · rw [Measure.fst_apply hA, ← Measure.setLIntegral_rnDeriv' hP (hA.preimage measurable_fst),
      ← lintegral_indicator (hA.preimage measurable_fst),
      lintegral_prod_indicator_fst μU μV hA hp_meas, ← withDensity_apply _ hA]
  · rw [Measure.snd_apply hB, ← Measure.setLIntegral_rnDeriv' hP (hB.preimage measurable_snd),
      ← lintegral_indicator (hB.preimage measurable_snd),
      lintegral_prod_indicator_snd μU μV hB hp_meas, ← withDensity_apply _ hB]

/-- If a finite joint measure $P$ satisfies $P \ll \mu_U \times \mu_V$ for $\sigma$-finite
$\mu_U, \mu_V$, then $P \ll P_U \times P_V$. -/
theorem ac_prod_marginals_of_ac_prod (P : Measure (U × V)) [IsFiniteMeasure P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) : P ≪ P.fst.prod P.snd := by
  let pU : U → ℝ≥0∞ := fun u ↦ ∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV
  let pV : V → ℝ≥0∞ := fun v ↦ ∫⁻ u, P.rnDeriv (μU.prod μV) (u, v) ∂μU
  have hpU_meas : Measurable pU :=
    (Measure.measurable_rnDeriv P (μU.prod μV)).lintegral_prod_right'
  have hpV_meas : Measurable pV :=
    (Measure.measurable_rnDeriv P (μU.prod μV)).lintegral_prod_left'
  obtain ⟨hPfst_wd, hPsnd_wd⟩ := fst_and_snd_eq_withDensity_of_ac P hP
  have hprod_wd : P.fst.prod P.snd = (μU.prod μV).withDensity (fun x ↦ pU x.1 * pV x.2) := by
    rw [hPfst_wd, hPsnd_wd, prod_withDensity hpU_meas hpV_meas]
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
  rw [hprod_wd, withDensity_apply _ hE] at h0
  have h0' := (setLIntegral_eq_zero_iff hE ((hpU_meas.comp measurable_fst).mul
    (hpV_meas.comp measurable_snd))).1 h0
  let NU : Set U := {u : U | pU u = 0}; let NV : Set V := {v : V | pV v = 0}
  have hNU : MeasurableSet NU := measurableSet_eq_fun hpU_meas measurable_const
  have hNV : MeasurableSet NV := measurableSet_eq_fun hpV_meas measurable_const
  have hPNU : P (Prod.fst ⁻¹' NU) = 0 := by
    rw [← Measure.fst_apply hNU, hPfst_wd, withDensity_apply pU hNU,
      setLIntegral_eq_zero_iff hNU hpU_meas]; exact Filter.Eventually.of_forall fun _ h ↦ h
  have hPNV : P (Prod.snd ⁻¹' NV) = 0 := by
    rw [← Measure.snd_apply hNV, hPsnd_wd, withDensity_apply pV hNV,
      setLIntegral_eq_zero_iff hNV hpV_meas]; exact Filter.Eventually.of_forall fun _ h ↦ h
  let E₀ : Set (U × V) := E \ (Prod.fst ⁻¹' NU ∪ Prod.snd ⁻¹' NV)
  have hμE₀ : (μU.prod μV) E₀ = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono fun x hx ↦ ?_).trans (ae_iff.1 h0').le
    simp only [E₀, Set.mem_sdiff, mem_union, mem_preimage, NU, NV, Set.mem_ofPred_eq,
      not_or] at hx
    simpa [hx.1, mul_eq_zero] using hx.2
  have hsub : E ⊆ E₀ ∪ (Prod.fst ⁻¹' NU ∪ Prod.snd ⁻¹' NV) := fun x hx ↦
    (Classical.em _).elim Or.inr fun hmem ↦ Or.inl ⟨hx, hmem⟩
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hP hμE₀, zero_add, measure_union_null hPNU hPNV]))) zero_le

private lemma ae_mul_sibsonJointDensity_eq_of_ac (P : Measure (U × V)) [IsProbabilityMeasure P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ u ∂μU, (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV) < ∞ ∧
      (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV) * sibsonJointDensity α P u =
        (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV) ^ α⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let p : U × V → ℝ≥0∞ := P.rnDeriv (μU.prod μV)
  let pU : U → ℝ≥0∞ := fun u ↦ ∫⁻ v, p (u, v) ∂μV; let pV : V → ℝ≥0∞ := fun v ↦ ∫⁻ u, p (u, v) ∂μU
  have hp_meas : Measurable p := Measure.measurable_rnDeriv P (μU.prod μV)
  have hpU_meas : Measurable pU := hp_meas.lintegral_prod_right'
  have hpV_meas : Measurable pV := hp_meas.lintegral_prod_left'
  obtain ⟨hPfst_wd, hPsnd_wd⟩ := fst_and_snd_eq_withDensity_of_ac P hP
  have hprod_wd : P.fst.prod P.snd = (μU.prod μV).withDensity (fun x ↦ pU x.1 * pV x.2) := by
    rw [hPfst_wd, hPsnd_wd, prod_withDensity hpU_meas hpV_meas]
  have hchain : p =ᵐ[μU.prod μV] fun x ↦ P.rnDeriv (P.fst.prod P.snd) x * (pU x.1 * pV x.2) := by
    have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
      (hprod_wd ▸ withDensity_absolutelyContinuous (μU.prod μV) _)
      (Measure.measurable_rnDeriv P (P.fst.prod P.snd)).aemeasurable
    rw [Measure.withDensity_rnDeriv_eq P _ (ac_prod_marginals_of_ac_prod P hP)] at h1
    filter_upwards [h1, hprod_wd ▸ Measure.rnDeriv_withDensity (μU.prod μV)
      ((hpU_meas.comp measurable_fst).mul (hpV_meas.comp measurable_snd))] with x hx1 hx3
    simp [p, hx1, hx3]
  have hpU_lt : ∀ᵐ u ∂μU, pU u < ∞ := ae_lt_top hpU_meas (by
    rw [← setLIntegral_univ, ← withDensity_apply pU MeasurableSet.univ, ← hPfst_wd, measure_univ]
    exact ENNReal.one_ne_top)
  have hpV_lt : ∀ᵐ v ∂μV, pV v < ∞ := ae_lt_top hpV_meas (by
    rw [← setLIntegral_univ, ← withDensity_apply pV MeasurableSet.univ, ← hPsnd_wd, measure_univ]
    exact ENNReal.one_ne_top)
  filter_upwards [hpU_lt, Measure.ae_ae_of_ae_prod hchain] with u hu_top hv_chain
  refine ⟨hu_top, ?_⟩
  by_cases hu0 : pU u = 0
  · have hpv0 : ∀ᵐ v ∂μV, p (u, v) = 0 :=
      (lintegral_eq_zero_iff (hp_meas.comp measurable_prodMk_left)).1 hu0
    have hinter0 : ∫⁻ v, p (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV = 0 :=
      (lintegral_eq_zero_iff (f := fun v ↦ p (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α))
        (((hp_meas.comp measurable_prodMk_left).pow_const α).mul
          ((Measure.measurable_rnDeriv P.snd μV).pow_const (1 - α)))).2
        (hpv0.mono fun v hv ↦ by simp [hv, ENNReal.zero_rpow_of_pos hα₀])
    dsimp [pU] at hu0 ⊢; rw [hu0, zero_mul, hinter0, ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀)]
  · have hinter : ∫⁻ v, P.rnDeriv (P.fst.prod P.snd) (u, v) ^ α ∂P.snd =
        (pU u)⁻¹ ^ α * ∫⁻ v, p (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV := by
      have hq_meas : Measurable fun v ↦ P.rnDeriv (P.fst.prod P.snd) (u, v) :=
        (Measure.measurable_rnDeriv P (P.fst.prod P.snd)).comp measurable_prodMk_left
      rw [← lintegral_rnDeriv_mul (hPsnd_wd ▸ withDensity_absolutelyContinuous μV pV)
          (hq_meas.pow_const α).aemeasurable,
        ← lintegral_const_mul ((pU u)⁻¹ ^ α)
          (f := fun v ↦ p (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α))
          (((hp_meas.comp measurable_prodMk_left).pow_const α).mul
            ((Measure.measurable_rnDeriv P.snd μV).pow_const (1 - α)))]
      refine lintegral_congr_ae ?_
      filter_upwards [hPsnd_wd ▸ Measure.rnDeriv_withDensity μV hpV_meas, hpV_lt, hv_chain] with
        v hv_rn hv_top hv_eq
      rw [hv_rn]
      by_cases hv0 : pV v = 0
      · simp [hv0, show p (u, v) = 0 by rw [hv_eq, hv0, mul_zero, mul_zero],
          ENNReal.zero_rpow_of_pos hα₀, ENNReal.zero_rpow_of_pos h1α]
      · have hq_eq : P.rnDeriv (P.fst.prod P.snd) (u, v) = p (u, v) * (pU u * pV v)⁻¹ := by
          rw [hv_eq, mul_assoc, ENNReal.mul_inv_cancel (mul_ne_zero hu0 hv0)
            (ENNReal.mul_ne_top hu_top.ne hv_top.ne), mul_one]
        rw [hq_eq, ENNReal.mul_inv (Or.inl hu0) (Or.inl hu_top.ne),
          ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le,
          ENNReal.inv_rpow (pV v), ← ENNReal.rpow_neg,
          show pV v * (p (u, v) ^ α * ((pU u)⁻¹ ^ α * pV v ^ (-α))) =
            (pU u)⁻¹ ^ α * (p (u, v) ^ α * (pV v ^ ((1 - α) - 1) * pV v)) by ring_nf,
          ennreal_rpow_sub_one_mul hv_top.ne h1α]
    change pU u * sibsonJointDensity α P u = _
    rw [sibsonJointDensity_def, hinter, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one, ← mul_assoc,
      ENNReal.mul_inv_cancel hu0 hu_top.ne, one_mul]

/-- **Dominating-product representation of `sibsonJointDensity`** under
$P \ll \mu_U \times \mu_V$. -/
theorem sibsonJointDensity_ae_eq_of_ac (P : Measure (U × V)) [IsProbabilityMeasure P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ u ∂P.fst, sibsonJointDensity α P u =
      (P.fst.rnDeriv μU u)⁻¹ *
        (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV) ^ α⁻¹ := by
  let pU : U → ℝ≥0∞ := fun u ↦ ∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV
  have hpU_meas : Measurable pU :=
    (Measure.measurable_rnDeriv P (μU.prod μV)).lintegral_prod_right'
  obtain ⟨hPfst_wd, _⟩ := fst_and_snd_eq_withDensity_of_ac P hP
  have hPfst_ac : P.fst ≪ μU := hPfst_wd ▸ withDensity_absolutelyContinuous μU pU
  have hpU_ne0 : ∀ᵐ u ∂P.fst, pU u ≠ 0 := by
    have hm0 : MeasurableSet {a : U | pU a = 0} := measurableSet_eq_fun hpU_meas measurable_const
    rw [ae_iff, show {a : U | ¬ pU a ≠ 0} = {a : U | pU a = 0} from by ext a; simp,
      hPfst_wd, withDensity_apply pU hm0, setLIntegral_eq_zero_iff hm0 hpU_meas]
    exact Filter.Eventually.of_forall fun _ hu ↦ hu
  filter_upwards [hPfst_ac.ae_le (hPfst_wd ▸ Measure.rnDeriv_withDensity μU hpU_meas), hpU_ne0,
    hPfst_ac.ae_le (ae_mul_sibsonJointDensity_eq_of_ac P hP hα₀ hα₁)] with
    u hu_rn hu0 ⟨hu_top, hu⟩
  rw [hu_rn, ← hu]; change sibsonJointDensity α P u = (pU u)⁻¹ * (pU u * sibsonJointDensity α P u)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hu0 hu_top.ne, one_mul]

/-- **Dominating-product representation of `sibsonJointPartition`** under
$P \ll \mu_U \times \mu_V$. -/
theorem sibsonJointPartition_eq_of_ac (P : Measure (U × V)) [IsProbabilityMeasure P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    sibsonJointPartition α P = ∫⁻ u,
      (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV) ^ α⁻¹ ∂μU := by
  obtain ⟨hPfst_wd, _⟩ := fst_and_snd_eq_withDensity_of_ac P hP
  rw [sibsonJointPartition_def]; nth_rw 1 [hPfst_wd]
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (Measure.measurable_rnDeriv P (μU.prod μV)).lintegral_prod_right'.aemeasurable
    (measurable_sibsonJointDensity α P).aemeasurable]
  exact lintegral_congr_ae ((ae_mul_sibsonJointDensity_eq_of_ac P hP hα₀ hα₁).mono fun _ h ↦ h.2)

/-- **Dominating-product representation of `sibsonTiltedFst`** under
$P \ll \mu_U \times \mu_V$. -/
theorem sibsonTiltedFst_eq_withDensity_of_ac (P : Measure (U × V)) [IsProbabilityMeasure P]
    {μU : Measure U} {μV : Measure V} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    sibsonTiltedFst α P = μU.withDensity fun u ↦
      (sibsonJointPartition α P)⁻¹ *
        (∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ^ α * P.snd.rnDeriv μV v ^ (1 - α) ∂μV) ^ α⁻¹ := by
  let pU : U → ℝ≥0∞ := fun u ↦ ∫⁻ v, P.rnDeriv (μU.prod μV) (u, v) ∂μV
  have hpU_meas : Measurable pU :=
    (Measure.measurable_rnDeriv P (μU.prod μV)).lintegral_prod_right'
  obtain ⟨hPfst_wd, _⟩ := fst_and_snd_eq_withDensity_of_ac P hP
  rw [sibsonTiltedFst_def]; nth_rw 1 [hPfst_wd]
  rw [← withDensity_mul μU (f := pU)
    (g := fun u ↦ (sibsonJointPartition α P)⁻¹ * sibsonJointDensity α P u)
    hpU_meas (measurable_const.mul (measurable_sibsonJointDensity α P))]
  refine withDensity_congr_ae
    ((ae_mul_sibsonJointDensity_eq_of_ac P hP hα₀ hα₁).mono fun u h ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [← mul_assoc, mul_comm (pU u), mul_assoc, h.2]

end SibsonJointTilting

end InformationTheory
