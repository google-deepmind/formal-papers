module

public import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness
public import PaperLib.Probability.StatisticalMechanics.PreModification.Kernels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pre-Modification Dobrushin Interdependence Bounds and Uniqueness

Georgii's off-diagonal and row-sum Dobrushin bounds for the single-site kernels induced by a
locally finite hypergraph pre-modification specification, total-variation quasilocality, and
uniqueness of DLR-compatible probability measures when the Dobrushin bound is uniformly strictly
below `1`.

## Main declarations

* `ProbabilityTheory.preModDobrushinBound`, `ProbabilityTheory.preModDobrushinBound_nonneg`.
* `ProbabilityTheory.dobrushinEntry_inducedSiteKernel_preModKernel_le`,
  `ProbabilityTheory.summable_dobrushinEntry_inducedSiteKernel_preModKernel`,
  `ProbabilityTheory.tsum_dobrushinEntry_inducedSiteKernel_preModKernel_le`.
* `ProbabilityTheory.satisfiesDobrushin_inducedSiteKernel_preModKernel`,
  `ProbabilityTheory.isTVQuasilocal_inducedSiteKernel_preModKernel`,
  `ProbabilityTheory.eq_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Pre-modification Dobrushin interdependence bounds -/

section DobrushinBound

variable {V S : Type*} [MeasurableSpace S]

/-- Pre-modification Dobrushin row-sum bound `(1 / 2) ∑_{e ∈ E_x} (|e| - 1) δ(e)` at vertex `x`
(following Georgii). -/
noncomputable def preModDobrushinBound (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (m M : ↥E(H) → ℝ≥0) (x : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ e ∈ H.incEdgesSubFinset hH x,
    ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e)

/-- Definitional unfolding of `preModDobrushinBound`. -/
lemma preModDobrushinBound_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (m M : ↥E(H) → ℝ≥0) (x : V) :
    preModDobrushinBound H hH hfin m M x =
      (1 / 2 : ℝ) * ∑ e ∈ H.incEdgesSubFinset hH x,
        ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) := rfl

/-- Nonnegativity of `preModDobrushinBound` when `0 < m e ≤ M e` for every edge. -/
theorem preModDobrushinBound_nonneg (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) {m M : ↥E(H) → ℝ≥0}
    (hmM : ∀ e : ↥E(H), 0 < m e ∧ m e ≤ M e) (x : V) :
    0 ≤ preModDobrushinBound H hH hfin m M x := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e he ↦ ?_)
  have hx := (H.mem_edgeVertexFinset_iff (hfin := hfin)).mpr ((H.mem_incEdgesSubFinset_iff).mp he)
  have hcard : 1 ≤ ((H.edgeVertexFinset hfin e).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  exact mul_nonneg (sub_nonneg.mpr hcard) (preModLogOsc_nonneg (hmM e).1 (hmM e).2)

private lemma exp_sub_one_le_half_mul_exp_add_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - 1 ≤ (t / 2) * (Real.exp t + 1) := by
  let φ : ℝ → ℝ := fun x ↦ (x / 2) * (Real.exp x + 1) - (Real.exp x - 1)
  have hd : ∀ x, HasDerivAt φ ((1 + (x - 1) * Real.exp x) / 2) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).div_const 2).mul ((Real.hasDerivAt_exp x).add_const 1)
    have h2 := h1.sub ((Real.hasDerivAt_exp x).sub_const 1)
    change HasDerivAt (fun x : ℝ ↦ (x / 2) * (Real.exp x + 1) - (Real.exp x - 1)) _ x
    rwa [show (1 / 2 : ℝ) * (Real.exp x + 1) + id x / 2 * Real.exp x - Real.exp x =
      (1 + (x - 1) * Real.exp x) / 2 by simp; ring] at h2
  have hmono : MonotoneOn φ (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by
        rw [(hd x).deriv]
        have h1 : (1 - x) * Real.exp x ≤ 1 := by
          calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)])
                  (Real.exp_nonneg x)
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [φ, zero_div, zero_mul, Real.exp_zero, sub_self] at hle
  exact sub_nonneg.mp hle

private lemma prod_le_prod_of_nonneg_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma probTvDist_withDensity_le_of_ratio_bound (χ : Measure S) [IsProbabilityMeasure χ]
    {u v : S → ℝ≥0} (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_pos : ∀ x, 0 < u x) (hv_pos : ∀ x, 0 < v x)
    {Cu Cv : ℝ≥0} (hu_le : ∀ x, u x ≤ Cu) (hv_le : ∀ x, v x ≤ Cv)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hratio : ∀ x, Real.exp (-Δ) * (v x : ℝ) ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ Real.exp Δ * (v x : ℝ)) :
    let Zu := ∫⁻ x, (u x : ℝ≥0∞) ∂χ
    let Zv := ∫⁻ x, (v x : ℝ≥0∞) ∂χ
    probTvDist (χ.withDensity fun x ↦ (u x : ℝ≥0∞) / Zu)
      (χ.withDensity fun x ↦ (v x : ℝ≥0∞) / Zv) ≤ (1 / 2 : ℝ) * Δ := by
  intro Zu Zv
  have hZ0 : ∀ {w : S → ℝ≥0}, Measurable w → (∀ x, 0 < w x) →
      (∫⁻ x, (w x : ℝ≥0∞) ∂χ) ≠ 0 := fun {w} hw hw_pos hz ↦ by
    have hm : Measurable fun x ↦ (w x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hw
    rw [lintegral_eq_zero_iff hm] at hz
    obtain ⟨x₀, hx₀⟩ := hz.exists
    exact (hw_pos x₀).ne' (ENNReal.coe_eq_zero.mp hx₀)
  have hZT : ∀ {w : S → ℝ≥0} {C : ℝ≥0}, (∀ x, w x ≤ C) → (∫⁻ x, (w x : ℝ≥0∞) ∂χ) ≠ ⊤ :=
    fun {w C} hC ↦ ne_of_lt (lt_of_le_of_lt (by
      calc ∫⁻ x, (w x : ℝ≥0∞) ∂χ ≤ ∫⁻ _ : S, (C : ℝ≥0∞) ∂χ :=
            lintegral_mono fun x ↦ ENNReal.coe_le_coe.mpr (hC x)
        _ = C := by rw [lintegral_const, measure_univ, mul_one]) (ENNReal.coe_lt_top (r := C)))
  have hZu0 := hZ0 hu_m hu_pos; have hZv0 := hZ0 hv_m hv_pos
  have hZuT := hZT hu_le; have hZvT := hZT hv_le
  have hZu_pos := ENNReal.toReal_pos hZu0 hZuT; have hZv_pos := ENNReal.toReal_pos hZv0 hZvT
  let μ := χ.withDensity (fun x ↦ (u x : ℝ≥0∞) / Zu)
  let ν := χ.withDensity (fun x ↦ (v x : ℝ≥0∞) / Zv)
  have hprob : ∀ {w : S → ℝ≥0} {Z : ℝ≥0∞}, Measurable w → Z = ∫⁻ x, (w x : ℝ≥0∞) ∂χ →
      Z ≠ 0 → Z ≠ ⊤ → IsProbabilityMeasure (χ.withDensity fun x ↦ (w x : ℝ≥0∞) / Z) :=
    fun {w Z} hw hZ h0 hT ↦ ⟨by
      have hw_e : Measurable fun x ↦ (w x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hw
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      change ∫⁻ x, (w x : ℝ≥0∞) / Z ∂χ = 1
      simp_rw [div_eq_mul_inv]
      change ∫⁻ x, (fun x ↦ (w x : ℝ≥0∞)) x * Z⁻¹ ∂χ = 1
      rw [lintegral_mul_const _ hw_e, ← hZ, ENNReal.mul_inv_cancel h0 hT]⟩
  have hμ_prob := hprob hu_m rfl hZu0 hZuT
  have hν_prob := hprob hv_m rfl hZv0 hZvT
  let f : S → ℝ := fun x ↦ (u x : ℝ) / Zu.toReal
  let g : S → ℝ := fun x ↦ (v x : ℝ) / Zv.toReal
  have hf_m : Measurable f := (NNReal.continuous_coe.measurable.comp hu_m).div_const _
  have hg_m : Measurable g := (NNReal.continuous_coe.measurable.comp hv_m).div_const _
  have hf_int : Integrable f χ := Integrable.of_bound hf_m.aestronglyMeasurable
    ((Cu : ℝ) / Zu.toReal) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (u x).coe_nonneg hZu_pos.le)]
      exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (hu_le x)) hZu_pos.le)
  have hg_int : Integrable g χ := Integrable.of_bound hg_m.aestronglyMeasurable
    ((Cv : ℝ) / Zv.toReal) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (v x).coe_nonneg hZv_pos.le)]
      exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (hv_le x)) hZv_pos.le)
  have hreal_eq : ∀ {w : S → ℝ≥0} {Z : ℝ≥0∞}, Measurable w → Z ≠ 0 → Z ≠ ⊤ →
      ∀ {B : Set S}, (χ.withDensity fun x ↦ (w x : ℝ≥0∞) / Z).real B =
        ∫ x in B, (w x : ℝ) / Z.toReal ∂χ := fun {w Z} hw h0 hT {B} ↦ by
    have hd : (fun x ↦ (w x : ℝ≥0∞) / Z) = fun x ↦ ((w x / Z.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      ext x; rw [ENNReal.coe_div (ENNReal.toNNReal_ne_zero.mpr ⟨h0, hT⟩), ENNReal.coe_toNNReal hT]
    have hzr : (Z.toNNReal : ℝ) = Z.toReal := by rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hT]
    have hwd : Measurable fun x ↦ ((w x / Z.toNNReal : ℝ≥0) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (hw.div_const _)
    rw [measureReal_def, withDensity_apply' (μ := χ) _ B, hd]
    change (∫⁻ x in B, (fun x ↦ ((w x / Z.toNNReal : ℝ≥0) : ℝ≥0∞)) x ∂χ).toReal = _
    rw [← integral_toReal hwd.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
    simp [NNReal.coe_div, hzr]
  have hf_tot : ∫ x, f x ∂χ = 1 := by
    rw [← setIntegral_univ, ← hreal_eq hu_m hZu0 hZuT, probReal_univ]
  have hg_tot : ∫ x, g x ∂χ = 1 := by
    rw [← setIntegral_univ, ← hreal_eq hv_m hZv0 hZvT, probReal_univ]
  let Spos : Set S := {x | g x ≤ f x}
  have hSpos_m : MeasurableSet Spos := measurableSet_le hg_m hf_m
  let Ipos : ℝ := ∫ x in Spos, (f x - g x) ∂χ
  let Ineg : ℝ := ∫ x in Sposᶜ, (g x - f x) ∂χ
  have hI_eq : Ipos = Ineg := by
    have hadd := integral_add_compl hSpos_m (hf_int.sub hg_int)
    change ∫ x in Spos, (f x - g x) ∂χ + ∫ x in Sposᶜ, (f x - g x) ∂χ = ∫ x, (f x - g x) ∂χ at hadd
    have hzero : ∫ x, (f x - g x) ∂χ = 0 := by
      rw [integral_sub hf_int hg_int, hf_tot, hg_tot, sub_self]
    have hneg : ∫ x in Sposᶜ, (f x - g x) ∂χ = -Ineg := by
      simp_rw [← neg_sub (g _), integral_neg]; rfl
    have hpos : ∫ x in Spos, (f x - g x) ∂χ = Ipos := rfl
    linarith
  have hI_nonneg : 0 ≤ Ipos := setIntegral_nonneg hSpos_m fun _ hx ↦ sub_nonneg.mpr hx
  have htv_le : probTvDist μ ν ≤ Ipos := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have hd1 : μ.real B - ν.real B = ∫ x in B, (f x - g x) ∂χ := by
        rw [hreal_eq hu_m hZu0 hZuT, hreal_eq hv_m hZv0 hZvT,
          integral_sub hf_int.integrableOn hg_int.integrableOn]
      have hd2 : ν.real B - μ.real B = ∫ x in B, (g x - f x) ∂χ := by
        rw [hreal_eq hv_m hZv0 hZvT, hreal_eq hu_m hZu0 hZuT,
          integral_sub hg_int.integrableOn hf_int.integrableOn]
      have hs1 := integral_inter_add_sdiff (f := fun x ↦ f x - g x) hSpos_m
        (hf_int.sub hg_int).integrableOn (s := B)
      have h1 : ∫ x in B ∩ Spos, (f x - g x) ∂χ ≤ Ipos :=
        setIntegral_mono_set (hf_int.sub hg_int).integrableOn
          (ae_restrict_of_forall_mem hSpos_m fun _ hx ↦ sub_nonneg.mpr hx)
          Set.inter_subset_right.eventuallySubset
      have h2 : ∫ x in B \ Spos, (f x - g x) ∂χ ≤ 0 :=
        setIntegral_nonpos (hB.diff hSpos_m) fun _ hx ↦ sub_nonpos.mpr (not_le.mp hx.2).le
      have hs2 := integral_inter_add_sdiff (f := fun x ↦ g x - f x) hSpos_m.compl
        (hg_int.sub hf_int).integrableOn (s := B)
      have h3 : ∫ x in B ∩ Sposᶜ, (g x - f x) ∂χ ≤ Ineg :=
        setIntegral_mono_set (hg_int.sub hf_int).integrableOn
          (ae_restrict_of_forall_mem hSpos_m.compl fun _ hx ↦ sub_nonneg.mpr (not_le.mp hx).le)
          Set.inter_subset_right.eventuallySubset
      have h4 : ∫ x in B \ Sposᶜ, (g x - f x) ∂χ ≤ 0 :=
        setIntegral_nonpos (hB.diff hSpos_m.compl) fun _ hx ↦ sub_nonpos.mpr (not_not.mp hx.2)
      exact abs_le.mpr ⟨by rw [← hI_eq] at h3; linarith, by linarith⟩
    · simp [hB, hI_nonneg]
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have huv : u = v := funext fun x ↦ NNReal.coe_injective (by
      have hr := hratio x; simp only [neg_zero, Real.exp_zero, one_mul] at hr
      exact le_antisymm hr.2 hr.1)
    subst huv; rw [probTvDist_self]; norm_num
  · let a := Real.exp (-Δ); let b := Real.exp Δ
    have hab : a * b = 1 := by simp [a, b, ← Real.exp_add]
    have hba_pos : 0 < b - a := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hu_ri : Integrable (fun x ↦ (u x : ℝ)) χ := Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp hu_m).aestronglyMeasurable (Cu : ℝ)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (u x).coe_nonneg]; exact NNReal.coe_le_coe.mpr (hu_le x))
    have hv_ri : Integrable (fun x ↦ (v x : ℝ)) χ := Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp hv_m).aestronglyMeasurable (Cv : ℝ)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (v x).coe_nonneg]; exact NNReal.coe_le_coe.mpr (hv_le x))
    have hZu_eq : Zu.toReal = ∫ x, (u x : ℝ) ∂χ := by
      have hu_e : Measurable fun x ↦ (u x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hu_m
      change (∫⁻ x, (fun x ↦ (u x : ℝ≥0∞)) x ∂χ).toReal = _
      rw [← integral_toReal hu_e.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
      simp
    have hZv_eq : Zv.toReal = ∫ x, (v x : ℝ) ∂χ := by
      have hv_e : Measurable fun x ↦ (v x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hv_m
      change (∫⁻ x, (fun x ↦ (v x : ℝ≥0∞)) x ∂χ).toReal = _
      rw [← integral_toReal hv_e.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
      simp
    have hZ_lo : a * Zv.toReal ≤ Zu.toReal := by
      rw [hZu_eq, hZv_eq, ← integral_const_mul]
      exact integral_mono (hv_ri.const_mul a) hu_ri fun x ↦ (hratio x).1
    have hZ_hi : Zu.toReal ≤ b * Zv.toReal := by
      rw [hZu_eq, hZv_eq, ← integral_const_mul]
      exact integral_mono hu_ri (hv_ri.const_mul b) fun x ↦ (hratio x).2
    let k := Zv.toReal / Zu.toReal
    have hk_pos : 0 < k := div_pos hZv_pos hZu_pos
    have hka : k * a ≤ 1 := by
      rw [show k * a = a * Zv.toReal / Zu.toReal from by simp [k]; ring]
      exact (div_le_one hZu_pos).mpr hZ_lo
    have hkb : 1 ≤ k * b := by
      rw [show k * b = b * Zv.toReal / Zu.toReal from by simp [k]; ring]
      exact (one_le_div hZu_pos).mpr hZ_hi
    let p := ∫ x in Spos, g x ∂χ; let q := ∫ x in Sposᶜ, g x ∂χ
    have hpq : p + q = 1 := by rw [← hg_tot]; exact integral_add_compl hSpos_m hg_int
    have hIp : Ipos ≤ (k * b - 1) * p := calc
      Ipos ≤ ∫ x in Spos, ((k * b - 1) * g x) ∂χ := setIntegral_mono_on
        (hf_int.sub hg_int).integrableOn (hg_int.const_mul _).integrableOn hSpos_m fun x _ ↦ by
          have : f x ≤ (k * b) * g x := by
            have hkb_eq : (k * b) * g x = b * (v x : ℝ) / Zu.toReal := by
              simp only [k, g]
              calc (Zv.toReal / Zu.toReal * b) * ((v x : ℝ) / Zv.toReal)
                  = (b * (v x : ℝ)) * Zv.toReal / (Zu.toReal * Zv.toReal) := by ring
                _ = b * (v x : ℝ) / Zu.toReal := mul_div_mul_right _ _ hZv_pos.ne'
            rw [hkb_eq]
            exact div_le_div_of_nonneg_right (hratio x).2 hZu_pos.le
          linarith
      _ = (k * b - 1) * p := integral_const_mul _ _
    have hIq : Ipos ≤ (1 - k * a) * q := calc
      Ipos = Ineg := hI_eq
      _ ≤ ∫ x in Sposᶜ, ((1 - k * a) * g x) ∂χ := setIntegral_mono_on
        (hg_int.sub hf_int).integrableOn (hg_int.const_mul _).integrableOn
          hSpos_m.compl fun x _ ↦ by
          have : (k * a) * g x ≤ f x := by
            have hka_eq : (k * a) * g x = a * (v x : ℝ) / Zu.toReal := by
              simp only [k, g]
              calc (Zv.toReal / Zu.toReal * a) * ((v x : ℝ) / Zv.toReal)
                  = (a * (v x : ℝ)) * Zv.toReal / (Zu.toReal * Zv.toReal) := by ring
                _ = a * (v x : ℝ) / Zu.toReal := mul_div_mul_right _ _ hZv_pos.ne'
            rw [hka_eq]
            exact div_le_div_of_nonneg_right (hratio x).1 hZu_pos.le
          linarith
      _ = (1 - k * a) * q := integral_const_mul _ _
    have hmul : k * (b - a) * Ipos ≤ k * (a + b - 2) := by
      have h1 := mul_le_mul_of_nonneg_left hIp (sub_nonneg.mpr hka)
      have h2 := mul_le_mul_of_nonneg_left hIq (sub_nonneg.mpr hkb)
      have hsum : ((1 - k * a) + (k * b - 1)) * Ipos ≤ (1 - k * a) * (k * b - 1) * (p + q) := by
        linarith
      have hid1 : ((1 - k * a) + (k * b - 1)) * Ipos = k * (b - a) * Ipos := by ring
      have hid2 : (1 - k * a) * (k * b - 1) * (p + q) = k * (a + b - 2) - (k - 1) ^ 2 := by
        rw [hpq, mul_one]
        calc (1 - k * a) * (k * b - 1) = k * b + k * a - k ^ 2 * (a * b) - 1 := by ring
          _ = k * (a + b - 2) - (k - 1) ^ 2 := by rw [hab]; ring
      linarith [sq_nonneg (k - 1)]
    have hIb : Ipos ≤ (a + b - 2) / (b - a) := by
      refine (le_div_iff₀ hba_pos).mpr ?_
      have hkba : 0 < k := hk_pos
      nlinarith
    have hrid : (a + b - 2) / (b - a) = (Real.exp Δ - 1) / (Real.exp Δ + 1) := by
      have he : 0 < Real.exp Δ := Real.exp_pos Δ
      have ha_inv : a = (Real.exp Δ)⁻¹ := Real.exp_neg Δ
      have hb_eq : b = Real.exp Δ := rfl
      rw [ha_inv, hb_eq]
      have h1 : (Real.exp Δ)⁻¹ + Real.exp Δ - 2 = (Real.exp Δ - 1) ^ 2 / Real.exp Δ := by
        field_simp [he.ne']; ring
      have h2 : Real.exp Δ - (Real.exp Δ)⁻¹ =
          (Real.exp Δ - 1) * (Real.exp Δ + 1) / Real.exp Δ := by
        field_simp [he.ne']; ring
      have hne : Real.exp Δ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hΔpos).ne'
      rw [h1, h2, div_div_div_cancel_right₀ he.ne', sq, mul_div_mul_left _ _ hne]
    have htanh : (Real.exp Δ - 1) / (Real.exp Δ + 1) ≤ (1 / 2 : ℝ) * Δ :=
      (div_le_iff₀ (by positivity : 0 < Real.exp Δ + 1)).mpr <| by
        linarith [exp_sub_one_le_half_mul_exp_add_one hΔpos.le]
    exact htv_le.trans (hIb.trans (hrid ▸ htanh))

private lemma inducedSiteKernel_preModKernel_eq_withDensity {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ] (i : V) (η : V → S) :
    let w : S → ℝ≥0 := fun x ↦ preModProdWeight H hH h {i} (updateCoord η i x)
    let Z : ℝ≥0∞ := ∫⁻ x, (w x : ℝ≥0∞) ∂χ
    inducedSiteKernel (preModKernel H hH h χ) i η =
      χ.withDensity fun x ↦ (w x : ℝ≥0∞) / Z := by
  intro w Z
  let φ : S → (↥({i} : Finset V) → S) := fun x _ ↦ x
  have hφ_m : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hpi_eq : (Measure.pi fun _ : ↥({i} : Finset V) ↦ χ) = χ.map φ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : φ ⁻¹' (Set.univ.pi s) = s ⟨i, Finset.mem_singleton_self i⟩ := by
      ext x; simp only [mem_preimage, mem_univ_pi, φ]
      refine ⟨fun hx ↦ hx _, fun hx k ↦ ?_⟩
      have hk : k = ⟨i, Finset.mem_singleton_self i⟩ :=
        Subtype.ext (Finset.mem_singleton.mp k.property)
      rw [hk]; exact hx
    rw [Measure.map_apply hφ_m (MeasurableSet.univ_pi hs), hpre]
    exact (Fintype.prod_eq_single (f := fun k : ↥({i} : Finset V) ↦ χ (s k))
      ⟨i, Finset.mem_singleton_self i⟩ fun k hk ↦
      (hk (Subtype.ext (Finset.mem_singleton.mp k.property))).elim).symm
  have hpatch : ∀ x : S, patchFinset {i} (φ x) η = updateCoord η i x := fun x ↦ by
    ext k; by_cases hk : k = i
    · subst hk; simp [φ]
    · simp only [φ]; rw [patchFinset_of_notMem _ _ (by simp [hk]), updateCoord_of_ne hk]
  have hZ_eq : preModPartition H hH h χ {i} η = Z := by
    rw [preModPartition_def, hpi_eq]
    have hm_f : Measurable fun ξ : ↥({i} : Finset V) → S ↦
        (preModProdWeight H hH h {i} (patchFinset {i} ξ η) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        ((measurable_preModProdWeight hH hw {i}).comp (measurable_patchFinset_left {i} η))
    change ∫⁻ ξ, (fun ξ ↦ (preModProdWeight H hH h {i} (patchFinset {i} ξ η) : ℝ≥0∞)) ξ
      ∂(χ.map φ) = Z
    rw [lintegral_map hm_f hφ_m]
    simp_rw [hpatch]; rfl
  have hw_m : Measurable w :=
    (measurable_preModProdWeight hH hw {i}).comp (measurable_updateCoord_right η i)
  ext B hB
  have hm_ev : Measurable (fun f : V → S ↦ f i) := measurable_pi_apply i
  rw [inducedSiteKernel_apply (Ξ := fun _ : V ↦ S), Measure.map_apply hm_ev hB,
    ← lintegral_indicator_one (hm_ev hB),
    lintegral_preModKernel hH hw χ {i} η (measurable_one.indicator (hm_ev hB)),
    hZ_eq, withDensity_apply _ hB,
    ← lintegral_indicator hB (fun x ↦ (w x : ℝ≥0∞) / Z)]
  have hm_prod : Measurable fun σ : V → S ↦
      (preModProdWeight H hH h {i} σ : ℝ≥0∞) * ((fun f : V → S ↦ f i) ⁻¹' B).indicator 1 σ :=
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw {i})).mul
      (measurable_one.indicator (hm_ev hB))
  have hnum_eq :
      ∫⁻ σ, (preModProdWeight H hH h {i} σ : ℝ≥0∞) *
          ((fun f : V → S ↦ f i) ⁻¹' B).indicator 1 σ ∂(preModRefKernel χ {i} η) =
        ∫⁻ x, (w x : ℝ≥0∞) * B.indicator 1 x ∂χ := by
    rw [lintegral_preModRefKernel χ {i} η hm_prod, hpi_eq]
    have h1 := lintegral_map (μ := χ) (hm_prod.comp (measurable_patchFinset_left {i} η)) hφ_m
    dsimp only [Function.comp_def] at h1
    rw [h1]
    refine lintegral_congr fun x ↦ ?_
    rw [hpatch]
    have hev : (updateCoord η i x) i = x := updateCoord_same η i x
    by_cases hx : x ∈ B
    · have hmem : updateCoord η i x ∈ (fun f : V → S ↦ f i) ⁻¹' B := by simpa [hev] using hx
      simp [w, hmem, hx]
    · have hmem : updateCoord η i x ∉ (fun f : V → S ↦ f i) ⁻¹' B := by simpa [hev] using hx
      simp [w, hmem, hx]
  have hm_ind : Measurable fun x ↦ (w x : ℝ≥0∞) * B.indicator 1 x :=
    (measurable_coe_nnreal_ennreal.comp hw_m).mul (measurable_one.indicator hB)
  rw [hnum_eq, div_eq_mul_inv]
  change (∫⁻ x, (fun x ↦ (w x : ℝ≥0∞) * B.indicator 1 x) x ∂χ) * Z⁻¹ = _
  rw [← lintegral_mul_const Z⁻¹ hm_ind]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B <;> simp [hx, div_eq_mul_inv]

/-- **Off-diagonal Dobrushin bound for pre-modifications** (Georgii): for `i ≠ j`,
`C_{i, j}(\pi) \le \frac{1}{2} \sum_{e \ni i, j} \delta(e)`. -/
theorem dobrushinEntry_inducedSiteKernel_preModKernel_le {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    {i j : V} (hij : i ≠ j) :
    dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i j ≤
      (1 / 2 : ℝ) * ∑ e ∈ H.sharedEdgesFinset hH i j, preModLogOsc (m e) (M e) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  have hm_le_M : ∀ e : ↥E(H), m e ≤ M e := fun e ↦ hw.m_le_M e
  let Δ := ∑ e ∈ H.sharedEdgesFinset hH i j, preModLogOsc (m e) (M e)
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun e _ ↦ preModLogOsc_nonneg (hw.m_pos e) (hm_le_M e)
  refine dobrushinEntryOn_le_of_forall (mul_nonneg (by norm_num) hΔ_nn) fun η _ ζ _ heq ↦ ?_
  let u : S → ℝ≥0 := fun x ↦ preModProdWeight H hH h {i} (updateCoord η i x)
  let v : S → ℝ≥0 := fun x ↦ preModProdWeight H hH h {i} (updateCoord ζ i x)
  have hu_m := (measurable_preModProdWeight hH hw {i}).comp (measurable_updateCoord_right η i)
  have hv_m := (measurable_preModProdWeight hH hw {i}).comp (measurable_updateCoord_right ζ i)
  have hratio : ∀ x, Real.exp (-Δ) * (v x : ℝ) ≤ (u x : ℝ) ∧
      (u x : ℝ) ≤ Real.exp Δ * (v x : ℝ) := fun x ↦ by
    classical
    have hsub : H.sharedEdgesFinset hH i j ⊆ H.incEdgesSubFinset hH i := fun e he ↦
      H.mem_incEdgesSubFinset_iff.mpr (H.mem_sharedEdgesFinset_iff.mp he).1
    have hsdiff :
        ∏ e ∈ H.incEdgesSubFinset hH i \ H.sharedEdgesFinset hH i j,
            (h e (updateCoord η i x) : ℝ) =
          ∏ e ∈ H.incEdgesSubFinset hH i \ H.sharedEdgesFinset hH i j,
            (h e (updateCoord ζ i x) : ℝ) := by
      refine Finset.prod_congr rfl fun e he ↦ congrArg NNReal.toReal (hw.eq_of_eqOn e fun k hk ↦ ?_)
      rcases eq_or_ne k i with rfl | hki
      · simp
      · have hkj : k ≠ j := fun hjk ↦ (Finset.mem_sdiff.mp he).2
          (H.mem_sharedEdgesFinset_iff.mpr
            ⟨H.mem_incEdgesSubFinset_iff.mp (Finset.mem_sdiff.mp he).1, hjk ▸ hk⟩)
        rw [updateCoord_of_ne hki, updateCoord_of_ne hki, heq k hkj]
    have hu_p : (u x : ℝ) =
        (∏ e ∈ H.incEdgesSubFinset hH i \ H.sharedEdgesFinset hH i j,
          (h e (updateCoord ζ i x) : ℝ)) *
        (∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord η i x) : ℝ)) := by
      simp only [u, preModProdWeight_apply, H.edgesTouchingFinset_singleton, NNReal.coe_prod]
      rw [← Finset.prod_sdiff hsub, hsdiff, mul_comm]
    have hv_p : (v x : ℝ) =
        (∏ e ∈ H.incEdgesSubFinset hH i \ H.sharedEdgesFinset hH i j,
          (h e (updateCoord ζ i x) : ℝ)) *
        (∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord ζ i x) : ℝ)) := by
      simp only [v, preModProdWeight_apply, H.edgesTouchingFinset_singleton, NNReal.coe_prod]
      rw [← Finset.prod_sdiff hsub, mul_comm]
    have hrest_nn : 0 ≤ ∏ e ∈ H.incEdgesSubFinset hH i \ H.sharedEdgesFinset hH i j,
        (h e (updateCoord ζ i x) : ℝ) := Finset.prod_nonneg fun _ _ ↦ (h _ _).coe_nonneg
    have hpair : ∀ e ∈ H.sharedEdgesFinset hH i j,
        Real.exp (-preModLogOsc (m e) (M e)) * (h e (updateCoord ζ i x) : ℝ) ≤
          (h e (updateCoord η i x) : ℝ) ∧
        (h e (updateCoord η i x) : ℝ) ≤
          Real.exp (preModLogOsc (m e) (M e)) * (h e (updateCoord ζ i x) : ℝ) := fun e _ ↦ by
      have hm_p : (0 : ℝ) < m e := NNReal.coe_pos.mpr (hw.m_pos e)
      have hM_p : (0 : ℝ) < M e := NNReal.coe_pos.mpr ((hw.m_pos e).trans_le (hm_le_M e))
      have hosc := exp_preModLogOsc_eq (hw.m_pos e) ((hw.m_pos e).trans_le (hm_le_M e))
      have hosc_n : Real.exp (-preModLogOsc (m e) (M e)) = (m e : ℝ) / (M e : ℝ) := by
        rw [Real.exp_neg, hosc, inv_div]
      refine ⟨?_, ?_⟩
      · rw [hosc_n, div_mul_eq_mul_div, div_le_iff₀ hM_p]
        exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hw.le_M e _)) hm_p.le).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hw.m_le e _)) hM_p.le)
      · rw [hosc, div_mul_eq_mul_div, le_div_iff₀ hm_p]
        exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hw.le_M e _)) hm_p.le).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hw.m_le e _)) hM_p.le)
    have hlo : Real.exp (-Δ) * ∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord ζ i x) : ℝ) ≤
        ∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord η i x) : ℝ) := by
      rw [show -Δ = ∑ e ∈ H.sharedEdgesFinset hH i j, -preModLogOsc (m e) (M e) by
        simp [Δ, Finset.sum_neg_distrib], Real.exp_sum, ← Finset.prod_mul_distrib]
      exact prod_le_prod_of_nonneg_real _
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (h _ _).coe_nonneg)
        fun e he ↦ (hpair e he).1
    have hhi : ∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord η i x) : ℝ) ≤
        Real.exp Δ * ∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord ζ i x) : ℝ) := by
      rw [show Δ = ∑ e ∈ H.sharedEdgesFinset hH i j, preModLogOsc (m e) (M e) from rfl,
        Real.exp_sum, ← Finset.prod_mul_distrib]
      exact prod_le_prod_of_nonneg_real _ (fun _ _ ↦ (h _ _).coe_nonneg) fun e he ↦ (hpair e he).2
    refine ⟨?_, ?_⟩
    · rw [hu_p, hv_p]
      calc Real.exp (-Δ) * (_ * _) = _ * (Real.exp (-Δ) * _) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hrest_nn
    · rw [hu_p, hv_p]
      calc _ * ∏ e ∈ H.sharedEdgesFinset hH i j, (h e (updateCoord η i x) : ℝ)
          ≤ _ * (Real.exp Δ * _) := mul_le_mul_of_nonneg_left hhi hrest_nn
        _ = _ := by ring
  rw [inducedSiteKernel_preModKernel_eq_withDensity hH hw χ i η,
    inducedSiteKernel_preModKernel_eq_withDensity hH hw χ i ζ]
  exact probTvDist_withDensity_le_of_ratio_bound χ hu_m hv_m
    (fun _ ↦ preModProdWeight_pos hH hw {i} _) (fun _ ↦ preModProdWeight_pos hH hw {i} _)
    (fun _ ↦ preModProdWeight_le_prod_M hH hw {i} _)
    (fun _ ↦ preModProdWeight_le_prod_M hH hw {i} _) hΔ_nn hratio

/-- Summability of the Dobrushin row `dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i`
for locally finite `H` with finite edges under `IsPreModWeights`. -/
theorem summable_dobrushinEntry_inducedSiteKernel_preModKernel {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (i : V) :
    Summable (dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i) := by
  classical
  have hmk : ∀ k, IsMarkovKernel (preModKernel H hH h χ {k}) := fun k ↦
    isMarkovKernel_preModKernel hH hw χ {k}
  let S_i := ((H.incEdgesSubFinset hH i).biUnion (H.edgeVertexFinset hfin)).erase i
  refine summable_of_ne_finset_zero (s := S_i) fun j hj ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · exact dobrushinEntry_self_eq_zero
      (isBoundaryOnlyVolKernel_preModKernel H hH h χ).inducedSiteKernel j
  · have h_empty : H.sharedEdgesFinset hH i j = ∅ := by
      ext e; simp only [H.mem_sharedEdgesFinset_iff, Finset.notMem_empty, iff_false, not_and]
      intro hi hje; exact hj (Finset.mem_erase.mpr ⟨hji, Finset.mem_biUnion.mpr
        ⟨e, H.mem_incEdgesSubFinset_iff.mpr hi, H.mem_edgeVertexFinset_iff.mpr hje⟩⟩)
    have hle := dobrushinEntry_inducedSiteKernel_preModKernel_le hH hw χ hji.symm
    rw [h_empty, Finset.sum_empty, mul_zero] at hle
    exact le_antisymm hle (dobrushinEntry_nonneg _ i j)

/-- **Dobrushin row-sum bound for pre-modifications** (Georgii):
`∑' j, C_{i, j}(π^γ) ≤ preModDobrushinBound H hH hfin m M i`. -/
theorem tsum_dobrushinEntry_inducedSiteKernel_preModKernel_le {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (i : V) :
    ∑' j, dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i j ≤
      preModDobrushinBound H hH hfin m M i := by
  classical
  have hmk : ∀ k, IsMarkovKernel (preModKernel H hH h χ {k}) := fun k ↦
    isMarkovKernel_preModKernel hH hw χ {k}
  let S_i := ((H.incEdgesSubFinset hH i).biUnion (H.edgeVertexFinset hfin)).erase i
  have hsupp : ∀ j ∉ S_i, dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i j = 0 := by
    intro j hj
    rcases eq_or_ne j i with rfl | hji
    · exact dobrushinEntry_self_eq_zero
        (isBoundaryOnlyVolKernel_preModKernel H hH h χ).inducedSiteKernel j
    · have h_empty : H.sharedEdgesFinset hH i j = ∅ := by
        ext e; simp only [H.mem_sharedEdgesFinset_iff, Finset.notMem_empty, iff_false, not_and]
        intro hi hje; exact hj (Finset.mem_erase.mpr ⟨hji, Finset.mem_biUnion.mpr
          ⟨e, H.mem_incEdgesSubFinset_iff.mpr hi, H.mem_edgeVertexFinset_iff.mpr hje⟩⟩)
      have hle := dobrushinEntry_inducedSiteKernel_preModKernel_le hH hw χ hji.symm
      rw [h_empty, Finset.sum_empty, mul_zero] at hle
      exact le_antisymm hle (dobrushinEntry_nonneg _ i j)
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ S_i, dobrushinEntry (inducedSiteKernel (preModKernel H hH h χ)) i j
      ≤ ∑ j ∈ S_i, (1 / 2 : ℝ) * ∑ e ∈ H.sharedEdgesFinset hH i j, preModLogOsc (m e) (M e) :=
          Finset.sum_le_sum fun j hj ↦
            dobrushinEntry_inducedSiteKernel_preModKernel_le hH hw χ (Finset.mem_erase.mp hj).1.symm
    _ = (1 / 2 : ℝ) * ∑ j ∈ S_i, ∑ e ∈ H.incEdgesSubFinset hH i,
          if j ∈ e.val then preModLogOsc (m e) (M e) else 0 := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext e; simp [H.mem_sharedEdgesFinset_iff, H.mem_incEdgesSubFinset_iff]
    _ = (1 / 2 : ℝ) * ∑ e ∈ H.incEdgesSubFinset hH i,
          ∑ j ∈ S_i, if j ∈ e.val then preModLogOsc (m e) (M e) else 0 := by rw [Finset.sum_comm]
    _ = preModDobrushinBound H hH hfin m M i := by
          rw [preModDobrushinBound_def]; congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : S_i.filter (fun j ↦ j ∈ e.val) = (H.edgeVertexFinset hfin e).erase i := by
            ext j; simp only [Finset.mem_filter, S_i, Finset.mem_erase, Finset.mem_biUnion,
              H.mem_edgeVertexFinset_iff]
            exact ⟨fun ⟨⟨hji, _⟩, hje⟩ ↦ ⟨hji, hje⟩, fun ⟨hji, hje⟩ ↦ ⟨⟨hji, e, he, hje⟩, hje⟩⟩
          have hi_mem :=
            (H.mem_edgeVertexFinset_iff (hfin := hfin)).mpr (H.mem_incEdgesSubFinset_iff.mp he)
          rw [hfilt, Finset.card_erase_of_mem hi_mem,
            Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi_mem⟩), Nat.cast_one]

/-- If `preModDobrushinBound H hH hfin m M` is uniformly bounded by `c < 1`, then
`inducedSiteKernel (preModKernel H hH h χ)` satisfies Dobrushin's uniqueness condition. -/
theorem satisfiesDobrushin_inducedSiteKernel_preModKernel {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (hc : ∃ c < 1, ∀ x : V, preModDobrushinBound H hH hfin m M x ≤ c) :
    SatisfiesDobrushin (inducedSiteKernel (preModKernel H hH h χ)) := by
  rw [satisfiesDobrushin_iff]
  refine ⟨fun i ↦ summable_dobrushinEntry_inducedSiteKernel_preModKernel hH hfin hw χ i, ?_⟩
  rcases hc with ⟨c, hclt, hcb⟩
  exact ⟨c, hclt, fun i ↦
    (tsum_dobrushinEntry_inducedSiteKernel_preModKernel_le hH hfin hw χ i).trans (hcb i)⟩

/-- `inducedSiteKernel (preModKernel H hH h χ)` is total-variation quasilocal for locally finite
`H` with finite edges under `IsPreModWeights`. -/
theorem isTVQuasilocal_inducedSiteKernel_preModKernel {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ] :
    IsTVQuasilocal (inducedSiteKernel (preModKernel H hH h χ)) := by
  classical
  rw [isTVQuasilocal_iff]; intro i ε hε
  refine ⟨(H.incEdgesSubFinset hH i).biUnion (H.edgeVertexFinset hfin), fun η ζ heq ↦ ?_⟩
  have hbdry : ∀ k ∈ H.vertexBoundary ({i} : Set V), η k = ζ k := by
    rintro k ⟨_, x, hx, e, he, hxe, hke⟩
    have hxi : x = i := Set.mem_singleton_iff.mp hx
    subst hxi
    exact heq k (Finset.mem_biUnion.mpr ⟨⟨e, he⟩, H.mem_incEdgesSubFinset_iff.mpr hxe,
      H.mem_edgeVertexFinset_iff.mpr hke⟩)
  rw [inducedSiteKernel_preModKernel_eq_of_eqOn_vertexBoundary hH hw χ i hbdry, probTvDist_self]
  exact hε.le

/-- **Dobrushin uniqueness for pre-modification specifications**: if `preModDobrushinBound` is
uniformly bounded by `c < 1`, at most one probability measure is DLR-compatible with
`preModKernel H hH h χ`. -/
theorem eq_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (hc : ∃ c < 1, ∀ x : V, preModDobrushinBound H hH hfin m M x ≤ c)
    {Q₁ Q₂ : Measure (V → S)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible (preModKernel H hH h χ) Q₁)
    (hQ₂ : IsVolDLRCompatible (preModKernel H hH h χ) Q₂) : Q₁ = Q₂ := by
  have hmk : ∀ i : V, IsMarkovKernel (preModKernel H hH h χ {i}) := fun i ↦
    isMarkovKernel_preModKernel hH hw χ {i}
  exact eq_of_isVolDLRCompatible_of_satisfiesDobrushin
    (isBoundaryOnlyVolKernel_preModKernel H hH h χ)
    (isTVQuasilocal_inducedSiteKernel_preModKernel hH hfin hw χ)
    (satisfiesDobrushin_inducedSiteKernel_preModKernel hH hfin hw χ hc) hQ₁ hQ₂

end DobrushinBound


end ProbabilityTheory
