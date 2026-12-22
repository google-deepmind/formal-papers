module

public import PaperLib.Analysis.NormedSpace.ContractiveProjection
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.MeasureTheory.Function.AndoProjection
import PaperLib.MeasureTheory.Function.LpSmooth
import PaperLib.MeasureTheory.Function.LpSupportMaximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Byrne--Sullivan Isometric Involution Theorem for Contractive $L^p$ Projections

This module formalizes the theorem of Byrne and Sullivan (1972) on contractive projections with
contractive complement on real Lebesgue spaces `MeasureTheory.Lp ℝ p μ` (`1 < p < ∞`, σ-finite
`μ`), its bidirectional characterization via self-inverse linear isometric equivalences
`U = 2 • P - id`, the Hilbert-space base case `p = 2` on `Lp ℝ 2 μ` (requiring neither
σ-finiteness nor contractivity of `id - P`), and a finite-measure sharpness counterexample on
`Lp ℝ 3 (Measure.count : Measure (Fin 3))` showing that dropping contractivity of `id - P` breaks
isometricity of `2 • P - id`, all proved unconditionally under standard Lean axioms.

## Main declarations

* `MeasureTheory.Lp.byrne_sullivan_norm_two_smul_sub_id`: for σ-finite `μ`, `1 < p < ∞`, and
  `P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` such that both `P` and `id - P` are contractive projections,
  `‖(2 • P - id) f‖ = ‖f‖` for every `f : Lp ℝ p μ` (C. Byrne, Jr. and F. E. Sullivan,
  *J. Multivariate Anal.* **2**(1), 1972, 1--13, Theorem 2.1).
* `MeasureTheory.Lp.byrne_sullivan_opNorm_two_smul_sub_id_le_one`,
  `MeasureTheory.Lp.byrne_sullivan_contractive_projection_iff`,
  `MeasureTheory.Lp.byrne_sullivan_contractive_projection_iff_exists_isometry`: equivalence between
  simultaneous contractivity of `P` and `id - P` on `Lp ℝ p μ` and representation
  `P = (2 : ℝ)⁻¹ • (id + U)` for a self-inverse linear isometry `U`.
* `MeasureTheory.Lp.isContractiveProjection_id_sub_L2`,
  `MeasureTheory.Lp.norm_two_smul_sub_id_L2`,
  `MeasureTheory.Lp.isContractiveProjection_L2_iff`: unconditional `p = 2` base case on
  `Lp ℝ 2 μ` for arbitrary measures.
* `MeasureTheory.Lp.exists_isContractiveProjection_not_id_sub_count_fin_three`: sharpness witness
  on `Fin 3` with `Measure.count` at exponent `p = 3` refuting both contractivity of `id - P` and
  isometricity of `2 • P - id` when only `P` is contractive.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-! ### Byrne--Sullivan theorem and isometric-involution corollaries (`1 < p < ∞`) -/

section ByrneSullivan

private lemma isContractiveProjection_conj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {Q : F →L[ℝ] F} (hQ : NormedSpace.IsContractiveProjection Q) :
    NormedSpace.IsContractiveProjection
      (e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp e.toLinearIsometry.toContinuousLinearMap)) := by
  rw [NormedSpace.isContractiveProjection_iff_forall_norm_le]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
      hQ.apply_idem]
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    exact (hQ.norm_apply_le (e x)).trans_eq (e.norm_map x)

private lemma id_sub_conj_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (Q : F →L[ℝ] F) :
    ContinuousLinearMap.id ℝ E -
        e.symm.toLinearIsometry.toContinuousLinearMap.comp
          (Q.comp e.toLinearIsometry.toContinuousLinearMap) =
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ F - Q).comp e.toLinearIsometry.toContinuousLinearMap) := by
  ext x
  simp

private lemma ac_withDensity_enorm_rpow_self
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p : ℝ≥0∞}
    {w : Ω → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂ν, w x ≠ 0) :
    ν ≪ ν.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal) := by
  refine withDensity_absolutelyContinuous' (hwm.eNorm.pow_const p.toReal).aemeasurable ?_
  filter_upwards [hw_nz] with x hx
  exact (ENNReal.rpow_pos (eNorm_pos.mpr hx) eNorm_ne_top).ne'

private lemma ae_notMem_of_nonneg_setIntegral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Set Ω} {F : Ω → ℝ} (hs : MeasurableSet s)
    (hnonneg : 0 ≤ᵐ[ν.restrict s] F) (hF_int : Integrable F ν)
    (hF_nz : ∀ᵐ x ∂ν, F x ≠ 0) (hint : ∫ x in s, F x ∂ν = 0) :
    ∀ᵐ x ∂ν, x ∉ s := by
  have hae_zero : F =ᵐ[ν.restrict s] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hF_int.integrableOn).mp hint
  have h_imp : ∀ᵐ x ∂ν, x ∈ s → F x = 0 := (ae_restrict_iff' hs).mp hae_zero
  filter_upwards [h_imp, hF_nz] with x hx hnz hxs
  exact hnz (hx hxs)

private lemma pointwise_two_atom_eq
    {r a b p₁ p₂ : ℝ} (hr2 : r ≠ 2) (ha : 0 < a) (hb : 0 < b)
    (hp₁ : 0 ≤ p₁) (hsum : p₁ + p₂ = 1)
    (heq1 : a * p₁ = b * p₂) (heq2 : a ^ (r - 1) * p₁ = b ^ (r - 1) * p₂) :
    a = b ∧ p₁ = 1 / 2 ∧ p₂ = 1 / 2 := by
  have hp₁_pos : 0 < p₁ := by
    by_contra hle
    have hp₁0 : p₁ = 0 := le_antisymm (not_lt.mp hle) hp₁
    rw [hp₁0, mul_zero] at heq1
    have hp₂0 : p₂ = 0 := (mul_eq_zero.mp heq1.symm).resolve_left hb.ne'
    linarith
  have hap₁_pos : 0 < a * p₁ := mul_pos ha hp₁_pos
  have ha_pow : a ^ (r - 1) = a ^ (r - 2) * a := by
    have : r - 1 = (r - 2) + 1 := by ring
    rw [this, Real.rpow_add ha, Real.rpow_one]
  have hb_pow : b ^ (r - 1) = b ^ (r - 2) * b := by
    have : r - 1 = (r - 2) + 1 := by ring
    rw [this, Real.rpow_add hb, Real.rpow_one]
  rw [ha_pow, hb_pow, mul_assoc, mul_assoc, heq1] at heq2
  have hpow_eq : a ^ (r - 2) = b ^ (r - 2) := mul_right_cancel₀ (heq1 ▸ hap₁_pos).ne' heq2
  have hc : r - 2 ≠ 0 := sub_ne_zero.mpr hr2
  have hab : a = b := by
    have hinv : (a ^ (r - 2)) ^ (r - 2)⁻¹ = (b ^ (r - 2)) ^ (r - 2)⁻¹ :=
      congrArg (fun t : ℝ ↦ t ^ (r - 2)⁻¹) hpow_eq
    rwa [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_inv_cancel₀ hc,
      Real.rpow_one, Real.rpow_one] at hinv
  have hp_eq : p₁ = p₂ := mul_left_cancel₀ ha.ne' (by simpa [hab] using heq1)
  refine ⟨hab, by linarith, by linarith⟩

private lemma aesm_inv_mul_id_sub
    {Ω : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {ν ρ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : Lp ℝ p ν →L[ℝ] Lp ℝ p ν) (hP : NormedSpace.IsContractiveProjection P)
    (Ψ : Lp ℝ p ρ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (Q_tilde : Lp ℝ p ρ →L[ℝ] Lp ℝ p ρ)
    (hQ_def : ∀ g : Lp ℝ p ρ,
      Q_tilde g = Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) (Ψ g)))
    (hQ_range : Set.range Q_tilde = (@lpMeas Ω ℝ ℝ _ _ _ m₀ mΩ p ρ : Set (Lp ℝ p ρ)))
    (hνρ : ν ≪ ρ) (g : Lp ℝ p ν) :
    AEStronglyMeasurable[m₀] ((Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) g) :
      Lp ℝ p ρ) : Ω → ℝ) ν := by
  let k : Lp ℝ p ρ := Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) g)
  have hfix : Q_tilde k = k := by
    dsimp only [k]
    rw [hQ_def, Ψ.apply_symm_apply]
    congr 1
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hP.apply_idem, sub_self,
      sub_zero]
  have hmem : k ∈ (@lpMeas Ω ℝ ℝ _ _ _ m₀ mΩ p ρ : Set (Lp ℝ p ρ)) := by
    rw [← hQ_range]; exact ⟨k, hfix⟩
  exact ((@mem_lpMeas_iff_aestronglyMeasurable Ω ℝ ℝ _ _ _ _ m₀ mΩ ρ k).mp hmem).mono_ac hνρ

private lemma ando_subsigma_eq
    {Ω : Type*} (m₀ m₁ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : Lp ℝ p ν →L[ℝ] Lp ℝ p ν) (hP : NormedSpace.IsContractiveProjection P)
    (hP1 : P (Lp.const p ν (1 : ℝ)) = Lp.const p ν (1 : ℝ))
    (v₀ : Lp ℝ p ν) (hv₀_ker : P v₀ = 0) (hv₀_nz : ∀ᵐ x ∂ν, (v₀ : Ω → ℝ) x ≠ 0)
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hρ_eq : ρ = ν.withDensity (fun x ↦ ‖(v₀ : Ω → ℝ) x‖ₑ ^ p.toReal))
    (Ψ : Lp ℝ p ρ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (hΨ_eq : ∀ g : Lp ℝ p ρ, (Ψ g : Ω → ℝ) =ᵐ[ν] fun x ↦ (v₀ : Ω → ℝ) x * (g : Ω → ℝ) x)
    (hΨ_symm_eq : ∀ f : Lp ℝ p ν,
      (Ψ.symm f : Ω → ℝ) =ᵐ[ρ] fun x ↦ ((v₀ : Ω → ℝ) x)⁻¹ * (f : Ω → ℝ) x)
    (Q_tilde : Lp ℝ p ρ →L[ℝ] Lp ℝ p ρ)
    (hQ_def : ∀ g : Lp ℝ p ρ,
      Q_tilde g = Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) (Ψ g)))
    (hm₀ : m₀ ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    (hm₀_iff : ∀ (s : Set Ω) (hs : MeasurableSet[mΩ] s),
      MeasurableSet[m₀] s ↔ indicatorConstLp p hs (measure_ne_top ν s) (1 : ℝ) ∈ Set.range P)
    (hP_ae : ∀ g : Lp ℝ p ν, (P g : Ω → ℝ) =ᵐ[ν] ν[(g : Ω → ℝ) | m₀])
    (hP_range : Set.range P = (@lpMeas Ω ℝ ℝ _ _ _ m₀ mΩ p ν : Set (Lp ℝ p ν)))
    (hm₁_iff : ∀ (s : Set Ω) (hs : MeasurableSet[mΩ] s),
      MeasurableSet[m₁] s ↔ indicatorConstLp p hs (measure_ne_top ρ s) (1 : ℝ) ∈ Set.range Q_tilde)
    (hQ_ae : ∀ g : Lp ℝ p ρ, (Q_tilde g : Ω → ℝ) =ᵐ[ρ] ρ[(g : Ω → ℝ) | m₁]) :
    m₁ = m₀ := by
  have hwm : Measurable (v₀ : Ω → ℝ) := (Lp.stronglyMeasurable v₀).measurable
  have hνρ : ν ≪ ρ := hρ_eq ▸ ac_withDensity_enorm_rpow_self hwm hv₀_nz
  have hρν : ρ ≪ ν := hρ_eq ▸ withDensity_absolutelyContinuous ν _
  have hm₀_le : m₀ ≤ m₁ := by
    intro s hs₀
    have hs : MeasurableSet[mΩ] s := hm₀ s hs₀
    refine (hm₁_iff s hs).mpr ?_
    let indρ : Lp ℝ p ρ := indicatorConstLp p hs (measure_ne_top ρ s) (1 : ℝ)
    let v_s : Lp ℝ p ν := ((Lp.memLp v₀).indicator hs.nullMeasurableSet).toLp
      (s.indicator (v₀ : Ω → ℝ))
    have hΨ_ind : Ψ indρ = v_s := by
      refine Lp.ext ?_
      filter_upwards [hΨ_eq indρ,
        hνρ (indicatorConstLp_coeFn (E := ℝ) (μ := ρ) (p := p) (hs := hs)
          (hμs := measure_ne_top ρ s) (c := (1 : ℝ))),
        ((Lp.memLp v₀).indicator hs.nullMeasurableSet).coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      by_cases hxs : x ∈ s <;> simp [hxs]
    have hPv₀_zero : ν[(v₀ : Ω → ℝ) | m₀] =ᵐ[ν] 0 := by
      refine (hP_ae v₀).symm.trans ?_
      rw [hv₀_ker]
      exact Lp.coeFn_zero ℝ p ν
    have hcond_vs_zero : (0 : Ω → ℝ) =ᵐ[ν] ν[(v_s : Ω → ℝ) | m₀] := by
      have : SigmaFinite (ν.trim hm₀) := (isFiniteMeasure_trim hm₀).toSigmaFinite
      refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ ((Lp.memLp v_s).integrable Fact.out)
        (fun _ _ _ ↦ integrableOn_zero) (fun t ht₀ _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable
      have ht : MeasurableSet[mΩ] t := hm₀ t ht₀
      have hts₀ : MeasurableSet[m₀] (t ∩ s) := ht₀.inter hs₀
      have h_int_eq : ∫ x in t, (v_s : Ω → ℝ) x ∂ν = ∫ x in t, s.indicator (v₀ : Ω → ℝ) x ∂ν := by
        refine setIntegral_congr_ae ht ?_
        filter_upwards [((Lp.memLp v₀).indicator hs.nullMeasurableSet).coeFn_toLp] with x hx _
        exact hx
      have h0 : ∫ x in t, (0 : Ω → ℝ) x ∂ν = 0 := by simp
      rw [h0, h_int_eq, setIntegral_indicator hs,
        ← setIntegral_condExp hm₀ ((Lp.memLp v₀).integrable Fact.out) hts₀]
      exact (setIntegral_eq_zero_of_ae_eq_zero (hPv₀_zero.mono fun _ hx _ ↦ hx)).symm
    have hP_vs : P v_s = 0 := by
      refine Lp.ext ?_
      filter_upwards [hP_ae v_s, hcond_vs_zero, Lp.coeFn_zero ℝ p ν] with x h1 h2 h3
      rw [h1, ← h2, h3]
    refine ⟨indρ, ?_⟩
    rw [hQ_def, hΨ_ind, sub_apply, ContinuousLinearMap.id_apply, hP_vs, sub_zero, ← hΨ_ind,
      Ψ.symm_apply_apply]
  have hm₁_le : m₁ ≤ m₀ := by
    intro s hs₁
    have hs : MeasurableSet[mΩ] s := hm₁ s hs₁
    refine (hm₀_iff s hs).mpr ?_
    let g : Lp ℝ p ν := indicatorConstLp p hs (measure_ne_top ν s) (1 : ℝ)
    let h : Lp ℝ p ν := P g
    let φ : Lp ℝ p ν := g - h
    have hg_aesm : AEStronglyMeasurable[m₁] (g : Ω → ℝ) ρ := by
      have hind_sm : StronglyMeasurable[m₁] (s.indicator fun _ : Ω ↦ (1 : ℝ)) :=
        stronglyMeasurable_const.indicator hs₁
      exact (hind_sm.aestronglyMeasurable.congr indicatorConstLp_coeFn.symm).mono_ac hρν
    have hh_aesm : AEStronglyMeasurable[m₁] (h : Ω → ℝ) ρ := by
      have hh_mem : h ∈ (@lpMeas Ω ℝ ℝ _ _ _ m₀ mΩ p ν : Set (Lp ℝ p ν)) := by
        rw [← hP_range]; exact ⟨g, rfl⟩
      have hh0 : AEStronglyMeasurable[m₀] (h : Ω → ℝ) ν :=
        (@mem_lpMeas_iff_aestronglyMeasurable Ω ℝ ℝ _ _ _ _ m₀ mΩ ν h).mp hh_mem
      exact (hh0.mono hm₀_le).mono_ac hρν
    have hφ_aesm : AEStronglyMeasurable[m₁] (φ : Ω → ℝ) ρ :=
      (hg_aesm.sub hh_aesm).congr (Filter.EventuallyEq.symm (hρν (Lp.coeFn_sub g h)))
    let one_inv : Lp ℝ p ρ := Ψ.symm (Lp.const p ν (1 : ℝ))
    have hone_inv_eq : (one_inv : Ω → ℝ) =ᵐ[ρ] fun x ↦ ((v₀ : Ω → ℝ) x)⁻¹ := by
      filter_upwards [hΨ_symm_eq (Lp.const p ν (1 : ℝ)), hρν (Lp.coeFn_const p ν (1 : ℝ))]
        with x hx1 hx2
      rw [hx1, hx2, Function.const_apply, mul_one]
    have hQ_one_inv : Q_tilde one_inv = 0 := by
      dsimp only [one_inv]
      rw [hQ_def, Ψ.apply_symm_apply, sub_apply, ContinuousLinearMap.id_apply, hP1, sub_self,
        map_zero]
    have hcond_inv_zero : ρ[fun x ↦ ((v₀ : Ω → ℝ) x)⁻¹ | m₁] =ᵐ[ρ] 0 := by
      refine (condExp_congr_ae (m := m₁) hone_inv_eq.symm).trans ((hQ_ae one_inv).symm.trans ?_)
      rw [hQ_one_inv]
      exact Lp.coeFn_zero ℝ p ρ
    have hφ_int : Integrable (fun x ↦ (φ : Ω → ℝ) x * ((v₀ : Ω → ℝ) x)⁻¹) ρ := by
      refine ((Lp.memLp (Ψ.symm φ)).integrable Fact.out).congr ?_
      filter_upwards [hΨ_symm_eq φ] with x hx
      rw [hx, mul_comm]
    have hinv_int : Integrable (fun x ↦ ((v₀ : Ω → ℝ) x)⁻¹) ρ :=
      ((Lp.memLp one_inv).integrable Fact.out).congr hone_inv_eq
    have hpull := condExp_mul_of_aestronglyMeasurable_left (m := m₁) hφ_aesm hφ_int hinv_int
    have hΨφ_cond : (Ψ.symm φ : Ω → ℝ) =ᵐ[ρ] 0 := by
      have hQ_fix : Q_tilde (Ψ.symm φ) = Ψ.symm φ := by
        rw [hQ_def, Ψ.apply_symm_apply]
        dsimp only [φ, h]
        simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hP.apply_idem, sub_self,
          sub_zero]
      have h1 : (Ψ.symm φ : Ω → ℝ) =ᵐ[ρ] ρ[(Ψ.symm φ : Ω → ℝ) | m₁] := by
        nth_rw 1 [← hQ_fix]; exact hQ_ae (Ψ.symm φ)
      have h2 : ρ[(Ψ.symm φ : Ω → ℝ) | m₁] =ᵐ[ρ]
          ρ[fun x ↦ (φ : Ω → ℝ) x * ((v₀ : Ω → ℝ) x)⁻¹ | m₁] := by
        refine condExp_congr_ae ?_
        filter_upwards [hΨ_symm_eq φ] with x hx
        rw [hx, mul_comm]
      refine h1.trans (h2.trans (hpull.trans ?_))
      filter_upwards [hcond_inv_zero] with x hx
      simp [hx]
    have hΨφ_zero : Ψ.symm φ = 0 := Lp.ext (hΨφ_cond.trans (Lp.coeFn_zero ℝ p ρ).symm)
    have hφ_zero : φ = 0 := Ψ.symm.injective (hΨφ_zero.trans (map_zero Ψ.symm).symm)
    have hg_eq : g = h := sub_eq_zero.mp hφ_zero
    change g ∈ Set.range P
    rw [hg_eq]
    exact ⟨g, rfl⟩
  exact le_antisymm hm₁_le hm₀_le

private lemma integral_indicator_mul_condExp
    {Ω : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (hm₀ : m₀ ≤ mΩ) [SigmaFinite (ν.trim hm₀)]
    {E B : Set Ω} (hE : MeasurableSet[mΩ] E) (hB₀ : MeasurableSet[m₀] B)
    {f : Ω → ℝ} (hf : Measurable[m₀] f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ x ∈ B, |f x| ≤ M) :
    Integrable (B.indicator f * E.indicator (fun _ ↦ (1 : ℝ))) ν ∧
      Integrable (B.indicator (fun x ↦ f x * ν[E.indicator (fun _ ↦ (1 : ℝ)) | m₀] x)) ν ∧
      ∫ x, B.indicator f x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν =
        ∫ x in B, f x * ν[E.indicator (fun _ ↦ (1 : ℝ)) | m₀] x ∂ν := by
  have hB : MeasurableSet[mΩ] B := hm₀ B hB₀
  let g : Ω → ℝ := B.indicator f
  let e : Ω → ℝ := E.indicator fun _ ↦ (1 : ℝ)
  have hg_sm : StronglyMeasurable[m₀] g := (hf.indicator hB₀).stronglyMeasurable
  have he_int : Integrable e ν := (integrable_const (1 : ℝ)).indicator hE
  have hge_int : Integrable (g * e) ν := by
    refine Integrable.mono' (integrable_const M)
      ((hg_sm.mono hm₀).aestronglyMeasurable.mul he_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have hgx : |g x| ≤ M := by
      dsimp only [g]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]; exact hf_bdd x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM
    have hex : |e x| ≤ 1 := by dsimp only [e]; by_cases hx : x ∈ E <;> simp [hx]
    simpa using mul_le_mul hgx hex (abs_nonneg _) hM
  have hgp_int : Integrable (B.indicator (fun x ↦ f x * ν[e | m₀] x)) ν := by
    refine Integrable.mono'
      ((integrable_condExp (m := m₀) (μ := ν) (f := e)).norm.const_mul M)
      (((hf.mono hm₀ le_rfl).stronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono hm₀)).aestronglyMeasurable.indicator hB) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bdd x hx) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hx, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg hM (norm_nonneg _)
  have hint : ∫ x, g x * e x ∂ν = ∫ x in B, f x * ν[e | m₀] x ∂ν := by
    have hpull : ν[g * e | m₀] =ᵐ[ν] g * ν[e | m₀] :=
      condExp_mul_of_stronglyMeasurable_left hg_sm hge_int he_int
    change ∫ x, (g * e) x ∂ν = _
    rw [← integral_condExp (m := m₀) hm₀, integral_congr_ae hpull, ← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g, Pi.mul_apply]
    by_cases hx : x ∈ B <;> simp [hx]
  exact ⟨hge_int, hgp_int, hint⟩

private lemma ae_mul_condExp_eq_of_split
    {Ω : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (hm₀ : m₀ ≤ mΩ)
    {Epos Eneg T : Set Ω} (hEpos : MeasurableSet[mΩ] Epos) (hEneg : MeasurableSet[mΩ] Eneg)
    (hT : MeasurableSet[m₀] T)
    (pPos pNeg : Ω → ℝ)
    (hpPos_def : pPos = ν[Epos.indicator (fun _ ↦ (1 : ℝ)) | m₀])
    (hpNeg_def : pNeg = ν[Eneg.indicator (fun _ ↦ (1 : ℝ)) | m₀])
    (fPos fNeg : Ω → ℝ) (hfPos : Measurable[m₀] fPos) (hfNeg : Measurable[m₀] fNeg)
    (C : ℝ) (hfPos_bdd : ∀ x ∈ T, |fPos x| ≤ C) (hfNeg_bdd : ∀ x ∈ T, |fNeg x| ≤ C)
    (F : Ω → ℝ)
    (hF_eq : ∀ᵐ x ∂ν, x ∈ T → F x = Epos.indicator fPos x - Eneg.indicator fNeg x)
    (hF_zero : ∀ B : Set Ω, MeasurableSet[m₀] B → ∫ x in B, F x ∂ν = 0) :
    ∀ᵐ x ∂ν, x ∈ T → fPos x * pPos x = fNeg x * pNeg x := by
  have : SigmaFinite (ν.trim hm₀) := (isFiniteMeasure_trim hm₀).toSigmaFinite
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have h_eq_on_B : ∀ B : Set Ω, MeasurableSet[m₀] B → B ⊆ T →
      ∫ x in B, (fPos x * pPos x - fNeg x * pNeg x) ∂ν = 0 := by
    intro B hB₀ hBT
    have hB : MeasurableSet[mΩ] B := hm₀ B hB₀
    obtain ⟨h1_int, hp1_int, hint1⟩ :=
      integral_indicator_mul_condExp (mΩ := mΩ) (ν := ν) m₀ hm₀ hEpos hB₀ hfPos hM
        (fun x hx ↦ (hfPos_bdd x (hBT hx)).trans (le_max_left _ _))
    obtain ⟨h2_int, hp2_int, hint2⟩ :=
      integral_indicator_mul_condExp (mΩ := mΩ) (ν := ν) m₀ hm₀ hEneg hB₀ hfNeg hM
        (fun x hx ↦ (hfNeg_bdd x (hBT hx)).trans (le_max_left _ _))
    have hBF_ae : B.indicator F =ᵐ[ν]
        B.indicator fPos * Epos.indicator (fun _ ↦ (1 : ℝ)) -
          B.indicator fNeg * Eneg.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hF_eq] with x hx
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, hx (hBT hxB), Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
          Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
        by_cases h1 : x ∈ Epos <;> by_cases h2 : x ∈ Eneg <;> simp [h1, h2]
      · simp [hxB]
    have hsub : ∫ x in B, (fPos x * pPos x - fNeg x * pNeg x) ∂ν =
        ∫ x in B, fPos x * pPos x ∂ν - ∫ x in B, fNeg x * pNeg x ∂ν := by
      rw [hpPos_def, hpNeg_def]
      exact integral_sub ((integrable_indicator_iff hB).mp hp1_int)
        ((integrable_indicator_iff hB).mp hp2_int)
    have hint1' : ∫ x, (B.indicator fPos * Epos.indicator (fun _ ↦ (1 : ℝ))) x ∂ν =
        ∫ x in B, fPos x * ν[Epos.indicator (fun _ ↦ (1 : ℝ)) | m₀] x ∂ν := hint1
    have hint2' : ∫ x, (B.indicator fNeg * Eneg.indicator (fun _ ↦ (1 : ℝ))) x ∂ν =
        ∫ x in B, fNeg x * ν[Eneg.indicator (fun _ ↦ (1 : ℝ)) | m₀] x ∂ν := hint2
    have hBF_ae' : B.indicator F =ᵐ[ν] fun x ↦
        (B.indicator fPos * Epos.indicator (fun _ ↦ (1 : ℝ))) x -
          (B.indicator fNeg * Eneg.indicator (fun _ ↦ (1 : ℝ))) x := hBF_ae
    rw [hsub, hpPos_def, hpNeg_def, ← hint1', ← hint2', ← integral_sub h1_int h2_int,
      ← integral_congr_ae hBF_ae', integral_indicator hB]
    exact hF_zero B hB₀
  have hpPos_m : Measurable[m₀] pPos := by
    rw [hpPos_def]; exact stronglyMeasurable_condExp.measurable
  have hpNeg_m : Measurable[m₀] pNeg := by
    rw [hpNeg_def]; exact stronglyMeasurable_condExp.measurable
  let D : Ω → ℝ := fun x ↦ fPos x * pPos x - fNeg x * pNeg x
  have hD_m : Measurable[m₀] D := (hfPos.mul hpPos_m).sub (hfNeg.mul hpNeg_m)
  let B₁ : Set Ω := T ∩ {x | 0 ≤ D x}
  let B₂ : Set Ω := T ∩ {x | D x ≤ 0}
  have hB₁ : MeasurableSet[m₀] B₁ := hT.inter (hD_m measurableSet_Ici)
  have hB₂ : MeasurableSet[m₀] B₂ := hT.inter (hD_m measurableSet_Iic)
  have hD_int_T : IntegrableOn D T ν := by
    have h1 : IntegrableOn (fun x ↦ fPos x * pPos x) T ν := by
      have hp1 : IntegrableOn pPos T ν := by rw [hpPos_def]; exact integrable_condExp.integrableOn
      refine Integrable.mono' (hp1.norm.const_mul M)
        ((hfPos.mono hm₀ le_rfl).stronglyMeasurable.mul
          (hpPos_m.mono hm₀ le_rfl).stronglyMeasurable).aestronglyMeasurable ?_
      refine (ae_restrict_iff' (hm₀ T hT)).mpr (Filter.Eventually.of_forall fun x hxT ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hfPos_bdd x hxT).trans (le_max_left _ _)) (abs_nonneg _)
    have h2 : IntegrableOn (fun x ↦ fNeg x * pNeg x) T ν := by
      have hp2 : IntegrableOn pNeg T ν := by rw [hpNeg_def]; exact integrable_condExp.integrableOn
      refine Integrable.mono' (hp2.norm.const_mul M)
        ((hfNeg.mono hm₀ le_rfl).stronglyMeasurable.mul
          (hpNeg_m.mono hm₀ le_rfl).stronglyMeasurable).aestronglyMeasurable ?_
      refine (ae_restrict_iff' (hm₀ T hT)).mpr (Filter.Eventually.of_forall fun x hxT ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hfNeg_bdd x hxT).trans (le_max_left _ _)) (abs_nonneg _)
    exact h1.sub h2
  have hD1 : D =ᵐ[ν.restrict B₁] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (hm₀ B₁ hB₁)).mpr (Filter.Eventually.of_forall fun _ hx ↦ hx.2))
      (hD_int_T.mono_set Set.inter_subset_left)).mp (h_eq_on_B B₁ hB₁ Set.inter_subset_left)
  have hD2 : (-D) =ᵐ[ν.restrict B₂] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (hm₀ B₂ hB₂)).mpr
        (Filter.Eventually.of_forall fun _ hx ↦ neg_nonneg.mpr hx.2))
      (hD_int_T.mono_set Set.inter_subset_left).neg).mp
      (by rw [integral_neg, h_eq_on_B B₂ hB₂ Set.inter_subset_left, neg_zero])
  filter_upwards [(ae_restrict_iff' (hm₀ B₁ hB₁)).mp hD1,
    (ae_restrict_iff' (hm₀ B₂ hB₂)).mp hD2] with x hx1 hx2 hxT
  by_cases hxpos : 0 ≤ D x
  · exact sub_eq_zero.mp (hx1 ⟨hxT, hxpos⟩)
  · exact sub_eq_zero.mp (neg_eq_zero.mp (hx2 ⟨hxT, (not_le.mp hxpos).le⟩))

private lemma norm_rpow_eq_three_add_of_supp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {S₁ S₂ E : Set Ω}
    (h12 : Disjoint S₁ S₂) (h1E : Disjoint S₁ E) (h2E : Disjoint S₂ E)
    {a b c : Lp ℝ p μ}
    (ha : ∀ᵐ x ∂μ, x ∉ S₁ → (a : Ω → ℝ) x = 0)
    (hb : ∀ᵐ x ∂μ, x ∉ S₂ → (b : Ω → ℝ) x = 0)
    (hc : ∀ᵐ x ∂μ, x ∉ E → (c : Ω → ℝ) x = 0) :
    ‖a + b + c‖ ^ p.toReal = ‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal + ‖c‖ ^ p.toReal := by
  have hab : ∀ᵐ x ∂μ, (a : Ω → ℝ) x = 0 ∨ (b : Ω → ℝ) x = 0 := by
    filter_upwards [ha, hb] with x hxa hxb
    by_cases hx1 : x ∈ S₁
    · exact Or.inr (hxb (Set.disjoint_left.mp h12 hx1))
    · exact Or.inl (hxa hx1)
  have habc : ∀ᵐ x ∂μ, ((a + b : Lp ℝ p μ) : Ω → ℝ) x = 0 ∨ (c : Ω → ℝ) x = 0 := by
    filter_upwards [Lp.coeFn_add a b, ha, hb, hc] with x hadd hxa hxb hxc
    by_cases hxE : x ∈ E
    · left
      rw [hadd, Pi.add_apply, hxa (Set.disjoint_right.mp h1E hxE),
        hxb (Set.disjoint_right.mp h2E hxE), add_zero]
    · exact Or.inr (hxc hxE)
  rw [norm_add_rpow_eq_add_of_ae_disjoint hp0 hp_top habc,
    norm_add_rpow_eq_add_of_ae_disjoint hp0 hp_top hab]

private lemma byrne_sullivan_finite_full_support
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (P : Lp ℝ p ν →L[ℝ] Lp ℝ p ν)
    (hP : NormedSpace.IsContractiveProjection P)
    (hPc : NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P))
    (hP1 : P (Lp.const p ν (1 : ℝ)) = Lp.const p ν (1 : ℝ))
    (v₀ : Lp ℝ p ν) (hv₀_ker : P v₀ = 0) (hv₀_nz : ∀ᵐ x ∂ν, (v₀ : Ω → ℝ) x ≠ 0)
    (f : Lp ℝ p ν) :
    ‖(2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) f‖ = ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr_gt_one : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hr_ne_two : p.toReal ≠ 2 := fun heq ↦ hp2 (by
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
      _ = ENNReal.ofReal 2 := by rw [heq]
      _ = 2 := by norm_num)
  let w : Ω → ℝ := (v₀ : Ω → ℝ)
  have hwm : Measurable w := (Lp.stronglyMeasurable v₀).measurable
  let ρ : Measure Ω := ν.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_enorm_rpow hp0 hp_top (Lp.memLp v₀)
  let Ψ : Lp ℝ p ρ ≃ₗᵢ[ℝ] Lp ℝ p ν := withDensityMulLIE ν p hp_top hwm hv₀_nz
  let Q_tilde : Lp ℝ p ρ →L[ℝ] Lp ℝ p ρ :=
    Ψ.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P).comp Ψ.toLinearIsometry.toContinuousLinearMap)
  have hQ_tilde : NormedSpace.IsContractiveProjection Q_tilde := isContractiveProjection_conj Ψ hPc
  have hQ_tilde1 : Q_tilde (Lp.const p ρ (1 : ℝ)) = Lp.const p ρ (1 : ℝ) := by
    have hΨ1 : Ψ (Lp.const p ρ (1 : ℝ)) = v₀ :=
      (withDensityMulLIE_const_one ν p hp_top hwm hv₀_nz (Lp.memLp v₀)).trans
        (Lp.ext (Lp.memLp v₀).coeFn_toLp)
    dsimp only [Q_tilde]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      hΨ1, sub_apply, ContinuousLinearMap.id_apply, hv₀_ker, sub_zero, ← hΨ1,
      Ψ.symm_apply_apply]
  have hAndoP := @ando_contractive_projection_eq_condExp Ω mΩ ν _ p _ hp1 hp_top hp2 P hP hP1
  have hAndoQ := @ando_contractive_projection_eq_condExp Ω mΩ ρ _ p _ hp1 hp_top hp2 Q_tilde
    hQ_tilde hQ_tilde1
  obtain ⟨m₀, hm₀, hm₀_iff, _, hP_ae, hP_range⟩ := hAndoP
  obtain ⟨m₁, hm₁, hm₁_iff, _, hQ_ae, hQ_range⟩ := hAndoQ
  let _ : MeasurableSpace Ω := mΩ
  have hm₁_eq : m₁ = m₀ :=
    ando_subsigma_eq (mΩ := mΩ) m₀ m₁ P hP hP1 v₀ hv₀_ker hv₀_nz ρ rfl Ψ
      (fun g ↦ by
        filter_upwards [coeFn_withDensityMulLIE ν p hp_top hwm hv₀_nz g] with x hx
        simpa [smul_eq_mul] using hx)
      (fun g ↦ by
        filter_upwards [coeFn_withDensityMulLIE_symm ν p hp_top hwm hv₀_nz g] with x hx
        simpa [smul_eq_mul] using hx)
      Q_tilde (fun _ ↦ rfl) hm₀ hm₁ hm₀_iff hP_ae hP_range hm₁_iff hQ_ae
  rw [hm₁_eq] at hm₁ hm₁_iff hQ_ae hQ_range
  have hνρ : ν ≪ ρ := ac_withDensity_enorm_rpow_self hwm hv₀_nz
  let s₀ : Ω → ℝ := fun x ↦ if 0 < w x then 1 else -1
  have hs₀_meas : Measurable[mΩ] s₀ :=
    Measurable.ite (hwm measurableSet_Ioi) measurable_const measurable_const
  have hs₀_mem : MemLp s₀ p ν :=
    MemLp.of_bound hs₀_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [s₀]; split_ifs <;> norm_num)
  let σ₀ : Lp ℝ p ν := hs₀_mem.toLp s₀
  have hu_aesm : AEStronglyMeasurable[m₀] ((P σ₀ : Lp ℝ p ν) : Ω → ℝ) ν :=
    (@mem_lpMeas_iff_aestronglyMeasurable Ω ℝ ℝ _ _ _ _ m₀ mΩ ν (P σ₀)).mp
      (by
        change P σ₀ ∈ (lpMeas ℝ ℝ m₀ p ν : Set (Lp ℝ p ν))
        rw [← hP_range]
        exact ⟨σ₀, rfl⟩)
  let u : Ω → ℝ := hu_aesm.mk ((P σ₀ : Lp ℝ p ν) : Ω → ℝ)
  have hu_meas : Measurable[m₀] u := hu_aesm.stronglyMeasurable_mk.measurable
  let h₀_Lp : Lp ℝ p ρ := Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) σ₀)
  have hh_aesm : AEStronglyMeasurable[m₀] (h₀_Lp : Ω → ℝ) ν :=
    aesm_inv_mul_id_sub m₀ P hP Ψ Q_tilde (fun _ ↦ rfl) hQ_range hνρ σ₀
  let h : Ω → ℝ := hh_aesm.mk (h₀_Lp : Ω → ℝ)
  have hh_meas : Measurable[m₀] h := hh_aesm.stronglyMeasurable_mk.measurable
  have hs₀_decomp : s₀ =ᵐ[ν] fun x ↦ u x + h x * w x := by
    have hsum_Lp : P σ₀ + (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) σ₀ = σ₀ := by
      rw [sub_apply, ContinuousLinearMap.id_apply]; abel
    have hΨh : Ψ h₀_Lp = (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) σ₀ := Ψ.apply_symm_apply _
    filter_upwards [hs₀_mem.coeFn_toLp, hsum_Lp ▸ Lp.coeFn_add (P σ₀)
        ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) σ₀),
      hu_aesm.ae_eq_mk, hΨh ▸ coeFn_withDensityMulLIE ν p hp_top hwm hv₀_nz h₀_Lp,
      hh_aesm.ae_eq_mk] with x hσ hadd hu_eq hΨ_eq hh_eq
    rw [← hσ, hadd, Pi.add_apply, hu_eq, hΨ_eq, smul_eq_mul, hh_eq, mul_comm]
  have hw_int : Integrable w ν := (Lp.memLp v₀).integrable Fact.out
  have hw_cond_zero : ∀ A : Set Ω, MeasurableSet[m₀] A → ∫ x in A, w x ∂ν = 0 := by
    intro A hA₀
    have : SigmaFinite (ν.trim hm₀) := (isFiniteMeasure_trim hm₀).toSigmaFinite
    rw [← setIntegral_condExp hm₀ hw_int hA₀]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(hP_ae v₀).symm, hv₀_ker ▸ (Lp.coeFn_zero ℝ p ν)] with x hx1 hx2 _
    exact hx1.trans hx2
  have hh_nz : ∀ᵐ x ∂ν, h x ≠ 0 := by
    let Zpos : Set Ω := {x | h x = 0 ∧ 0 < u x}
    let Zneg : Set Ω := {x | h x = 0 ∧ u x < 0}
    let Zzero : Set Ω := {x | h x = 0 ∧ u x = 0}
    have hZpos : MeasurableSet[m₀] Zpos :=
      (hh_meas (measurableSet_singleton 0)).inter (hu_meas measurableSet_Ioi)
    have hZneg : MeasurableSet[m₀] Zneg :=
      (hh_meas (measurableSet_singleton 0)).inter (hu_meas measurableSet_Iio)
    have h_notZpos : ∀ᵐ x ∂ν, x ∉ Zpos := by
      refine ae_notMem_of_nonneg_setIntegral_eq_zero (hm₀ Zpos hZpos) ?_ hw_int hv₀_nz
        (hw_cond_zero Zpos hZpos)
      refine (ae_restrict_iff' (hm₀ Zpos hZpos)).mpr ?_
      filter_upwards [hs₀_decomp] with x hdec ⟨hx0, hxpos⟩
      rw [hx0, zero_mul, add_zero] at hdec
      dsimp only [s₀] at hdec
      split_ifs at hdec with hwx
      · exact hwx.le
      · linarith
    have h_notZneg : ∀ᵐ x ∂ν, x ∉ Zneg := by
      refine ae_notMem_of_nonneg_setIntegral_eq_zero (hm₀ Zneg hZneg) ?_ hw_int.neg
        (by filter_upwards [hv₀_nz] with x hx; exact neg_ne_zero.mpr hx)
        (by
          change ∫ x in Zneg, -w x ∂ν = 0
          rw [integral_neg, hw_cond_zero Zneg hZneg, neg_zero])
      refine (ae_restrict_iff' (hm₀ Zneg hZneg)).mpr ?_
      filter_upwards [hs₀_decomp] with x hdec ⟨hx0, hxneg⟩
      rw [hx0, zero_mul, add_zero] at hdec
      dsimp only [s₀] at hdec
      split_ifs at hdec with hwx
      · linarith
      · exact neg_nonneg.mpr (not_lt.mp hwx)
    have h_notZzero : ∀ᵐ x ∂ν, x ∉ Zzero := by
      filter_upwards [hs₀_decomp] with x hdec ⟨hx0, hxu⟩
      rw [hx0, hxu, zero_mul, add_zero] at hdec
      dsimp only [s₀] at hdec
      split_ifs at hdec <;> norm_num at hdec
    filter_upwards [h_notZpos, h_notZneg, h_notZzero] with x h1 h2 h3 hx0
    rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
    · exact h2 ⟨hx0, hlt⟩
    · exact h3 ⟨hx0, heq⟩
    · exact h1 ⟨hx0, hgt⟩
  let α_fn : Ω → ℝ := fun x ↦ (1 - u x) / h x
  let β_fn : Ω → ℝ := fun x ↦ (1 + u x) / h x
  have hα_meas : Measurable[m₀] α_fn := (measurable_const.sub hu_meas).div hh_meas
  have hβ_meas : Measurable[m₀] β_fn := (measurable_const.add hu_meas).div hh_meas
  let Epos : Set Ω := {x | 0 < w x}
  let Eneg : Set Ω := {x | w x < 0}
  have hEpos_meas : MeasurableSet[mΩ] Epos := hwm measurableSet_Ioi
  have hEneg_meas : MeasurableSet[mΩ] Eneg := hwm measurableSet_Iio
  have hw_on_Epos : ∀ᵐ x ∂ν, x ∈ Epos → w x = α_fn x ∧ 0 < α_fn x := by
    filter_upwards [hs₀_decomp, hh_nz] with x hdec hhnz hwx
    have hwx' : 0 < w x := hwx
    have hdec' : (1 : ℝ) = u x + h x * w x := by simpa [s₀, hwx'] using hdec
    have hdiv : w x = α_fn x := by dsimp only [α_fn]; field_simp [hhnz]; linarith
    exact ⟨hdiv, hdiv ▸ hwx'⟩
  have hw_on_Eneg : ∀ᵐ x ∂ν, x ∈ Eneg → w x = -β_fn x ∧ 0 < β_fn x := by
    filter_upwards [hs₀_decomp, hh_nz] with x hdec hhnz hwx
    have hwx' : w x < 0 := hwx
    have hdec' : (-1 : ℝ) = u x + h x * w x := by simpa [s₀, not_lt.mpr hwx'.le] using hdec
    have hdiv : w x = -β_fn x := by dsimp only [β_fn]; field_simp [hhnz]; linarith
    exact ⟨hdiv, by linarith [hwx']⟩
  have hα_pos : ∀ᵐ x ∂ν, 0 < α_fn x := by
    let Npos : Set Ω := {x | α_fn x ≤ 0}
    have hNpos : MeasurableSet[m₀] Npos := hα_meas measurableSet_Iic
    have hnot : ∀ᵐ x ∂ν, x ∉ Npos := by
      refine ae_notMem_of_nonneg_setIntegral_eq_zero (hm₀ Npos hNpos) ?_ hw_int.neg
        (by filter_upwards [hv₀_nz] with x hx; exact neg_ne_zero.mpr hx)
        (by
          change ∫ x in Npos, -w x ∂ν = 0
          rw [integral_neg, hw_cond_zero Npos hNpos, neg_zero])
      refine (ae_restrict_iff' (hm₀ Npos hNpos)).mpr ?_
      filter_upwards [hw_on_Epos] with x hE hxN
      by_cases hwx : 0 < w x
      · exact False.elim ((not_le.mpr (hE hwx).2) hxN)
      · exact neg_nonneg.mpr (not_lt.mp hwx)
    exact hnot.mono fun _ hx ↦ not_le.mp hx
  have hβ_pos : ∀ᵐ x ∂ν, 0 < β_fn x := by
    let Nneg : Set Ω := {x | β_fn x ≤ 0}
    have hNneg : MeasurableSet[m₀] Nneg := hβ_meas measurableSet_Iic
    have hnot : ∀ᵐ x ∂ν, x ∉ Nneg := by
      refine ae_notMem_of_nonneg_setIntegral_eq_zero (hm₀ Nneg hNneg) ?_ hw_int hv₀_nz
        (hw_cond_zero Nneg hNneg)
      refine (ae_restrict_iff' (hm₀ Nneg hNneg)).mpr ?_
      filter_upwards [hw_on_Eneg] with x hE hxN
      by_cases hwx : w x < 0
      · exact False.elim ((not_le.mpr (hE hwx).2) hxN)
      · exact not_lt.mp hwx
    exact hnot.mono fun _ hx ↦ not_le.mp hx
  have hw_split : ∀ᵐ x ∂ν, w x = Epos.indicator α_fn x - Eneg.indicator β_fn x := by
    filter_upwards [hv₀_nz, hw_on_Epos, hw_on_Eneg] with x hnz hE1 hE2
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · rw [Set.indicator_of_notMem (not_lt.mpr hneg.le), Set.indicator_of_mem hneg, zero_sub]
      exact (hE2 hneg).1
    · rw [Set.indicator_of_mem hpos, Set.indicator_of_notMem (not_lt.mpr hpos.le), sub_zero]
      exact (hE1 hpos).1
  have hdual_zero : ∀ A : Set Ω, MeasurableSet[m₀] A →
      ∫ x in A, Real.lpDualPower p.toReal (w x) ∂ν = 0 := by
    intro A hA₀
    have hA : MeasurableSet[mΩ] A := hm₀ A hA₀
    let indA : Lp ℝ p ν :=
      indicatorConstLp (E := ℝ) (μ := ν) p hA (measure_ne_top ν A) (1 : ℝ)
    have hv₀_mem : v₀ ∈ Set.range (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) :=
      ⟨v₀, by rw [sub_apply, ContinuousLinearMap.id_apply, hv₀_ker, sub_zero]⟩
    have hindA_mem : indA ∈ Set.range
        (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P)) := by
      rcases (hm₀_iff A hA).mp hA₀ with ⟨z, hz⟩
      exact ⟨z, by simp [hz, indA]⟩
    have hint_eq := @integral_dualPowerMap_mul_eq_zero_of_isContractiveProjection Ω mΩ ν p _
      hp1 hp_top (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) hPc v₀ indA hv₀_mem hindA_mem
    rw [← integral_indicator hA]
    refine (integral_congr_ae ?_).symm.trans hint_eq
    filter_upwards [indicatorConstLp_coeFn (E := ℝ) (μ := ν) (p := p) (hs := hA)
      (hμs := measure_ne_top ν A) (c := (1 : ℝ))] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA, w]
  let pPos : Ω → ℝ := ν[Epos.indicator (fun _ ↦ (1 : ℝ)) | m₀]
  let pNeg : Ω → ℝ := ν[Eneg.indicator (fun _ ↦ (1 : ℝ)) | m₀]
  have hpPos_nonneg : 0 ≤ᵐ[ν] pPos :=
    condExp_nonneg (Filter.Eventually.of_forall fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hp_sum : pPos + pNeg =ᵐ[ν] 1 := by
    have he1 : Integrable (Epos.indicator fun _ ↦ (1 : ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hEpos_meas
    have he2 : Integrable (Eneg.indicator fun _ ↦ (1 : ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hEneg_meas
    have hsum_ind : Epos.indicator (fun _ ↦ (1 : ℝ)) + Eneg.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hv₀_nz] with x hnz
      rw [Pi.add_apply]
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · rw [Set.indicator_of_notMem (not_lt.mpr hneg.le), Set.indicator_of_mem hneg, zero_add]
      · rw [Set.indicator_of_mem hpos, Set.indicator_of_notMem (not_lt.mpr hpos.le), add_zero]
    exact (condExp_add he1 he2 m₀).symm.trans ((condExp_congr_ae hsum_ind).trans
      (by rw [condExp_const hm₀ (1 : ℝ)]; exact Filter.EventuallyEq.rfl))
  let T : ℕ → Set Ω := fun N ↦
    {x | α_fn x ≤ (N : ℝ) ∧ β_fn x ≤ (N : ℝ) ∧ 0 < α_fn x ∧ 0 < β_fn x}
  have hT_meas : ∀ N, MeasurableSet[m₀] (T N) := fun N ↦
    (hα_meas measurableSet_Iic).inter ((hβ_meas measurableSet_Iic).inter
      ((hα_meas measurableSet_Ioi).inter (hβ_meas measurableSet_Ioi)))
  have hrel1 : ∀ N : ℕ, ∀ᵐ x ∂ν, x ∈ T N → α_fn x * pPos x = β_fn x * pNeg x := fun N ↦
    ae_mul_condExp_eq_of_split m₀ hm₀ hEpos_meas hEneg_meas (hT_meas N) pPos pNeg rfl rfl α_fn β_fn
      hα_meas hβ_meas (N : ℝ) (fun _ hx ↦ by rw [abs_of_pos hx.2.2.1]; exact hx.1)
      (fun _ hx ↦ by rw [abs_of_pos hx.2.2.2]; exact hx.2.1) w
      (by filter_upwards [hw_split] with x hx _; exact hx) hw_cond_zero
  have hrel2 : ∀ N : ℕ, ∀ᵐ x ∂ν,
      x ∈ T N → α_fn x ^ (p.toReal - 1) * pPos x = β_fn x ^ (p.toReal - 1) * pNeg x := by
    intro N
    have hr1_nonneg : 0 ≤ p.toReal - 1 := sub_nonneg.mpr hr_gt_one.le
    refine ae_mul_condExp_eq_of_split m₀ hm₀ hEpos_meas hEneg_meas (hT_meas N) pPos pNeg rfl rfl
      (fun x ↦ α_fn x ^ (p.toReal - 1)) (fun x ↦ β_fn x ^ (p.toReal - 1))
      (hα_meas.pow_const _) (hβ_meas.pow_const _) ((N : ℝ) ^ (p.toReal - 1))
      (fun x hx ↦ by
        rw [abs_of_pos (Real.rpow_pos_of_pos hx.2.2.1 _)]
        exact Real.rpow_le_rpow hx.2.2.1.le hx.1 hr1_nonneg)
      (fun x hx ↦ by
        rw [abs_of_pos (Real.rpow_pos_of_pos hx.2.2.2 _)]
        exact Real.rpow_le_rpow hx.2.2.2.le hx.2.1 hr1_nonneg)
      (fun x ↦ Real.lpDualPower p.toReal (w x)) ?_ hdual_zero
    filter_upwards [hw_split, hα_pos, hβ_pos] with x hw_eq hαp hβp _
    rw [hw_eq]
    by_cases hx1 : x ∈ Epos
    · rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem (not_lt.mpr (show 0 < w x from hx1).le),
        sub_zero, Real.lpDualPower_of_pos _ hαp, Set.indicator_of_mem hx1,
        Set.indicator_of_notMem (not_lt.mpr (show 0 < w x from hx1).le), sub_zero]
    · by_cases hx2 : x ∈ Eneg
      · rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_sub,
          Real.lpDualPower_neg, Real.lpDualPower_of_pos _ hβp,
          Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_sub]
      · simp [hx1, hx2]
  have hsymm_ae : ∀ᵐ x ∂ν, α_fn x = β_fn x ∧ pPos x = 1 / 2 ∧ pNeg x = 1 / 2 := by
    filter_upwards [hα_pos, hβ_pos, hpPos_nonneg, hp_sum, ae_all_iff.mpr hrel1,
      ae_all_iff.mpr hrel2] with x hαp hβp hp1n hsum h1all h2all
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (α_fn x) (β_fn x))
    have hxT : x ∈ T N₁ :=
      ⟨(le_max_left _ _).trans hN₁, (le_max_right _ _).trans hN₁, hαp, hβp⟩
    exact pointwise_two_atom_eq hr_ne_two hαp hβp hp1n hsum (h1all N₁ hxT) (h2all N₁ hxT)
  have hα_eq_β : α_fn =ᵐ[ν] β_fn := hsymm_ae.mono fun _ h ↦ h.1
  have hpPos_half : pPos =ᵐ[ν] fun _ ↦ (1 / 2 : ℝ) := hsymm_ae.mono fun _ h ↦ h.2.1
  have hpNeg_half : pNeg =ᵐ[ν] fun _ ↦ (1 / 2 : ℝ) := hsymm_ae.mono fun _ h ↦ h.2.2
  have h_trim_eq : (ν.restrict Epos).trim hm₀ = (ν.restrict Eneg).trim hm₀ := by
    have : SigmaFinite (ν.trim hm₀) := (isFiniteMeasure_trim hm₀).toSigmaFinite
    refine @Measure.ext Ω m₀ _ _ fun A hA₀ ↦ ?_
    have hA : MeasurableSet[mΩ] A := hm₀ A hA₀
    rw [trim_measurableSet_eq hm₀ hA₀, trim_measurableSet_eq hm₀ hA₀]
    have hreal_eq : ((ν.restrict Epos) A).toReal = ((ν.restrict Eneg) A).toReal := by
      have h1 : ((ν.restrict Epos) A).toReal = ∫ x in A, Epos.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
        rw [setIntegral_indicator hEpos_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Measure.restrict_apply hA, Set.inter_comm]
      have h2 : ((ν.restrict Eneg) A).toReal = ∫ x in A, Eneg.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
        rw [setIntegral_indicator hEneg_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Measure.restrict_apply hA, Set.inter_comm]
      rw [h1, h2, ← setIntegral_condExp hm₀ ((integrable_const (1 : ℝ)).indicator hEpos_meas) hA₀,
        ← setIntegral_condExp hm₀ ((integrable_const (1 : ℝ)).indicator hEneg_meas) hA₀]
      refine setIntegral_congr_ae hA ?_
      filter_upwards [hpPos_half, hpNeg_half] with x hx1 hx2 _
      exact hx1.trans hx2.symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq
  let u_f_Lp := P f
  have hu_f_aesm : AEStronglyMeasurable[m₀] (u_f_Lp : Ω → ℝ) ν :=
    (@mem_lpMeas_iff_aestronglyMeasurable Ω ℝ ℝ _ _ _ _ m₀ mΩ ν u_f_Lp).mp
      (by
        change u_f_Lp ∈ (lpMeas ℝ ℝ m₀ p ν : Set (Lp ℝ p ν))
        rw [← hP_range]
        exact ⟨f, rfl⟩)
  let U : Ω → ℝ := hu_f_aesm.mk (u_f_Lp : Ω → ℝ)
  have hU_meas : Measurable[m₀] U := hu_f_aesm.stronglyMeasurable_mk.measurable
  let h_f_Lp : Lp ℝ p ρ := Ψ.symm ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f)
  have hh_f_aesm : AEStronglyMeasurable[m₀] (h_f_Lp : Ω → ℝ) ν :=
    aesm_inv_mul_id_sub m₀ P hP Ψ Q_tilde (fun _ ↦ rfl) hQ_range hνρ f
  let H : Ω → ℝ := hh_f_aesm.mk (h_f_Lp : Ω → ℝ)
  have hH_meas : Measurable[m₀] H := hh_f_aesm.stronglyMeasurable_mk.measurable
  let V : Ω → ℝ := fun x ↦ H x * α_fn x
  have hV_meas : Measurable[m₀] V := hH_meas.mul hα_meas
  have hw_eq_αs : w =ᵐ[ν] fun x ↦ α_fn x * s₀ x := by
    filter_upwards [hw_split, hα_eq_β, hv₀_nz] with x hsp hαβ hnz
    rw [hsp]
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · have hwx : ¬ 0 < w x := not_lt.mpr (show w x ≤ 0 from hneg.le)
      have hs : s₀ x = -1 := by simp [s₀, hwx]
      rw [Set.indicator_of_notMem hwx, Set.indicator_of_mem (show w x < 0 from hneg), zero_sub,
        hs, mul_neg_one, hαβ]
    · have hwx : 0 < w x := hpos
      have hs : s₀ x = 1 := by simp [s₀, hwx]
      rw [Set.indicator_of_mem hwx, Set.indicator_of_notMem (not_lt.mpr hwx.le), sub_zero, hs,
        mul_one]
  have hf_ae_decomp : (f : Ω → ℝ) =ᵐ[ν] fun x ↦ U x + V x * s₀ x := by
    have hsum : u_f_Lp + (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f = f := by
      dsimp only [u_f_Lp]; rw [sub_apply, ContinuousLinearMap.id_apply]; abel
    have hΨh : Ψ h_f_Lp = (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f := Ψ.apply_symm_apply _
    filter_upwards [hsum ▸ Lp.coeFn_add u_f_Lp ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f),
      hu_f_aesm.ae_eq_mk, hΨh ▸ coeFn_withDensityMulLIE ν p hp_top hwm hv₀_nz h_f_Lp,
      hh_f_aesm.ae_eq_mk, hw_eq_αs] with x hadd hU hΨ hH hw_as
    rw [hadd, Pi.add_apply, hU, hΨ, smul_eq_mul, hH, hw_as]
    dsimp only [V]; ring
  have hrefl_ae_decomp :
      ((2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) f : Ω → ℝ) =ᵐ[ν]
        fun x ↦ U x - V x * s₀ x := by
    have hrefl_eq : (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) f =
        u_f_Lp - (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f := by
      dsimp only [u_f_Lp]; rw [sub_apply, smul_apply, two_nsmul, sub_apply,
        ContinuousLinearMap.id_apply]; abel
    have hΨh : Ψ h_f_Lp = (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f := Ψ.apply_symm_apply _
    filter_upwards [hrefl_eq ▸ Lp.coeFn_sub u_f_Lp ((ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P) f),
      hu_f_aesm.ae_eq_mk, hΨh ▸ coeFn_withDensityMulLIE ν p hp_top hwm hv₀_nz h_f_Lp,
      hh_f_aesm.ae_eq_mk, hw_eq_αs] with x hsub hU hΨ hH hw_as
    rw [hsub, Pi.sub_apply, hU, hΨ, smul_eq_mul, hH, hw_as]
    dsimp only [V]; ring
  let φPos : Ω → ℝ≥0∞ := fun x ↦ ‖U x + V x‖ₑ ^ p.toReal
  let φNeg : Ω → ℝ≥0∞ := fun x ↦ ‖U x - V x‖ₑ ^ p.toReal
  have hφPos_m₀ : Measurable[m₀] φPos := by
    let _ : MeasurableSpace Ω := m₀
    exact (hU_meas.add hV_meas).eNorm.pow_const p.toReal
  have hφNeg_m₀ : Measurable[m₀] φNeg := by
    let _ : MeasurableSpace Ω := m₀
    exact (hU_meas.sub hV_meas).eNorm.pow_const p.toReal
  have hsplit_lint : ∀ g : Ω → ℝ≥0∞,
      ∫⁻ x, g x ∂ν = ∫⁻ x in Epos, g x ∂ν + ∫⁻ x in Eneg, g x ∂ν := by
    intro g
    have hdisj : Disjoint Epos Eneg :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (show 0 < w x from h1) (show w x < 0 from h2)
    have hunion_ae : (Epos ∪ Eneg : Set Ω) =ᵐ[ν] (Set.univ : Set Ω) := by
      refine ae_eq_univ.mpr (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hv₀_nz))
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Epos, Eneg, Set.mem_ofPred_eq,
        not_lt] at hx
      exact not_not.mpr (le_antisymm hx.1 hx.2)
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion_ae, lintegral_union hEneg_meas hdisj]
  have h_trim_pos : ∫⁻ x in Epos, φPos x ∂ν = ∫⁻ x in Eneg, φPos x ∂ν := by
    rw [← lintegral_trim hm₀ hφPos_m₀, h_trim_eq, lintegral_trim hm₀ hφPos_m₀]
  have h_trim_neg : ∫⁻ x in Eneg, φNeg x ∂ν = ∫⁻ x in Epos, φNeg x ∂ν := by
    rw [← lintegral_trim hm₀ hφNeg_m₀, ← h_trim_eq, lintegral_trim hm₀ hφNeg_m₀]
  have hf_lint : ∫⁻ x, ‖(f : Ω → ℝ) x‖ₑ ^ p.toReal ∂ν =
      ∫⁻ x in Epos, φPos x ∂ν + ∫⁻ x in Eneg, φNeg x ∂ν := by
    rw [lintegral_congr_ae (hf_ae_decomp.mono fun _ hx ↦ by rw [hx]), hsplit_lint]
    congr 1
    · refine setLIntegral_congr_fun hEpos_meas fun x hx ↦ ?_
      have hwx : 0 < w x := hx
      have hs : s₀ x = 1 := by simp [s₀, hwx]
      dsimp only [φPos]; rw [hs, mul_one]
    · refine setLIntegral_congr_fun hEneg_meas fun x hx ↦ ?_
      have hwx : ¬ 0 < w x := not_lt.mpr (show w x < 0 from hx).le
      have hs : s₀ x = -1 := by simp [s₀, hwx]
      dsimp only [φNeg]; rw [hs, mul_neg_one, ← sub_eq_add_neg]
  have hrefl_lint : ∫⁻ x, ‖((2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) f : Ω → ℝ) x‖ₑ ^
        p.toReal ∂ν = ∫⁻ x in Epos, φNeg x ∂ν + ∫⁻ x in Eneg, φPos x ∂ν := by
    rw [lintegral_congr_ae (hrefl_ae_decomp.mono fun _ hx ↦ by rw [hx]), hsplit_lint]
    congr 1
    · refine setLIntegral_congr_fun hEpos_meas fun x hx ↦ ?_
      have hwx : 0 < w x := hx
      have hs : s₀ x = 1 := by simp [s₀, hwx]
      dsimp only [φNeg]; rw [hs, mul_one]
    · refine setLIntegral_congr_fun hEneg_meas fun x hx ↦ ?_
      have hwx : ¬ 0 < w x := not_lt.mpr (show w x < 0 from hx).le
      have hs : s₀ x = -1 := by simp [s₀, hwx]
      dsimp only [φPos]; rw [hs, mul_neg_one, sub_neg_eq_add]
  have hl_eq : ∫⁻ x, ‖((2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) f : Ω → ℝ) x‖ₑ ^
        p.toReal ∂ν = ∫⁻ x, ‖(f : Ω → ℝ) x‖ₑ ^ p.toReal ∂ν := by
    rw [hrefl_lint, hf_lint, h_trim_pos, h_trim_neg, add_comm]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f), hl_eq]

/-- **Byrne--Sullivan isometric reflection theorem** (C. Byrne, Jr. and F. E. Sullivan,
*"Contractive projections with contractive complement in $L_p$ spaces"*, *Journal of Multivariate
Analysis* **2**(1), 1972, 1--13, Theorem 2.1): on `MeasureTheory.Lp ℝ p μ` over a σ-finite measure
space for `1 < p < ∞`, if a bounded linear operator `P` and its complement `id - P` are both
contractive projections, then the involutive operator `2 • P - id` preserves norms pointwise.
Proved unconditionally under standard Lean axioms. -/
theorem byrne_sullivan_norm_two_smul_sub_id
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hP : NormedSpace.IsContractiveProjection P)
    (hPc : NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P))
    (f : Lp ℝ p μ) :
    ‖(2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f‖ = ‖f‖ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact hP.norm_two_smul_sub_id_apply f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let Q_comp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P
  obtain ⟨A_M, u₀, hAM_meas, hu₀_mem, hu₀_iff, hAM_max⟩ :=
    exists_maximal_support_of_isClosed hp_top (LinearMap.range P.toLinearMap)
      hP.isClosed_linearMap_range
  obtain ⟨A_N, v₀, hAN_meas, hv₀_mem, hv₀_iff, hAN_max⟩ :=
    exists_maximal_support_of_isClosed hp_top (LinearMap.range Q_comp.toLinearMap)
      hPc.isClosed_linearMap_range
  let E : Set Ω := A_M ∩ A_N
  let S₁ : Set Ω := A_Mᶜ
  let S₂ : Set Ω := A_M ∩ A_Nᶜ
  have hE_meas : MeasurableSet E := hAM_meas.inter hAN_meas
  have hS₁_meas : MeasurableSet S₁ := hAM_meas.compl
  have hS₂_meas : MeasurableSet S₂ := hAM_meas.inter hAN_meas.compl
  let f₁ : Lp ℝ p μ := extendZeroLI μ p hS₁_meas (restrictCLM μ p S₁ f)
  let f₂ : Lp ℝ p μ := extendZeroLI μ p hS₂_meas (restrictCLM μ p S₂ f)
  let f_E : Lp ℝ p μ := extendZeroLI μ p hE_meas (restrictCLM μ p E f)
  have hf₁_supp : ∀ᵐ x ∂μ, x ∉ S₁ → (f₁ : Ω → ℝ) x = 0 := by
    filter_upwards [coeFn_extendZeroLI μ p hS₁_meas (restrictCLM μ p S₁ f)] with x hx hxS
    rw [hx, Set.indicator_of_notMem hxS]
  have hf₂_supp : ∀ᵐ x ∂μ, x ∉ S₂ → (f₂ : Ω → ℝ) x = 0 := by
    filter_upwards [coeFn_extendZeroLI μ p hS₂_meas (restrictCLM μ p S₂ f)] with x hx hxS
    rw [hx, Set.indicator_of_notMem hxS]
  have hf_E_supp : ∀ᵐ x ∂μ, x ∉ E → (f_E : Ω → ℝ) x = 0 := by
    filter_upwards [coeFn_extendZeroLI μ p hE_meas (restrictCLM μ p E f)] with x hx hxE
    rw [hx, Set.indicator_of_notMem hxE]
  have hf_sum : f₁ + f₂ + f_E = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (f₁ + f₂) f_E, Lp.coeFn_add f₁ f₂,
      coeFn_extendZeroLI μ p hS₁_meas (restrictCLM μ p S₁ f),
      coeFn_extendZeroLI μ p hS₂_meas (restrictCLM μ p S₂ f),
      coeFn_extendZeroLI μ p hE_meas (restrictCLM μ p E f),
      (ae_restrict_iff' hS₁_meas).mp (coeFn_restrictCLM μ p S₁ f),
      (ae_restrict_iff' hS₂_meas).mp (coeFn_restrictCLM μ p S₂ f),
      (ae_restrict_iff' hE_meas).mp (coeFn_restrictCLM μ p E f)]
      with x hadd12 hadd1 h1 h2 hE hr1 hr2 hrE
    rw [hadd12, Pi.add_apply, hadd1, Pi.add_apply, h1, h2, hE]
    by_cases hM : x ∈ A_M
    · by_cases hN : x ∈ A_N
      · have hxE : x ∈ E := ⟨hM, hN⟩
        rw [Set.indicator_of_notMem (show x ∉ S₁ from fun hc ↦ hc hM),
          Set.indicator_of_notMem (show x ∉ S₂ from fun hc ↦ hc.2 hN),
          Set.indicator_of_mem hxE, zero_add, zero_add, hrE hxE]
      · have hx2 : x ∈ S₂ := ⟨hM, hN⟩
        rw [Set.indicator_of_notMem (show x ∉ S₁ from fun hc ↦ hc hM), Set.indicator_of_mem hx2,
          Set.indicator_of_notMem (show x ∉ E from fun hc ↦ hN hc.2), zero_add, add_zero,
          hr2 hx2]
    · have hx1 : x ∈ S₁ := hM
      rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem (show x ∉ S₂ from fun hc ↦ hM hc.1),
        Set.indicator_of_notMem (show x ∉ E from fun hc ↦ hM hc.1), add_zero, add_zero, hr1 hx1]
  have hP_f₁ : P f₁ = 0 :=
    eq_zero_of_isContractiveProjection_disjoint_support hp1 hp_top hP (A := S₁)
      (fun u hu ↦ hAM_max u hu) hf₁_supp
  have hQ_f₂ : Q_comp f₂ = 0 :=
    eq_zero_of_isContractiveProjection_disjoint_support hp1 hp_top hPc (A := S₂)
      (fun v hv ↦ by filter_upwards [hAN_max v hv] with x hx hxS₂; exact hx hxS₂.2) hf₂_supp
  have hP_f₂ : P f₂ = f₂ := (sub_eq_zero.mp (by simpa [Q_comp] using hQ_f₂)).symm
  have hP_ext_vanish : ∀ g : Lp ℝ p μ, (∀ᵐ x ∂μ, x ∉ E → (g : Ω → ℝ) x = 0) →
      ∀ᵐ x ∂μ, x ∉ E → (P g : Ω → ℝ) x = 0 := by
    intro g hg_supp
    filter_upwards [hAM_max (P g) ⟨g, rfl⟩, hAN_max (Q_comp g) ⟨g, rfl⟩, hg_supp,
      Lp.coeFn_sub g (P g)] with x hM hN hgx hsub hxE
    by_cases hxM : x ∈ A_M
    · have hQx : (Q_comp g : Ω → ℝ) x = 0 := hN (fun hc ↦ hxE ⟨hxM, hc⟩)
      change (g - P g : Lp ℝ p μ) x = 0 at hQx
      rw [hsub, Pi.sub_apply, hgx hxE, zero_sub, neg_eq_zero] at hQx
      exact hQx
    · exact hM hxM
  have hrefl_E_supp : ∀ᵐ x ∂μ, x ∉ E →
      ((2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f_E : Ω → ℝ) x = 0 := by
    filter_upwards [hP_ext_vanish f_E hf_E_supp, hf_E_supp,
      Lp.coeFn_sub (2 • P f_E) f_E, Lp.coeFn_add (P f_E) (P f_E)] with x hP0 hf0 hsub hadd hxE
    change ((2 • P f_E - f_E : Lp ℝ p μ) : Ω → ℝ) x = 0
    rw [hsub, Pi.sub_apply, two_nsmul, hadd, Pi.add_apply, hP0 hxE, hf0 hxE, add_zero, sub_zero]
  let P_E : Lp ℝ p (μ.restrict E) →L[ℝ] Lp ℝ p (μ.restrict E) :=
    (restrictCLM μ p E).comp (P.comp (extendZeroLI μ p hE_meas).toContinuousLinearMap)
  have hext_PE : ∀ g : Lp ℝ p (μ.restrict E),
      extendZeroLI μ p hE_meas (P_E g) = P (extendZeroLI μ p hE_meas g) := by
    intro g
    have hg_supp : ∀ᵐ x ∂μ, x ∉ E → (extendZeroLI μ p hE_meas g : Ω → ℝ) x = 0 := by
      filter_upwards [coeFn_extendZeroLI μ p hE_meas g] with x hx hxE
      rw [hx, Set.indicator_of_notMem hxE]
    exact extendZeroLI_restrictCLM_of_ae_zero μ p hE_meas (hP_ext_vanish _ hg_supp)
  have hP_E : NormedSpace.IsContractiveProjection P_E := by
    rw [NormedSpace.isContractiveProjection_iff_forall_norm_le]
    refine ⟨fun g ↦ (extendZeroLI μ p hE_meas).injective (by
        rw [hext_PE, hext_PE, hP.apply_idem]),
      fun g ↦ by
        calc ‖P_E g‖ = ‖extendZeroLI μ p hE_meas (P_E g)‖ :=
              ((extendZeroLI μ p hE_meas).norm_map _).symm
          _ = ‖P (extendZeroLI μ p hE_meas g)‖ := by rw [hext_PE]
          _ ≤ ‖extendZeroLI μ p hE_meas g‖ := hP.norm_apply_le _
          _ = ‖g‖ := (extendZeroLI μ p hE_meas).norm_map g⟩
  have hP_Ec : NormedSpace.IsContractiveProjection
      (ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E)) - P_E) := by
    rw [NormedSpace.isContractiveProjection_iff_forall_norm_le]
    have hext_sub : ∀ g : Lp ℝ p (μ.restrict E),
        extendZeroLI μ p hE_meas
          ((ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E)) - P_E) g) =
          Q_comp (extendZeroLI μ p hE_meas g) := fun g ↦ by
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hext_PE]; rfl
    refine ⟨fun g ↦ (extendZeroLI μ p hE_meas).injective (by
        rw [hext_sub, hext_sub, hPc.apply_idem]),
      fun g ↦ by
        calc ‖(ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E)) - P_E) g‖
            = ‖extendZeroLI μ p hE_meas
                ((ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E)) - P_E) g)‖ :=
              ((extendZeroLI μ p hE_meas).norm_map _).symm
          _ = ‖Q_comp (extendZeroLI μ p hE_meas g)‖ := by rw [hext_sub]
          _ ≤ ‖extendZeroLI μ p hE_meas g‖ := hPc.norm_apply_le _
          _ = ‖g‖ := (extendZeroLI μ p hE_meas).norm_map g⟩
  let u_E : Lp ℝ p (μ.restrict E) := restrictCLM μ p E u₀
  let v_E : Lp ℝ p (μ.restrict E) := restrictCLM μ p E v₀
  have hP_E_uE : P_E u_E = u_E := by
    have hdiff_supp : ∀ᵐ x ∂μ, x ∉ A_Nᶜ →
        ((u₀ - extendZeroLI μ p hE_meas u_E : Lp ℝ p μ) : Ω → ℝ) x = 0 := by
      filter_upwards [Lp.coeFn_sub u₀ (extendZeroLI μ p hE_meas u_E),
        coeFn_extendZeroLI μ p hE_meas u_E,
        (ae_restrict_iff' hE_meas).mp (coeFn_restrictCLM μ p E u₀)] with x hsub hext hres hxN
      rw [hsub, Pi.sub_apply, hext]
      by_cases hxAM : x ∈ A_M
      · have hxE : x ∈ E := ⟨hxAM, not_not.mp hxN⟩
        rw [Set.indicator_of_mem hxE, hres hxE, sub_self]
      · have hu0x : (u₀ : Ω → ℝ) x = 0 := by
          by_contra hne; exact hxAM ((hu₀_iff x).mpr hne)
        rw [hu0x, Set.indicator_of_notMem (show x ∉ E from fun hc ↦ hxAM hc.1), sub_zero]
    have hQ_diff := eq_zero_of_isContractiveProjection_disjoint_support hp1 hp_top hPc (A := A_Nᶜ)
      (fun v hv ↦ hAN_max v hv) hdiff_supp
    have hQu₀ : Q_comp u₀ = 0 := by
      rcases hu₀_mem with ⟨g, hg⟩
      change P g = u₀ at hg
      dsimp only [Q_comp]
      rw [sub_apply, ContinuousLinearMap.id_apply, ← hg, hP.apply_idem, sub_self]
    have hQ_ext : Q_comp (extendZeroLI μ p hE_meas u_E) = 0 := by
      rw [map_sub, hQu₀, zero_sub, neg_eq_zero] at hQ_diff; exact hQ_diff
    apply (extendZeroLI μ p hE_meas).injective
    rw [hext_PE]
    exact (sub_eq_zero.mp hQ_ext).symm
  have hP_E_vE : P_E v_E = 0 := by
    have hdiff_supp : ∀ᵐ x ∂μ, x ∉ A_Mᶜ →
        ((v₀ - extendZeroLI μ p hE_meas v_E : Lp ℝ p μ) : Ω → ℝ) x = 0 := by
      filter_upwards [Lp.coeFn_sub v₀ (extendZeroLI μ p hE_meas v_E),
        coeFn_extendZeroLI μ p hE_meas v_E,
        (ae_restrict_iff' hE_meas).mp (coeFn_restrictCLM μ p E v₀)] with x hsub hext hres hxM
      rw [hsub, Pi.sub_apply, hext]
      by_cases hxAN : x ∈ A_N
      · have hxE : x ∈ E := ⟨not_not.mp hxM, hxAN⟩
        rw [Set.indicator_of_mem hxE, hres hxE, sub_self]
      · have hv0x : (v₀ : Ω → ℝ) x = 0 := by
          by_contra hne; exact hxAN ((hv₀_iff x).mpr hne)
        rw [hv0x, Set.indicator_of_notMem (show x ∉ E from fun hc ↦ hxAN hc.2), sub_zero]
    have hP_diff := eq_zero_of_isContractiveProjection_disjoint_support hp1 hp_top hP (A := A_Mᶜ)
      (fun u hu ↦ hAM_max u hu) hdiff_supp
    have hPv₀ : P v₀ = 0 := by
      rcases hv₀_mem with ⟨g, hg⟩
      change Q_comp g = v₀ at hg
      have hQv₀ : Q_comp v₀ = v₀ := by rw [← hg]; exact hPc.apply_idem g
      dsimp only [Q_comp] at hQv₀
      rwa [sub_apply, ContinuousLinearMap.id_apply, sub_eq_self] at hQv₀
    have hP_ext : P (extendZeroLI μ p hE_meas v_E) = 0 := by
      rw [map_sub, hPv₀, zero_sub, neg_eq_zero] at hP_diff; exact hP_diff
    apply (extendZeroLI μ p hE_meas).injective
    rw [hext_PE, hP_ext, map_zero]
  have huE_nz : ∀ᵐ x ∂(μ.restrict E), (u_E : Ω → ℝ) x ≠ 0 := by
    filter_upwards [coeFn_restrictCLM μ p E u₀, ae_restrict_mem hE_meas] with x hres hxE
    rw [hres]; exact (hu₀_iff x).mp hxE.1
  have hvE_nz : ∀ᵐ x ∂(μ.restrict E), (v_E : Ω → ℝ) x ≠ 0 := by
    filter_upwards [coeFn_restrictCLM μ p E v₀, ae_restrict_mem hE_meas] with x hres hxE
    rw [hres]; exact (hv₀_iff x).mp hxE.2
  have huEm : Measurable (u_E : Ω → ℝ) := (Lp.stronglyMeasurable u_E).measurable
  let ν : Measure Ω := (μ.restrict E).withDensity (fun x ↦ ‖(u_E : Ω → ℝ) x‖ₑ ^ p.toReal)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_enorm_rpow hp0 hp_top (Lp.memLp u_E)
  let Φ : Lp ℝ p ν ≃ₗᵢ[ℝ] Lp ℝ p (μ.restrict E) :=
    withDensityMulLIE (μ.restrict E) p hp_top huEm huE_nz
  let P_tilde : Lp ℝ p ν →L[ℝ] Lp ℝ p ν :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap.comp
      (P_E.comp Φ.toLinearIsometry.toContinuousLinearMap)
  have hP_tilde : NormedSpace.IsContractiveProjection P_tilde := isContractiveProjection_conj Φ hP_E
  have hP_tilde_c : NormedSpace.IsContractiveProjection
      (ContinuousLinearMap.id ℝ (Lp ℝ p ν) - P_tilde) := by
    rw [id_sub_conj_eq Φ P_E]; exact isContractiveProjection_conj Φ hP_Ec
  have hΦ1 : Φ (Lp.const p ν (1 : ℝ)) = u_E :=
    (withDensityMulLIE_const_one (μ.restrict E) p hp_top huEm huE_nz (Lp.memLp u_E)).trans
      (Lp.ext (Lp.memLp u_E).coeFn_toLp)
  have hP_tilde1 : P_tilde (Lp.const p ν (1 : ℝ)) = Lp.const p ν (1 : ℝ) := by
    dsimp only [P_tilde]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      hΦ1, hP_E_uE, ← hΦ1, Φ.symm_apply_apply]
  let v_tilde : Lp ℝ p ν := Φ.symm v_E
  have hv_tilde_ker : P_tilde v_tilde = 0 := by
    dsimp only [P_tilde, v_tilde]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Φ.apply_symm_apply, hP_E_vE, map_zero]
  have hνμE : ν ≪ μ.restrict E := withDensity_absolutelyContinuous (μ.restrict E) _
  have hv_tilde_nz : ∀ᵐ x ∂ν, (v_tilde : Ω → ℝ) x ≠ 0 := by
    filter_upwards [coeFn_withDensityMulLIE_symm (μ.restrict E) p hp_top huEm huE_nz v_E,
      hνμE huE_nz, hνμE hvE_nz] with x hsymm hu_ne hv_ne
    rw [hsymm, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hu_ne) hv_ne
  have h_E_iso : ∀ g : Lp ℝ p (μ.restrict E),
      ‖(2 • P_E - ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E))) g‖ = ‖g‖ := by
    intro g
    let h := Φ.symm g
    have h_pe : Φ (P_tilde h) = P_E (Φ h) := by
      dsimp only [P_tilde]
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Φ.apply_symm_apply]
    have h_conj : (2 • P_E - ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E))) g =
        Φ ((2 • P_tilde - ContinuousLinearMap.id ℝ (Lp ℝ p ν)) h) := by
      nth_rw 1 [show g = Φ h from (Φ.apply_symm_apply g).symm]
      rw [sub_apply, smul_apply, two_nsmul, sub_apply, smul_apply, two_nsmul,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, map_sub, map_add, h_pe]
    rw [h_conj, Φ.norm_map,
      byrne_sullivan_finite_full_support hp1 hp_top hp2 P_tilde hP_tilde hP_tilde_c hP_tilde1
        v_tilde hv_tilde_ker hv_tilde_nz h,
      Φ.symm.norm_map]
  have hrefl_E_norm : ‖(2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f_E‖ = ‖f_E‖ := by
    have hrefl_comm : (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f_E =
        extendZeroLI μ p hE_meas
          ((2 • P_E - ContinuousLinearMap.id ℝ (Lp ℝ p (μ.restrict E))) (restrictCLM μ p E f)) := by
      dsimp only [f_E]
      rw [sub_apply, smul_apply, two_nsmul, ContinuousLinearMap.id_apply,
        sub_apply, smul_apply, two_nsmul, ContinuousLinearMap.id_apply, map_sub, map_add, hext_PE]
    rw [hrefl_comm, (extendZeroLI μ p hE_meas).norm_map, h_E_iso,
      (extendZeroLI μ p hE_meas).norm_map]
  have h12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ h1 h2.1
  have h1E : Disjoint S₁ E := Set.disjoint_left.mpr fun x h1 h2 ↦ h1 h2.1
  have h2E : Disjoint S₂ E := Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2 h2.2
  have hf_norm_pow : ‖f‖ ^ p.toReal = ‖f₁‖ ^ p.toReal + ‖f₂‖ ^ p.toReal + ‖f_E‖ ^ p.toReal := by
    rw [← hf_sum]
    exact norm_rpow_eq_three_add_of_supp hp0 hp_top h12 h1E h2E hf₁_supp hf₂_supp hf_E_supp
  have hrefl_eq_sum : (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f =
      (-f₁) + f₂ + (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f_E := by
    rw [← hf_sum, map_add, map_add]
    have h1 : (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f₁ = -f₁ := by
      rw [sub_apply, smul_apply, two_nsmul, ContinuousLinearMap.id_apply, hP_f₁, add_zero, zero_sub]
    have h2 : (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f₂ = f₂ := by
      rw [sub_apply, smul_apply, two_nsmul, ContinuousLinearMap.id_apply, hP_f₂]; abel
    rw [h1, h2]
  have hneg1_supp : ∀ᵐ x ∂μ, x ∉ S₁ → ((-f₁ : Lp ℝ p μ) : Ω → ℝ) x = 0 := by
    filter_upwards [hf₁_supp, Lp.coeFn_neg f₁] with x h1 hneg hx
    rw [hneg, Pi.neg_apply, h1 hx, neg_zero]
  have hrefl_norm_pow : ‖(2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)) f‖ ^ p.toReal =
      ‖f₁‖ ^ p.toReal + ‖f₂‖ ^ p.toReal + ‖f_E‖ ^ p.toReal := by
    rw [hrefl_eq_sum,
      norm_rpow_eq_three_add_of_supp hp0 hp_top h12 h1E h2E hneg1_supp hf₂_supp hrefl_E_supp,
      norm_neg, hrefl_E_norm]
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hr_pos.ne').mp
    (hrefl_norm_pow.trans hf_norm_pow.symm)

/-- Operator-norm bound `‖2 • P - id‖ ≤ 1` for a contractive projection `P` with contractive
complement `id - P` on `MeasureTheory.Lp ℝ p μ` (`1 < p < ∞`, σ-finite `μ`). -/
theorem byrne_sullivan_opNorm_two_smul_sub_id_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hP : NormedSpace.IsContractiveProjection P)
    (hPc : NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) :
    ‖2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)‖ ≤ 1 :=
  (2 • P - ContinuousLinearMap.id ℝ (Lp ℝ p μ)).opNorm_le_bound zero_le_one fun f ↦ by
    rw [one_mul, byrne_sullivan_norm_two_smul_sub_id hp1 hp_top P hP hPc f]

/-- **Byrne--Sullivan characterization** packaged with `LinearIsometryEquiv`: on `Lp ℝ p μ`
(`1 < p < ∞`, σ-finite `μ`), `P` and `id - P` are contractive projections if and only if there
exists a self-inverse linear isometric equivalence `U : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ` such that
`∀ f, P f = (2 : ℝ)⁻¹ • (f + U f)`. -/
theorem byrne_sullivan_contractive_projection_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (NormedSpace.IsContractiveProjection P ∧
        NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, U (U f) = f) ∧
        ∀ f : Lp ℝ p μ, P f = (2 : ℝ)⁻¹ • (f + U f) := by
  rw [← NormedSpace.isContractiveProjection_and_id_sub_and_opNorm_iff_linearIsometryEquiv]
  exact ⟨fun ⟨hP, hPc⟩ ↦ ⟨hP, hPc,
    byrne_sullivan_opNorm_two_smul_sub_id_le_one hp1 hp_top P hP hPc⟩,
    fun ⟨hP, hPc, _⟩ ↦ ⟨hP, hPc⟩⟩

/-- Continuous-linear-map formulation of the Byrne--Sullivan characterization on `Lp ℝ p μ`
(`1 < p < ∞`, σ-finite `μ`): `P` and `id - P` are contractive projections if and only if
`P = (2 : ℝ)⁻¹ • (id + U)` for a norm-preserving continuous linear involution `U`. -/
theorem byrne_sullivan_contractive_projection_iff_exists_isometry
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (NormedSpace.IsContractiveProjection P ∧
        NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, ‖U f‖ = ‖f‖) ∧
        U.comp U = ContinuousLinearMap.id ℝ (Lp ℝ p μ) ∧
        P = (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p μ) + U) := by
  rw [← NormedSpace.isContractiveProjection_and_id_sub_and_opNorm_le_one_iff]
  exact ⟨fun ⟨hP, hPc⟩ ↦ ⟨hP, hPc,
    byrne_sullivan_opNorm_two_smul_sub_id_le_one hp1 hp_top P hP hPc⟩,
    fun ⟨hP, hPc, _⟩ ↦ ⟨hP, hPc⟩⟩

end ByrneSullivan

/-! ### Unconditional Hilbert base case (`p = 2`) under standard Lean axioms -/

section BaseCaseL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On `Lp ℝ 2 μ` for an arbitrary measure `μ`, the complement `id - P` of every contractive
linear projection `P` is automatically a contractive linear projection under standard Lean
axioms. -/
theorem isContractiveProjection_id_sub_L2 (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hP : NormedSpace.IsContractiveProjection P) :
    NormedSpace.IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - P) :=
  hP.id_sub

/-- Unconditional `p = 2` case of the Byrne--Sullivan theorem under standard Lean axioms: for any
measure `μ` and any contractive linear projection `P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`, the reflection
`2 • P - id` preserves norms pointwise without assuming contractivity of `id - P` or
σ-finiteness. -/
theorem norm_two_smul_sub_id_L2 (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hP : NormedSpace.IsContractiveProjection P) (f : Lp ℝ 2 μ) :
    ‖(2 • P - ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) f‖ = ‖f‖ :=
  hP.norm_two_smul_sub_id_apply f

/-- On `Lp ℝ 2 μ` for any measure `μ`, `P` is a contractive linear projection if and only if
`P = (2 : ℝ)⁻¹ • (id + U)` for a self-inverse linear isometric equivalence `U`. -/
theorem isContractiveProjection_L2_iff (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    NormedSpace.IsContractiveProjection P ↔
      ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
        (∀ f : Lp ℝ 2 μ, U (U f) = f) ∧
        ∀ f : Lp ℝ 2 μ, P f = (2 : ℝ)⁻¹ • (f + U f) :=
  NormedSpace.isContractiveProjection_iff_exists_linearIsometryEquiv_inner

end BaseCaseL2

/-! ### Sharpness of contractive-complement hypothesis (`p = 3` on `Fin 3`) -/

section SharpnessFinThree

private lemma finThree_eq_of_ae {u v : Fin 3 → ℝ}
    (h : u =ᵐ[(Measure.count : Measure (Fin 3))] v) : u = v := by
  ext i
  by_contra hne
  have hzero : (Measure.count : Measure (Fin 3)) {x | u x ≠ v x} = 0 := ae_iff.mp h
  have hone : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 3)) {x | u x ≠ v x} := by
    rw [← Measure.count_singleton i]
    exact measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [hzero] at hone
  exact absurd hone (by norm_num)

private lemma finThreeL3_norm_cubed {p : ℝ≥0∞} (hp : p = 3)
    (f : Lp ℝ p (Measure.count : Measure (Fin 3))) :
    ‖f‖ ^ 3 = |f 0| ^ 3 + |f 1| ^ 3 + |f 2| ^ 3 := by
  have hp0 : p ≠ 0 := by rw [hp]; norm_num
  have hp_top : p ≠ ∞ := by rw [hp]; norm_num
  have h_int := integral_norm_rpow_eq_norm_rpow (m := (Measure.count : Measure (Fin 3)))
    hp0 hp_top f
  have htoReal : p.toReal = (3 : ℝ) := by rw [hp]; norm_num
  rw [htoReal] at h_int
  have hrpow : ∀ x : ℝ, (‖x‖ : ℝ) ^ (3 : ℝ) = |x| ^ 3 := fun x ↦ by
    rw [Real.norm_eq_abs, Real.rpow_ofNat]
  have hnorm_pow : ‖f‖ ^ (3 : ℝ) = ‖f‖ ^ 3 := Real.rpow_ofNat ‖f‖ 3
  rw [← hnorm_pow, ← h_int, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, hrpow,
    Fin.sum_univ_three]

private lemma finThree_memLp {p : ℝ≥0∞} (u : Fin 3 → ℝ) :
    MemLp u p (Measure.count : Measure (Fin 3)) := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite u))
    (∑ i : Fin 3, ‖u i‖) (Filter.Eventually.of_forall fun i ↦ ?_)
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_univ i)

private noncomputable def finThreeToLp {p : ℝ≥0∞} (u : Fin 3 → ℝ) :
    Lp ℝ p (Measure.count : Measure (Fin 3)) :=
  (finThree_memLp u).toLp u

private lemma finThreeToLp_apply {p : ℝ≥0∞} (u : Fin 3 → ℝ) (i : Fin 3) :
    (finThreeToLp (p := p) u : Fin 3 → ℝ) i = u i :=
  congrFun (finThree_eq_of_ae (MemLp.coeFn_toLp (finThree_memLp u))) i

private lemma finThreeLp_add_apply {p : ℝ≥0∞}
    (f g : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((f + g : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = f i + g i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_add f g)) i

private lemma finThreeLp_sub_apply {p : ℝ≥0∞}
    (f g : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((f - g : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = f i - g i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_sub f g)) i

private lemma finThreeLp_smul_apply {p : ℝ≥0∞} (c : ℝ)
    (f : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((c • f : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = c * f i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_smul c f)) i

private noncomputable def finThreeEvalCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 3) (i : Fin 3) :
    Lp ℝ p (Measure.count : Measure (Fin 3)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f : Fin 3 → ℝ) i
      map_add' := fun f g ↦ finThreeLp_add_apply f g i
      map_smul' := fun c f ↦ finThreeLp_smul_apply c f i }
    1
    (fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hcube : |f i| ^ 3 ≤ ‖f‖ ^ 3 := by
        rw [finThreeL3_norm_cubed hp f]
        have h0 : 0 ≤ |f 0| ^ 3 := by positivity
        have h1 : 0 ≤ |f 1| ^ 3 := by positivity
        have h2 : 0 ≤ |f 2| ^ 3 := by positivity
        fin_cases i <;> dsimp <;> linarith
      by_contra hlt
      push Not at hlt
      have hstrict : ‖f‖ ^ 3 < |f i| ^ 3 :=
        pow_lt_pow_left₀ hlt (norm_nonneg f) (by decide)
      linarith)

private noncomputable def finThreeAvgProj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 3) :
    Lp ℝ p (Measure.count : Measure (Fin 3)) →L[ℝ]
      Lp ℝ p (Measure.count : Measure (Fin 3)) :=
  ((3 : ℝ)⁻¹ • (finThreeEvalCLM hp 0 + finThreeEvalCLM hp 1 + finThreeEvalCLM hp 2)).smulRight
    (finThreeToLp fun _ ↦ 1)

private lemma finThreeAvgProj_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 3)
    (f : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    (finThreeAvgProj hp f : Fin 3 → ℝ) i = (f 0 + f 1 + f 2) / 3 := by
  change ((((3 : ℝ)⁻¹ * (f 0 + f 1 + f 2)) • finThreeToLp (p := p) (fun _ ↦ 1) :
    Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = (f 0 + f 1 + f 2) / 3
  rw [finThreeLp_smul_apply, finThreeToLp_apply]
  ring

private lemma cube_sum_three_le_nine_mul {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 3 ≤ 9 * (x ^ 3 + y ^ 3 + z ^ 3) := by
  have hsos :
      9 * (x ^ 3 + y ^ 3 + z ^ 3) - (x + y + z) ^ 3 =
        3 * ((x - y) ^ 2 * (x + y) + (y - z) ^ 2 * (y + z) + (z - x) ^ 2 * (z + x)) +
          (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    ring
  have hnonneg :
      0 ≤ 3 * ((x - y) ^ 2 * (x + y) + (y - z) ^ 2 * (y + z) + (z - x) ^ 2 * (z + x)) +
        (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  linarith

/-- Sharpness of the contractive-complement hypothesis in the Byrne--Sullivan theorem (proved
unconditionally under standard Lean axioms): on `Fin 3` equipped with σ-finite `Measure.count` at
exponent `p = 3` (`1 < 3 < ∞`), the uniform averaging projection `P` is a contractive linear
projection, yet `id - P` is not contractive and `2 • P - id` is not an isometry. -/
theorem exists_isContractiveProjection_not_id_sub_count_fin_three
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 3) :
    ∃ P : Lp ℝ p (Measure.count : Measure (Fin 3)) →L[ℝ]
        Lp ℝ p (Measure.count : Measure (Fin 3)),
      NormedSpace.IsContractiveProjection P ∧
      ¬ NormedSpace.IsContractiveProjection
        (ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3))) - P) ∧
      ∃ g : Lp ℝ p (Measure.count : Measure (Fin 3)),
        ‖(2 • P - ContinuousLinearMap.id ℝ
          (Lp ℝ p (Measure.count : Measure (Fin 3)))) g‖ ≠ ‖g‖ := by
  refine ⟨finThreeAvgProj hp, ?_, ?_, ?_⟩
  · rw [NormedSpace.isContractiveProjection_iff_forall_norm_le]
    refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
    · apply Lp.ext
      refine Filter.Eventually.of_forall fun i ↦ ?_
      rw [finThreeAvgProj_apply hp, finThreeAvgProj_apply hp, finThreeAvgProj_apply hp,
        finThreeAvgProj_apply hp, finThreeAvgProj_apply hp]
      ring
    · have hcube : ‖finThreeAvgProj hp f‖ ^ 3 ≤ ‖f‖ ^ 3 := by
        rw [finThreeL3_norm_cubed hp (finThreeAvgProj hp f), finThreeL3_norm_cubed hp f,
          finThreeAvgProj_apply hp, finThreeAvgProj_apply hp, finThreeAvgProj_apply hp]
        have habs : |f 0 + f 1 + f 2| ≤ |f 0| + |f 1| + |f 2| := by
          linarith [abs_add_le (f 0 + f 1) (f 2), abs_add_le (f 0) (f 1)]
        have hstep1 : |(f 0 + f 1 + f 2) / 3| ^ 3 ≤ ((|f 0| + |f 1| + |f 2|) / 3) ^ 3 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3)]
          gcongr
        have hstep2 := cube_sum_three_le_nine_mul (abs_nonneg (f 0)) (abs_nonneg (f 1))
          (abs_nonneg (f 2))
        linarith
      by_contra hlt
      push Not at hlt
      have hstrict : ‖f‖ ^ 3 < ‖finThreeAvgProj hp f‖ ^ 3 :=
        pow_lt_pow_left₀ hlt (norm_nonneg f) (by decide)
      linarith
  · intro hPc
    let f : Lp ℝ p (Measure.count : Measure (Fin 3)) := finThreeToLp ![4, 4, -5]
    have hf_cubed : ‖f‖ ^ 3 = 253 := by
      rw [finThreeL3_norm_cubed hp f, finThreeToLp_apply, finThreeToLp_apply, finThreeToLp_apply]
      norm_num
    have hsub_val : ∀ i : Fin 3,
        (((ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3))) -
          finThreeAvgProj hp) f : Lp ℝ p (Measure.count : Measure (Fin 3))) :
          Fin 3 → ℝ) i = ![4, 4, -5] i - 1 := by
      intro i
      change ((f - finThreeAvgProj hp f : Lp ℝ p (Measure.count : Measure (Fin 3))) :
        Fin 3 → ℝ) i = ![4, 4, -5] i - 1
      rw [finThreeLp_sub_apply, finThreeAvgProj_apply hp, finThreeToLp_apply,
        finThreeToLp_apply, finThreeToLp_apply, finThreeToLp_apply]
      norm_num
    have hsub_cubed :
        ‖(ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3))) -
          finThreeAvgProj hp) f‖ ^ 3 = 270 := by
      rw [finThreeL3_norm_cubed hp, hsub_val 0, hsub_val 1, hsub_val 2]
      norm_num
    have hle :
        ‖(ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3))) -
          finThreeAvgProj hp) f‖ ^ 3 ≤ ‖f‖ ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hPc.norm_apply_le f) 3
    linarith
  · let g : Lp ℝ p (Measure.count : Measure (Fin 3)) := finThreeToLp ![3, 0, 0]
    refine ⟨g, fun heq ↦ ?_⟩
    have hg_cubed : ‖g‖ ^ 3 = 27 := by
      rw [finThreeL3_norm_cubed hp g, finThreeToLp_apply, finThreeToLp_apply, finThreeToLp_apply]
      norm_num
    have hrefl_val : ∀ i : Fin 3,
        (((2 • finThreeAvgProj hp -
          ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3)))) g :
          Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = 2 - ![3, 0, 0] i := by
      intro i
      rw [two_nsmul]
      change ((finThreeAvgProj hp g + finThreeAvgProj hp g - g :
        Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = 2 - ![3, 0, 0] i
      rw [finThreeLp_sub_apply, finThreeLp_add_apply, finThreeAvgProj_apply hp,
        finThreeToLp_apply, finThreeToLp_apply, finThreeToLp_apply, finThreeToLp_apply]
      norm_num
    have hrefl_cubed :
        ‖(2 • finThreeAvgProj hp -
          ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3)))) g‖ ^ 3 = 17 := by
      rw [finThreeL3_norm_cubed hp, hrefl_val 0, hrefl_val 1, hrefl_val 2]
      norm_num
    have heq_cubed :
        ‖(2 • finThreeAvgProj hp -
          ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure (Fin 3)))) g‖ ^ 3 =
            ‖g‖ ^ 3 :=
      congrArg (fun r : ℝ ↦ r ^ 3) heq
    linarith

end SharpnessFinThree

end MeasureTheory.Lp
