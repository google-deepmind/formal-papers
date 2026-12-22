module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic

import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Stieltjes–Perron Boundary Density Recovery on the Complex Slit Plane

This module proves a general Stieltjes–Perron boundary density theorem on `Complex.slitPlane`: any
holomorphic function `F` on `Complex.slitPlane` extending a nonnegative real function `f` on
`(0, ∞)`, satisfying the Pick condition `0 ≤ (z * F z).im` on the upper half-plane and vanishing
endpoint limits `t * f t → 0` (`t → 0⁺`) and `f t → 0` (`t → ∞`), whose negative real-axis
boundary imaginary part tends pointwise to `-π * ψ(ξ)` under local boundedness on compact
subintervals `[a, b] ⊂ (0, ∞)` is the pure Stieltjes transform (`a = 0, b = 0`) of the absolutely
continuous density measure `ψ(ξ) dξ` on `(0, ∞)`.

## Main declarations

* `Real.representsStieltjes_withDensity_of_analyticOnNhd_slitPlane`: pure (`a = 0, b = 0`)
  Stieltjes–Perron boundary density recovery on `Complex.slitPlane`.

## References

* Thorsten Prustel, Martin Meier-Schellersheim, *Note on an integral expression for the average
  lifetime of the bound state in 2D*, arXiv:1210.1265 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Real

private def extendZeroIoi (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if 0 < ξ then φ ξ else 0

private lemma extendZeroIoi_eq {φ : ℝ → ℝ} {ξ : ℝ} (hξ : 0 < ξ) :
    extendZeroIoi φ ξ = φ ξ := by
  simp [extendZeroIoi, hξ]

private lemma measurable_extendZeroIoi {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) :
    Measurable (extendZeroIoi φ) := by
  classical
  have hpiece : Measurable (Set.piecewise (Ioi 0) φ 0) :=
    hφ.measurable_piecewise continuousOn_const measurableSet_Ioi
  have heq : extendZeroIoi φ = Set.piecewise (Ioi 0) φ 0 := by
    ext ξ
    by_cases hξ : 0 < ξ <;> simp [Set.piecewise, hξ, extendZeroIoi]
  rwa [heq]

private lemma ofReal_toNNReal_div_add {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖(1 + ((-y).toNNReal : ℝ)) / (t + ((-y).toNNReal : ℝ))‖ ≤ max 1 t⁻¹ := by
  set u : ℝ := ((-y).toNNReal : ℝ)
  have hu : 0 ≤ u := NNReal.coe_nonneg _
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ max 1 t⁻¹ := le_max_left _ _
  have h2 : 1 ≤ max 1 t⁻¹ * t := by
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
      _ ≤ max 1 t⁻¹ * t := by gcongr; exact le_max_right _ _
  nlinarith

/-- **Stieltjes–Perron boundary density theorem**: suppose `F` is holomorphic on
`Complex.slitPlane`, agrees on `(0, ∞)` with a nonnegative function `f : ℝ → ℝ`, satisfies the
Pick condition `0 ≤ (z * F z).im` on the open upper half-plane, and vanishes at both endpoints
(`t * f t → 0` as `t → 0⁺` and `f t → 0` as `t → ∞`). Suppose `ψ : ℝ → ℝ` is continuous and
nonnegative on `(0, ∞)`, `(F (-ξ + i η)).im → -π * ψ ξ` pointwise as `η → 0⁺` for `ξ > 0`, and
`F (-ξ + i η)` is locally bounded on `[a, b] × (0, η₀]` for each `0 < a < b`.
Then `f` is represented as a pure Stieltjes transform (`a = 0, b = 0`) by the density measure
`ψ(ξ) dξ` on `(0, ∞)`. -/
theorem representsStieltjes_withDensity_of_analyticOnNhd_slitPlane
    {F : ℂ → ℂ} {f ψ : ℝ → ℝ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hFf : ∀ t : ℝ, 0 < t → F (t : ℂ) = f t)
    (hpick : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (z * F z).im)
    (hf_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hf_zero : Tendsto (fun t : ℝ ↦ t * f t) (𝓝[>] 0) (𝓝 0))
    (hf_top : Tendsto f atTop (𝓝 0))
    (hψ_cont : ContinuousOn ψ (Ioi 0))
    (hψ_nonneg : ∀ ξ : ℝ, 0 < ξ → 0 ≤ ψ ξ)
    (hbdy_pt : ∀ ξ : ℝ, 0 < ξ →
      Tendsto (fun η : ℝ ↦ (F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).im) (𝓝[>] 0)
        (𝓝 (-Real.pi * ψ ξ)))
    (hbdy_bd : ∀ a b : ℝ, 0 < a → a < b → ∃ M η₀ : ℝ, 0 < η₀ ∧
      ∀ ξ ∈ Icc a b, ∀ η ∈ Ioo 0 η₀, ‖F (-(ξ : ℂ) + (η : ℂ) * Complex.I)‖ ≤ M) :
    let μ₀ : Measure ℝ≥0 :=
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ))).map
        Real.toNNReal
    TauCeti.RepresentsStieltjes μ₀ 0 0 f ∧
      (∀ t : ℝ, 0 < t → IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (t + ξ)) (Ioi 0)) ∧
      (∀ t : ℝ, 0 < t → f t = ∫ ξ in Ioi (0 : ℝ), ψ ξ / (t + ξ)) := by
  intro μ₀
  have hF_mul : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * F z) Complex.slitPlane :=
    analyticOnNhd_id.mul hF
  have hFf_mul : ∀ t : ℝ, 0 < t → ((t : ℂ) * F (t : ℂ)) = ((t * f t : ℝ) : ℂ) := by
    intro t ht; rw [hFf t ht]; push_cast; rfl
  obtain ⟨g, hg_cbf, hgf⟩ := TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd
    hF_mul hFf_mul hpick fun t ht ↦ mul_nonneg ht.le (hf_nonneg t ht)
  have hf_st : TauCeti.IsStieltjesFunction f :=
    hg_cbf.isStieltjesFunction_div.congr fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only
      rw [hgf ht, mul_div_cancel_left₀ _ ht0.ne']
  obtain ⟨⟨a, b, μ⟩, hμ, -⟩ := hf_st.existsUnique_representsStieltjes
  dsimp only at hμ
  have ha0 : a = 0 := by
    have ht_eq : (fun t : ℝ ↦ t * f t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (a : ℝ) + (b : ℝ) * t + ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hμ.eq_div_add_add_integral_inv_add ht, mul_add, mul_add,
        mul_div_cancel₀ _ ht.ne', mul_comm t (b : ℝ), ← integral_const_mul]
      simp_rw [← div_eq_mul_inv]
    have hx_ne : ∀ᵐ x ∂μ, x ≠ 0 :=
      (measure_eq_zero_iff_ae_notMem.mp hμ.measure_singleton_zero).mono fun _ h ↦ h
    have hint_lim :
        Tendsto (fun t : ℝ ↦ ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
      have hint0 := tendsto_integral_filter_of_dominated_convergence
        (F := fun (t : ℝ) (x : ℝ≥0) ↦ t / (t + (x : ℝ)))
        (f := fun _ : ℝ≥0 ↦ (0 : ℝ)) (l := 𝓝[>] (0 : ℝ))
        TauCeti.stieltjesWeight
        (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
          (continuous_const.div (continuous_const.add NNReal.continuous_coe)
            fun x ↦ (add_pos_of_pos_of_nonneg ht x.coe_nonneg).ne').aestronglyMeasurable)
        ?_ hμ.integrable_weight ?_
      · simpa using hint0
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        refine ae_of_all _ fun x ↦ ?_
        have htx_pos : 0 < t + (x : ℝ) := add_pos_of_pos_of_nonneg ht.1 x.coe_nonneg
        have h1x_pos : 0 < 1 + (x : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one x.coe_nonneg
        rw [Real.norm_of_nonneg (div_nonneg ht.1.le htx_pos.le), TauCeti.stieltjesWeight_apply,
          ← one_div, div_le_div_iff₀ htx_pos h1x_pos]
        nlinarith [ht.2, x.coe_nonneg]
      · filter_upwards [hx_ne] with x hx
        have hxp : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
        have hc : ContinuousAt (fun t : ℝ ↦ t / (t + (x : ℝ))) 0 :=
          continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)
        simpa using (hc.tendsto).mono_left nhdsWithin_le_nhds
    have hlim_a : Tendsto (fun t : ℝ ↦ (a : ℝ) + (b : ℝ) * t +
        ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
      have hbt : Tendsto (fun t : ℝ ↦ (b : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (b : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds.add hbt).add hint_lim)
    have ha_real : (a : ℝ) = 0 := tendsto_nhds_unique (hlim_a.congr' ht_eq.symm) hf_zero
    exact_mod_cast ha_real
  have hb0 : b = 0 := by
    have heq_f : f =ᶠ[atTop] fun t : ℝ ↦ (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      rw [hμ.eq_div_add_add_integral_inv_add ht, ha0]; simp
    have hlim_b :
        Tendsto (fun t : ℝ ↦ (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) atTop (𝓝 (b : ℝ)) := by
      simpa using tendsto_const_nhds.add
        (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hμ.integrable_weight)
    have hb_real : (b : ℝ) = 0 := tendsto_nhds_unique (hlim_b.congr' heq_f.symm) hf_top
    exact_mod_cast hb_real
  subst ha0; subst hb0
  let G : ℂ → ℂ := fun z ↦ ∫ x : ℝ≥0, (z + (x : ℂ))⁻¹ ∂μ
  have hG_diff : DifferentiableOn ℂ G Complex.slitPlane := fun z hz ↦
    (TauCeti.hasDerivAt_integral_inv_add
      hμ.integrable_weight hz).differentiableAt.differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G Complex.slitPlane :=
    hG_diff.analyticOnNhd Complex.isOpen_slitPlane
  have hF_ext : EqOn F G Complex.slitPlane := by
    refine AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq hF hG_ana fun t ht ↦ ?_
    dsimp only [G]
    rw [hFf t ht, hμ.eq_div_add_add_integral_inv_add ht]
    simp only [NNReal.coe_zero, zero_div, zero_add]
    have hcomp := (Complex.ofRealCLM.integral_comp_comm
      (TauCeti.integrable_inv_add hμ.integrable_weight ht)).symm
    simpa [Complex.ofRealCLM_apply] using hcomp
  let wNN : ℝ≥0 → ℝ≥0 := fun x ↦ (1 + x)⁻¹
  have hw_meas : Measurable wNN := by fun_prop
  let μ_w : Measure ℝ≥0 := μ.withDensity (fun x ↦ (wNN x : ℝ≥0∞))
  have hμw_fin : IsFiniteMeasure μ_w := by
    refine ⟨?_⟩
    have hlint : ∫⁻ x : ℝ≥0, (wNN x : ℝ≥0∞) ∂μ < ⊤ := by
      have hi := hμ.integrable_weight.hasFiniteIntegral
      have heq :
          (fun x : ℝ≥0 ↦ (wNN x : ℝ≥0∞)) = fun x : ℝ≥0 ↦ ‖TauCeti.stieltjesWeight x‖ₑ := by
        ext x
        rw [TauCeti.stieltjesWeight_apply, Real.eNorm_of_nonneg (by positivity)]
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add zero_le_one x.coe_nonneg,
          ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
        simp [wNN, ENNReal.coe_inv]
      rwa [heq]
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hμw_zero : μ_w {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ hμ.measure_singleton_zero
  let negMap : ℝ≥0 → ℝ := fun x ↦ -(x : ℝ)
  have hneg_meas : Measurable negMap := by fun_prop
  let ρ : Measure ℝ := μ_w.map negMap
  have hρ_fin : IsFiniteMeasure ρ :=
    ⟨by
      rw [Measure.map_apply hneg_meas MeasurableSet.univ, preimage_univ]
      exact hμw_fin.measure_univ_lt_top⟩
  have hρ_Ici : ρ (Ici 0) = 0 := by
    rw [Measure.map_apply hneg_meas measurableSet_Ici]
    have hpre : negMap ⁻¹' Ici 0 = {0} := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_singleton_iff, negMap, neg_nonneg]
      exact ⟨fun h ↦ NNReal.coe_eq_zero.mp (le_antisymm h x.coe_nonneg), fun h ↦ by simp [h]⟩
    rw [hpre, hμw_zero]
  have hres : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      resolventTransform ρ z = (F z - F 1) / (z - 1) := by
    intro z hz
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    have hint_neg : Integrable (fun x : ℝ≥0 ↦ (-(x : ℂ) - z)⁻¹) μ_w := by
      have hi := integrable_resolvent_of_im_ne_zero (μ := ρ) (z := z) hz.ne'
      rw [integrable_map_measure hi.aestronglyMeasurable hneg_meas.aemeasurable] at hi
      refine hi.congr (.of_forall fun x ↦ ?_)
      simp [resolvent, Ring.inverse_eq_inv', negMap]
    have hres_eq : resolventTransform ρ z = ∫ x : ℝ≥0, (wNN x : ℝ) • (-(x : ℂ) - z)⁻¹ ∂μ := by
      rw [resolventTransform_apply, integral_map hneg_meas.aemeasurable
        (integrable_resolvent_of_im_ne_zero (μ := ρ) (z := z) hz.ne').aestronglyMeasurable,
        integral_withDensity_eq_integral_smul hw_meas]
      congr 1; ext x
      simp [resolvent, Ring.inverse_eq_inv', negMap, NNReal.smul_def, Complex.real_smul]
    rw [hres_eq, hF_ext hzs, hF_ext Complex.one_mem_slitPlane]
    dsimp only [G]
    have hi1 := TauCeti.integrable_inv_add_of_mem_slitPlane hμ.integrable_weight hzs
    have hi2 := TauCeti.integrable_inv_add_of_mem_slitPlane hμ.integrable_weight
      Complex.one_mem_slitPlane
    rw [← integral_sub hi1 hi2, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hzx : z + (x : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero
        (add_comm (x : ℂ) z ▸ TauCeti.ofReal_add_mem_slitPlane hzs x.coe_nonneg)
    have h1x : (1 : ℂ) + (x : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero (add_comm (x : ℂ) 1 ▸
        TauCeti.ofReal_add_mem_slitPlane Complex.one_mem_slitPlane x.coe_nonneg)
    dsimp only
    rw [Complex.real_smul]
    simp only [wNN, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    have hneg_zx : -(x : ℂ) - z = -(z + (x : ℂ)) := by ring
    rw [hneg_zx, inv_neg]
    field_simp [hz1, hzx, h1x]
    ring
  have hinterval : ∀ a b : ℝ, 0 < a → a < b →
      ρ.real (Ioo (-b) (-a)) + (ρ.real {-b} + ρ.real {-a}) / 2 =
        ∫ ξ in a..b, ψ ξ / (1 + ξ) := by
    intro a b ha hab
    have hinv := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := ρ)
      (by linarith : -b < -a)
    obtain ⟨M, η₀, hη₀, hbd⟩ := hbdy_bd a b ha hab
    have hdct : Tendsto (fun η : ℝ ↦
        π⁻¹ * ∫ ξ in a..b, ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1) /
          (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)).im) (𝓝[>] 0)
        (𝓝 (∫ ξ in a..b, ψ ξ / (1 + ξ))) := by
      have hconst_pi : ∫ ξ in a..b, ψ ξ / (1 + ξ) =
          π⁻¹ * ∫ ξ in a..b, Real.pi * (ψ ξ / (1 + ξ)) := by
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero,
          one_mul]
      rw [hconst_pi]
      refine tendsto_const_nhds.mul ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M + |f 1|) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
        have hcont_g : ContinuousOn (fun ξ : ℝ ↦
            ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1) /
              (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)).im) (uIcc a b) := by
          have hz_mem : ∀ ξ ∈ uIcc a b, -(ξ : ℂ) + (η : ℂ) * Complex.I ∈ Complex.slitPlane :=
            fun ξ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hη.1.ne']))
          have hF_c :
              ContinuousOn (fun ξ : ℝ ↦ F (-(ξ : ℂ) + (η : ℂ) * Complex.I)) (uIcc a b) :=
            hF.continuousOn.comp (by fun_prop) hz_mem
          refine Complex.continuous_im.comp_continuousOn
            ((hF_c.sub continuousOn_const).div (by fun_prop) fun ξ _ h0 ↦ ?_)
          have him0 := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.one_im,
            Complex.zero_im] at him0
          linarith [hη.1]
        exact (hcont_g.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
        filter_upwards with ξ hξ
        rw [uIoc_of_le hab.le] at hξ
        have hξ_icc : ξ ∈ Icc a b := ⟨hξ.1.le, hξ.2⟩
        have h1ξ : 1 ≤ 1 + ξ := by linarith [ha, hξ.1]
        have hden : 1 ≤ ‖-(ξ : ℂ) + (η : ℂ) * Complex.I - 1‖ := by
          refine h1ξ.trans ?_
          have hre := Complex.abs_re_le_norm (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)
          have hre_val : (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1).re = -(1 + ξ) := by simp; ring
          rwa [hre_val, abs_neg, abs_of_pos (by positivity : 0 < 1 + ξ)] at hre
        have hnum : ‖F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1‖ ≤ M + |f 1| := by
          refine (norm_sub_le _ _).trans (add_le_add (hbd ξ hξ_icc η hη) ?_)
          rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, hFf 1 zero_lt_one, Complex.norm_real,
            Real.norm_eq_abs]
        calc ‖((F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1) /
                (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)).im‖
            ≤ ‖(F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1) /
                (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)‖ :=
              Real.norm_eq_abs _ ▸ Complex.abs_im_le_norm _
          _ = ‖F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1‖ /
                ‖-(ξ : ℂ) + (η : ℂ) * Complex.I - 1‖ := norm_div _ _
          _ ≤ (M + |f 1|) / 1 := div_le_div₀ ((norm_nonneg _).trans hnum) hnum zero_lt_one hden
          _ = M + |f 1| := div_one _
      · filter_upwards with ξ hξ
        rw [uIoc_of_le hab.le] at hξ
        have hξp : 0 < ξ := ha.trans hξ.1
        have hξ_icc : ξ ∈ Icc a b := ⟨hξ.1.le, hξ.2⟩
        have h1ξ_pos : 0 < 1 + ξ := by linarith
        have hJ_lim := hbdy_pt ξ hξp
        have hR_bd :
            Tendsto (fun η : ℝ ↦ η * ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).re - f 1))
              (𝓝[>] 0) (𝓝 0) := by
          have hbound : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
              ‖η * ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).re - f 1)‖ ≤ (M + |f 1|) * η := by
            filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη.1]
            have hre : |(F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).re - f 1| ≤ M + |f 1| :=
              (abs_sub _ _).trans
                (add_le_add ((Complex.abs_re_le_norm _).trans (hbd ξ hξ_icc η hη)) le_rfl)
            exact (mul_le_mul_of_nonneg_left hre hη.1.le).trans_eq (mul_comm _ _)
          have hlin : Tendsto (fun η : ℝ ↦ (M + |f 1|) * η) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_const_mul (M + |f 1|)).tendsto 0).mono_left nhdsWithin_le_nhds
          exact squeeze_zero_norm' hbound hlin
        have hden_lim :
            Tendsto (fun η : ℝ ↦ (1 + ξ) ^ 2 + η ^ 2) (𝓝[>] 0) (𝓝 ((1 + ξ) ^ 2)) := by
          have hc : Continuous (fun η : ℝ ↦ (1 + ξ) ^ 2 + η ^ 2) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hnum_lim : Tendsto (fun η : ℝ ↦
            -(1 + ξ) * (F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).im -
              η * ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).re - f 1)) (𝓝[>] 0)
            (𝓝 (-(1 + ξ) * (-Real.pi * ψ ξ) - 0)) :=
          (hJ_lim.const_mul (-(1 + ξ))).sub hR_bd
        have hq := hnum_lim.div hden_lim (pow_ne_zero 2 h1ξ_pos.ne')
        have hval :
            (-(1 + ξ) * (-Real.pi * ψ ξ) - 0) / (1 + ξ) ^ 2 = Real.pi * (ψ ξ / (1 + ξ)) := by
          field_simp [h1ξ_pos.ne']; ring
        rw [hval] at hq
        refine hq.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_)
        have hF1 : (F 1).re = f 1 ∧ (F 1).im = 0 := by
          have h1 := hFf 1 zero_lt_one
          simp only [Complex.ofReal_one] at h1
          rw [h1]; simp
        have hz1_re : (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1).re = -(1 + ξ) := by simp; ring
        have hz1_im : (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1).im = η := by simp
        dsimp only [Pi.div_apply]
        rw [Complex.div_im, hz1_re, hz1_im, Complex.normSq_apply, hz1_re, hz1_im,
          Complex.sub_re, Complex.sub_im, hF1.1, hF1.2, sub_zero]
        ring
    have heq :
        (fun η : ℝ ↦ π⁻¹ * ∫ t in (-b)..(-a), (resolventTransform ρ (t + η * Complex.I)).im)
        =ᶠ[𝓝[>] 0] fun η : ℝ ↦ π⁻¹ * ∫ ξ in a..b,
          ((F (-(ξ : ℂ) + (η : ℂ) * Complex.I) - F 1) /
            (-(ξ : ℂ) + (η : ℂ) * Complex.I - 1)).im := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      congr 1
      rw [← intervalIntegral.integral_comp_neg
        (fun t ↦ (resolventTransform ρ (t + η * Complex.I)).im)]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [Complex.ofReal_neg, hres (-(ξ : ℂ) + (η : ℂ) * Complex.I)
        (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hη)]
    exact tendsto_nhds_unique hinv (hdct.congr' heq.symm)
  have hρ_atom : ∀ c : ℝ, c < 0 → ρ {c} = 0 := by
    intro c hc
    rw [← measureReal_eq_zero_iff (measure_ne_top ρ _)]
    by_contra hne
    have hc_pos : 0 < ρ.real {c} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    set a0 : ℝ := (-c) / 2
    set b0 : ℝ := (-c) * 3 / 2
    have ha0_pos : 0 < a0 := by dsimp [a0]; linarith
    have hcont0 : ContinuousOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Icc a0 b0) :=
      (hψ_cont.mono (fun ξ (hξ : ξ ∈ Icc a0 b0) ↦ lt_of_lt_of_le ha0_pos hξ.1)).div
        (continuousOn_const.add continuousOn_id) fun ξ hξ ↦ by linarith [hξ.1, ha0_pos]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
    set B' : ℝ := max B 1
    have hB' : 0 < B' := by positivity
    set ε : ℝ := min (a0 / 2) (ρ.real {c} / (8 * B'))
    have hε_pos : 0 < ε := lt_min (half_pos ha0_pos) (div_pos hc_pos (by positivity))
    have hε_le : ε ≤ a0 / 2 := min_le_left _ _
    have hε_b : ε ≤ ρ.real {c} / (8 * B') := min_le_right _ _
    have ha' : 0 < -c - ε := by dsimp [a0] at hε_le; linarith
    have hab' : -c - ε < -c + ε := by linarith
    have hint_bd := hinterval (-c - ε) (-c + ε) ha' hab'
    have hsub_icc : Icc (-c - ε) (-c + ε) ⊆ Icc a0 b0 := fun ξ hξ ↦
      ⟨by dsimp [a0] at hε_le ⊢; linarith [hξ.1],
        by dsimp [a0, b0] at hε_le ⊢; linarith [hξ.2]⟩
    have hint_le : ∫ ξ in (-c - ε)..(-c + ε), ψ ξ / (1 + ξ) ≤ (2 * ε) * B' := by
      have hi : IntervalIntegrable (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) volume (-c - ε) (-c + ε) :=
        (hcont0.mono hsub_icc).intervalIntegrable_of_Icc hab'.le
      have hmono := intervalIntegral.integral_mono_on hab'.le hi
        (intervalIntegrable_const (c := B'))
        fun ξ hξ ↦ (le_trans (le_abs_self _) (hB ξ (hsub_icc hξ))).trans (le_max_left B 1)
      calc ∫ ξ in (-c - ε)..(-c + ε), ψ ξ / (1 + ξ)
          ≤ ∫ _ in (-c - ε)..(-c + ε), B' := hmono
        _ = (2 * ε) * B' := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmem : c ∈ Ioo (-(-c + ε)) (-(-c - ε)) := ⟨by linarith, by linarith⟩
    have hmono_c : ρ.real {c} ≤ ρ.real (Ioo (-(-c + ε)) (-(-c - ε))) :=
      measureReal_mono (singleton_subset_iff.mpr hmem) (measure_ne_top ρ _)
    have hnn_atoms : 0 ≤ (ρ.real {-(-c + ε)} + ρ.real {-(-c - ε)}) / 2 := by positivity
    linarith [show 2 * ε * B' ≤ ρ.real {c} / 4 by
      rw [mul_assoc]; linarith [(le_div_iff₀ (by positivity)).mp hε_b]]
  have hinterval_pure : ∀ a b : ℝ, 0 < a → a < b →
      ρ.real (Ioo (-b) (-a)) = ∫ ξ in a..b, ψ ξ / (1 + ξ) := by
    intro a b ha hab
    have h1 := hinterval a b ha hab
    simp only [measureReal_def, hρ_atom (-b) (by linarith), hρ_atom (-a) (by linarith),
      ENNReal.toReal_zero, add_zero, zero_div] at h1
    simpa [measureReal_def] using h1
  let ψ₀ : ℝ → ℝ := extendZeroIoi ψ
  have hψ₀_meas : Measurable ψ₀ := measurable_extendZeroIoi hψ_cont
  have hψ₀_eq : ∀ ξ : ℝ, 0 < ξ → ψ₀ ξ = ψ ξ := fun _ hξ ↦ extendZeroIoi_eq hξ
  let ψw₀ : ℝ → ℝ := extendZeroIoi (fun ξ ↦ ψ ξ / (1 + ξ))
  have hψw₀_cont : ContinuousOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Ioi 0) :=
    hψ_cont.div (continuousOn_const.add continuousOn_id) fun ξ hξ ↦ by linarith [mem_Ioi.mp hξ]
  have hψw₀_meas : Measurable ψw₀ := measurable_extendZeroIoi hψw₀_cont
  have hψw₀_eq : ∀ ξ : ℝ, 0 < ξ → ψw₀ ξ = ψ ξ / (1 + ξ) :=
    fun _ hξ ↦ extendZeroIoi_eq hξ
  have hψ_w_int : IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Ioi 0) := by
    let g : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (ψw₀ ξ)
    have hg_meas : Measurable g := hψw₀_meas.ennreal_ofReal
    let S : ℕ → Set ℝ := fun n ↦ Ioo ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ)
    have hS_mono : Monotone S := fun m n hmn ξ hξ ↦
      ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) (by gcongr)) hξ.1,
        lt_of_lt_of_le hξ.2 (by gcongr)⟩
    have hS_union : (⋃ n : ℕ, S n) = Ioi 0 := by
      ext ξ; simp only [mem_iUnion, S, mem_Ioo, mem_Ioi]
      refine ⟨fun ⟨n, h1, _⟩ ↦ lt_trans (by positivity) h1, fun hξ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max ξ ξ⁻¹)
      refine ⟨n, ?_, ?_⟩
      · have h1 : ξ⁻¹ < (n : ℝ) + 2 := (max_lt_iff.mp hn).2.trans (by linarith)
        calc (n + 2 : ℝ)⁻¹ < (ξ⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hξ) h1
          _ = ξ := inv_inv ξ
      · exact (max_lt_iff.mp hn).1.trans (by linarith)
    have hlint_bd : ∀ n : ℕ, ∫⁻ ξ in S n, g ξ ≤ ENNReal.ofReal (ρ.real univ) := by
      intro n
      set a : ℝ := (n + 2 : ℝ)⁻¹
      set b : ℝ := (n : ℝ) + 2
      have ha : 0 < a := by dsimp [a]; positivity
      have hab : a < b := by
        dsimp [a, b]
        calc (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)])
          _ < (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
      have hcont_S : ContinuousOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Icc a b) :=
        (hψ_cont.mono fun ξ (hξ : ξ ∈ Icc a b) ↦ lt_of_lt_of_le ha hξ.1).div (by fun_prop)
          fun ξ hξ ↦ by linarith [hξ.1, ha]
      have hint_S : IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Ioo a b) :=
        (hcont_S.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hnn_S : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun ξ : ℝ ↦ ψ ξ / (1 + ξ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
        exact div_nonneg (hψ_nonneg ξ (ha.trans hξ.1)) (by linarith [ha.trans hξ.1])
      have hg_eq : ∫⁻ ξ in S n, g ξ = ∫⁻ ξ in Ioo a b, ENNReal.ofReal (ψ ξ / (1 + ξ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun ξ (hξ : ξ ∈ Ioo a b) ↦ ?_
        dsimp [g]
        rw [hψw₀_eq ξ (ha.trans hξ.1)]
      rw [hg_eq, ← ofReal_integral_eq_lintegral_ofReal hint_S hnn_S,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hab.le, ← hinterval_pure a b ha hab]
      exact ENNReal.ofReal_le_ofReal (measureReal_mono (subset_univ _) (measure_ne_top ρ _))
    have hlint_top : ∫⁻ ξ in Ioi (0 : ℝ), g ξ < ⊤ := by
      have hsup : ∫⁻ ξ in Ioi (0 : ℝ), g ξ = ⨆ n : ℕ, ∫⁻ ξ in S n, g ξ := by
        rw [← hS_union]
        exact setLIntegral_iUnion_of_directed g hS_mono.directed_le
      rw [hsup]
      exact (iSup_le hlint_bd).trans_lt ENNReal.ofReal_lt_top
    have haesm :
        AEStronglyMeasurable (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (volume.restrict (Ioi 0)) :=
      hψw₀_cont.aestronglyMeasurable measurableSet_Ioi
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ?_]
    · have hcongr : ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal (ψ ξ / (1 + ξ)) =
          ∫⁻ ξ in Ioi (0 : ℝ), g ξ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
        dsimp [g]; rw [hψw₀_eq ξ hξ]
      rwa [hcongr]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
      exact div_nonneg (hψ_nonneg ξ hξ) (by linarith)
  let ν₀ : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ ↦ ENNReal.ofReal (ψw₀ ξ))
  have hν₀_fin : IsFiniteMeasure ν₀ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    have hint_ψw₀ : IntegrableOn ψw₀ (Ioi 0) :=
      hψ_w_int.congr_fun (fun ξ (hξ : 0 < ξ) ↦ (hψw₀_eq ξ hξ).symm) measurableSet_Ioi
    exact hint_ψw₀.hasFiniteIntegral
  let ρ₀ : Measure ℝ := ν₀.map (fun ξ : ℝ ↦ -ξ)
  have hρ₀_fin : IsFiniteMeasure ρ₀ :=
    ⟨by
      rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ]
      exact hν₀_fin.measure_univ_lt_top⟩
  have hρ₀_Ici : ρ₀ (Ici 0) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ici,
      withDensity_apply _ (measurable_neg measurableSet_Ici)]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply (measurable_neg measurableSet_Ici)]
    have hdisj : ((fun ξ : ℝ ↦ -ξ) ⁻¹' Ici 0) ∩ Ioi 0 = ∅ := by
      ext ξ; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    rw [hdisj, measure_empty]
  have hρ₀_atom : ∀ c : ℝ, c < 0 → ρ₀ {c} = 0 := by
    intro c _
    rw [Measure.map_apply measurable_neg (measurableSet_singleton c),
      withDensity_apply _ (measurable_neg (measurableSet_singleton c))]
    refine setLIntegral_measure_zero _ _ ?_
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' {c} = {-c} := by
      ext ξ; simp
    rw [hpre, Measure.restrict_apply (measurableSet_singleton (-c)),
      measure_mono_null inter_subset_left]
    simp
  have hρ₀_Ioo :
      ∀ a b : ℝ, 0 < a → a < b → ρ₀.real (Ioo (-b) (-a)) = ∫ ξ in a..b, ψ ξ / (1 + ξ) := by
    intro a b ha hab
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo (-b) (-a) = Ioo a b := by
      ext ξ; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioo, hpre,
      withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun ξ : ℝ ↦ ψ ξ / (1 + ξ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      exact div_nonneg (hψ_nonneg ξ (ha.trans hξ.1)) (by linarith [ha.trans hξ.1])
    have hint_ab : IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (1 + ξ)) (Ioo a b) :=
      hψ_w_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
    have hlin_eq : ∫⁻ ξ in Ioo a b, ENNReal.ofReal (ψw₀ ξ) =
        ∫⁻ ξ in Ioo a b, ENNReal.ofReal (ψ ξ / (1 + ξ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun ξ (hξ : ξ ∈ Ioo a b) ↦ by
        rw [hψw₀_eq ξ (ha.trans hξ.1)]
    rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hint_ab hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab.le]
  have hρ_eq_ρ₀ : ρ = ρ₀ := by
    refine Measure.ext_of_Iic ρ ρ₀ fun y ↦ ?_
    have hIoo_eq : ∀ a b : ℝ, 0 < a → a < b → ρ (Ioo (-b) (-a)) = ρ₀ (Ioo (-b) (-a)) := by
      intro a b ha hab
      have h1 := (hinterval_pure a b ha hab).trans (hρ₀_Ioo a b ha hab).symm
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ _) (measure_ne_top ρ₀ _)] at h1
    have hIio_zero : ρ (Iio 0) = ρ₀ (Iio 0) := by
      let T : ℕ → Set ℝ := fun n ↦ Ioo (-(n + 2 : ℝ)) (-((n + 2 : ℝ)⁻¹))
      have hT_mono : Monotone T := fun m n hmn x hx ↦
        ⟨lt_of_le_of_lt (by gcongr) hx.1, lt_of_lt_of_le hx.2 (by gcongr)⟩
      have hT_union : (⋃ n : ℕ, T n) = Iio 0 := by
        ext x; simp only [mem_iUnion, T, mem_Ioo, mem_Iio]
        refine ⟨fun ⟨n, _, h2⟩ ↦ lt_trans h2
          (neg_lt_zero.mpr (inv_pos.mpr (by positivity))), fun hx ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (max (-x) (-x)⁻¹)
        refine ⟨n, ?_, ?_⟩
        · have h1 : -x < (n : ℝ) + 2 := (max_lt_iff.mp hn).1.trans (by linarith)
          linarith
        · have h2 : (-x)⁻¹ < (n : ℝ) + 2 := (max_lt_iff.mp hn).2.trans (by linarith)
          have h3 : (n + 2 : ℝ)⁻¹ < -x := by
            calc (n + 2 : ℝ)⁻¹ < ((-x)⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr (by linarith)) h2
              _ = -x := inv_inv (-x)
          linarith
      rw [← hT_union, hT_mono.measure_iUnion, hT_mono.measure_iUnion]
      congr 1; ext n
      exact hIoo_eq ((n + 2 : ℝ)⁻¹) (n + 2 : ℝ) (by positivity)
        (lt_trans (inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)]))
          (by linarith [n.cast_nonneg (α := ℝ)]))
    rcases le_or_gt 0 y with hy | hy
    · have hy_eq : ∀ (m : Measure ℝ), m (Ici 0) = 0 → m (Iic y) = m (Iio 0) := fun m hm ↦ by
        have hsub : Iio (0 : ℝ) ⊆ Iic y := fun x hx ↦ le_trans hx.le hy
        have hdiff : Iic y ⊆ Iio 0 ∪ Ici 0 := fun x _ ↦ lt_or_ge x 0
        exact le_antisymm
          ((measure_mono hdiff).trans ((measure_union_le _ _).trans (by rw [hm, add_zero])))
          (measure_mono hsub)
      rw [hy_eq ρ hρ_Ici, hy_eq ρ₀ hρ₀_Ici, hIio_zero]
    · have hy_iio : ∀ (m : Measure ℝ), m {y} = 0 → m (Iic y) = m (Iio y) := fun m hm ↦ by
        rw [← Iio_union_right]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hm, add_zero]))
          (measure_mono subset_union_left)
      rw [hy_iio ρ (hρ_atom y hy), hy_iio ρ₀ (hρ₀_atom y hy)]
      let U : ℕ → Set ℝ := fun n ↦ Ioo (-(-y + (n : ℝ) + 1)) (-(-y))
      have hU_mono : Monotone U := fun m n hmn x hx ↦
        ⟨lt_of_le_of_lt (by gcongr) hx.1, hx.2⟩
      have hU_union : (⋃ n : ℕ, U n) = Iio y := by
        ext x; simp only [mem_iUnion, U, mem_Ioo, mem_Iio, neg_neg]
        refine ⟨fun ⟨_, _, h2⟩ ↦ h2, fun hx ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
        exact ⟨n, by linarith, hx⟩
      rw [← hU_union, hU_mono.measure_iUnion, hU_mono.measure_iUnion]
      congr 1; ext n
      exact hIoo_eq (-y) (-y + (n : ℝ) + 1) (by linarith)
        (by linarith [n.cast_nonneg (α := ℝ)])
  have hf_int_eq : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (t + ξ)) (Ioi 0) ∧
        f t = ∫ ξ in Ioi (0 : ℝ), ψ ξ / (t + ξ) := by
    intro t ht
    let φ : ℝ → ℝ := fun y ↦ (1 + ((-y).toNNReal : ℝ)) / (t + ((-y).toNNReal : ℝ))
    have htoNN : Continuous (fun y : ℝ ↦ ((-y).toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_neg)
    have hφ_cont : Continuous φ :=
      (continuous_const.add htoNN).div (continuous_const.add htoNN) fun y ↦ by
        linarith [NNReal.coe_nonneg (-y).toNNReal]
    have hφ_int_ρ₀ : Integrable φ ρ₀ :=
      (integrable_const (max 1 t⁻¹)).mono' hφ_cont.aestronglyMeasurable
        (.of_forall fun y ↦ ofReal_toNNReal_div_add ht y)
    have hφ_int_ρ : Integrable φ ρ := hρ_eq_ρ₀ ▸ hφ_int_ρ₀
    have hφ_int_ν₀ : Integrable (fun ξ : ℝ ↦ φ (-ξ)) ν₀ :=
      (integrable_map_measure hφ_cont.aestronglyMeasurable measurable_neg.aemeasurable).mp
        hφ_int_ρ₀
    have hdens_meas : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (ψw₀ ξ)) := hψw₀_meas.ennreal_ofReal
    have hφ_int_ψ : IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (t + ξ)) (Ioi 0) := by
      have hsm : Integrable (fun ξ : ℝ ↦ (ENNReal.ofReal (ψw₀ ξ)).toReal • φ (-ξ))
          (volume.restrict (Ioi 0)) :=
        (integrable_withDensity_iff_integrable_smul' hdens_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hφ_int_ν₀
      refine Integrable.congr hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
      rw [smul_eq_mul, hψw₀_eq ξ hξ,
        ENNReal.toReal_ofReal (div_nonneg (hψ_nonneg ξ hξ) (by linarith))]
      dsimp [φ]
      rw [neg_neg, max_eq_left hξ.le]
      field_simp [(by linarith : 1 + ξ ≠ 0), (by linarith : t + ξ ≠ 0)]
    have hint_eq : ∫ y, φ y ∂ρ = ∫ y, φ y ∂ρ₀ := by rw [hρ_eq_ρ₀]
    have hLHS : ∫ y, φ y ∂ρ = f t := by
      rw [integral_map hneg_meas.aemeasurable hφ_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul hw_meas]
      rw [hμ.eq_div_add_add_integral_inv_add ht]
      simp only [NNReal.coe_zero, zero_div, zero_add]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [φ, negMap, neg_neg, Real.toNNReal_coe, NNReal.smul_def, smul_eq_mul, wNN,
        NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one]
      field_simp [(by linarith [x.coe_nonneg] : 1 + (x : ℝ) ≠ 0),
        (by linarith [x.coe_nonneg] : t + (x : ℝ) ≠ 0)]
    have hRHS : ∫ y, φ y ∂ρ₀ = ∫ ξ in Ioi (0 : ℝ), ψ ξ / (t + ξ) := by
      rw [integral_map measurable_neg.aemeasurable hφ_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
      rw [smul_eq_mul, hψw₀_eq ξ hξ,
        ENNReal.toReal_ofReal (div_nonneg (hψ_nonneg ξ hξ) (by linarith))]
      dsimp [φ]
      rw [neg_neg, max_eq_left hξ.le]
      field_simp [(by linarith : 1 + ξ ≠ 0), (by linarith : t + ξ ≠ 0)]
    exact ⟨hφ_int_ψ, hLHS.symm.trans (hint_eq.trans hRHS)⟩
  have hν_ψ_meas : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (ψ₀ ξ)) := hψ₀_meas.ennreal_ofReal
  have hμ₀_eq : μ₀ = ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun ξ ↦ ENNReal.ofReal (ψ₀ ξ))).map Real.toNNReal := by
    refine congrArg (Measure.map Real.toNNReal) (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    rw [hψ₀_eq ξ hξ]
  have hμ₀_zero : μ₀ {0} = 0 := by
    rw [Measure.map_apply continuous_real_toNNReal.measurable (measurableSet_singleton 0),
      withDensity_apply _ (continuous_real_toNNReal.measurable (measurableSet_singleton 0))]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply (continuous_real_toNNReal.measurable (measurableSet_singleton 0))]
    have hdisj : (Real.toNNReal ⁻¹' {0}) ∩ Ioi 0 = ∅ := by
      ext ξ; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi,
        Real.toNNReal_eq_zero, mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith
    rw [hdisj, measure_empty]
  have hμ₀_wt : Integrable TauCeti.stieltjesWeight μ₀ := by
    rw [hμ₀_eq, integrable_map_measure TauCeti.measurable_stieltjesWeight.aestronglyMeasurable
      continuous_real_toNNReal.measurable.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hν_ψ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hψ_w_int.congr_fun ?_ measurableSet_Ioi
    intro ξ (hξ : 0 < ξ)
    dsimp only
    rw [smul_eq_mul, hψ₀_eq ξ hξ, ENNReal.toReal_ofReal (hψ_nonneg ξ hξ), Function.comp_apply,
      TauCeti.stieltjesWeight_apply, Real.coe_toNNReal ξ hξ.le]
    ring
  have hμ₀_rep : TauCeti.RepresentsStieltjes μ₀ 0 0 f := by
    refine TauCeti.representsStieltjes_iff.mpr ⟨hμ₀_zero, hμ₀_wt, fun t ht ↦ ?_⟩
    simp only [NNReal.coe_zero, zero_div, zero_add]
    have hinv_cont : Continuous fun x : ℝ≥0 ↦ (t + (x : ℝ))⁻¹ :=
      (continuous_const.add NNReal.continuous_coe).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg ht x.coe_nonneg).ne'
    rw [hμ₀_eq, integral_map continuous_real_toNNReal.measurable.aemeasurable
        hinv_cont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hν_ψ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [(hf_int_eq t ht).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [smul_eq_mul, hψ₀_eq ξ hξ, ENNReal.toReal_ofReal (hψ_nonneg ξ hξ),
      Real.coe_toNNReal ξ hξ.le]
    ring
  exact ⟨hμ₀_rep, fun t ht ↦ (hf_int_eq t ht).1, fun t ht ↦ (hf_int_eq t ht).2⟩

end Real

end
