module

public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Ahlfors–Beurling Cauchy Transform Bound and Pólya's Area Inequality

This module establishes the sharp Ahlfors–Beurling uniform bound and analytic regularity properties
for the planar Cauchy transform `TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))` of finite-area
and compact planar sets, deduces the Alexander–Pólya area inequality
`Real.sqrt ((volume A).toReal / Real.pi) ≤ Complex.logCapacity A` for arbitrary bounded subsets of
`ℂ` together with its equality and strict-inequality witnesses, and proves that convergence to zero
in logarithmic capacity implies convergence to zero in planar Lebesgue measure, convergence in
measure (and probability on positive-measure bounded sets), and exclusion of nondegenerate
continuous curves, contrasted with an explicit typewriter sequence whose `limsup` fills `[0, 1]`.

## Main declarations

* `Complex.volume_toReal_le_sqrt_two_mul_integral_id`,
  `Complex.integrableOn_sub_inv_of_volume_ne_top`, `Complex.integral_norm_sub_inv_le`,
  `Complex.norm_cauchyTransform_indicator_one_le`.
* `Complex.continuous_cauchyTransform_indicator_one`,
  `Complex.differentiableOn_cauchyTransform_indicator_one_compl`,
  `Complex.tendsto_mul_cauchyTransform_indicator_one_cobounded`.
* `Complex.sqrt_div_pi_volume_le_logCapacity_of_isCompact`,
  `Complex.sqrt_div_pi_volume_le_logCapacity`,
  `Complex.volume_toReal_le_pi_mul_logCapacity_sq`,
  `Complex.volume_le_ofReal_pi_mul_logCapacity_sq`,
  `Complex.sqrt_div_pi_volume_eq_logCapacity_closedBall`,
  `Complex.volume_eq_zero_and_logCapacity_eq_one_Icc_zero_four`.
* `Complex.tendsto_volume_zero_of_tendsto_logCapacity_zero`,
  `Complex.tendstoInMeasure_of_tendsto_logCapacity_zero`,
  `Complex.tendstoInMeasure_probability_of_tendsto_logCapacity_zero`,
  `Complex.not_frequently_curve_subset_of_tendsto_logCapacity_zero`,
  `Complex.not_curve_subset_biInter_of_tendsto_logCapacity_zero`,
  `Complex.exists_typewriter_tendsto_logCapacity_zero_iInter_iUnion`.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Polynomial Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace Complex

/-! ### Part 1: Ahlfors–Beurling Cauchy-transform inequality and regularity -/

section AhlforsBeurling

private lemma volume_inter_Ioc_toReal_le_sqrt_two_mul_integral_id {S : Set ℝ}
    (hS : MeasurableSet S) (hpos : S ⊆ Set.Ioi (0 : ℝ))
    (hint : IntegrableOn id S volume) (R : ℝ) :
    (volume (S ∩ Set.Ioc 0 R)).toReal ≤ Real.sqrt (2 * ∫ r in S, r) := by
  set T : Set ℝ := S ∩ Set.Ioc 0 R
  have hT_meas : MeasurableSet T := hS.inter measurableSet_Ioc
  have hT_lt : volume T < ⊤ := (measure_mono inter_subset_right).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  let L : ℝ := (volume T).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hpt : ∀ r : ℝ,
      (Set.Ioc 0 L).indicator (fun x ↦ x - L) r ≤ T.indicator (fun x ↦ x - L) r := fun r ↦ by
    by_cases hrL : r ∈ Set.Ioc 0 L <;> by_cases hrT : r ∈ T
    · simp [hrL, hrT]
    · simp only [hrL, indicator_of_mem, hrT, not_false_eq_true, indicator_of_notMem]
      linarith [hrL.2]
    · simp only [hrL, not_false_eq_true, indicator_of_notMem, hrT, indicator_of_mem]
      have hgt : L < r := by by_contra hle; exact hrL ⟨hpos hrT.1, not_lt.mp hle⟩
      linarith
    · simp [hrL, hrT]
  have hc_sub : Continuous (fun x : ℝ ↦ x - L) := continuous_id.sub continuous_const
  have hint_Ioc : Integrable ((Set.Ioc 0 L).indicator (fun x ↦ x - L)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((hc_sub.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hint_T : Integrable (T.indicator (fun x ↦ x - L)) volume :=
    (integrable_indicator_iff hT_meas).mpr
      ((hc_sub.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R))).mono_set
        (inter_subset_right.trans Ioc_subset_Icc_self))
  have hle_int := integral_mono hint_Ioc hint_T hpt
  rw [integral_indicator measurableSet_Ioc, integral_indicator hT_meas] at hle_int
  have hIoc_val : ∫ x in Set.Ioc 0 L, (x - L) = -(L ^ 2 / 2) := by
    rw [← intervalIntegral.integral_of_le hL_nn]
    have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - L * t) (x - L) x :=
      fun x _ ↦ ((((hasDerivAt_id x).pow 2).div_const 2).sub
        ((hasDerivAt_id x).const_mul L)).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable 0 L)]; ring
  have hT_id : IntegrableOn (fun x : ℝ ↦ x) T volume := hint.mono_set inter_subset_left
  have hT_const : IntegrableOn (fun _ : ℝ ↦ L) T volume := integrableOn_const (hs := hT_lt.ne)
  have hT_val : ∫ x in T, (x - L) = (∫ x in T, x) - L ^ 2 := by
    rw [integral_sub hT_id hT_const, setIntegral_const, Measure.real_def, smul_eq_mul]
    change (∫ x in T, x) - L * L = (∫ x in T, x) - L ^ 2; ring
  have hT_le_S : ∫ x in T, x ≤ ∫ x in S, x :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem hS fun x hx ↦ le_of_lt (hpos hx))
        inter_subset_left.eventuallySubset
  rw [hIoc_val, hT_val] at hle_int
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **One-dimensional radial distribution inequality**: for any measurable subset
`S ⊆ Set.Ioi (0 : ℝ)` on which `id` is Lebesgue integrable,
`(volume S).toReal ≤ Real.sqrt (2 * ∫ r in S, r)`. -/
theorem volume_toReal_le_sqrt_two_mul_integral_id {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : S ⊆ Set.Ioi (0 : ℝ)) (hint : IntegrableOn id S volume) :
    (volume S).toReal ≤ Real.sqrt (2 * ∫ r in S, r) := by
  let B : ℝ := Real.sqrt (2 * ∫ r in S, r)
  have hmono : Monotone (fun n : ℕ ↦ S ∩ Set.Ioc 0 (n : ℝ)) := fun _ _ hmn ↦
    inter_subset_inter_right S (Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
  have hiUnion : (⋃ n : ℕ, S ∩ Set.Ioc 0 (n : ℝ)) = S := by
    ext r; simp only [mem_iUnion, mem_inter_iff, mem_Ioc]; constructor
    · rintro ⟨_, hrS, -⟩; exact hrS
    · intro hrS; obtain ⟨n, hn⟩ := exists_nat_ge r; exact ⟨n, hrS, hpos hrS, hn⟩
  have hvol_n : ∀ n : ℕ, volume (S ∩ Set.Ioc 0 (n : ℝ)) ≤ ENNReal.ofReal B := fun n ↦ by
    have hlt : volume (S ∩ Set.Ioc 0 (n : ℝ)) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal
      (volume_inter_Ioc_toReal_le_sqrt_two_mul_integral_id hS hpos hint n)
  have hvol_S : volume S ≤ ENNReal.ofReal B :=
    hiUnion ▸ le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) hvol_n
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- For any finite-measure subset `K ⊆ ℂ` and any pole `w : ℂ`, the Cauchy kernel
`z ↦ (w - z)⁻¹` is Lebesgue integrable on `K`. -/
theorem integrableOn_sub_inv_of_volume_ne_top {K : Set ℂ} (hvol : volume K ≠ ⊤) (w : ℂ) :
    IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹) K volume := by
  refine ⟨(measurable_const.sub measurable_id).inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [show ∀ z : ℂ, ‖(w - z)⁻¹‖ₑ = ‖(z - w)⁻¹‖ₑ from fun z ↦ by
    rw [show w - z = -(z - w) by ring, inv_neg, eNorm_neg]]
  exact (TauCeti.setLIntegral_enorm_sub_inv_le K w).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hvol.lt_top⟩)

private noncomputable def polarRaySet (K : Set ℂ) (w : ℂ) (θ : ℝ) : Set ℝ :=
  Set.Ioi (0 : ℝ) ∩ (fun r : ℝ ↦ Complex.polarCoord.symm (r, θ)) ⁻¹' ((fun z : ℂ ↦ w - z) ⁻¹' K)

private lemma polarRaySet_setup {K : Set ℂ} (hK : MeasurableSet K) (hvol : volume K ≠ ⊤)
    (w : ℂ) :
    (∀ θ, MeasurableSet (polarRaySet K w θ)) ∧
      IntegrableOn (fun θ : ℝ ↦ ∫ r in polarRaySet K w θ, r)
        (Set.Ioo (-Real.pi) Real.pi) volume ∧
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in polarRaySet K w θ, r) = (volume K).toReal ∧
      (∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        (volume (polarRaySet K w θ)).toReal ≤ Real.sqrt (2 * ∫ r in polarRaySet K w θ, r)) := by
  let E : Set ℂ := (fun z : ℂ ↦ w - z) ⁻¹' K
  let P : Set (ℝ × ℝ) := Complex.polarCoord.symm ⁻¹' E
  have hE : MeasurableSet E := (measurable_const.sub measurable_id) hK
  have hcont_symm : Continuous Complex.polarCoord.symm := by
    rw [funext Complex.polarCoord_symm_apply]; fun_prop
  have hP : MeasurableSet P := hcont_symm.measurable hE
  have hS_meas : ∀ θ, MeasurableSet (polarRaySet K w θ) := fun θ ↦
    measurableSet_Ioi.inter ((measurable_id.prodMk measurable_const) hP)
  have hvolE : volume E = volume K :=
    (volume.measurePreserving_sub_left w).measure_preimage hK.nullMeasurableSet
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hprod : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
  have hint_Pr : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * P.indicator (1 : ℝ × ℝ → ℝ) p)
      polarCoord.target volume := by
    refine ⟨(measurable_fst.mul (measurable_const.indicator hP)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlin := Complex.lintegral_comp_polarCoord_symm (E.indicator (1 : ℂ → ℝ≥0∞))
    have hcongr : ∫⁻ p in polarCoord.target, ‖p.1 * P.indicator (1 : ℝ × ℝ → ℝ) p‖ₑ =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • E.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) := by
      refine setLIntegral_congr_fun htarget_meas fun p hp ↦ ?_
      by_cases hpP : p ∈ P
      · have hpE : Complex.polarCoord.symm p ∈ E := hpP
        rw [indicator_of_mem hpP, indicator_of_mem hpE, Pi.one_apply, mul_one, Pi.one_apply,
          smul_eq_mul, mul_one, Real.eNorm_eq_ofReal hp.1.le]
      · have hpE : Complex.polarCoord.symm p ∉ E := hpP
        rw [indicator_of_notMem hpP, indicator_of_notMem hpE]; simp
    rw [hcongr, hlin, lintegral_indicator_one hE, hvolE]; exact hvol.lt_top
  have hPr_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * P.indicator (1 : ℝ × ℝ → ℝ) p)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by rwa [← hprod]
  have hS_eq : ∀ θ : ℝ, EqOn (fun r : ℝ ↦ r * P.indicator (1 : ℝ × ℝ → ℝ) (r, θ))
      ((polarRaySet K w θ).indicator id) (Set.Ioi (0 : ℝ)) := fun θ r hr ↦ by
    dsimp only
    by_cases hrP : (r, θ) ∈ P
    · rw [indicator_of_mem hrP, indicator_of_mem (⟨hr, hrP⟩ : r ∈ polarRaySet K w θ)]; simp
    · rw [indicator_of_notMem hrP, indicator_of_notMem (fun h : r ∈ polarRaySet K w θ ↦ hrP h.2)]
      simp
  have hray_eq : ∀ θ : ℝ, (∫ r in Set.Ioi (0 : ℝ), r * P.indicator (1 : ℝ × ℝ → ℝ) (r, θ)) =
      ∫ r in polarRaySet K w θ, r := fun θ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (hS_eq θ),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
        indicator_of_notMem (fun h : r ∈ polarRaySet K w θ ↦ hr h.1) _,
      integral_indicator (hS_meas θ)]; rfl
  have hint_A : IntegrableOn (fun θ : ℝ ↦ ∫ r in polarRaySet K w θ, r)
      (Set.Ioo (-Real.pi) Real.pi) volume := by
    simpa only [IntegrableOn, hray_eq] using hPr_prod.integral_prod_right
  have hA_val : (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in polarRaySet K w θ, r) =
      (volume K).toReal := by
    calc
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in polarRaySet K w θ, r)
          = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              ∫ r in Set.Ioi (0 : ℝ), r * P.indicator (1 : ℝ × ℝ → ℝ) (r, θ) := by
            simp_rw [hray_eq]
      _ = ∫ p in polarCoord.target, p.1 * P.indicator (1 : ℝ × ℝ → ℝ) p := by
            rw [hprod, integral_prod_symm _ hPr_prod]
      _ = ∫ p in polarCoord.target,
            p.1 • E.indicator (1 : ℂ → ℝ) (Complex.polarCoord.symm p) := by
            refine setIntegral_congr_fun htarget_meas fun p _ ↦ ?_
            by_cases hpP : p ∈ P
            · have hpE : Complex.polarCoord.symm p ∈ E := hpP
              rw [indicator_of_mem hpP, indicator_of_mem hpE, Pi.one_apply, mul_one,
                Pi.one_apply, smul_eq_mul, mul_one]
            · have hpE : Complex.polarCoord.symm p ∉ E := hpP
              rw [indicator_of_notMem hpP, indicator_of_notMem hpE, mul_zero, smul_zero]
      _ = ∫ z : ℂ, E.indicator (1 : ℂ → ℝ) z :=
            Complex.integral_comp_polarCoord_symm (E.indicator (1 : ℂ → ℝ))
      _ = (volume K).toReal := by
            rw [integral_indicator_one hE, Measure.real_def, hvolE]
  have hae_ray : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      (volume (polarRaySet K w θ)).toReal ≤ Real.sqrt (2 * ∫ r in polarRaySet K w θ, r) := by
    filter_upwards [hPr_prod.prod_left_ae] with θ hθ_int
    have h1 : IntegrableOn ((polarRaySet K w θ).indicator id) (Set.Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun hθ_int (hS_eq θ) measurableSet_Ioi
    have h2 : Integrable ((polarRaySet K w θ).indicator id) volume :=
      h1.integrable_of_ae_notMem_eq_zero (Eventually.of_forall fun r hr ↦
        indicator_of_notMem (fun h : r ∈ polarRaySet K w θ ↦ hr h.1) _)
    exact volume_toReal_le_sqrt_two_mul_integral_id (hS_meas θ) inter_subset_left
      ((integrable_indicator_iff (hS_meas θ)).mp h2)
  exact ⟨hS_meas, hint_A, hA_val, hae_ray⟩

private lemma polarRaySet_weighted {K : Set ℂ} (hK : MeasurableSet K) (hvol : volume K ≠ ⊤)
    (w : ℂ) {φ : ℂ → ℝ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_le : ∀ θ, |ψ θ| ≤ 1)
    (hφψ : ∀ p ∈ polarCoord.target, p.1 * φ (Complex.polarCoord.symm p) = ψ p.2) :
    IntegrableOn (fun θ : ℝ ↦ ψ θ * (volume (polarRaySet K w θ)).toReal)
      (Set.Ioo (-Real.pi) Real.pi) volume ∧
    (∫ z in K, φ (w - z)) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ψ θ * (volume (polarRaySet K w θ)).toReal := by
  let E : Set ℂ := (fun z : ℂ ↦ w - z) ⁻¹' K
  let P : Set (ℝ × ℝ) := Complex.polarCoord.symm ⁻¹' E
  have hE : MeasurableSet E := (measurable_const.sub measurable_id) hK
  have hcont_symm : Continuous Complex.polarCoord.symm := by
    rw [funext Complex.polarCoord_symm_apply]; fun_prop
  have hP : MeasurableSet P := hcont_symm.measurable hE
  have hvolE_ne : volume E ≠ ⊤ :=
    ((volume.measurePreserving_sub_left w).measure_preimage hK.nullMeasurableSet).trans_ne hvol
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hprod : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
  have hint_P1 : IntegrableOn (P.indicator (1 : ℝ × ℝ → ℝ)) polarCoord.target volume := by
    refine ⟨(measurable_const.indicator hP).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlin := Complex.lintegral_comp_polarCoord_symm (E.indicator (fun z : ℂ ↦ ‖z⁻¹‖ₑ))
    have hcongr : ∫⁻ p in polarCoord.target, ‖P.indicator (1 : ℝ × ℝ → ℝ) p‖ₑ =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • E.indicator (fun z : ℂ ↦ ‖z⁻¹‖ₑ) (Complex.polarCoord.symm p) := by
      refine setLIntegral_congr_fun htarget_meas fun p hp ↦ ?_
      by_cases hpP : p ∈ P
      · have hpE : Complex.polarCoord.symm p ∈ E := hpP
        rw [indicator_of_mem hpP, indicator_of_mem hpE, Pi.one_apply, eNorm_one, smul_eq_mul,
          ← ofReal_norm, norm_inv, Complex.norm_polarCoord_symm, abs_of_pos hp.1,
          ← ENNReal.ofReal_mul hp.1.le, mul_inv_cancel₀ hp.1.ne', ENNReal.ofReal_one]
      · have hpE : Complex.polarCoord.symm p ∉ E := hpP
        rw [indicator_of_notMem hpP, indicator_of_notMem hpE]; simp
    rw [hcongr, hlin, lintegral_indicator hE]
    simpa [HasFiniteIntegral] using (integrableOn_sub_inv_of_volume_ne_top hvolE_ne 0).2
  let G : ℝ × ℝ → ℝ := P.indicator (fun q ↦ ψ q.2)
  have hint_G : IntegrableOn G polarCoord.target volume := by
    refine hint_P1.mono'
      (((hψ_cont.comp continuous_snd).measurable.indicator hP).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    by_cases hpP : p ∈ P
    · rw [indicator_of_mem hpP, indicator_of_mem hpP, Pi.one_apply, Real.norm_eq_abs]
      exact hψ_le p.2
    · rw [indicator_of_notMem hpP, indicator_of_notMem hpP, norm_zero]
  have hG_prod : Integrable G
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by rwa [← hprod]
  have hG_ray : ∀ θ : ℝ,
      (∫ r in Set.Ioi (0 : ℝ), G (r, θ)) = ψ θ * (volume (polarRaySet K w θ)).toReal := fun θ ↦ by
    have hSθ : MeasurableSet (polarRaySet K w θ) :=
      measurableSet_Ioi.inter ((measurable_id.prodMk measurable_const) hP)
    have hcongr : EqOn (fun r : ℝ ↦ G (r, θ))
        (fun r : ℝ ↦ ψ θ * (polarRaySet K w θ).indicator (1 : ℝ → ℝ) r) (Set.Ioi 0) :=
      fun r hr ↦ by
        dsimp only [G]
        by_cases hrP : (r, θ) ∈ P
        · rw [indicator_of_mem hrP, indicator_of_mem (⟨hr, hrP⟩ : r ∈ polarRaySet K w θ)]; simp
        · rw [indicator_of_notMem hrP,
            indicator_of_notMem (fun h : r ∈ polarRaySet K w θ ↦ hrP h.2)]; simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
        indicator_of_notMem (fun h : r ∈ polarRaySet K w θ ↦ hr h.1) _,
      integral_indicator_one hSθ, Measure.real_def]
  refine ⟨by simpa only [IntegrableOn, hG_ray] using hG_prod.integral_prod_right, ?_⟩
  calc
    (∫ z in K, φ (w - z)) = ∫ z : ℂ, K.indicator (fun y ↦ φ (w - y)) z :=
      (integral_indicator hK).symm
    _ = ∫ z : ℂ, K.indicator (fun y ↦ φ (w - y)) (w - z) :=
      (integral_sub_left_eq_self _ volume w).symm
    _ = ∫ z : ℂ, E.indicator φ z := by
      congr 1; ext z
      by_cases hz : w - z ∈ K
      · have hzE : z ∈ E := hz
        rw [indicator_of_mem hz, indicator_of_mem hzE, sub_sub_cancel]
      · have hzE : z ∉ E := hz
        rw [indicator_of_notMem hz, indicator_of_notMem hzE]
    _ = ∫ p in polarCoord.target, p.1 • E.indicator φ (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, G p := by
      refine setIntegral_congr_fun htarget_meas fun p hp ↦ ?_
      dsimp only [G]
      by_cases hpP : p ∈ P
      · have hpE : Complex.polarCoord.symm p ∈ E := hpP
        rw [indicator_of_mem hpE, indicator_of_mem hpP, smul_eq_mul, hφψ p hp]
      · have hpE : Complex.polarCoord.symm p ∉ E := hpP
        rw [indicator_of_notMem hpE, indicator_of_notMem hpP, smul_zero]
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioi (0 : ℝ), G (r, θ) := by
      rw [hprod, integral_prod_symm _ hG_prod]
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi, ψ θ * (volume (polarRaySet K w θ)).toReal := by
      simp_rw [hG_ray]

/-- **Radial Cauchy-kernel norm bound**: for any finite-measure measurable set `K ⊆ ℂ` and any
`w : ℂ`, `∫ z in K, ‖(w - z)⁻¹‖ ≤ 2 * Real.sqrt (Real.pi * (volume K).toReal)`. -/
theorem integral_norm_sub_inv_le {K : Set ℂ} (hK : MeasurableSet K) (hvol : volume K ≠ ⊤)
    (w : ℂ) :
    ∫ z in K, ‖(w - z)⁻¹‖ ≤ 2 * Real.sqrt (Real.pi * (volume K).toReal) := by
  let V : ℝ := (volume K).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ V) with hV0 | hV_pos
  · have hvol0 : volume K = 0 :=
      ((ENNReal.toReal_eq_zero_iff (volume K)).mp hV0.symm).resolve_right hvol
    rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]; positivity
  · obtain ⟨hS_meas, hint_A, hA_val, hae_ray⟩ := polarRaySet_setup hK hvol w
    obtain ⟨hint_lhs, hpolar_eq⟩ := polarRaySet_weighted hK hvol w (φ := fun z ↦ ‖z⁻¹‖)
      (ψ := fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num) fun p hp ↦ by
        rw [norm_inv, Complex.norm_polarCoord_symm, abs_of_pos hp.1, mul_inv_cancel₀ hp.1.ne']
    simp only [one_mul] at hint_lhs hpolar_eq
    let s : ℝ := Real.sqrt (Real.pi * V)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hV_pos)
    let c : ℝ := V / s
    have hc_pos : 0 < c := div_pos hV_pos hs_pos
    have hIoo_lt : volume (Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hint_rhs : IntegrableOn (fun θ : ℝ ↦ (∫ r in polarRaySet K w θ, r) / c + c / 2)
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      (hint_A.div_const c).add (integrableOn_const (hs := hIoo_lt.ne))
    have hae_le : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        (volume (polarRaySet K w θ)).toReal ≤ (∫ r in polarRaySet K w θ, r) / c + c / 2 := by
      filter_upwards [hae_ray] with θ hθ
      have hA_nn : 0 ≤ ∫ r in polarRaySet K w θ, r :=
        setIntegral_nonneg (hS_meas θ) fun r hr ↦ le_of_lt hr.1
      let u : ℝ := Real.sqrt (2 * ∫ r in polarRaySet K w θ, r)
      have hu_sq : u ^ 2 = 2 * ∫ r in polarRaySet K w θ, r := Real.sq_sqrt (by positivity)
      have hamgm : 2 * c * u ≤ u ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (u - c)]
      have hdiv : u ≤ (∫ r in polarRaySet K w θ, r) / c + c / 2 := by
        rw [div_add_div _ _ hc_pos.ne' two_ne_zero, le_div_iff₀ (by positivity)]
        linarith [hu_sq]
      exact hθ.trans hdiv
    rw [hpolar_eq]
    calc
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, (volume (polarRaySet K w θ)).toReal)
          ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              ((∫ r in polarRaySet K w θ, r) / c + c / 2) :=
        integral_mono_ae hint_lhs hint_rhs hae_le
      _ = V / c + (2 * Real.pi) * (c / 2) := by
        rw [integral_add (hint_A.div_const c) (integrableOn_const (hs := hIoo_lt.ne)),
          integral_div, hA_val, setIntegral_const, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
        change V / c + (Real.pi - -Real.pi) * (c / 2) = V / c + 2 * Real.pi * (c / 2)
        ring
      _ = 2 * s := by
        have hs_sq : s ^ 2 = Real.pi * V := Real.sq_sqrt (by positivity)
        have hV_ne : V ≠ 0 := hV_pos.ne'
        change V / (V / s) + 2 * Real.pi * ((V / s) / 2) = 2 * s
        field_simp [hV_ne, hs_pos.ne']
        nlinarith [hs_sq]

private lemma integral_Ioo_max_zero_cos_add_sq (β : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, (max 0 (Real.cos (β + θ))) ^ 2) = Real.pi / 2 := by
  let h : ℝ → ℝ := fun φ ↦ (max 0 (Real.cos φ)) ^ 2
  have hh_cont : Continuous h := by fun_prop
  have hh_per : Function.Periodic h (2 * Real.pi) := fun φ ↦ by dsimp [h]; rw [Real.cos_add_two_pi]
  have h1 : (∫ θ in Set.Ioo (-Real.pi) Real.pi, h (β + θ)) = ∫ φ in (-Real.pi)..Real.pi, h φ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_comp_add_left h β]
    convert hh_per.intervalIntegral_add_eq (β - Real.pi) (-Real.pi) using 2 <;> ring
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (-Real.pi) 0) (hh_cont.intervalIntegrable 0 Real.pi)]
  have hsub : (∫ φ in (-Real.pi)..(0 : ℝ), h φ) = ∫ ψ in (0 : ℝ)..Real.pi, h (ψ - Real.pi) := by
    simp [intervalIntegral.integral_comp_sub_right h Real.pi]
  rw [hsub, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi) (hh_cont.intervalIntegrable 0 Real.pi)]
  have hsum : ∀ ψ : ℝ, h (ψ - Real.pi) + h ψ = (Real.cos ψ) ^ 2 := fun ψ ↦ by
    dsimp [h]; rw [Real.cos_sub_pi]
    rcases le_total 0 (Real.cos ψ) with hc | hc
    · rw [max_eq_right hc, max_eq_left (neg_nonpos.mpr hc)]; ring
    · rw [max_eq_left hc, max_eq_right (neg_nonneg.mpr hc)]; ring
  simp_rw [hsum]
  have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * t) / 4) ((Real.cos ψ) ^ 2) ψ := fun ψ _ ↦
    (((hasDerivAt_id ψ).div_const 2).add
      ((((hasDerivAt_id ψ).const_mul 2).sin).div_const 4)).congr_deriv
      (by rw [id_eq, Real.cos_two_mul ψ]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi), Real.sin_two_pi]; norm_num

private lemma cauchyTransform_indicator_one_eq {K : Set ℂ} (hK : MeasurableSet K) (w : ℂ) :
    TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w =
      (Real.pi : ℂ)⁻¹ • ∫ z in K, (w - z)⁻¹ := by
  rw [TauCeti.cauchyTransform_apply]
  simp_rw [show ∀ z : ℂ, (w - z)⁻¹ • K.indicator (1 : ℂ → ℂ) z =
    K.indicator (fun z ↦ (w - z)⁻¹) z from fun z ↦ by by_cases hz : z ∈ K <;> simp [hz]]
  rw [integral_indicator hK]

/-- **Sharp Ahlfors–Beurling Cauchy-transform inequality**: for any finite-measure measurable set
`K ⊆ ℂ` and every `w : ℂ`,
`‖TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w‖ ≤ Real.sqrt ((volume K).toReal / Real.pi)`.
-/
theorem norm_cauchyTransform_indicator_one_le {K : Set ℂ} (hK : MeasurableSet K)
    (hvol : volume K ≠ ⊤) (w : ℂ) :
    ‖TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w‖ ≤
      Real.sqrt ((volume K).toReal / Real.pi) := by
  let Iw : ℂ := ∫ z in K, (w - z)⁻¹
  let V : ℝ := (volume K).toReal
  suffices hIw : ‖Iw‖ ≤ Real.sqrt (Real.pi * V) by
    rw [cauchyTransform_indicator_one_eq hK w, norm_smul, norm_inv, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc
      Real.pi⁻¹ * ‖Iw‖ ≤ Real.pi⁻¹ * Real.sqrt (Real.pi * V) :=
        mul_le_mul_of_nonneg_left hIw (inv_nonneg.mpr Real.pi_pos.le)
      _ = Real.sqrt ((Real.pi⁻¹) ^ 2) * Real.sqrt (Real.pi * V) := by
        rw [Real.sqrt_sq (inv_nonneg.mpr Real.pi_pos.le)]
      _ = Real.sqrt (V / Real.pi) := by
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [Real.pi_ne_zero]
  rcases eq_or_ne Iw 0 with hIw0 | hIw_ne
  · rw [hIw0, norm_zero]; exact Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ V) with hV0 | hV_pos
  · have hvol0 : volume K = 0 :=
      ((ENNReal.toReal_eq_zero_iff (volume K)).mp hV0.symm).resolve_right hvol
    dsimp only [Iw]; rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure, norm_zero]
    exact Real.sqrt_nonneg _
  · obtain ⟨hS_meas, hint_A, hA_val, hae_ray⟩ := polarRaySet_setup hK hvol w
    let β : ℝ := Complex.arg Iw
    let u : ℂ := (Real.cos β : ℂ) - (Real.sin β : ℂ) * Complex.I
    have hu_Iw : (u * Iw).re = ‖Iw‖ := by
      have hmul : u * Iw = (‖Iw‖ : ℂ) := by
        conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I Iw, ← ofReal_cos, ← ofReal_sin]
        dsimp only [u, β]
        calc
          ((Real.cos (arg Iw) : ℂ) - (Real.sin (arg Iw) : ℂ) * I) *
              ((‖Iw‖ : ℂ) * ((Real.cos (arg Iw) : ℂ) + (Real.sin (arg Iw) : ℂ) * I))
              = (‖Iw‖ : ℂ) *
                  ((Real.cos (arg Iw) : ℂ) ^ 2 - (Real.sin (arg Iw) : ℂ) ^ 2 * I ^ 2) := by ring
          _ = (‖Iw‖ : ℂ) * ((Real.cos (arg Iw) ^ 2 + Real.sin (arg Iw) ^ 2 : ℝ) : ℂ) := by
              rw [I_sq]; push_cast; ring
          _ = (‖Iw‖ : ℂ) := by rw [Real.cos_sq_add_sin_sq, ofReal_one, mul_one]
      rw [hmul, ofReal_re]
    have hIw_re : ‖Iw‖ = ∫ z in K, (u * (w - z)⁻¹).re := by
      rw [← hu_Iw, ← integral_const_mul]
      exact (Complex.reCLM.integral_comp_comm
        ((integrableOn_sub_inv_of_volume_ne_top hvol w).const_mul u)).symm
    obtain ⟨hint_lhs, hpolar_cos⟩ := polarRaySet_weighted hK hvol w
      (φ := fun z ↦ (u * z⁻¹).re) (ψ := fun θ ↦ Real.cos (β + θ))
      (Real.continuous_cos.comp (continuous_const.add continuous_id))
      (fun θ ↦ Real.abs_cos_le_one _) fun p hp ↦ by
        rw [Complex.polarCoord_symm_apply]
        set eθ : ℂ := (Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I
        have heθ_inv : eθ⁻¹ = (Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * I := by
          refine inv_eq_of_mul_eq_one_right ?_
          calc
            ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) *
                ((Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * I)
                = (Real.cos p.2 : ℂ) ^ 2 - (Real.sin p.2 : ℂ) ^ 2 * I ^ 2 := by ring
            _ = ((Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
            _ = 1 := by rw [Real.cos_sq_add_sin_sq, ofReal_one]
        have hre : (u * ((p.1 : ℂ) * eθ)⁻¹).re = p.1⁻¹ * Real.cos (β + p.2) := by
          rw [mul_inv, heθ_inv, ← mul_assoc, mul_comm u (p.1 : ℂ)⁻¹, mul_assoc, ← ofReal_inv,
            re_ofReal_mul]
          congr 1; dsimp only [u]; rw [Real.cos_add]
          simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
        rw [hre, ← mul_assoc, mul_inv_cancel₀ hp.1.ne', one_mul]
    let s : ℝ := Real.sqrt (Real.pi * V)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hV_pos)
    let t : ℝ := 2 * V / s
    have ht_pos : 0 < t := div_pos (by positivity) hs_pos
    let b : ℝ → ℝ := fun θ ↦ max 0 (Real.cos (β + θ))
    have hb_int : IntegrableOn (fun θ : ℝ ↦ (b θ) ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume :=
      (((continuous_const.max (Real.continuous_cos.comp (continuous_const.add
        continuous_id))).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn
        (fun θ : ℝ ↦ (∫ r in polarRaySet K w θ, r) / t + (t / 2) * (b θ) ^ 2)
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      (hint_A.div_const t).add (hb_int.const_mul (t / 2))
    have hae_le : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        Real.cos (β + θ) * (volume (polarRaySet K w θ)).toReal ≤
          (∫ r in polarRaySet K w θ, r) / t + (t / 2) * (b θ) ^ 2 := by
      filter_upwards [hae_ray] with θ hθ
      have hb_nn : 0 ≤ b θ := le_max_left 0 _
      have hA_nn : 0 ≤ ∫ r in polarRaySet K w θ, r :=
        setIntegral_nonneg (hS_meas θ) fun r hr ↦ le_of_lt hr.1
      let q : ℝ := Real.sqrt (2 * ∫ r in polarRaySet K w θ, r)
      have hq_sq : q ^ 2 = 2 * ∫ r in polarRaySet K w θ, r := Real.sq_sqrt (by positivity)
      have hstep1 : Real.cos (β + θ) * (volume (polarRaySet K w θ)).toReal ≤ b θ * q :=
        (mul_le_mul_of_nonneg_right (le_max_right 0 _) ENNReal.toReal_nonneg).trans
          (mul_le_mul_of_nonneg_left hθ hb_nn)
      have hamgm : 2 * t * (b θ * q) ≤ q ^ 2 + t ^ 2 * (b θ) ^ 2 := by
        nlinarith [sq_nonneg (q - t * b θ)]
      have hstep2 : b θ * q ≤ (∫ r in polarRaySet K w θ, r) / t + (t / 2) * (b θ) ^ 2 := by
        rw [show (t / 2) * (b θ) ^ 2 = (t * (b θ) ^ 2) / 2 by ring,
          div_add_div _ _ ht_pos.ne' two_ne_zero, le_div_iff₀ (by positivity)]
        linarith [hq_sq]
      exact hstep1.trans hstep2
    rw [hIw_re, hpolar_cos]
    calc (∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.cos (β + θ) * (volume (polarRaySet K w θ)).toReal)
        ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            ((∫ r in polarRaySet K w θ, r) / t + (t / 2) * (b θ) ^ 2) :=
          integral_mono_ae hint_lhs hint_rhs hae_le
      _ = V / t + (t / 2) * (Real.pi / 2) := by
          rw [integral_add (hint_A.div_const t) (hb_int.const_mul (t / 2)), integral_div, hA_val,
            integral_const_mul, integral_Ioo_max_zero_cos_add_sq β]
      _ = s := by
          have hs_sq : s ^ 2 = Real.pi * V := Real.sq_sqrt (by positivity)
          have hV_ne : V ≠ 0 := hV_pos.ne'
          change V / (2 * V / s) + ((2 * V / s) / 2) * (Real.pi / 2) = s
          field_simp [hV_ne, hs_pos.ne']; nlinarith [hs_sq]

/-- For every compact set `K ⊆ ℂ`, the planar Cauchy transform
`TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))` is continuous on the entire complex plane `ℂ`.
-/
theorem continuous_cauchyTransform_indicator_one {K : Set ℂ} (hK : IsCompact K) :
    Continuous (TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_vol : volume K ≠ ⊤ := hK.isBounded.measure_lt_top.ne
  have hB_vol : volume (closedBall (0 : ℂ) R) ≠ ⊤ := isBounded_closedBall.measure_lt_top.ne
  have hlim := (TauCeti.tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
    (l := 𝓝 w₀) tendsto_id (0 : ℂ) R).const_mul Real.pi⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ ?_) hlim
  rw [cauchyTransform_indicator_one_eq hK_meas w, cauchyTransform_indicator_one_eq hK_meas w₀,
    ← smul_sub, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    ← integral_sub (integrableOn_sub_inv_of_volume_ne_top hK_vol w)
      (integrableOn_sub_inv_of_volume_ne_top hK_vol w₀)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have hneg : ∀ z : ℂ, ‖(w - z)⁻¹ - (w₀ - z)⁻¹‖ = ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ := fun z ↦ by
    rw [show (w - z)⁻¹ - (w₀ - z)⁻¹ = -((z - w)⁻¹ - (z - w₀)⁻¹) by
      rw [show w - z = -(z - w) by ring, show w₀ - z = -(z - w₀) by ring, inv_neg, inv_neg]; ring,
      norm_neg]
  have hint_B : IntegrableOn (fun z : ℂ ↦ ‖(z - w)⁻¹ - (z - w₀)⁻¹‖)
      (closedBall (0 : ℂ) R) volume := by
    have hinv : ∀ u : ℂ, IntegrableOn (fun z : ℂ ↦ (z - u)⁻¹) (closedBall (0 : ℂ) R) volume :=
      fun u ↦ by
        simpa [show ∀ z : ℂ, (z - u)⁻¹ = -(u - z)⁻¹ from fun z ↦ by
          rw [show z - u = -(u - z) by ring, inv_neg]] using
          (integrableOn_sub_inv_of_volume_ne_top hB_vol u).neg
    exact ((hinv w).sub (hinv w₀)).norm
  calc
    ‖∫ z in K, ((w - z)⁻¹ - (w₀ - z)⁻¹)‖
        ≤ ∫ z in K, ‖(w - z)⁻¹ - (w₀ - z)⁻¹‖ := norm_integral_le_integral_norm _
    _ = ∫ z in K, ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ := by simp_rw [hneg]
    _ ≤ ∫ z in closedBall (0 : ℂ) R, ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ :=
        setIntegral_mono_set hint_B (Eventually.of_forall fun _ ↦ norm_nonneg _) hR.eventuallySubset

/-- For every compact set `K ⊆ ℂ`, `TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))` is complex
differentiable on `Kᶜ`. -/
theorem differentiableOn_cauchyTransform_indicator_one_compl {K : Set ℂ} (hK : IsCompact K) :
    DifferentiableOn ℂ (TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))) Kᶜ := by
  intro w₀ hw₀
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_lt : volume K < ⊤ := hK.isBounded.measure_lt_top
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl w₀ hw₀
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hwz_ge : ∀ z ∈ K, ∀ w ∈ ball w₀ r, r ≤ ‖w - z‖ := fun z hz w hw ↦ by
    have hdist : δ ≤ dist z w₀ := not_lt.mp (fun h ↦ hball (mem_ball.mpr h) hz)
    have hww₀ : dist w w₀ < r := mem_ball.mp hw
    have htri : dist z w₀ ≤ dist z w + dist w w₀ := dist_triangle z w w₀
    rw [← dist_eq_norm, dist_comm w z]; dsimp only [r] at hww₀ ⊢; linarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := fun w z : ℂ ↦ (w - z)⁻¹) (F' := fun w z : ℂ ↦ -((w - z) ^ 2)⁻¹)
    (bound := fun _ : ℂ ↦ (r ^ 2)⁻¹) (ball_mem_nhds w₀ hr_pos)
    (Eventually.of_forall fun _ ↦ (measurable_const.sub measurable_id).inv.aestronglyMeasurable)
    (integrableOn_sub_inv_of_volume_ne_top hK_lt.ne w₀)
    ((((measurable_const.sub measurable_id).pow_const 2).inv).neg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem hK_meas fun z hz w hw ↦ by
      rw [norm_neg, norm_inv, norm_pow]
      exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_left₀ hr_pos.le (hwz_ge z hz w hw) 2))
    (integrableOn_const (hs := hK_lt.ne))
    (ae_restrict_of_forall_mem hK_meas fun z hz w hw ↦ by
      have hne : w - z ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (hwz_ge z hz w hw))
      exact ((hasDerivAt_inv hne).comp w ((hasDerivAt_id w).sub_const z)).congr_deriv
        (mul_one _))
  rw [funext (cauchyTransform_indicator_one_eq hK_meas)]
  exact (hd.2.const_smul (Real.pi : ℂ)⁻¹).differentiableAt.differentiableWithinAt

/-- **Asymptotic residue of the Cauchy transform at infinity**: for every compact set `K ⊆ ℂ`,
`w * TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w → (volume K).toReal / Real.pi` along
`Bornology.cobounded ℂ`. -/
theorem tendsto_mul_cauchyTransform_indicator_one_cobounded {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun w : ℂ ↦ w * TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w)
      (cobounded ℂ) (𝓝 (((volume K).toReal / Real.pi : ℝ) : ℂ)) := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_lt : volume K < ⊤ := hK.isBounded.measure_lt_top
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ w : ℂ in cobounded ℂ,
      ‖w * TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ)) w -
          (((volume K).toReal / Real.pi : ℝ) : ℂ)‖ ≤
        Real.pi⁻¹ * (volume K).toReal * R * (‖w‖ - R)⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_ge_atTop (R + 1))] with w hw
    have hwR_pos : 0 < ‖w‖ - R := by linarith
    rw [cauchyTransform_indicator_one_eq hK_meas w, smul_eq_mul, ← mul_assoc,
      mul_comm w (Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
    have hconst_int : (((volume K).toReal / Real.pi : ℝ) : ℂ) =
        (Real.pi : ℂ)⁻¹ * ∫ _ in K, (1 : ℂ) := by
      rw [setIntegral_const, Measure.real_def, real_smul, mul_one, ofReal_div]; ring
    rw [hconst_int, ← mul_sub, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      ← integral_sub ((integrableOn_sub_inv_of_volume_ne_top hK_lt.ne w).const_mul w)
        (integrableOn_const (hs := hK_lt.ne))]
    have hcongr : EqOn (fun z : ℂ ↦ w * (w - z)⁻¹ - 1)
        (fun z : ℂ ↦ z * (w - z)⁻¹) K := fun z hz ↦ by
      have hwz_pos : 0 < ‖w - z‖ := by have := norm_sub_norm_le w z; linarith [hKR z hz]
      field_simp [norm_pos_iff.mp hwz_pos]; ring
    rw [setIntegral_congr_fun hK_meas hcongr]
    have hpt : ∀ z ∈ K, ‖z * (w - z)⁻¹‖ ≤ R * (‖w‖ - R)⁻¹ := fun z hz ↦ by
      rw [norm_mul, norm_inv]
      have hwz : ‖w‖ - R ≤ ‖w - z‖ := by have := norm_sub_norm_le w z; linarith [hKR z hz]
      exact mul_le_mul (hKR z hz) (inv_anti₀ hwR_pos hwz) (by positivity) hR_nn
    have hint_z : IntegrableOn (fun z : ℂ ↦ ‖z * (w - z)⁻¹‖) K volume :=
      (IntegrableOn.congr_fun
        (((integrableOn_sub_inv_of_volume_ne_top hK_lt.ne w).const_mul w).sub
          (integrableOn_const (hs := hK_lt.ne))) hcongr hK_meas).norm
    calc Real.pi⁻¹ * ‖∫ z in K, z * (w - z)⁻¹‖
        ≤ Real.pi⁻¹ * ∫ z in K, ‖z * (w - z)⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ Real.pi⁻¹ * ∫ _ in K, R * (‖w‖ - R)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_z (integrableOn_const (hs := hK_lt.ne)) hK_meas hpt)
            (inv_nonneg.mpr Real.pi_pos.le)
      _ = Real.pi⁻¹ * (volume K).toReal * R * (‖w‖ - R)⁻¹ := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]; ring
  have hsub : Tendsto (fun w : ℂ ↦ ‖w‖ - R) (cobounded ℂ) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) tendsto_norm_cobounded_atTop
  have hlim : Tendsto (fun w : ℂ ↦ Real.pi⁻¹ * (volume K).toReal * R * (‖w‖ - R)⁻¹)
      (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsub).const_mul (Real.pi⁻¹ * (volume K).toReal * R)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

end AhlforsBeurling

/-! ### Part 2: Alexander–Pólya area bound and capacity-to-measure convergence -/

section PolyaArea

private lemma chebyshevNumber_closure (n : ℕ) (A : Set ℂ) :
    chebyshevNumber n (closure A) = chebyshevNumber n A := by
  classical
  rw [chebyshevNumber_def, chebyshevNumber_def]
  have hiff : ((closure A).Nonempty ∧ IsBounded (closure A)) ↔ A.Nonempty ∧ IsBounded A := by
    rw [closure_nonempty_iff, isBounded_closure_iff]
  have hset : {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧
        ∀ z ∈ closure A, ‖P.eval z‖ ≤ r} =
      {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r} := by
    ext r; refine and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun h z hz ↦ h z (subset_closure hz), fun h z hz ↦ ?_⟩
    exact closure_minimal (show A ⊆ {w : ℂ | ‖P.eval w‖ ≤ r} from h)
      (isClosed_le P.continuous.norm continuous_const) hz
  simp only [hiff, hset]

private lemma logCapacity_closure (A : Set ℂ) : logCapacity (closure A) = logCapacity A := by
  classical
  rw [logCapacity_def, logCapacity_def]; simp_rw [isBounded_closure_iff, chebyshevNumber_closure]

private lemma tendsto_eval_div_pow_cobounded {P : ℂ[X]} (hP : P.Monic) :
    Tendsto (fun z : ℂ ↦ P.eval z / z ^ P.natDegree) (cobounded ℂ) (𝓝 1) := by
  set d := P.natDegree
  have hterm : ∀ k ∈ Finset.range d,
      Tendsto (fun z : ℂ ↦ P.coeff k / z ^ (d - k)) (cobounded ℂ) (𝓝 0) := fun k hk ↦ by
    have hdk : d - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    have hpow : Tendsto (fun z : ℂ ↦ z ^ (d - k)) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact ((tendsto_pow_atTop hdk).comp tendsto_norm_cobounded_atTop).congr
        fun z ↦ (norm_pow z (d - k)).symm
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (Filter.tendsto_inv₀_cobounded.comp hpow)
  have hstep : ∀ m ≤ d, Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range m, P.coeff k / z ^ (d - k))
      (cobounded ℂ) (𝓝 0) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      simpa using (ihm (Nat.le_of_succ_le hm)).add (hterm m (Finset.mem_range.mpr hm))
  have hsum : Tendsto (fun z : ℂ ↦ (∑ k ∈ Finset.range d, P.coeff k / z ^ (d - k)) + 1)
      (cobounded ℂ) (𝓝 1) := by simpa using (hstep d le_rfl).add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop (0 : ℂ)]
    with z hz
  rw [eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, add_div, Finset.sum_div,
    coeff_natDegree, hP.leadingCoeff, one_mul, div_self (pow_ne_zero d hz)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show z ^ d = z ^ k * z ^ (d - k) by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt (Finset.mem_range.mp hk))]]
  field_simp [pow_ne_zero k hz, pow_ne_zero (d - k) hz]

/-- **Alexander–Pólya area inequality for compact sets**: for every compact planar set `K ⊆ ℂ`,
`Real.sqrt ((volume K).toReal / Real.pi) ≤ logCapacity K`. -/
theorem sqrt_div_pi_volume_le_logCapacity_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Real.sqrt ((volume K).toReal / Real.pi) ≤ logCapacity K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · classical
    rw [logCapacity_def]; simp only [hK.isBounded, ↓reduceIte]; refine le_ciInf fun m ↦ ?_
    let n : ℕ := m + 1
    let s : ℝ := Real.sqrt ((volume K).toReal / Real.pi)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ s) with hs0 | hs_pos
    · rw [← hs0]; exact Real.rpow_nonneg (chebyshevNumber_nonneg _ _) _
    · obtain ⟨P, hPmon, hPdeg, hPb⟩ := exists_monic_chebyshevPolynomial hK hne n
      let f : ℂ → ℂ := TauCeti.cauchyTransform (K.indicator (1 : ℂ → ℂ))
      let g : ℂ → ℂ := fun w ↦ P.eval w * (f w) ^ n
      let c : ℂ := (((volume K).toReal / Real.pi : ℝ) : ℂ) ^ n
      have hg_cont : Continuous g :=
        P.continuous.mul ((continuous_cauchyTransform_indicator_one hK).pow n)
      have hg_diff : DifferentiableOn ℂ g Kᶜ :=
        P.differentiable.differentiableOn.mul
          ((differentiableOn_cauchyTransform_indicator_one_compl hK).pow n)
      have hg_lim : Tendsto g (cobounded ℂ) (𝓝 c) := by
        have h1 : Tendsto (fun w : ℂ ↦ P.eval w / w ^ n) (cobounded ℂ) (𝓝 1) :=
          hPdeg ▸ tendsto_eval_div_pow_cobounded hPmon
        have h2 : Tendsto (fun w : ℂ ↦ (w * f w) ^ n) (cobounded ℂ) (𝓝 c) :=
          (tendsto_mul_cauchyTransform_indicator_one_cobounded hK).pow n
        have hprod := h1.mul h2; rw [one_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop (0 : ℂ)]
          with w hw
        dsimp only [g]; rw [mul_pow]; field_simp [pow_ne_zero n hw]
      have hg_bound : ∀ z ∈ K, ‖g z‖ ≤ chebyshevNumber n K * s ^ n := fun z hz ↦ by
        dsimp only [g]; rw [norm_mul, norm_pow]
        exact mul_le_mul (hPb z hz)
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_cauchyTransform_indicator_one_le hK.isClosed.measurableSet
              hK.isBounded.measure_lt_top.ne z) n)
          (pow_nonneg (norm_nonneg _) n) (chebyshevNumber_nonneg n K)
      have hc_le := norm_lim_cobounded_le_of_continuous_of_differentiableOn_compl
        hK hne hg_cont hg_diff hg_lim hg_bound
      have hs_sq : s ^ 2 = (volume K).toReal / Real.pi := Real.sq_sqrt (by positivity)
      have hc_norm : ‖c‖ = s ^ n * s ^ n := by
        dsimp only [c]
        rw [norm_pow, norm_real, Real.norm_of_nonneg (by positivity), ← hs_sq, ← pow_mul,
          two_mul, pow_add]
      rw [hc_norm] at hc_le
      have hcheb : s ^ n ≤ chebyshevNumber n K :=
        le_of_mul_le_mul_right hc_le (pow_pos hs_pos n)
      exact (Real.pow_rpow_inv_natCast hs_pos.le (Nat.succ_ne_zero m)).symm.trans_le
        (Real.rpow_le_rpow (pow_nonneg hs_pos.le n) hcheb (by positivity))

/-- **Alexander–Pólya area inequality**: for every bounded planar set `A ⊆ ℂ`,
`Real.sqrt ((volume A).toReal / Real.pi) ≤ logCapacity A`. -/
theorem sqrt_div_pi_volume_le_logCapacity {A : Set ℂ} (hA : IsBounded A) :
    Real.sqrt ((volume A).toReal / Real.pi) ≤ logCapacity A := by
  have hcl_comp : IsCompact (closure A) := hA.isCompact_closure
  have hvol_le : (volume A).toReal ≤ (volume (closure A)).toReal :=
    ENNReal.toReal_mono hcl_comp.isBounded.measure_lt_top.ne (measure_mono subset_closure)
  calc
    Real.sqrt ((volume A).toReal / Real.pi)
        ≤ Real.sqrt ((volume (closure A)).toReal / Real.pi) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvol_le Real.pi_pos.le)
    _ ≤ logCapacity (closure A) := sqrt_div_pi_volume_le_logCapacity_of_isCompact hcl_comp
    _ = logCapacity A := logCapacity_closure A

/-- Squared real-measure form of Pólya's area bound: for every bounded planar set `A ⊆ ℂ`,
`(volume A).toReal ≤ Real.pi * (logCapacity A) ^ 2`. -/
theorem volume_toReal_le_pi_mul_logCapacity_sq {A : Set ℂ} (hA : IsBounded A) :
    (volume A).toReal ≤ Real.pi * (logCapacity A) ^ 2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_div_pi_volume_le_logCapacity hA) 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ Real.pi_pos] at h
  linarith

/-- Extended-nonnegative-real measure form of Pólya's area bound: for every bounded planar set
`A ⊆ ℂ`, `volume A ≤ ENNReal.ofReal (Real.pi * (logCapacity A) ^ 2)`. -/
theorem volume_le_ofReal_pi_mul_logCapacity_sq {A : Set ℂ} (hA : IsBounded A) :
    volume A ≤ ENNReal.ofReal (Real.pi * (logCapacity A) ^ 2) := by
  rw [← ENNReal.ofReal_toReal hA.measure_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (volume_toReal_le_pi_mul_logCapacity_sq hA)

/-- **Sharpness of Pólya's area bound on closed discs**: for every `z₀ : ℂ` and `r ≥ 0`,
`Real.sqrt ((volume (Metric.closedBall z₀ r)).toReal / Real.pi)` equals
`logCapacity (Metric.closedBall z₀ r)`. -/
theorem sqrt_div_pi_volume_eq_logCapacity_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt ((volume (Metric.closedBall z₀ r)).toReal / Real.pi) =
      logCapacity (Metric.closedBall z₀ r) := by
  rw [Complex.volume_closedBall, logCapacity_closedBall z₀ hr, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, Real.sqrt_sq hr]

/-- **Strict-inequality witness for Pólya's area bound**: the real interval `[0, 4] ⊆ ℂ` has zero
planar Lebesgue measure yet logarithmic capacity `1`. -/
theorem volume_eq_zero_and_logCapacity_eq_one_Icc_zero_four :
    volume (Complex.ofReal '' Set.Icc (0 : ℝ) 4) = 0 ∧
      logCapacity (Complex.ofReal '' Set.Icc (0 : ℝ) 4) = 1 := by
  refine ⟨?_, logCapacity_ofReal_Icc_zero_four⟩
  let L : Submodule ℝ ℂ := Submodule.span ℝ {(1 : ℂ)}
  have hsub : Complex.ofReal '' Set.Icc (0 : ℝ) 4 ⊆ (L : Set ℂ) := by
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨x, by simp [real_smul]⟩
  have hne_top : L ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : Complex.I ∈ L)
    have him := congr_arg Complex.im hc
    simp [real_smul] at him
  exact measure_mono_null hsub (Measure.addHaar_submodule volume L hne_top)

end PolyaArea

/-! ### Part 3: Convergence in capacity, convergence in measure, and curve exclusion -/

section ConvergenceAndCurves

/-- If subsets `A k ⊆ E` of a bounded planar set `E` satisfy `logCapacity (A k) → 0` as `k → ∞`,
then `volume (A k) → 0`. -/
theorem tendsto_volume_zero_of_tendsto_logCapacity_zero {A : ℕ → Set ℂ} {E : Set ℂ}
    (hE : IsBounded E) (hsub : ∀ k, A k ⊆ E)
    (hcap : Tendsto (fun k ↦ logCapacity (A k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ volume (A k)) atTop (𝓝 0) := by
  have hlim_real : Tendsto (fun k ↦ Real.pi * (logCapacity (A k)) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hcap.pow 2)
  have hlim : Tendsto (fun k ↦ ENNReal.ofReal (Real.pi * (logCapacity (A k)) ^ 2))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun k ↦ volume_le_ofReal_pi_mul_logCapacity_sq (hE.subset (hsub k))

/-- **Convergence in logarithmic capacity implies convergence in planar Lebesgue measure** on any
bounded set `E ⊆ ℂ`. -/
theorem tendstoInMeasure_of_tendsto_logCapacity_zero {V : Type*} [PseudoMetricSpace V]
    {E : Set ℂ} {f : ℕ → ℂ → V} {g : ℂ → V} (hE : IsBounded E)
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict E))
    (hg : AEStronglyMeasurable g (volume.restrict E))
    (hcap : ∀ ε > 0, Tendsto (fun k ↦ logCapacity {z ∈ E | ε ≤ dist (f k z) (g z)})
      atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict E) f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hnull : ∀ k, NullMeasurableSet {z : ℂ | ε ≤ dist (f k z) (g z)} (volume.restrict E) :=
    fun k ↦ nullMeasurableSet_le aemeasurable_const ((hf k).dist hg).aemeasurable
  have heq : (fun k ↦ (volume.restrict E) {z : ℂ | ε ≤ dist (f k z) (g z)}) =
      fun k ↦ volume {z ∈ E | ε ≤ dist (f k z) (g z)} := by
    ext k; rw [Measure.restrict_apply₀ (hnull k)]; congr 1; ext z; simp [and_comm]
  rw [heq]
  exact tendsto_volume_zero_of_tendsto_logCapacity_zero hE (fun _ _ hz ↦ hz.1) (hcap ε hε)

/-- **Convergence in logarithmic capacity implies convergence in probability** with respect to the
normalized planar measure `(volume E)⁻¹ • volume.restrict E` on any bounded set `E ⊆ ℂ` of nonzero
Lebesgue measure. -/
theorem tendstoInMeasure_probability_of_tendsto_logCapacity_zero {V : Type*} [PseudoMetricSpace V]
    {E : Set ℂ} {f : ℕ → ℂ → V} {g : ℂ → V} (hE : IsBounded E) (hE₀ : volume E ≠ 0)
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict E))
    (hg : AEStronglyMeasurable g (volume.restrict E))
    (hcap : ∀ ε > 0, Tendsto (fun k ↦ logCapacity {z ∈ E | ε ≤ dist (f k z) (g z)})
      atTop (𝓝 0)) :
    IsProbabilityMeasure ((volume E)⁻¹ • volume.restrict E) ∧
      TendstoInMeasure ((volume E)⁻¹ • volume.restrict E) f atTop g := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hE₀ hE.measure_lt_top.ne
  · have htm := tendstoInMeasure_of_tendsto_logCapacity_zero hE hf hg hcap
    rw [tendstoInMeasure_iff_dist] at htm ⊢
    intro ε hε
    simp_rw [smul_apply, smul_eq_mul]
    simpa using ENNReal.Tendsto.const_mul (htm ε hε) (Or.inr (ENNReal.inv_ne_top.mpr hE₀))

/-- **Curve exclusion under capacity convergence**: if `logCapacity (A k) → 0` and `A k` is
eventually bounded, then no continuous curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) with distinct
endpoints `γ a ≠ γ b` is contained in `A k` for infinitely many `k`. -/
theorem not_frequently_curve_subset_of_tendsto_logCapacity_zero {A : ℕ → Set ℂ} {a b : ℝ}
    {γ : ℝ → ℂ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b)) (hne : γ a ≠ γ b)
    (hbdd : ∀ᶠ k in atTop, IsBounded (A k))
    (hcap : Tendsto (fun k ↦ logCapacity (A k)) atTop (𝓝 0)) :
    ¬ ∃ᶠ k in atTop, γ '' Set.Icc a b ⊆ A k := by
  intro hfreq
  have hpos : 0 < logCapacity (γ '' Set.Icc a b) := logCapacity_image_curve_pos hab hγ hne
  have hev : ∀ᶠ k in atTop, IsBounded (A k) ∧ logCapacity (A k) < logCapacity (γ '' Set.Icc a b) :=
    hbdd.and (hcap.eventually (gt_mem_nhds hpos))
  obtain ⟨k, hsub, hk_bdd, hk_lt⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (logCapacity_mono hsub hk_bdd) hk_lt

/-- No nondegenerate continuous curve on `[a, b]` (`a ≤ b`, `γ a ≠ γ b`) can lie in any tail
intersection `⋂ k ≥ l, A k` when `logCapacity (A k) → 0` and `A k` is eventually bounded. -/
theorem not_curve_subset_biInter_of_tendsto_logCapacity_zero {A : ℕ → Set ℂ} {a b : ℝ}
    {γ : ℝ → ℂ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b)) (hne : γ a ≠ γ b)
    (hbdd : ∀ᶠ k in atTop, IsBounded (A k))
    (hcap : Tendsto (fun k ↦ logCapacity (A k)) atTop (𝓝 0)) (l : ℕ) :
    ¬ (γ '' Set.Icc a b ⊆ ⋂ k ≥ l, A k) := by
  intro hsub
  refine not_frequently_curve_subset_of_tendsto_logCapacity_zero hab hγ hne hbdd hcap ?_
  exact ((eventually_ge_atTop l).mono fun k hk z hz ↦ mem_iInter₂.mp (hsub hz) k hk).frequently

/-- **Sharpness witness (typewriter sequence in capacity)**: there exists an explicit sequence
`A : ℕ → Set ℂ` of subintervals of `Complex.ofReal '' Set.Icc 0 1` whose logarithmic capacities
converge to `0`, yet whose `limsup` `(⋂ l : ℕ, ⋃ k ≥ l, A k)` equals the entire interval
`Complex.ofReal '' Set.Icc 0 1`. -/
theorem exists_typewriter_tendsto_logCapacity_zero_iInter_iUnion :
    ∃ A : ℕ → Set ℂ,
      (∀ k, A k ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun k ↦ logCapacity (A k)) atTop (𝓝 0) ∧
      (⋂ l : ℕ, ⋃ k ≥ l, A k) = Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  let jIdx : ℕ → ℕ := fun k ↦ min (k - Nat.sqrt k * Nat.sqrt k) (Nat.sqrt k)
  let A : ℕ → Set ℂ := fun k ↦
    Complex.ofReal '' Set.Icc
      ((jIdx k : ℝ) / ((Nat.sqrt k + 1 : ℕ) : ℝ))
      (((jIdx k + 1 : ℕ) : ℝ) / ((Nat.sqrt k + 1 : ℕ) : ℝ))
  have hj_le : ∀ k, jIdx k ≤ Nat.sqrt k := fun _ ↦ min_le_right _ _
  have hsub : ∀ k, A k ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
    rintro k _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨x, ⟨(by positivity : (0 : ℝ) ≤ _).trans hx1, hx2.trans ?_⟩, rfl⟩
    rw [div_le_one (by positivity)]
    exact Nat.cast_le.mpr (Nat.succ_le_succ (hj_le k))
  refine ⟨A, hsub, ?_, ?_⟩
  · have hcap_eq : ∀ k, logCapacity (A k) = (1 / 4 : ℝ) * (1 / ((Nat.sqrt k : ℝ) + 1)) := by
      intro k
      have hab : (jIdx k : ℝ) / ((Nat.sqrt k + 1 : ℕ) : ℝ) ≤
          ((jIdx k + 1 : ℕ) : ℝ) / ((Nat.sqrt k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
      rw [logCapacity_ofReal_Icc hab]; push_cast; field_simp; ring
    simp_rw [hcap_eq]
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M * M, fun k hk ↦
        (Nat.sqrt_eq M) ▸ Nat.sqrt_le_sqrt hk⟩
    simpa using tendsto_const_nhds.mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsqrt_top)
  · refine Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp (mem_iInter.mp hz 0)
      exact hsub k hk
    · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      refine mem_iInter.mpr fun l ↦ mem_iUnion₂.mpr ?_
      let m : ℕ := l + 1
      let y : ℝ := x * ((m + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by positivity
      have hy_le : y ≤ ((m + 1 : ℕ) : ℝ) := mul_le_of_le_one_left (by positivity) hx1
      let j : ℕ := min ⌊y⌋₊ m
      have hj_m : j ≤ m := min_le_right _ _
      let k : ℕ := m * m + j
      have hk_ge : l ≤ k := by
        have : l ≤ m * m := by dsimp [m]; nlinarith
        omega
      have hsqrt_k : Nat.sqrt k = m := Nat.sqrt_add_eq m (by omega)
      have hjIdx_k : jIdx k = j := by
        dsimp only [jIdx, k]; rw [hsqrt_k, Nat.add_sub_cancel_left, min_eq_left hj_m]
      refine ⟨k, hk_ge, ?_⟩
      dsimp only [A]; rw [hsqrt_k, hjIdx_k]
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ (by positivity)]
        rcases le_or_gt ⌊y⌋₊ m with hfl | hfl
        · rw [show j = ⌊y⌋₊ from min_eq_left hfl]; exact Nat.floor_le hy0
        · rw [show j = m from min_eq_right hfl.le]
          linarith [Nat.cast_le (α := ℝ).mpr hfl, Nat.floor_le hy0,
            Nat.cast_le (α := ℝ).mpr (Nat.le_succ m)]
      · rw [le_div_iff₀ (by positivity)]
        rcases le_or_gt ⌊y⌋₊ m with hfl | hfl
        · rw [show j = ⌊y⌋₊ from min_eq_left hfl]
          exact (Nat.lt_floor_add_one y).le.trans_eq (by push_cast; rfl)
        · rw [show j = m from min_eq_right hfl.le]; exact hy_le

end ConvergenceAndCurves

end Complex
