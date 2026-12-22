module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.MeasureTheory.Measure.MeasureTheory.PreciseRepresentative
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Fatou's Radial and Nontangential Limit Theorems on the Unit Circle

Proves Fatou's radial and nontangential limit theorems for the Poisson integral of an arbitrary
finite Borel measure `μ` on `Circle` via radial layer-cake integration by parts, Besicovitch
differentiation with respect to `circleLebesgueMeasure`, Stolz Harnack comparison, and
pointwise convergence at Lebesgue points of `L¹` densities.

## Main declarations

* `MeasureTheory.tendsto_integral_poissonKernel_radial_ae`: for any finite Borel measure `μ`
  on `Circle` and `circleLebesgueMeasure`-almost every `ζ : Circle`,
  `∫ ξ, poissonKernel 0 (r * ζ) ξ ∂μ → (μ.rnDeriv circleLebesgueMeasure ζ).toReal` as `r → 1⁻`.
* `MeasureTheory.poissonKernel_stolz_le_radial`: Stolz-region Harnack comparison for
  `poissonKernel`.
* `MeasureTheory.tendsto_integral_poissonKernel_nontangential_of_radial_zero`: vanishing radial
  Poisson limit implies vanishing nontangential limit.
* `MeasureTheory.hasNontangentialLimit_integral_mul_poissonKernel_of_isLebesguePoint`,
  `MeasureTheory.tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint`: pointwise
  nontangential and radial Poisson recovery at any Lebesgue point of `θ ↦ f (Circle.exp θ)`.
* `MeasureTheory.tendsto_integral_poissonKernel_nontangential_ae`: almost everywhere
  nontangential Fatou theorem for finite Borel measures on `Circle`.

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma poissonKernel_circle_eq_kernel {r : ℝ} (ζ ξ : Circle) :
    poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) =
      (1 - r ^ 2) /
        ((1 - r) ^ 2 + 4 * r * Real.sin (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2) ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs]
  have hrot : ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 =
      ‖((ζ⁻¹ * ξ : Circle) : ℂ) - (r : ℂ) * ((1 : Circle) : ℂ)‖ ^ 2 := by
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_one, mul_one]
    have hnorm : ‖(starRingEnd ℂ (ζ : ℂ))‖ = 1 := by simp
    have hzz : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by rw [Complex.conj_mul']; simp
    calc
      ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2
          = (‖starRingEnd ℂ (ζ : ℂ)‖ * ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖) ^ 2 := by
            rw [hnorm, one_mul]
      _ = ‖starRingEnd ℂ (ζ : ℂ) * ((ξ : ℂ) - (r : ℂ) * (ζ : ℂ))‖ ^ 2 := by rw [norm_mul]
      _ = ‖starRingEnd ℂ (ζ : ℂ) * (ξ : ℂ) - (r : ℂ)‖ ^ 2 := by
            rw [mul_sub, show starRingEnd ℂ (ζ : ℂ) * ((r : ℂ) * (ζ : ℂ)) =
              (r : ℂ) * (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) by ring, hzz, mul_one]
  rw [hrot, Complex.norm_sub_r_smul_sq (ζ⁻¹ * ξ) 1 r, Circle.coe_one]
  have hexp : ‖((ζ⁻¹ * ξ : Circle) : ℂ) - 1‖ ^ 2 =
      4 * Real.sin (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2) ^ 2 := by
    conv_lhs => rw [← Circle.exp_arg (ζ⁻¹ * ξ)]
    rw [Complex.norm_circleExp_sub_one, mul_pow, sq_abs]
    norm_num
  rw [hexp]
  ring_nf

private def radialPoissonProfile (r t : ℝ) : ℝ :=
  (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2)

private def radialPoissonDerivNeg (r t : ℝ) : ℝ :=
  (1 - r ^ 2) * (2 * r * Real.sin t) / ((1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2) ^ 2

private lemma radialPoissonDenom_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    0 < (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have h2 : 0 ≤ 4 * r * Real.sin (t / 2) ^ 2 := by positivity
  linarith

private lemma hasDerivAt_radialPoissonProfile {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (radialPoissonProfile r) (-radialPoissonDerivNeg r t) t := by
  let D : ℝ → ℝ := fun s ↦ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (2 : ℝ)⁻¹) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (2 : ℝ)⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 : ℝ)⁻¹
    exact (Real.hasDerivAt_sin (t / 2)).comp t hlin
  have hsin2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2) ^ 2)
      (2 * Real.sin (t / 2) * (Real.cos (t / 2) * (2 : ℝ)⁻¹)) t := by
    have hp := hsin.mul hsin
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [sq]) |>.congr_deriv ?_
    ring
  have hD : HasDerivAt D (4 * r * (2 * Real.sin (t / 2) * (Real.cos (t / 2) * (2 : ℝ)⁻¹))) t :=
    (hsin2.const_mul (4 * r)).const_add ((1 - r) ^ 2)
  have hD_simp : 4 * r * (2 * Real.sin (t / 2) * (Real.cos (t / 2) * (2 : ℝ)⁻¹)) =
      2 * r * Real.sin t := by
    have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [two_mul] using Real.sin_two_mul (t / 2)
    rw [h2]; ring
  have hD' : HasDerivAt D (2 * r * Real.sin t) t := hD_simp ▸ hD
  have hinv := (hasDerivAt_const t (1 - r ^ 2)).div hD' (radialPoissonDenom_pos hr0 hr1 t).ne'
  refine hinv.congr_deriv ?_
  dsimp [D, radialPoissonDerivNeg]
  ring

private lemma radialPoissonProfile_eq_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    radialPoissonProfile r t =
      radialPoissonProfile r π +
        ∫ δ in Ioc 0 π, (if t ≤ δ then radialPoissonDerivNeg r δ else 0) ∂volume := by
  have hcont : Continuous (radialPoissonDerivNeg r) := by
    refine Continuous.div (by fun_prop) ?_ (fun s ↦ pow_ne_zero 2
      (radialPoissonDenom_pos hr0 hr1 s).ne')
    exact (continuous_const.add ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_id.div_const 2)).pow 2)))).pow 2
  have hint_tπ : ∫ δ in t..π, radialPoissonDerivNeg r δ =
      radialPoissonProfile r t - radialPoissonProfile r π := by
    have hderiv : ∀ δ ∈ uIcc t π,
        HasDerivAt (fun x ↦ -radialPoissonProfile r x) (radialPoissonDerivNeg r δ) δ :=
      fun δ _ ↦ (hasDerivAt_radialPoissonProfile hr0 hr1 δ).neg.congr_deriv (neg_neg _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable t π)
    linarith
  have hle : ∫ δ in t..π, radialPoissonDerivNeg r δ =
      ∫ δ in Ioc t π, radialPoissonDerivNeg r δ :=
    intervalIntegral.integral_of_le htπ
  have hae : (fun δ : ℝ ↦ if t ≤ δ then radialPoissonDerivNeg r δ else 0) =ᵐ[volume.restrict
      (Ioc 0 π)] (Ioc t π).indicator (radialPoissonDerivNeg r) := by
    have hnull : (volume.restrict (Ioc 0 π)) ({t} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hnull] with δ hδ hne
    have hne' : δ ≠ t := by simpa using hne
    by_cases htd : t ≤ δ
    · have hlt : t < δ := lt_of_le_of_ne htd hne'.symm
      rw [ite_eq_left htd, Set.indicator_of_mem (⟨hlt, hδ.2⟩ : δ ∈ Ioc t π)]
    · have hnot : δ ∉ Ioc t π := fun h ↦ htd h.1.le
      rw [ite_eq_right htd, Set.indicator_of_notMem hnot]
  have hinter : Ioc 0 π ∩ Ioc t π = Ioc t π := by
    ext x
    simp only [mem_inter_iff, mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨lt_of_le_of_lt ht0 h.1, h.2⟩, h⟩⟩
  have hint_ind : ∫ δ in Ioc 0 π, (if t ≤ δ then radialPoissonDerivNeg r δ else 0) ∂volume =
      ∫ δ in Ioc t π, radialPoissonDerivNeg r δ := by
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc, hinter]
  linarith

private lemma radialPoissonDerivNeg_nonneg {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hδ0 : 0 ≤ δ) (hδπ : δ ≤ π) : 0 ≤ radialPoissonDerivNeg r δ := by
  dsimp [radialPoissonDerivNeg]
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h2 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδπ
  positivity

private lemma centeredArc_Icc_eq_preimage (ζ : Circle) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ π) :
    (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ) =
      {ξ : Circle | |Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)| ≤ δ} := by
  ext ξ
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    rw [show ζ⁻¹ * (ζ * Circle.exp t) = Circle.exp t by group]
    rcases eq_or_lt_of_le hδπ with rfl | hlt
    · exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    · have ht1 : -π < t := by linarith [ht.1]
      have ht2 : t ≤ π := by linarith [ht.2]
      rw [Circle.coe_exp, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨ht1, ht2⟩]
      exact abs_le.mpr ht
  · intro harg
    refine ⟨ζ⁻¹ * ξ, ⟨Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ), abs_le.mp harg, Circle.exp_arg _⟩,
      by group⟩

private lemma radialPoisson_layer_cake (μ : Measure Circle) [IsFiniteMeasure μ]
    (ζ : Circle) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ =
      radialPoissonProfile r π * μ.real Set.univ +
        ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ *
          μ.real ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) ∂volume := by
  let θ : Circle → ℝ := fun ξ ↦ |Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)|
  have hθ_meas : Measurable θ :=
    (Complex.measurable_arg.comp (continuous_subtypeVal.measurable.comp
      (continuous_const.mul continuous_id).measurable)).norm
  have hθ_range : ∀ ξ : Circle, 0 ≤ θ ξ ∧ θ ξ ≤ π := fun ξ ↦
    ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
  have hprof : ∀ ξ : Circle,
      poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) =
        radialPoissonProfile r π +
          ∫ δ in Ioc 0 π, (if θ ξ ≤ δ then radialPoissonDerivNeg r δ else 0) ∂volume := by
    intro ξ
    have heq : radialPoissonProfile r (θ ξ) =
        poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
      rw [poissonKernel_circle_eq_kernel]
      dsimp [radialPoissonProfile, θ]
      have hsq : Real.sin (|Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)| / 2) ^ 2 =
          Real.sin (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (|Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)| / 2)),
          ← sq_abs (Real.sin (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2))]
        congr 1
        have hadiv : |Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)| / 2 =
            |Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2| := by
          rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        rw [hadiv]
        rcases le_total 0 (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2) with hpos | hneg
        · rw [abs_of_nonneg hpos]
        · rw [abs_of_nonpos hneg, Real.sin_neg, abs_neg]
      change (1 - r ^ 2) /
        ((1 - r) ^ 2 + 4 * r * Real.sin (|Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ)| / 2) ^ 2) =
        (1 - r ^ 2) /
          ((1 - r) ^ 2 + 4 * r * Real.sin (Complex.arg ((ζ⁻¹ * ξ : Circle) : ℂ) / 2) ^ 2)
      rw [hsq]
    rw [← heq]
    exact radialPoissonProfile_eq_integral hr0 hr1 (hθ_range ξ).1 (hθ_range ξ).2
  let F : Circle → ℝ → ℝ := fun ξ δ ↦ if θ ξ ≤ δ then radialPoissonDerivNeg r δ else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcont_g : Continuous (radialPoissonDerivNeg r) := Continuous.div (by fun_prop)
      ((continuous_const.add ((continuous_const.mul ((Real.continuous_sin.comp
        (continuous_id.div_const 2)).pow 2)))).pow 2)
      (fun s ↦ pow_ne_zero 2 (radialPoissonDenom_pos hr0 hr1 s).ne')
    have hset : MeasurableSet {p : Circle × ℝ | θ p.1 ≤ p.2} :=
      measurableSet_le (hθ_meas.comp measurable_fst) measurable_snd
    exact Measurable.ite hset (hcont_g.measurable.comp measurable_snd) measurable_const
  have hbound : ∃ C : ℝ, ∀ δ ∈ Ioc 0 π, ‖radialPoissonDerivNeg r δ‖ ≤ C := by
    have hcont_g : Continuous (radialPoissonDerivNeg r) := Continuous.div (by fun_prop)
      ((continuous_const.add ((continuous_const.mul ((Real.continuous_sin.comp
        (continuous_id.div_const 2)).pow 2)))).pow 2)
      (fun s ↦ pow_ne_zero 2 (radialPoissonDenom_pos hr0 hr1 s).ne')
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g.continuousOn
    exact ⟨C, fun δ hδ ↦ hC δ ⟨hδ.1.le, hδ.2⟩⟩
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC π ⟨Real.pi_pos, le_rfl⟩)
  let ν : Measure ℝ := volume.restrict (Ioc 0 π)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    have hmem : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Ioc 0 π := by
      have hset : MeasurableSet {p : Circle × ℝ | p.2 ∈ Ioc 0 π} :=
        measurableSet_Ioc.preimage measurable_snd
      rw [Measure.ae_prod_iff_ae_ae hset]
      exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with p hp
    dsimp [Function.uncurry, F]
    split_ifs
    · exact hC p.2 hp
    · simpa using hC0
  have hinner_int : Integrable (fun ξ : Circle ↦ ∫ δ in Ioc 0 π, F ξ δ ∂volume) μ :=
    hF_int.integral_prod_left
  have hswap := integral_integral_swap hF_int
  have hint_const : Integrable (fun _ : Circle ↦ radialPoissonProfile r π) μ :=
    integrable_const _
  calc
    ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ
        = ∫ ξ : Circle, (radialPoissonProfile r π + ∫ δ in Ioc 0 π, F ξ δ ∂volume) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall hprof)
    _ = (∫ _ : Circle, radialPoissonProfile r π ∂μ) +
          ∫ ξ : Circle, (∫ δ in Ioc 0 π, F ξ δ ∂volume) ∂μ :=
        integral_add hint_const hinner_int
    _ = radialPoissonProfile r π * μ.real Set.univ +
          ∫ δ in Ioc 0 π, (∫ ξ : Circle, F ξ δ ∂μ) ∂volume := by
        rw [integral_const, smul_eq_mul, mul_comm, hswap]
    _ = radialPoissonProfile r π * μ.real Set.univ +
          ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ *
            μ.real ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) ∂volume := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun δ hδ ↦ ?_
        have hset_eq : {ξ : Circle | θ ξ ≤ δ} =
            (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ) :=
          (centeredArc_Icc_eq_preimage ζ hδ.1.le hδ.2).symm
        have hmeas_arc : MeasurableSet ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) :=
          ((isCompact_Icc.image Circle.exp.continuous).image
            (continuous_const.mul continuous_id)).isClosed.measurableSet
        have hfun : (fun ξ : Circle ↦ F ξ δ) =
            ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)).indicator
              (fun _ ↦ radialPoissonDerivNeg r δ) := by
          ext ξ
          dsimp [F]
          by_cases hξ : θ ξ ≤ δ
          · rw [ite_eq_left hξ, Set.indicator_of_mem (hset_eq ▸ hξ)]
          · rw [ite_eq_right hξ, Set.indicator_of_notMem (hset_eq ▸ hξ)]
        rw [hfun, integral_indicator hmeas_arc, setIntegral_const, smul_eq_mul, mul_comm]

private lemma circleLebesgueMeasure_centeredArc (ζ : Circle) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ π) :
    circleLebesgueMeasure ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) =
      ENNReal.ofReal (δ / π) := by
  have hmeas : MeasurableSet ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) :=
    ((isCompact_Icc.image Circle.exp.continuous).image
      (continuous_const.mul continuous_id)).isClosed.measurableSet
  have hpre : (fun z : Circle ↦ ζ * z) ⁻¹'
      ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) = Circle.exp '' Icc (-δ) δ := by
    ext z
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨w, hw, hzw⟩
      have hmul : w = z := mul_left_cancel (a := ζ) hzw
      exact hmul ▸ hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  rw [← (measurePreserving_mul_circleLebesgueMeasure ζ).measure_preimage hmeas.nullMeasurableSet,
    hpre, circleLebesgueMeasure_exp_image_Icc hδ0 hδπ]

private lemma ae_tendsto_arc_div (μ : Measure Circle) [IsFiniteMeasure μ] :
    ∀ᵐ ζ ∂circleLebesgueMeasure,
      Tendsto (fun δ : ℝ ↦
          μ.real ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) / (δ / π))
        (𝓝[>] 0) (𝓝 (μ.rnDeriv circleLebesgueMeasure ζ).toReal) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let e₀ : Circle ≃ᵐ Ioc (-π) (-π + 2 * π) :=
    AddCircle.homeomorphCircle'.symm.toMeasurableEquiv.trans
      (AddCircle.measurableEquivIoc (2 * π) (-π))
  have hIoc_eq : Ioc (-π) (-π + 2 * π) = Ioc (-π) π := by
    rw [show (-π + 2 * π : ℝ) = π by ring]
  let c : Ioc (-π) (-π + 2 * π) ≃ᵐ Ioc (-π) π :=
    { toEquiv := Set.equivOfEq hIoc_eq
      measurable_toFun := measurable_subtypeVal.subtype_mk
      measurable_invFun := measurable_subtypeVal.subtype_mk }
  let e : Circle ≃ᵐ Ioc (-π) π := e₀.trans c
  have he_symm : ∀ t : Ioc (-π) π, e.symm t = Circle.exp t.val := fun t ↦ by
    have ht' : t.val ∈ Ioc (-π) (-π + 2 * π) := ⟨t.property.1, by linarith [t.property.2]⟩
    have hc : c.symm t = ⟨t.val, ht'⟩ := rfl
    have he0 : e.symm t = e₀.symm (c.symm t) := rfl
    rw [he0, hc]
    have hme : e₀.symm ⟨t.val, ht'⟩ =
        AddCircle.homeomorphCircle' ((AddCircle.measurableEquivIoc (2 * π)
            (-π)).symm ⟨t.val, ht'⟩) :=
      rfl
    rw [hme, (MeasurableEquiv.symm_apply_eq _).2 (AddCircle.equivIoc_coe_eq ht').symm,
      AddCircle.homeomorphCircle'_apply_mk]
  let ι : Ioc (-π) π → ℝ := Subtype.val
  have hι_me : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal measurableSet_Ioc
  have hie_me : MeasurableEmbedding (ι ∘ e) := hι_me.comp e.measurableEmbedding
  let ρ : Measure ℝ := μ.map (ι ∘ e)
  let ν : Measure ℝ := circleLebesgueMeasure.map (ι ∘ e)
  have _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hbes := Besicovitch.ae_tendsto_rnDeriv ρ ν
  have hbes' : ∀ᵐ ζ ∂circleLebesgueMeasure,
      Tendsto (fun r ↦ ρ (Metric.closedBall ((e ζ : Ioc (-π) π) : ℝ) r) /
          ν (Metric.closedBall ((e ζ : Ioc (-π) π) : ℝ) r))
        (𝓝[>] 0) (𝓝 (ρ.rnDeriv ν ((e ζ : Ioc (-π) π) : ℝ))) :=
    ae_of_ae_map hie_me.measurable.aemeasurable hbes
  have h_rn_lt : ∀ᵐ ζ ∂circleLebesgueMeasure, ρ.rnDeriv ν ((e ζ : Ioc (-π) π) : ℝ) ≠ ∞ :=
    ae_of_ae_map hie_me.measurable.aemeasurable (Measure.rnDeriv_ne_top ρ ν)
  have h_rn_e : ∀ᵐ ζ ∂circleLebesgueMeasure,
      ρ.rnDeriv ν ((e ζ : Ioc (-π) π) : ℝ) = μ.rnDeriv circleLebesgueMeasure ζ :=
    hie_me.rnDeriv_map μ circleLebesgueMeasure
  have h_not_pi : ∀ᵐ ζ ∂circleLebesgueMeasure, (e ζ : Ioc (-π) π).val ≠ π := by
    have hm_sing : circleLebesgueMeasure {(-1 : Circle)} = 0 := by
      have h0 := circleLebesgueMeasure_exp_image_Icc le_rfl Real.pi_pos.le
      rw [zero_div, ENNReal.ofReal_zero] at h0
      have heq : Circle.exp '' Icc (-0) (0 : ℝ) = {(1 : Circle)} := by simp
      rw [heq] at h0
      have hpre : (fun z : Circle ↦ (-1 : Circle) * z) ⁻¹' {(-1 : Circle)} = {(1 : Circle)} := by
        ext z; simp
      rw [← (measurePreserving_mul_circleLebesgueMeasure (-1)).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet, hpre, h0]
    have hexp_pi : Circle.exp π = (-1 : Circle) := by
      ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    have heq_set : {ζ : Circle | ¬ (e ζ : Ioc (-π) π).val ≠ π} = {(-1 : Circle)} := by
      ext ζ
      simp only [Set.mem_ofPred_eq, not_not, mem_singleton_iff]
      constructor
      · intro h
        have h1 : e.symm (e ζ) = e.symm ⟨π, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩ := by
          congr 1; exact Subtype.ext h
        rw [e.symm_apply_apply, he_symm] at h1
        exact h1.trans hexp_pi
      · intro h
        rw [h]
        have h1 : e (-1 : Circle) = ⟨π, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩ := by
          apply e.symm.injective
          rw [e.symm_apply_apply, he_symm]
          exact hexp_pi.symm
        exact congrArg Subtype.val h1
    rw [ae_iff, heq_set, hm_sing]
  filter_upwards [hbes', h_rn_lt, h_rn_e, h_not_pi] with ζ hlim hlt hrn hne
  let t : Ioc (-π) π := e ζ
  have ht_lo : -π < t.val := t.property.1
  have ht_hi : t.val < π := lt_of_le_of_ne t.property.2 hne
  let δ₀ : ℝ := min (t.val + π) (min (π - t.val) π)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (lt_min (by linarith) Real.pi_pos)
  have hlim_real : Tendsto (fun r ↦
        (ρ (Metric.closedBall (t : ℝ) r) / ν (Metric.closedBall (t : ℝ) r)).toReal)
      (𝓝[>] 0) (𝓝 (μ.rnDeriv circleLebesgueMeasure ζ).toReal) := by
    rw [← hrn]
    exact (ENNReal.tendsto_toReal hlt).comp hlim
  refine hlim_real.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hsub : Icc (t.val - δ) (t.val + δ) ⊆ Ioc (-π) π := fun s hs ↦ by
    have h1 : δ < t.val + π := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have h2 : δ < π - t.val := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hδπ : δ ≤ π :=
    hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have himg : e.symm '' (ι ⁻¹' Icc (t.val - δ) (t.val + δ)) =
      (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ) := by
    ext w
    simp only [mem_image, mem_preimage, mem_Icc, ι]
    have hζ_eq : Circle.exp t.val = ζ := by rw [← he_symm t]; exact e.symm_apply_apply ζ
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Circle.exp (s.val - t.val),
        ⟨s.val - t.val, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, ?_⟩
      rw [he_symm s, ← hζ_eq, ← Circle.exp_add]
      congr 1; ring
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      have hmem : t.val + v ∈ Ioc (-π) π := hsub ⟨by linarith [hv.1], by linarith [hv.2]⟩
      refine ⟨⟨t.val + v, hmem⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
      rw [he_symm ⟨t.val + v, hmem⟩, ← hζ_eq, Circle.exp_add]
  have hpre_eq : (ι ∘ e) ⁻¹' Icc (t.val - δ) (t.val + δ) =
      (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ) := by
    rw [← himg]
    ext w
    simp only [Function.comp_apply, mem_preimage, mem_image]
    constructor
    · intro h; exact ⟨e w, h, e.symm_apply_apply w⟩
    · rintro ⟨s, hs, rfl⟩; simpa using hs
  have hρ_eq : ρ (Metric.closedBall (t : ℝ) δ) =
      μ ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) := by
    rw [Real.closedBall_eq_Icc, Measure.map_apply hie_me.measurable measurableSet_Icc, hpre_eq]
  have hν_eq : ν (Metric.closedBall (t : ℝ) δ) = ENNReal.ofReal (δ / π) := by
    rw [Real.closedBall_eq_Icc, Measure.map_apply hie_me.measurable measurableSet_Icc, hpre_eq,
      circleLebesgueMeasure_centeredArc ζ hδ.1.le hδπ]
  rw [hρ_eq, hν_eq, ENNReal.toReal_div, ENNReal.toReal_ofReal (div_nonneg hδ.1.le Real.pi_pos.le)]
  rfl

private lemma tendsto_integral_poissonKernel_radial_of_arc_div
    (μ : Measure Circle) [IsFiniteMeasure μ] (ζ : Circle) {L : ℝ}
    (hζ : Tendsto (fun δ : ℝ ↦
        μ.real ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) / (δ / π))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ)
      (𝓝[<] 1) (𝓝 L) := by
  let arc : ℝ → Set Circle := fun δ ↦ (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hζ (ε / 3) hε3
  let δ₀ : ℝ := min (δ₁ / 2) (π / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ₁) (half_pos Real.pi_pos)
  have hδ₀_lt_δ₁ : δ₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hδ₀_lt_π : δ₀ < π := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin (δ₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ₀_pos) (by linarith [Real.pi_pos])
  let M : ℝ := μ.real Set.univ + |L|
  have hM : 0 ≤ M := add_nonneg measureReal_nonneg (abs_nonneg L)
  have hprof_lim_pi : Tendsto (fun r : ℝ ↦ radialPoissonProfile r π) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ radialPoissonProfile r π) 1 := by
      dsimp [radialPoissonProfile]
      have hden : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.sin (π / 2) ^ 2 ≠ 0 := by
        simp [Real.sin_pi_div_two]
      exact (ContinuousAt.div
        (continuousAt_const.sub (continuousAt_id.pow 2))
        (((continuousAt_const.sub continuousAt_id).pow 2).add
          ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)) hden)
    have hval : radialPoissonProfile 1 π = 0 := by simp [radialPoissonProfile]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprof_lim_δ₀ : Tendsto (fun r : ℝ ↦ radialPoissonProfile r δ₀) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ radialPoissonProfile r δ₀) 1 := by
      dsimp [radialPoissonProfile]
      have hden : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.sin (δ₀ / 2) ^ 2 ≠ 0 := by
        simp [hsin_pos.ne']
      exact (ContinuousAt.div
        (continuousAt_const.sub (continuousAt_id.pow 2))
        (((continuousAt_const.sub continuousAt_id).pow 2).add
          ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)) hden)
    have hval : radialPoissonProfile 1 δ₀ = 0 := by simp [radialPoissonProfile]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hr.1
  have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), radialPoissonProfile r π * (μ.real Set.univ + |L|) < ε / 3 := by
    have hlim := hprof_lim_pi.mul_const (μ.real Set.univ + |L|)
    rw [zero_mul] at hlim
    exact (hlim.eventually (gt_mem_nhds hε3))
  have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), radialPoissonProfile r δ₀ * (μ.real Set.univ + |L|) < ε / 3 := by
    have hlim := hprof_lim_δ₀.mul_const (μ.real Set.univ + |L|)
    rw [zero_mul] at hlim
    exact (hlim.eventually (gt_mem_nhds hε3))
  have hall : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      0 < r ∧ radialPoissonProfile r π * (μ.real Set.univ + |L|) < ε / 3 ∧
        radialPoissonProfile r δ₀ * (μ.real Set.univ + |L|) < ε / 3 :=
    h1.and (h2.and h3)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨η, hη, hη_prop⟩ := hall
  refine ⟨η, hη, fun {r} hr_lt hdist ↦ ?_⟩
  obtain ⟨hr0, hpi_small, hδ₀_small⟩ := hη_prop hdist hr_lt
  have hr1 : r < 1 := hr_lt
  have hμ_lc := radialPoisson_layer_cake μ ζ hr0 hr1
  have hm_lc := radialPoisson_layer_cake circleLebesgueMeasure ζ hr0 hr1
  have hz_ball : ‖(r : ℂ) * (ζ : ℂ)‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hm_one :
      ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure = 1 :=
    integral_poissonKernel_circleLebesgueMeasure hz_ball
  have hm_univ : circleLebesgueMeasure.real Set.univ = 1 := by simp [measureReal_def]
  have hm_arc : ∀ δ ∈ Ioc 0 π, circleLebesgueMeasure.real (arc δ) = δ / π := fun δ hδ ↦ by
    rw [measureReal_def, circleLebesgueMeasure_centeredArc ζ hδ.1.le hδ.2,
      ENNReal.toReal_ofReal (div_nonneg hδ.1.le Real.pi_pos.le)]
  have hm_int : ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume =
      1 - radialPoissonProfile r π := by
    have hm_congr : ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * circleLebesgueMeasure.real (arc δ)
        ∂volume = ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioc fun δ hδ ↦ by rw [hm_arc δ hδ]
    have hm_sum : radialPoissonProfile r π +
        ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume = 1 := by
      calc
        radialPoissonProfile r π + ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume
            = radialPoissonProfile r π * circleLebesgueMeasure.real Set.univ +
                ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ *
                  circleLebesgueMeasure.real (arc δ) ∂volume := by
              rw [hm_univ, mul_one, hm_congr]
        _ = ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
              ∂circleLebesgueMeasure := hm_lc.symm
        _ = 1 := hm_one
    linarith
  have hprof_pi_nonneg : 0 ≤ radialPoissonProfile r π := by
    dsimp [radialPoissonProfile]
    have _hden := radialPoissonDenom_pos hr0 hr1 π
    have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
    positivity
  have _hprof_pi_le_one : radialPoissonProfile r π ≤ 1 := by
    dsimp [radialPoissonProfile]
    rw [div_le_one (radialPoissonDenom_pos hr0 hr1 π)]
    have hsin_pi : Real.sin (π / 2) = 1 := Real.sin_pi_div_two
    rw [hsin_pi]
    nlinarith
  have hcont_g : Continuous (radialPoissonDerivNeg r) := Continuous.div (by fun_prop)
    ((continuous_const.add ((continuous_const.mul ((Real.continuous_sin.comp
      (continuous_id.div_const 2)).pow 2)))).pow 2)
    (fun s ↦ pow_ne_zero 2 (radialPoissonDenom_pos hr0 hr1 s).ne')
  have hmono_arc : Monotone (fun δ : ℝ ↦ μ.real (arc δ)) := fun δ₁ δ₂ h12 ↦
    measureReal_mono (Set.image_mono (Set.image_mono (Icc_subset_Icc (neg_le_neg h12) h12)))
  have hint_g : IntegrableOn (radialPoissonDerivNeg r) (Ioc 0 π) volume :=
    hcont_g.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint1 : IntegrableOn (fun δ ↦ radialPoissonDerivNeg r δ * μ.real (arc δ))
      (Ioc 0 π) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g.continuousOn
    refine Integrable.of_bound ?_ (C * μ.real Set.univ) ?_
    · exact hcont_g.aestronglyMeasurable.restrict.mul hmono_arc.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul (hC δ ⟨hδ.1.le, hδ.2⟩) (measureReal_mono (Set.subset_univ _))
        measureReal_nonneg ((norm_nonneg _).trans (hC δ ⟨hδ.1.le, hδ.2⟩))
  have hint2 : IntegrableOn (fun δ ↦ radialPoissonDerivNeg r δ * (L * (δ / π)))
      (Ioc 0 π) volume := by
    have hcont2 : Continuous (fun δ : ℝ ↦ radialPoissonDerivNeg r δ * (L * (δ / π))) :=
      hcont_g.mul (continuous_const.mul (continuous_id.div_const π))
    exact hcont2.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_eq :
      ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ - L =
        radialPoissonProfile r π * (μ.real Set.univ - L) +
          ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume := by
    have hsub : ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume =
        (∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * μ.real (arc δ) ∂volume) -
          L * ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume := by
      have hcongr : (fun δ ↦ radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π))) =
          fun δ ↦ radialPoissonDerivNeg r δ * μ.real (arc δ) -
            radialPoissonDerivNeg r δ * (L * (δ / π)) := by
        ext δ; ring
      rw [hcongr, integral_sub hint1 hint2]
      congr 1
      have hcongr2 : (fun δ ↦ radialPoissonDerivNeg r δ * (L * (δ / π))) =
          fun δ ↦ L * (radialPoissonDerivNeg r δ * (δ / π)) := by
        ext δ; ring
      rw [hcongr2, integral_const_mul]
    rw [hμ_lc, hsub, hm_int]
    ring
  have hint_diff : IntegrableOn
      (fun δ ↦ radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π))) (Ioc 0 π) volume := by
    have hsub := hint1.sub hint2
    refine hsub.congr_fun (fun δ _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.sub_apply]
    ring
  have hIoc_union : Ioc 0 π = Ioc 0 δ₀ ∪ Ioc δ₀ π :=
    (Set.Ioc_union_Ioc_eq_Ioc hδ₀_pos.le hδ₀_lt_π.le).symm
  have hsplit : ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume =
      (∫ δ in Ioc 0 δ₀, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume) +
        ∫ δ in Ioc δ₀ π, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume := by
    rw [hIoc_union]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_diff.mono_set (Ioc_subset_Ioc_right hδ₀_lt_π.le))
      (hint_diff.mono_set (Ioc_subset_Ioc_left hδ₀_pos.le))
  have hpart1 : ‖∫ δ in Ioc 0 δ₀,
      radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖ ≤ ε / 3 := by
    have hnorm_le : ‖∫ δ in Ioc 0 δ₀,
        radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖ ≤
        ∫ δ in Ioc 0 δ₀, (ε / 3) * (radialPoissonDerivNeg r δ * (δ / π)) ∂volume := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · have hint_m : IntegrableOn (fun δ ↦ radialPoissonDerivNeg r δ * (δ / π))
            (Ioc 0 δ₀) volume :=
          (hcont_g.mul (continuous_id.div_const π)).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        exact hint_m.const_mul (ε / 3)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
        have hg0 : 0 ≤ radialPoissonDerivNeg r δ :=
          radialPoissonDerivNeg_nonneg hr0 hr1 hδ.1.le (hδ.2.trans hδ₀_lt_π.le)
        have hdist_δ : dist δ 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
          exact hδ.2.trans_lt hδ₀_lt_δ₁
        have hnear_δ := hnear hδ.1 hdist_δ
        rw [Real.dist_eq] at hnear_δ
        have hδ_pos : 0 < δ / π := div_pos hδ.1 Real.pi_pos
        have hdiff_le : |μ.real (arc δ) - L * (δ / π)| ≤ (ε / 3) * (δ / π) := by
          have hmul : |μ.real (arc δ) / (δ / π) - L| * (δ / π) ≤ (ε / 3) * (δ / π) :=
            mul_le_mul_of_nonneg_right hnear_δ.le hδ_pos.le
          have hmul' : |μ.real (arc δ) / (δ / π) - L| * |δ / π| ≤ (ε / 3) * (δ / π) := by
            rwa [abs_of_pos hδ_pos]
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hδ_pos.ne'] at hmul'
          exact hmul'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
        calc
          radialPoissonDerivNeg r δ * |μ.real (arc δ) - L * (δ / π)|
              ≤ radialPoissonDerivNeg r δ * ((ε / 3) * (δ / π)) :=
                mul_le_mul_of_nonneg_left hdiff_le hg0
          _ = (ε / 3) * (radialPoissonDerivNeg r δ * (δ / π)) := by ring
    refine hnorm_le.trans ?_
    rw [integral_const_mul]
    have hsub_le : ∫ δ in Ioc 0 δ₀, radialPoissonDerivNeg r δ * (δ / π) ∂volume ≤
        ∫ δ in Ioc 0 π, radialPoissonDerivNeg r δ * (δ / π) ∂volume := by
      refine setIntegral_mono_set ?_ ?_
        (ae_of_all _ fun _ hδ ↦ Ioc_subset_Ioc_right hδ₀_lt_π.le hδ)
      · exact (hcont_g.mul (continuous_id.div_const π)).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
        exact mul_nonneg (radialPoissonDerivNeg_nonneg hr0 hr1 hδ.1.le hδ.2)
          (div_nonneg hδ.1.le Real.pi_pos.le)
    rw [hm_int] at hsub_le
    have hle1 : 1 - radialPoissonProfile r π ≤ 1 := by linarith
    calc
      ε / 3 * ∫ δ in Ioc 0 δ₀, radialPoissonDerivNeg r δ * (δ / π) ∂volume
          ≤ ε / 3 * (1 - radialPoissonProfile r π) :=
            mul_le_mul_of_nonneg_left hsub_le hε3.le
      _ ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left hle1 hε3.le
      _ = ε / 3 := mul_one _
  have hpart2 : ‖∫ δ in Ioc δ₀ π,
      radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖ < ε / 3 := by
    have hnorm_le : ‖∫ δ in Ioc δ₀ π,
        radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖ ≤
        ∫ δ in Ioc δ₀ π, (μ.real Set.univ + |L|) * radialPoissonDerivNeg r δ ∂volume := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · exact (hint_g.mono_set (Ioc_subset_Ioc_left hδ₀_pos.le)).const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
        have hδ_pos : 0 ≤ δ := (hδ₀_pos.trans hδ.1).le
        have hg0 : 0 ≤ radialPoissonDerivNeg r δ :=
          radialPoissonDerivNeg_nonneg hr0 hr1 hδ_pos hδ.2
        have hδπ : δ / π ≤ 1 := (div_le_one Real.pi_pos).mpr hδ.2
        have hdiff_le : |μ.real (arc δ) - L * (δ / π)| ≤ μ.real Set.univ + |L| := by
          calc
            |μ.real (arc δ) - L * (δ / π)|
                ≤ |μ.real (arc δ)| + |L * (δ / π)| := abs_sub _ _
            _ = μ.real (arc δ) + |L| * (δ / π) := by
                rw [abs_of_nonneg measureReal_nonneg, abs_mul,
                  abs_of_nonneg (div_nonneg hδ_pos Real.pi_pos.le)]
            _ ≤ μ.real Set.univ + |L| * 1 :=
                add_le_add (measureReal_mono (Set.subset_univ _))
                  (mul_le_mul_of_nonneg_left hδπ (abs_nonneg L))
            _ = μ.real Set.univ + |L| := by rw [mul_one]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
        calc
          radialPoissonDerivNeg r δ * |μ.real (arc δ) - L * (δ / π)|
              ≤ radialPoissonDerivNeg r δ * (μ.real Set.univ + |L|) :=
                mul_le_mul_of_nonneg_left hdiff_le hg0
          _ = (μ.real Set.univ + |L|) * radialPoissonDerivNeg r δ := by ring
    have hint_δ₀π : ∫ δ in Ioc δ₀ π, radialPoissonDerivNeg r δ ∂volume =
        radialPoissonProfile r δ₀ - radialPoissonProfile r π := by
      rw [← intervalIntegral.integral_of_le hδ₀_lt_π.le]
      have hderiv : ∀ δ ∈ uIcc δ₀ π,
          HasDerivAt (fun x ↦ -radialPoissonProfile r x) (radialPoissonDerivNeg r δ) δ :=
        fun δ _ ↦ (hasDerivAt_radialPoissonProfile hr0 hr1 δ).neg.congr_deriv (neg_neg _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_g.intervalIntegrable δ₀ π)
      linarith
    rw [integral_const_mul, hint_δ₀π] at hnorm_le
    have hle_δ₀ : (μ.real Set.univ + |L|) * (radialPoissonProfile r δ₀ - radialPoissonProfile r π) ≤
        radialPoissonProfile r δ₀ * (μ.real Set.univ + |L|) := by
      nlinarith
    exact hnorm_le.trans_lt (hle_δ₀.trans_lt hδ₀_small)
  have hpart0 : ‖radialPoissonProfile r π * (μ.real Set.univ - L)‖ < ε / 3 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprof_pi_nonneg]
    have hle : |μ.real Set.univ - L| ≤ μ.real Set.univ + |L| := by
      calc
        |μ.real Set.univ - L| ≤ |μ.real Set.univ| + |L| := abs_sub _ _
        _ = μ.real Set.univ + |L| := by rw [abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_left hle hprof_pi_nonneg).trans_lt hpi_small
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff_eq, hsplit]
  have htri : ‖radialPoissonProfile r π * (μ.real Set.univ - L) +
        ((∫ δ in Ioc 0 δ₀, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume) +
          ∫ δ in Ioc δ₀ π, radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume)‖ ≤
      ‖radialPoissonProfile r π * (μ.real Set.univ - L)‖ +
        (‖∫ δ in Ioc 0 δ₀,
            radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖ +
          ‖∫ δ in Ioc δ₀ π,
            radialPoissonDerivNeg r δ * (μ.real (arc δ) - L * (δ / π)) ∂volume‖) :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  linarith

/-- **Fatou's radial limit theorem** for finite Borel measures on `Circle`: for any finite Borel
measure `μ` on `Circle` and `circleLebesgueMeasure`-almost every `ζ : Circle`, the Poisson
integral `r ↦ ∫ ξ, poissonKernel 0 (r * ζ) ξ ∂μ` converges as `r → 1⁻` to the Radon–Nikodym
derivative `(μ.rnDeriv circleLebesgueMeasure ζ).toReal`. -/
theorem tendsto_integral_poissonKernel_radial_ae (μ : Measure Circle) [IsFiniteMeasure μ] :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Tendsto (fun r : ℝ ↦ ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ)
        (𝓝[<] 1) (𝓝 (μ.rnDeriv circleLebesgueMeasure ζ).toReal) := by
  filter_upwards [ae_tendsto_arc_div μ] with ζ hζ
  exact tendsto_integral_poissonKernel_radial_of_arc_div μ ζ hζ

/-! ### Stolz Harnack Comparison and Nontangential Limits -/

/-- **Stolz-region Poisson kernel Harnack inequality**: for `ζ, ξ : Circle`, `M : ℝ`, and
`z ∈ Complex.stolzRegion (ζ : ℂ) M`,
`poissonKernel 0 z ξ ≤ (M + 2) ^ 2 * poissonKernel 0 (‖z‖ * ζ) ξ`. -/
theorem poissonKernel_stolz_le_radial (ζ ξ : Circle) {M : ℝ} {z : ℂ}
    (hz : z ∈ Complex.stolzRegion (ζ : ℂ) M) :
    poissonKernel 0 z (ξ : ℂ) ≤
      (M + 2) ^ 2 * poissonKernel 0 ((‖z‖ : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
  rw [Complex.mem_stolzRegion_iff] at hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hM0 : 0 < M := by
    have hnn : 0 ≤ ‖(ζ : ℂ) - z‖ := norm_nonneg _
    nlinarith [hz.2]
  have hr_norm : ‖((‖z‖ : ℂ) * (ζ : ℂ))‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Circle.norm_coe ζ, mul_one]
  have h_xi_z : 1 - ‖z‖ ≤ ‖(ξ : ℂ) - z‖ := by
    simpa [Circle.norm_coe ξ] using norm_sub_norm_le (ξ : ℂ) z
  have h_xi_rz : ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ≤ (M + 2) * ‖(ξ : ℂ) - z‖ := by
    have htri1 : ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ≤
        ‖(ξ : ℂ) - z‖ + ‖z - (‖z‖ : ℂ) * (ζ : ℂ)‖ := by
      simpa using norm_add_le ((ξ : ℂ) - z) (z - (‖z‖ : ℂ) * (ζ : ℂ))
    have htri2 : ‖z - (‖z‖ : ℂ) * (ζ : ℂ)‖ ≤ ‖(ζ : ℂ) - z‖ + ‖(ζ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ := by
      have hid : z - (‖z‖ : ℂ) * (ζ : ℂ) = ((ζ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)) - ((ζ : ℂ) - z) := by
        ring
      rw [hid, add_comm]
      exact norm_sub_le _ _
    have hrad : ‖(ζ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ = 1 - ‖z‖ := by
      rw [show (ζ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ) = ((1 - ‖z‖ : ℝ) : ℂ) * (ζ : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le, Circle.norm_coe ζ, mul_one]
    have _h_z_rz : ‖z - (‖z‖ : ℂ) * (ζ : ℂ)‖ < (M + 1) * (1 - ‖z‖) := by
      linarith [hz.2, hrad]
    nlinarith
  have hden_z_pos : 0 < ‖(ξ : ℂ) - z‖ := lt_of_lt_of_le h1z_pos h_xi_z
  have hden_rz_pos : 0 < ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ := by
    have : 1 - ‖((‖z‖ : ℂ) * (ζ : ℂ))‖ ≤ ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ := by
      simpa [Circle.norm_coe ξ] using norm_sub_norm_le (ξ : ℂ) ((‖z‖ : ℂ) * (ζ : ℂ))
    linarith
  have hsq : ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ^ 2 ≤ ((M + 2) * ‖(ξ : ℂ) - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_xi_rz 2
  have hpk1 : poissonKernel 0 z (ξ : ℂ) = (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2 := by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe ξ, one_pow]
  have hpk2 : poissonKernel 0 ((‖z‖ : ℂ) * (ζ : ℂ)) (ξ : ℂ) =
      (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ^ 2 := by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe ξ, one_pow, hr_norm]
  rw [hpk1, hpk2]
  have hnum_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc
    (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2
        = ((M + 2) ^ 2 * (1 - ‖z‖ ^ 2)) / ((M + 2) * ‖(ξ : ℂ) - z‖) ^ 2 := by
          have hM2 : M + 2 ≠ 0 := by linarith
          field_simp [hden_z_pos.ne', hM2]
    _ ≤ ((M + 2) ^ 2 * (1 - ‖z‖ ^ 2)) / ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ^ 2 := by
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_rz_pos) hsq
    _ = (M + 2) ^ 2 * ((1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - (‖z‖ : ℂ) * (ζ : ℂ)‖ ^ 2) := by ring

private lemma tendsto_norm_nhdsLT_of_stolzRegion (ζ : Circle) (M : ℝ) :
    Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[(Complex.stolzRegion (ζ : ℂ) M)] (ζ : ℂ)) (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝 (ζ : ℂ)) (𝓝 ‖(ζ : ℂ)‖) :=
      continuous_norm.tendsto _
    rw [Circle.norm_coe ζ] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Complex.mem_stolzRegion_iff] at hz
    exact mem_ball_zero_iff.mp hz.1

/-- If the radial Poisson integral of a finite measure `ν` vanishes at `ζ` as `r → 1⁻`, then its
Poisson integral has nontangential limit `0` at `ζ`. -/
theorem tendsto_integral_poissonKernel_nontangential_of_radial_zero
    (ν : Measure Circle) [IsFiniteMeasure ν] (ζ : Circle)
    (hrad : Tendsto (fun r : ℝ ↦ ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν)
      (𝓝[<] 1) (𝓝 0)) :
    Complex.HasNontangentialLimit
      (fun z : ℂ ↦ ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν : ℝ) : ℂ)) (ζ : ℂ) 0 := by
  rw [Complex.hasNontangentialLimit_iff]
  intro M _
  rw [← Complex.ofReal_zero]
  refine (Complex.continuous_ofReal.tendsto 0).comp ?_
  have hbound_lim : Tendsto (fun z : ℂ ↦
      (M + 2) ^ 2 * ∫ ξ : Circle, poissonKernel 0 ((‖z‖ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν)
      (𝓝[(Complex.stolzRegion (ζ : ℂ) M)] (ζ : ℂ)) (𝓝 0) := by
    have hcomp := ((tendsto_const_nhds (x := (M + 2) ^ 2)).mul
      (hrad.comp (tendsto_norm_nhdsLT_of_stolzRegion ζ M)))
    simpa [mul_zero] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Complex.mem_stolzRegion_iff] at hz
    refine integral_nonneg fun ξ ↦ TauCeti.poissonKernel_nonneg ?_
    have h1 : ‖z - (0 : ℂ)‖ ≤ ‖(ξ : ℂ) - (0 : ℂ)‖ := by
      rw [sub_zero, sub_zero, Circle.norm_coe ξ]
      exact (mem_ball_zero_iff.mp hz.1).le
    exact h1
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz).1
    have hrz1 : ‖(‖z‖ : ℂ) * (ζ : ℂ)‖ < 1 := by
      simpa [Circle.norm_coe ζ, Complex.norm_real] using hz1
    have hK_int :
        Integrable (fun ξ : Circle ↦ poissonKernel 0 ((‖z‖ : ℂ) * (ζ : ℂ)) (ξ : ℂ)) ν := by
      have hnot : (‖z‖ : ℂ) * (ζ : ℂ) ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
        rw [mem_sphere_zero_iff_norm] at hm; exact hrz1.ne hm
      have hcont : Continuous (fun ξ : Circle ↦
          poissonKernel 0 ((‖z‖ : ℂ) * (ζ : ℂ)) (ξ : ℂ)) :=
        (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtypeVal
          fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul]
    refine integral_mono ?_ (hK_int.const_mul ((M + 2) ^ 2))
      fun ξ ↦ poissonKernel_stolz_le_radial ζ ξ hz
    have hnot : z ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
      rw [mem_sphere_zero_iff_norm] at hm; exact hz1.ne hm
    have hcont : Continuous (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) :=
      (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtypeVal
        fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_exp_Ioc_of_integrable_circle {h : Circle → ℝ}
    (hh_int : Integrable h circleLebesgueMeasure) (t : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ h (Circle.exp θ)) (Ioc t (t + 2 * π)) volume := by
  let ν₀ : Measure ℝ := volume.restrict (Ioc t (t + 2 * π))
  let ν : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • ν₀
  have hmap_circle : circleLebesgueMeasure = ν.map Circle.exp :=
    circleLebesgueMeasure_eq_map_exp_Ioc t
  have hint_ν : Integrable (fun θ : ℝ ↦ h (Circle.exp θ)) ν := by
    rw [hmap_circle] at hh_int
    exact (integrable_map_measure hh_int.aestronglyMeasurable
      Circle.exp.continuous.measurable.aemeasurable).mp hh_int
  have hsmul : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.two_pi_pos)
  exact (MeasureTheory.integrable_smul_measure hsmul ENNReal.ofReal_ne_top).mp hint_ν

private lemma tendsto_arc_div_of_isLebesguePoint_exp {h : Circle → ℝ} (hh0 : ∀ ξ : Circle, 0 ≤ h ξ)
    (hh_int : Integrable h circleLebesgueMeasure) {θ₀ L : ℝ}
    (hL_pt : Tendsto (fun δ : ℝ ↦ ⨍ t in Metric.ball θ₀ δ, |h (Circle.exp t) - L| ∂volume)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ ↦
        (circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).real
            ((fun z : Circle ↦ Circle.exp θ₀ * z) '' (Circle.exp '' Icc (-δ) δ)) /
          (δ / π))
      (𝓝[>] 0) (𝓝 L) := by
  have hh_loc : IntegrableAtFilter (fun t : ℝ ↦ h (Circle.exp t)) (𝓝 θ₀) volume := by
    have hIoo : Ioo (θ₀ - π) (θ₀ + π) ∈ 𝓝 θ₀ :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨Ioo (θ₀ - π) (θ₀ + π), hIoo, ?_⟩
    exact (integrable_exp_Ioc_of_integrable_circle hh_int (θ₀ - π)).mono_set
      (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hLP := PaperLib.MeasureTheory.isLebesguePoint_of_tendsto_average_abs_sub hh_loc hL_pt
  have havg_L : Tendsto (fun δ : ℝ ↦ ⨍ t in Metric.ball θ₀ δ, h (Circle.exp t) ∂volume)
      (𝓝[>] 0) (𝓝 L) := by
    simpa [← hLP.1] using hLP.2.tendsto_setAverage hh_loc
  refine havg_L.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ ⟨hδ0, hδπ⟩
  set ζ : Circle := Circle.exp θ₀
  set S : Set Circle := (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)
  have hS_meas : MeasurableSet S :=
    ((isCompact_Icc.image Circle.exp.continuous).image
      (continuous_const.mul continuous_id)).isClosed.measurableSet
  have hwd_real : (circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).real S =
      ∫ ξ in S, h ξ ∂circleLebesgueMeasure := by
    have h_meas_h : AEStronglyMeasurable h circleLebesgueMeasure := hh_int.aestronglyMeasurable
    have hfin : (∫⁻ ξ in S, ENNReal.ofReal (h ξ) ∂circleLebesgueMeasure) ≠ ⊤ := by
      have hle : ∫⁻ ξ in S, ENNReal.ofReal (h ξ) ∂circleLebesgueMeasure ≤
          ∫⁻ ξ : Circle, ‖h ξ‖ₑ ∂circleLebesgueMeasure := by
        refine (setLIntegral_le_lintegral _ _).trans_eq ?_
        refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        change ENNReal.ofReal (h ξ) = ‖h ξ‖ₑ
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh0 ξ)]
      exact ne_top_of_le_ne_top hh_int.hasFiniteIntegral.ne hle
    rw [measureReal_def, withDensity_apply _ hS_meas]
    have heq : ∫ ξ in S, h ξ ∂circleLebesgueMeasure =
        (∫⁻ ξ in S, ENNReal.ofReal (h ξ) ∂circleLebesgueMeasure).toReal := by
      have h_eq' := integral_eq_lintegral_of_nonneg_ae
        (μ := circleLebesgueMeasure.restrict S)
        (ae_restrict_of_ae (ae_of_all circleLebesgueMeasure hh0)) h_meas_h.restrict
      exact h_eq'
    have h_ofReal_int : ENNReal.ofReal (∫ ξ in S, h ξ ∂circleLebesgueMeasure) =
        ∫⁻ ξ in S, ENNReal.ofReal (h ξ) ∂circleLebesgueMeasure := by
      rw [heq, ENNReal.ofReal_toReal hfin]
    have hint_nn : 0 ≤ ∫ ξ in S, h ξ ∂circleLebesgueMeasure :=
      setIntegral_nonneg hS_meas fun ξ _ ↦ hh0 ξ
    rw [← h_ofReal_int, ENNReal.toReal_ofReal hint_nn]
  have h_set_int : ∫ ξ in S, h ξ ∂circleLebesgueMeasure =
      (2 * π)⁻¹ * ∫ t in Metric.ball θ₀ δ, h (Circle.exp t) ∂volume := by
    have hmap : circleLebesgueMeasure =
        (ENNReal.ofReal (2 * π)⁻¹ •
          volume.restrict (Ioc (θ₀ - π) (θ₀ - π + 2 * π))).map Circle.exp :=
      circleLebesgueMeasure_eq_map_exp_Ioc (θ₀ - π)
    have hpre_eq : Circle.exp ⁻¹' S ∩ Ioc (θ₀ - π) (θ₀ - π + 2 * π) =
        Icc (θ₀ - δ) (θ₀ + δ) := by
      have hsub_ioc : Icc (θ₀ - δ) (θ₀ + δ) ⊆ Ioc (θ₀ - π) (θ₀ - π + 2 * π) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨z, ⟨u, hu, rfl⟩, hze⟩, ht1, ht2⟩
        have h1 : Circle.exp (θ₀ + u) = Circle.exp t := by
          simpa [ζ, Circle.exp_add] using hze
        have hsub1 : (θ₀ + u) - θ₀ ∈ Ioc (-π) π :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hsub2 : t - θ₀ ∈ Ioc (-π) π :=
          ⟨by linarith, by linarith⟩
        have hinj := Circle.exp_injOn_Ioc (by linarith [Real.pi_pos]) hsub1 hsub2
          (by simp only [Circle.exp_sub, h1])
        have htu : t = θ₀ + u := by linarith
        rw [htu]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · intro ht
        refine ⟨⟨Circle.exp (t - θ₀), ⟨t - θ₀, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩,
          hsub_ioc ht⟩
        change Circle.exp θ₀ * Circle.exp (t - θ₀) = Circle.exp t
        rw [← Circle.exp_add, add_sub_cancel]
    have hinter_eq : (Icc (θ₀ - δ) (θ₀ + δ) : Set ℝ) =ᵐ[volume] Metric.ball θ₀ δ := by
      rw [Real.ball_eq_Ioo]
      exact (Ioo_ae_eq_Icc (a := θ₀ - δ) (b := θ₀ + δ)).symm
    have hm_exp : Measurable Circle.exp := Circle.exp.continuous.measurable
    have hint_pre : ∫ ξ in S, h ξ ∂circleLebesgueMeasure =
        (2 * π)⁻¹ * ∫ t in Circle.exp ⁻¹' S ∩ Ioc (θ₀ - π) (θ₀ - π + 2 * π),
          h (Circle.exp t) ∂volume := by
      let μ₀ : Measure ℝ := volume.restrict (Ioc (θ₀ - π) (θ₀ - π + 2 * π))
      have h_res_map : circleLebesgueMeasure.restrict S =
          (ENNReal.ofReal (2 * π)⁻¹ • (μ₀.restrict (Circle.exp ⁻¹' S))).map Circle.exp := by
        rw [hmap, Measure.restrict_map hm_exp hS_meas, Measure.restrict_smul]
      rw [h_res_map]
      have h_meas_map : AEStronglyMeasurable h
          ((ENNReal.ofReal (2 * π)⁻¹ • (μ₀.restrict (Circle.exp ⁻¹' S))).map Circle.exp) := by
        rw [← h_res_map]
        exact hh_int.aestronglyMeasurable.restrict
      rw [integral_map hm_exp.aemeasurable h_meas_map, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul,
        Measure.restrict_restrict (hm_exp hS_meas)]
    rw [hint_pre, hpre_eq, setIntegral_congr_set hinter_eq]
  have hvol_ball : volume.real (Metric.ball θ₀ δ) = 2 * δ := by
    rw [Real.volume_real_ball]
    exact hδ0.le
  rw [hwd_real, h_set_int, setAverage_eq, hvol_ball, smul_eq_mul]
  field_simp [hδ0.ne', Real.pi_pos.ne']

/-- **Pointwise nontangential Poisson convergence at a Lebesgue point on `Circle`**:
for any `f ∈ L¹(circleLebesgueMeasure)` and any angle `θ₀ : ℝ` that is an open-ball Lebesgue
point of `fun θ ↦ f (Circle.exp θ)` with precise representative `L`, the Poisson integral of `f`
converges nontangentially (`Complex.HasNontangentialLimit`) to `(L : ℂ)` at `Circle.exp θ₀`. -/
theorem hasNontangentialLimit_integral_mul_poissonKernel_of_isLebesguePoint
    {f : Circle → ℝ} (hf : Integrable f circleLebesgueMeasure) {θ₀ : ℝ}
    (hx₀ : IsLebesguePoint (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀) :
    let L : ℝ := preciseRep (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀
    Complex.HasNontangentialLimit
      (fun z : ℂ ↦
        ((∫ ξ : Circle, f ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure : ℝ) : ℂ))
      ((Circle.exp θ₀ : Circle) : ℂ) (L : ℂ) := by
  intro L
  let ζ : Circle := Circle.exp θ₀
  let g : Circle → ℝ := fun ξ ↦ |f ξ - L|
  have hg0 : ∀ ξ : Circle, 0 ≤ g ξ := fun ξ ↦ abs_nonneg _
  have hg_int : Integrable g circleLebesgueMeasure := (hf.sub (integrable_const L)).abs
  let g₀ : Circle → ℝ := hg_int.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_ae : g =ᵐ[circleLebesgueMeasure] g₀ := hg_int.aestronglyMeasurable.ae_eq_mk
  let g₁ : Circle → ℝ := fun ξ ↦ max (g₀ ξ) 0
  have hg₁_meas : Measurable g₁ := hg₀_meas.max measurable_const
  have hg₁_nn : ∀ ξ : Circle, 0 ≤ g₁ ξ := fun ξ ↦ le_max_right _ _
  have hg₁_ae : g =ᵐ[circleLebesgueMeasure] g₁ := by
    filter_upwards [hg₀_ae] with ξ hξ
    dsimp [g₁]
    rw [← hξ, max_eq_left (hg0 ξ)]
  let ν : Measure Circle := circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (g₁ ξ))
  have hν_fin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (hg_int.congr hg₁_ae).hasFiniteIntegral
  have hν_eq_g : ν = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (g ξ)) :=
    withDensity_congr_ae (hg₁_ae.symm.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hν_arc : Tendsto (fun δ : ℝ ↦
        ν.real ((fun z : Circle ↦ ζ * z) '' (Circle.exp '' Icc (-δ) δ)) / (δ / π))
      (𝓝[>] 0) (𝓝 0) := by
    have hL_pt : Tendsto (fun δ : ℝ ↦ ⨍ t in Metric.ball θ₀ δ, |g (Circle.exp t) - 0| ∂volume)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [g, isLebesguePoint_iff] using hx₀
    rw [hν_eq_g]
    exact tendsto_arc_div_of_isLebesguePoint_exp hg0 hg_int hL_pt
  have hν_rad : Tendsto (fun r : ℝ ↦ ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν)
      (𝓝[<] 1) (𝓝 0) :=
    tendsto_integral_poissonKernel_radial_of_arc_div ν ζ hν_arc
  have hν_nt := tendsto_integral_poissonKernel_nontangential_of_radial_zero ν ζ hν_rad
  rw [Complex.hasNontangentialLimit_iff]
  intro M hM
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp ((Complex.hasNontangentialLimit_iff.mp hν_nt) M hM) ε hε
  refine ⟨δ, hδ, fun {z} hz_mem hz_dist ↦ ?_⟩
  have hbound := hnear hz_mem hz_dist
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz_mem).1
  have hnot : z ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
    rw [mem_sphere_zero_iff_norm] at hm; exact hz1.ne hm
  have hP_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) :=
    (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtypeVal
      fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
  have hP_nn : ∀ ξ : Circle, 0 ≤ poissonKernel 0 z (ξ : ℂ) := fun ξ ↦
    TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, Circle.norm_coe ξ]; exact hz1.le)
  have hP_int : Integrable (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) circleLebesgueMeasure :=
    hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfP_int :
      Integrable (fun ξ : Circle ↦ f ξ * poissonKernel 0 z (ξ : ℂ)) circleLebesgueMeasure := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
    have heq : (fun ξ : Circle ↦ f ξ * poissonKernel 0 z (ξ : ℂ)) =
        fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ) * f ξ := by ext ξ; ring
    rw [heq]
    exact hf.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  have _hgP_int :
      Integrable (fun ξ : Circle ↦ g ξ * poissonKernel 0 z (ξ : ℂ)) circleLebesgueMeasure := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
    have heq : (fun ξ : Circle ↦ g ξ * poissonKernel 0 z (ξ : ℂ)) =
        fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ) * g ξ := by ext ξ; ring
    rw [heq]
    exact hg_int.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  have hν_eq : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν =
      ∫ ξ : Circle, g ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul (E := ℝ) hg₁_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_ae] with ξ hξ
    change (ENNReal.ofReal (g₁ ξ)).toReal * poissonKernel 0 z (ξ : ℂ) =
      g ξ * poissonKernel 0 z (ξ : ℂ)
    rw [ENNReal.toReal_ofReal (hg₁_nn ξ), ← hξ]
  have hdiff_le :
      |(∫ ξ : Circle, f ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure) - L| ≤
        ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν := by
    have hLP : L = ∫ ξ : Circle, L * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure := by
      rw [integral_const_mul, integral_poissonKernel_circleLebesgueMeasure hz1, mul_one]
    have hLP_int : Integrable (fun ξ : Circle ↦ L * poissonKernel 0 z (ξ : ℂ))
        circleLebesgueMeasure := hP_int.const_mul L
    rw [hLP, ← integral_sub hfP_int hLP_int, hν_eq]
    calc
      |∫ ξ : Circle, (f ξ * poissonKernel 0 z (ξ : ℂ) - L * poissonKernel 0 z (ξ : ℂ))
          ∂circleLebesgueMeasure|
          ≤ ∫ ξ : Circle, |f ξ * poissonKernel 0 z (ξ : ℂ) - L * poissonKernel 0 z (ξ : ℂ)|
              ∂circleLebesgueMeasure :=
            (norm_integral_le_integral_norm _ :
              ‖∫ ξ : Circle, (f ξ * poissonKernel 0 z (ξ : ℂ) - L * poissonKernel 0 z (ξ : ℂ))
                  ∂circleLebesgueMeasure‖ ≤
                ∫ ξ : Circle, ‖f ξ * poissonKernel 0 z (ξ : ℂ) - L * poissonKernel 0 z (ξ : ℂ)‖
                  ∂circleLebesgueMeasure)
      _ = ∫ ξ : Circle, g ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure := by
            refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
            change |f ξ * poissonKernel 0 z (ξ : ℂ) - L * poissonKernel 0 z (ξ : ℂ)| =
              g ξ * poissonKernel 0 z (ξ : ℂ)
            rw [← sub_mul, abs_mul, abs_of_nonneg (hP_nn ξ)]
  have hnorm_eq :
      dist ((∫ ξ : Circle, f ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure : ℝ) : ℂ)
          (L : ℂ) =
        |(∫ ξ : Circle, f ξ * poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure) - L| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hbound_real : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν < ε := by
    have hnn : 0 ≤ ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν :=
      integral_nonneg fun ξ ↦ TauCeti.poissonKernel_nonneg
        (by rw [sub_zero, sub_zero, Circle.norm_coe ξ]; exact hz1.le)
    simpa [Complex.dist_eq, Real.norm_eq_abs, abs_of_nonneg hnn] using hbound
  exact hnorm_eq.trans_lt (hdiff_le.trans_lt hbound_real)

/-- **Pointwise radial Poisson convergence at a Lebesgue point on `Circle`**:
for any `f ∈ L¹(circleLebesgueMeasure)` and any angle `θ₀ : ℝ` that is an open-ball Lebesgue
point of `fun θ ↦ f (Circle.exp θ)` with precise representative `L`, the radial Poisson integral
`r ↦ ∫ ξ, f ξ * poissonKernel 0 (r * Circle.exp θ₀) ξ ∂circleLebesgueMeasure` converges to `L` as
`r → 1⁻`. -/
theorem tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint
    {f : Circle → ℝ} (hf : Integrable f circleLebesgueMeasure) {θ₀ : ℝ}
    (hx₀ : IsLebesguePoint (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀) :
    let L : ℝ := preciseRep (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀
    Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, f ξ * poissonKernel 0 ((r : ℂ) * (Circle.exp θ₀ : ℂ)) (ξ : ℂ)
          ∂circleLebesgueMeasure)
      (𝓝[<] 1) (𝓝 L) := by
  intro L
  have hnt :=
    (hasNontangentialLimit_integral_mul_poissonKernel_of_isLebesguePoint hf hx₀).tendsto_radial
      (Circle.norm_coe (Circle.exp θ₀))
  have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp hnt
  simpa only [Function.comp_def, Complex.ofReal_re] using hre

/-- **Fatou's nontangential limit theorem** for finite Borel measures on `Circle`: for any finite
Borel measure `μ` on `Circle` and `circleLebesgueMeasure`-almost every `ζ : Circle`, the Poisson
integral `z ↦ (∫ ξ, poissonKernel 0 z ξ ∂μ : ℂ)` has nontangential limit
`((μ.rnDeriv circleLebesgueMeasure ζ).toReal : ℂ)` at `ζ`. -/
theorem tendsto_integral_poissonKernel_nontangential_ae (μ : Measure Circle) [IsFiniteMeasure μ] :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Complex.HasNontangentialLimit
        (fun z : ℂ ↦ ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ : ℝ) : ℂ))
        (ζ : ℂ) ((μ.rnDeriv circleLebesgueMeasure ζ).toReal : ℂ) := by
  let m : Measure Circle := circleLebesgueMeasure
  let μ_s : Measure Circle := μ.singularPart m
  let w : Circle → ℝ := fun ξ ↦ (μ.rnDeriv m ξ).toReal
  have hμ_eq : m.withDensity (μ.rnDeriv m) + μ_s = μ :=
    (add_comm _ _).trans (μ.haveLebesgueDecomposition_add m).symm
  have hw_int : Integrable w m := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    exact (lt_of_le_of_lt Measure.lintegral_rnDeriv_le (measure_lt_top μ Set.univ)).ne
  have hsing : μ_s.MutuallySingular m := μ.mutuallySingular_singularPart m
  have hrn_sing : μ_s.rnDeriv m =ᵐ[m] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
  have hae_sing_nt : ∀ᵐ ζ : Circle ∂m, Complex.HasNontangentialLimit
      (fun z : ℂ ↦ ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ_s : ℝ) : ℂ)) (ζ : ℂ) 0 := by
    filter_upwards [tendsto_integral_poissonKernel_radial_ae μ_s, hrn_sing] with ζ hrad h0
    have hrad0 : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ_s) (𝓝[<] 1) (𝓝 0) := by
      have h0_eq : (μ_s.rnDeriv m ζ).toReal = 0 := by
        have h' : μ_s.rnDeriv m ζ = 0 := h0
        rw [h', ENNReal.toReal_zero]
      exact h0_eq ▸ hrad
    exact tendsto_integral_poissonKernel_nontangential_of_radial_zero μ_s ζ hrad0
  have h_ae_exp : ∀ᵐ θ : ℝ ∂volume,
      IsLebesguePoint (volume : Measure ℝ) (fun t : ℝ ↦ w (Circle.exp t)) θ ∧
        preciseRep (volume : Measure ℝ) (fun t : ℝ ↦ w (Circle.exp t)) θ = w (Circle.exp θ) := by
    have hw_loc : LocallyIntegrable (fun t : ℝ ↦ w (Circle.exp t)) volume := by
      intro θ
      refine ⟨Ioo (θ - π) (θ + π),
        Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), ?_⟩
      exact (integrable_exp_Ioc_of_integrable_circle hw_int (θ - π)).mono_set
        (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
    exact (ae_isLebesguePoint volume hw_loc).and (preciseRep_ae_eq volume hw_loc)
  have h_ae_circle : ∀ᵐ ζ : Circle ∂m,
      Complex.HasNontangentialLimit
        (fun z : ℂ ↦
          ((∫ ξ : Circle, w ξ * poissonKernel 0 z (ξ : ℂ) ∂m : ℝ) : ℂ))
        (ζ : ℂ) (w ζ : ℂ) := by
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    let e₀ : Circle ≃ᵐ Ioc (-π) (-π + 2 * π) :=
      AddCircle.homeomorphCircle'.symm.toMeasurableEquiv.trans
        (AddCircle.measurableEquivIoc (2 * π) (-π))
    have he₀_symm : ∀ s : Ioc (-π) (-π + 2 * π), e₀.symm s = Circle.exp s.val := fun s ↦ by
      have hme : e₀.symm s =
          AddCircle.homeomorphCircle' ((AddCircle.measurableEquivIoc (2 * π) (-π)).symm s) := rfl
      rw [hme, (MeasurableEquiv.symm_apply_eq _).2 (AddCircle.equivIoc_coe_eq s.property).symm,
        AddCircle.homeomorphCircle'_apply_mk]
    let ι : Ioc (-π) (-π + 2 * π) → ℝ := Subtype.val
    have hι_me : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal measurableSet_Ioc
    have hie_me : MeasurableEmbedding (ι ∘ e₀) := hι_me.comp e₀.measurableEmbedding
    have hmap_ν : m =
        (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc (-π) (-π + 2 * π))).map Circle.exp :=
      circleLebesgueMeasure_eq_map_exp_Ioc (-π)
    have hnull_push : ∀ s : Set ℝ, volume s = 0 →
        m (Circle.exp '' (s ∩ Ioc (-π) (-π + 2 * π))) = 0 := by
      intro s hs0
      have hsub_s : (Circle.exp '' (s ∩ Ioc (-π) (-π + 2 * π))) =
          (ι ∘ e₀) ⁻¹' (s ∩ Ioc (-π) (-π + 2 * π)) := by
        ext ζ
        simp only [mem_image, mem_inter_iff, mem_preimage, Function.comp_apply, ι]
        constructor
        · rintro ⟨θ, hθ, rfl⟩
          have he : e₀ (Circle.exp θ) = ⟨θ, hθ.2⟩ := by
            apply e₀.symm.injective
            rw [e₀.symm_apply_apply, he₀_symm]
          simpa [he] using hθ
        · intro hζ
          refine ⟨(e₀ ζ).val, hζ, ?_⟩
          have := he₀_symm (e₀ ζ)
          rw [e₀.symm_apply_apply] at this
          exact this.symm
      rw [hsub_s]
      obtain ⟨N, hN_sub, hN_meas, hN0⟩ := exists_measurable_superset_of_null hs0
      have hN_inter : (ι ∘ e₀) ⁻¹' (s ∩ Ioc (-π) (-π + 2 * π)) ⊆
          (ι ∘ e₀) ⁻¹' (N ∩ Ioc (-π) (-π + 2 * π)) :=
        preimage_mono (inter_subset_inter_left _ hN_sub)
      refine measure_mono_null hN_inter ?_
      have hpre_eq : Circle.exp ⁻¹' ((ι ∘ e₀) ⁻¹' (N ∩ Ioc (-π) (-π + 2 * π))) ∩
          Ioc (-π) (-π + 2 * π) = N ∩ Ioc (-π) (-π + 2 * π) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, Function.comp_apply, ι]
        constructor
        · rintro ⟨h1, h2⟩
          have he : e₀ (Circle.exp θ) = ⟨θ, h2⟩ := by
            apply e₀.symm.injective; rw [e₀.symm_apply_apply, he₀_symm]
          simpa [he] using h1
        · rintro ⟨h1, h2⟩
          have he : e₀ (Circle.exp θ) = ⟨θ, h2⟩ := by
            apply e₀.symm.injective; rw [e₀.symm_apply_apply, he₀_symm]
          refine ⟨?_, h2⟩
          rw [he]
          exact ⟨h1, h2⟩
      rw [hmap_ν, Measure.map_apply Circle.exp.continuous.measurable
        ((hN_meas.inter measurableSet_Ioc).preimage hie_me.measurable),
        smul_apply, smul_eq_mul,
        Measure.restrict_apply ((hN_meas.inter measurableSet_Ioc).preimage hie_me.measurable
          |>.preimage Circle.exp.continuous.measurable),
        hpre_eq, measure_mono_null inter_subset_left hN0, mul_zero]
    rw [ae_iff] at h_ae_exp
    have hbad_null := hnull_push _ h_ae_exp
    have hm_compl : m {ζ : Circle | ¬ Complex.HasNontangentialLimit
        (fun z : ℂ ↦ ((∫ ξ : Circle, w ξ * poissonKernel 0 z (ξ : ℂ) ∂m : ℝ) : ℂ))
        (ζ : ℂ) (w ζ : ℂ)} = 0 := by
      refine measure_mono_null (fun ζ hζ ↦ ?_) hbad_null
      refine ⟨(e₀ ζ).val, ⟨fun ⟨hLP, hPR⟩ ↦ hζ ?_, (e₀ ζ).property⟩, ?_⟩
      · have hexp_eq : Circle.exp (e₀ ζ).val = ζ := by
          have := he₀_symm (e₀ ζ)
          rw [e₀.symm_apply_apply] at this
          exact this.symm
        have hnt := hasNontangentialLimit_integral_mul_poissonKernel_of_isLebesguePoint hw_int hLP
        simpa only [hexp_eq, hPR] using hnt
      · have := he₀_symm (e₀ ζ)
        rw [e₀.symm_apply_apply] at this
        exact this.symm
    exact ae_iff.mpr hm_compl
  filter_upwards [hae_sing_nt, h_ae_circle] with ζ hsing_nt hac_nt
  rw [Complex.hasNontangentialLimit_iff]
  intro M hM
  have hsum_eq :
      (fun z : ℂ ↦ ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ : ℝ) : ℂ)) =ᶠ[
          𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ)]
        fun z : ℂ ↦
          ((∫ ξ : Circle, w ξ * poissonKernel 0 z (ξ : ℂ) ∂m : ℝ) : ℂ) +
            ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ_s : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz).1
    have hnot : z ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
      rw [mem_sphere_zero_iff_norm] at hm; exact hz1.ne hm
    have hP_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) :=
      (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtypeVal
        fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
    have hP_int_ac : Integrable (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ))
        (m.withDensity (μ.rnDeriv m)) :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP_int_s : Integrable (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) μ_s :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_add : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ =
        (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂(m.withDensity (μ.rnDeriv m))) +
          ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ_s := by
      conv_lhs => rw [← hμ_eq]
      exact integral_add_measure hP_int_ac hP_int_s
    have h_wd : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂(m.withDensity (μ.rnDeriv m)) =
        ∫ ξ : Circle, w ξ * poissonKernel 0 z (ξ : ℂ) ∂m :=
      (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top μ m) (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)))
    rw [h_add, h_wd, Complex.ofReal_add]
  have hadd := ((Complex.hasNontangentialLimit_iff.mp hac_nt) M hM).add
    ((Complex.hasNontangentialLimit_iff.mp hsing_nt) M hM)
  rw [add_zero] at hadd
  exact hadd.congr' (hsum_eq.mono fun _ h ↦ h.symm)

end MeasureTheory
