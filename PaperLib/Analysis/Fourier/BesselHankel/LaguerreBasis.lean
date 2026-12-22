/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Kernel
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Laguerre–Bessel Orthonormal Bases in 1D and `N` Dimensions

Constructs the normalized 1D Laguerre–Bessel functions
`ℓ_n^{(α)}(x) = √(2 / Γ((α + 1)/2)) * Q_n^{(α+1)/2, 1}(x²) * exp(-x² / 2)` on `(0, ∞)` where
`Q_n` is `Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n`, transports
`Polynomial.laguerreHilbertBasis` across the explicit unitary equivalence
`gammaToBesselEquiv : Lp ℂ 2 (gammaMeasure ((α + 1)/2) 1) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub α)`
to obtain the complete 1D Hilbert basis `laguerreBesselBasis`, and constructs the complete
`N`-dimensional product Hilbert basis `laguerreBesselBasisPi` of `Lp ℂ 2 (besselMeasure α)`.

## Main declarations

* `MeasureTheory.laguerreBesselFun`, `MeasureTheory.laguerreBesselFun_def`,
  `MeasureTheory.laguerreBesselFun_zero`, `MeasureTheory.continuous_laguerreBesselFun`,
  `MeasureTheory.measurable_laguerreBesselFun`.
* `MeasureTheory.lintegral_Ioi_sq_subst`, `MeasureTheory.lintegral_gammaMeasure_sq_subst`,
  `MeasureTheory.ae_sq_besselMeasure1DSub_of_gammaMeasure`,
  `MeasureTheory.ae_sqrt_gammaMeasure_of_besselMeasure1DSub`.
* `MeasureTheory.gammaToBesselEquiv`, `MeasureTheory.coeFn_gammaToBesselEquiv`,
  `MeasureTheory.coeFn_gammaToBesselEquiv_symm`.
* `MeasureTheory.laguerreBesselBasis`, `MeasureTheory.coeFn_laguerreBesselBasis`.
* `MeasureTheory.laguerreBesselFunPi`, `MeasureTheory.laguerreBesselFunPi_def`,
  `MeasureTheory.laguerreBesselFunPi_zero_dim`, `MeasureTheory.measurable_laguerreBesselFunPi`,
  `MeasureTheory.besselPiEquiv`, `MeasureTheory.laguerreBesselBasisPi`,
  `MeasureTheory.coeFn_laguerreBesselBasisPi`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Normalized 1D Laguerre–Bessel Functions -/

/-- Normalized `n`-th Laguerre–Bessel function on `(0, ∞)` for parameter `α > -1`:
`ℓ_n^{(α)}(x) = √(2 / Γ((α + 1) / 2)) * Q_n^{(α+1)/2, 1}(x²) * exp(-x² / 2)`. -/
@[expose] def laguerreBesselFun (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
    (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
    Real.exp (-x ^ 2 / 2)

/-- Definitional unfolding of `laguerreBesselFun`. -/
theorem laguerreBesselFun_def (α : ℝ) (n : ℕ) (x : ℝ) :
    laguerreBesselFun α n x =
      Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
        (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
        Real.exp (-x ^ 2 / 2) := rfl

/-- Zero-order Laguerre–Bessel function is the normalized Gaussian. -/
@[simp] theorem laguerreBesselFun_zero (α x : ℝ) :
    laguerreBesselFun α 0 x = Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x ^ 2 / 2) := by
  rw [laguerreBesselFun_def, Polynomial.orthonormalLaguerrePoly_zero, Polynomial.eval_one, mul_one]

/-- Continuity of `laguerreBesselFun α n`. -/
@[fun_prop] theorem continuous_laguerreBesselFun (α : ℝ) (n : ℕ) :
    Continuous (laguerreBesselFun α n) := by
  have heq : laguerreBesselFun α n = fun x ↦
      Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
        (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
        Real.exp (-x ^ 2 / 2) := funext (laguerreBesselFun_def α n)
  rw [heq]
  exact (continuous_const.mul
    ((Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).continuous.comp
      (continuous_pow 2))).mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

/-- Measurability of `laguerreBesselFun α n`. -/
@[fun_prop] theorem measurable_laguerreBesselFun (α : ℝ) (n : ℕ) :
    Measurable (laguerreBesselFun α n) :=
  (continuous_laguerreBesselFun α n).measurable

/-! ### 2. Substitution `u = x²` and Unitary `gammaToBesselEquiv` -/

/-- Substitution `u = x²` for Lebesgue integrals on `(0, ∞)`. -/
theorem lintegral_Ioi_sq_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioi (0 : ℝ), g u =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * x) * g (x ^ 2) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ pow_pos hx 2,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy h ↦ by
    nlinarith [sq_nonneg (x - y), mem_Ioi.mp hx, mem_Ioi.mp hy]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) hinj g
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hx))]

/-- `lintegral` against `gammaMeasure r rate` expressed via `u = x²` on `(0, ∞)`. -/
theorem lintegral_gammaMeasure_sq_subst {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ u, g u ∂(gammaMeasure r rate) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ (2 * r - 1) *
          Real.exp (-(rate * x ^ 2))) * g (x ^ 2) := by
  have hfin : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), gammaPDF r rate x < ∞ :=
    ae_of_all _ fun x ↦ by rw [gammaPDF_eq]; exact ENNReal.ofReal_lt_top
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (TauCeti.Probability.measurable_gammaPDF r rate) hfin,
    lintegral_Ioi_sq_subst]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  simp only [Pi.mul_apply]
  rw [gammaPDF_of_nonneg hx2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow : x * (x ^ 2) ^ (r - 1) = x ^ (2 * r - 1) := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hrat : 0 < rate ^ r / Real.Gamma r :=
    div_pos (Real.rpow_pos_of_pos hrate r) (Real.Gamma_pos_of_pos hr)
  congr 1; congr 1
  linear_combination 2 * (rate ^ r / Real.Gamma r) * Real.exp (-(rate * x ^ 2)) * hpow

/-- Transfer a.e. properties from `gammaMeasure ((α + 1)/2) rate` to `besselMeasure1DSub α`
along `x ↦ x.val ^ 2`. -/
theorem ae_sq_besselMeasure1DSub_of_gammaMeasure {α rate : ℝ} (hα : -1 < α) (hrate : 0 < rate)
    {p : ℝ → Prop} (hp : ∀ᵐ u ∂(gammaMeasure ((α + 1) / 2) rate), p u) :
    ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), p (x.val ^ 2) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  let μg := gammaMeasure r rate
  let t : Set ℝ := toMeasurable μg {u : ℝ | ¬ p u}
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable μg _
  have ht_sub : {u : ℝ | ¬ p u} ⊆ t := subset_toMeasurable μg _
  have ht_zero : μg t = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  have hlint0 : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2))) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) = 0 := by
    have h1 := lintegral_gammaMeasure_sq_subst hr hrate (t.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator ht_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
      ht_zero] at h1
    rw [← hαr]; exact h1.symm
  have hmeas_int : Measurable fun x : ℝ ↦
      ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2))) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ?_
    · fun_prop
    · exact (measurable_const.indicator ht_meas).comp (measurable_id.pow_const 2)
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) = 0 := by
    have h := (lintegral_eq_zero_iff hmeas_int).mp hlint0
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    have hx0 : 0 < x := mem_Ioi.mp hxpos
    have hdens_pos : 0 < 2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2)) := by
      have hrp := Real.rpow_pos_of_pos hrate r
      have hGp := Real.Gamma_pos_of_pos hr
      have hxp := Real.rpow_pos_of_pos hx0 α
      positivity
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hdens_pos).ne'
    · exact h0
  rw [ae_iff]
  refine measure_mono_null (t := {x : PosHalfLine | x.val ^ 2 ∈ t}) (fun x hx ↦ ht_sub hx) ?_
  have hset_meas : MeasurableSet {x : PosHalfLine | x.val ^ 2 ∈ t} :=
    ht_meas.preimage (continuous_subtypeVal.pow 2).measurable
  have hcalc : besselMeasure1DSub α {x : PosHalfLine | x.val ^ 2 ∈ t} =
      ∫⁻ x : PosHalfLine, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.val ^ 2) ∂(besselMeasure1DSub α) := by
    have heq : (fun x : PosHalfLine ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.val ^ 2)) =
        ({x : PosHalfLine | x.val ^ 2 ∈ t}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x.val ^ 2 ∈ t <;> simp [hx]
    rw [heq, lintegral_indicator hset_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [hcalc]
  rw [lintegral_besselMeasure1DSub_eq_setLIntegral α
    (f := fun y : ℝ ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y ^ 2))
    ((measurable_const.indicator ht_meas).comp (measurable_id.pow_const 2))]
  have hae0 : (fun x : ℝ ↦ ENNReal.ofReal (x ^ α) * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ 0 := by
    filter_upwards [hae_vol] with x hx; simp [hx]
  rw [lintegral_congr_ae hae0, lintegral_zero]

/-- Transfer a.e. properties from `besselMeasure1DSub α` to `gammaMeasure ((α + 1)/2) rate`
along `u ↦ ⟨√u, _⟩`. -/
theorem ae_sqrt_gammaMeasure_of_besselMeasure1DSub {α rate : ℝ} (hα : -1 < α) (hrate : 0 < rate)
    {p : PosHalfLine → Prop} (hp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), p x) :
    ∀ᵐ u ∂(gammaMeasure ((α + 1) / 2) rate),
      ∀ hu : 0 < u, p ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let t : Set PosHalfLine := toMeasurable (besselMeasure1DSub α) {x : PosHalfLine | ¬ p x}
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable (besselMeasure1DSub α) _
  have ht_sub : {x : PosHalfLine | ¬ p x} ⊆ t := subset_toMeasurable (besselMeasure1DSub α) _
  have ht_zero : besselMeasure1DSub α t = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  let S : Set ℝ := Subtype.val '' t
  have hS_meas : MeasurableSet S :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr ht_meas
  have hlint0 : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (x ^ α) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    rw [← lintegral_besselMeasure1DSub_eq_setLIntegral α (measurable_const.indicator hS_meas)]
    have heq : (fun x : PosHalfLine ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x.val) =
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      have hx : x.val ∈ S ↔ x ∈ t := Subtype.val_injective.mem_set_image
      by_cases hxt : x ∈ t <;> simp [hxt, hx]
    rw [heq, lintegral_indicator ht_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
      ht_zero]
  have hmeas_b : Measurable fun x : ℝ ↦
      ENNReal.ofReal (x ^ α) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)).mul
      (measurable_const.indicator hS_meas)
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    have h := (lintegral_eq_zero_iff hmeas_b).mp hlint0
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact absurd h0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hxpos) α)).ne'
    · exact h0
  let U : Set ℝ := Set.Ioi (0 : ℝ) ∩ (Real.sqrt ⁻¹' S)
  have hU_meas : MeasurableSet U :=
    measurableSet_Ioi.inter (hS_meas.preimage Real.continuous_sqrt.measurable)
  rw [ae_iff]
  refine measure_mono_null (t := U) ?_ ?_
  · intro u hu
    simp only [Set.mem_ofPred_eq, not_forall] at hu
    rcases hu with ⟨hu0, hnp⟩
    exact ⟨hu0, ⟨⟨Real.sqrt u, Real.sqrt_pos.mpr hu0⟩, ht_sub hnp, rfl⟩⟩
  · have hcalc : gammaMeasure r rate U =
        ∫⁻ u, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂(gammaMeasure r rate) := by
      rw [lintegral_indicator hU_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [hcalc, lintegral_gammaMeasure_sq_subst hr hrate]
    have hae0 : (fun x : ℝ ↦
        ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ (2 * r - 1) *
          Real.exp (-(rate * x ^ 2))) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2))
        =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ 0 := by
      filter_upwards [hae_vol, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
      have hx0 : 0 < x := mem_Ioi.mp hxpos
      have hxU : x ^ 2 ∈ U ↔ x ∈ S := by
        simp [U, pow_pos hx0 2, Real.sqrt_sq hx0.le]
      have hxnotS : x ∉ S := fun hmem ↦ by simp [hmem] at hx
      simp [hxU, hxnotS]
    rw [lintegral_congr_ae hae0, lintegral_zero]

private def sqrtPosHalf (u : ℝ) : PosHalfLine :=
  if hu : 0 < u then ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else ⟨1, zero_lt_one⟩

private theorem measurable_sqrtPosHalf : Measurable sqrtPosHalf := by
  have hm : Measurable fun u : ℝ ↦ (sqrtPosHalf u).val := by
    have hfun : (fun u : ℝ ↦ (sqrtPosHalf u).val) =
        fun u : ℝ ↦ if 0 < u then Real.sqrt u else 1 := by
      ext u; dsimp [sqrtPosHalf]; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi Real.continuous_sqrt.measurable measurable_const
  exact hm.subtype_mk

private theorem eLpNorm_bessel_weight_fwd {α : ℝ} (hα : -1 < α)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (gammaMeasure ((α + 1) / 2) 1)) :
    eLpNorm (fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2))
      2 (besselMeasure1DSub α) = eLpNorm g 2 (gammaMeasure ((α + 1) / 2) 1) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  set w : ℝ → ℝ := fun x ↦ Real.sqrt (2 / Real.Gamma r) * Real.exp (-x ^ 2 / 2)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  let g' : ℝ → ℂ := hg.mk g
  have hg'_meas : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hgg' : g =ᵐ[gammaMeasure r 1] g' := hg.ae_eq_mk
  have hae_eq : (fun x : PosHalfLine ↦ (w x.val : ℂ) * g (x.val ^ 2)) =ᵐ[besselMeasure1DSub α]
      (fun x : PosHalfLine ↦ (w x.val : ℂ) * g' (x.val ^ 2)) := by
    filter_upwards [ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos hgg'] with x hx
    rw [hx]
  have hsm' : StronglyMeasurable fun x : PosHalfLine ↦ (w x.val : ℂ) * g' (x.val ^ 2) :=
    ((Complex.continuous_ofReal.comp (hw_cont.comp continuous_subtypeVal)).stronglyMeasurable).mul
      (hg'_meas.comp_measurable (continuous_subtypeVal.pow 2).measurable)
  rw [eLpNorm_congr_ae hae_eq, eLpNorm_congr_ae hgg',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hsm'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg'_meas.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, one_div]
  congr 1
  have hf_meas : Measurable fun x : ℝ ↦ ‖(w x : ℂ) * g' (x ^ 2)‖ₑ ^ (2 : ℝ) :=
    (((Complex.continuous_ofReal.comp hw_cont).measurable.mul
      (hg'_meas.measurable.comp (measurable_id.pow_const 2))).eNorm).pow_const (2 : ℝ)
  rw [lintegral_besselMeasure1DSub_eq_setLIntegral α hf_meas,
    lintegral_gammaMeasure_sq_subst hr one_pos]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hw_nn : 0 ≤ w x := by dsimp [w]; positivity
  have hwx_enorm : ‖(w x : ℂ)‖ₑ = ENNReal.ofReal (w x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw_nn]
  have hw_rpow : ENNReal.ofReal (w x) ^ (2 : ℝ) = ENNReal.ofReal (w x ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow hw_nn]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    hwx_enorm, hw_rpow, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le α)]
  congr 1; congr 1
  have hwsq : w x ^ 2 = (2 / Real.Gamma r) * Real.exp (-(1 * x ^ 2)) := by
    dsimp [w]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    congr 1; congr 1; ring
  rw [hwsq, hαr, Real.one_rpow]; ring

private theorem bessel_weight_fwd_memLp {α : ℝ} (hα : -1 < α)
    {g : ℝ → ℂ} (hg : MemLp g 2 (gammaMeasure ((α + 1) / 2) 1)) :
    MemLp (fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2))
      2 (besselMeasure1DSub α) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_bessel_weight_fwd hα hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

private theorem bessel_weight_bwd_memLp {α : ℝ} (hα : -1 < α)
    {f : PosHalfLine → ℂ} (hf : MemLp f 2 (besselMeasure1DSub α)) :
    MemLp (fun u : ℝ ↦
        if hu : 0 < u then
          ((Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
            f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
        else 0)
      2 (gammaMeasure ((α + 1) / 2) 1) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let f' : PosHalfLine → ℂ := hf.aestronglyMeasurable.mk f
  have hf'_meas : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[besselMeasure1DSub α] f' := hf.aestronglyMeasurable.ae_eq_mk
  let bwd (h : PosHalfLine → ℂ) (u : ℝ) : ℂ :=
    if hu : 0 < u then
      ((Real.sqrt (Real.Gamma r / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
        h ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
    else 0
  have hbwd_sm : StronglyMeasurable (bwd f') := by
    have heq : bwd f' = (Set.Ioi (0 : ℝ)).indicator (fun u ↦
        ((Real.sqrt (Real.Gamma r / 2) * Real.exp (u / 2) : ℝ) : ℂ) * f' (sqrtPosHalf u)) := by
      ext u
      by_cases hu : 0 < u
      · simp [bwd, sqrtPosHalf, hu]
      · simp [bwd, hu]
    rw [heq]
    refine StronglyMeasurable.indicator ?_ measurableSet_Ioi
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).stronglyMeasurable).mul
      (hf'_meas.comp_measurable measurable_sqrtPosHalf)
  have hae_bwd : bwd f =ᵐ[gammaMeasure r 1] bwd f' := by
    filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα one_pos hff'] with u hu
    by_cases hu0 : 0 < u
    · simp only [bwd, dite_eq_left hu0]; rw [hu hu0]
    · simp only [bwd, dite_eq_right hu0]
  have hae_inv : (fun x : PosHalfLine ↦
      ((Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
        bwd f' (x.val ^ 2)) = f' := by
    ext x
    have hx0 : 0 < x.val := mem_Ioi.mp x.prop
    have hx2 : 0 < x.val ^ 2 := pow_pos hx0 2
    have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    simp only [bwd, dite_eq_left hx2]
    have hsub : (⟨Real.sqrt (x.val ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = x :=
      Subtype.ext (Real.sqrt_sq hx0.le)
    rw [hsub, ← mul_assoc, ← Complex.ofReal_mul]
    have h1 : (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2)) *
        (Real.sqrt (Real.Gamma r / 2) * Real.exp (x.val ^ 2 / 2)) = 1 := by
      calc (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2)) *
            (Real.sqrt (Real.Gamma r / 2) * Real.exp (x.val ^ 2 / 2))
          = (Real.sqrt (2 / Real.Gamma r) * Real.sqrt (Real.Gamma r / 2)) *
              (Real.exp (-x.val ^ 2 / 2) * Real.exp (x.val ^ 2 / 2)) := by ring
        _ = Real.sqrt ((2 / Real.Gamma r) * (Real.Gamma r / 2)) *
              Real.exp (-x.val ^ 2 / 2 + x.val ^ 2 / 2) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
        _ = 1 := by field_simp [hΓpos.ne']; norm_num
    rw [h1, Complex.ofReal_one, one_mul]
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), eLpNorm_congr_ae hae_bwd,
    ← eLpNorm_bessel_weight_fwd hα hbwd_sm.aestronglyMeasurable,
    hae_inv, ← eLpNorm_congr_ae hff']
  exact hf.eLpNorm_lt_top

/-- **Unitary equivalence** `L²(gammaMeasure ((α + 1)/2) 1) ≃ₗᵢ[ℂ] L²(besselMeasure1DSub α)`
induced by `g ↦ (x ↦ √(2 / Γ((α + 1)/2)) * exp(-x² / 2) * g(x²))`. -/
def gammaToBesselEquiv (α : ℝ) (hα : -1 < α) :
    Lp ℂ 2 (gammaMeasure ((α + 1) / 2) 1) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub α) :=
  { toFun := fun g ↦ (bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _
    invFun := fun f ↦ (bessel_weight_bwd_memLp hα (Lp.memLp f)).toLp _
    map_add' := fun g₁ g₂ ↦ by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp (g₁ + g₂))),
        Lp.coeFn_add ((bessel_weight_fwd_memLp hα (Lp.memLp g₁)).toLp _)
          ((bessel_weight_fwd_memLp hα (Lp.memLp g₂)).toLp _),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g₁)),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g₂)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos (Lp.coeFn_add g₁ g₂)]
        with x h1 h2 h3 h4 h5
      simp only [Pi.add_apply] at h2 h5
      rw [h1, h2, h3, h4, h5, mul_add]
    map_smul' := fun c g ↦ by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp (c • g))),
        Lp.coeFn_smul c ((bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos (Lp.coeFn_smul c g)]
        with x h1 h2 h3 h4
      simp only [Pi.smul_apply, smul_eq_mul] at h2 h4
      simp only [RingHom.id_apply]
      rw [h1, h2, h3, h4]; ring
    left_inv := fun g ↦ by
      have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
      have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hr
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp _)),
        ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα one_pos
          (MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))),
        TauCeti.Probability.ae_pos_gammaMeasure ((α + 1) / 2) 1] with u h1 h2 hu0
      rw [h1, dite_eq_left hu0, h2 hu0, Real.sq_sqrt hu0.le, ← mul_assoc, ← Complex.ofReal_mul]
      have hinv : (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2)) *
          (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-u / 2)) = 1 := by
        calc (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2)) *
              (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-u / 2))
            = (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) *
                Real.sqrt (2 / Real.Gamma ((α + 1) / 2))) *
                (Real.exp (u / 2) * Real.exp (-u / 2)) := by ring
          _ = Real.sqrt ((Real.Gamma ((α + 1) / 2) / 2) * (2 / Real.Gamma ((α + 1) / 2))) *
                Real.exp (u / 2 + -u / 2) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
          _ = 1 := by field_simp [hΓpos.ne']; norm_num
      rw [hinv, Complex.ofReal_one, one_mul]
    right_inv := fun f ↦ by
      have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
      have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hr
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp _)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos
          (MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp f)))] with x h1 h2
      have hx0 : 0 < x.val := mem_Ioi.mp x.prop
      have hx2 : 0 < x.val ^ 2 := pow_pos hx0 2
      rw [h1, h2, dite_eq_left hx2]
      have hsub : (⟨Real.sqrt (x.val ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = x :=
        Subtype.ext (Real.sqrt_sq hx0.le)
      rw [hsub, ← mul_assoc, ← Complex.ofReal_mul]
      have hinv : (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2)) *
          (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (x.val ^ 2 / 2)) = 1 := by
        calc (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2)) *
              (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (x.val ^ 2 / 2))
            = (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
                Real.sqrt (Real.Gamma ((α + 1) / 2) / 2)) *
                (Real.exp (-x.val ^ 2 / 2) * Real.exp (x.val ^ 2 / 2)) := by ring
          _ = Real.sqrt ((2 / Real.Gamma ((α + 1) / 2)) * (Real.Gamma ((α + 1) / 2) / 2)) *
                Real.exp (-x.val ^ 2 / 2 + x.val ^ 2 / 2) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
          _ = 1 := by field_simp [hΓpos.ne']; norm_num
      rw [hinv, Complex.ofReal_one, one_mul]
    norm_map' := fun g ↦ by
      change ‖(bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _‖ = ‖g‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))),
        eLpNorm_bessel_weight_fwd hα (Lp.aestronglyMeasurable g)] }

/-- Element-level formula for `gammaToBesselEquiv`. -/
theorem coeFn_gammaToBesselEquiv {α : ℝ} (hα : -1 < α)
    (g : Lp ℂ 2 (gammaMeasure ((α + 1) / 2) 1)) :
    ⇑(gammaToBesselEquiv α hα g) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2) :=
  MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))

/-- Element-level formula for `(gammaToBesselEquiv α hα).symm`. -/
theorem coeFn_gammaToBesselEquiv_symm {α : ℝ} (hα : -1 < α)
    (f : Lp ℂ 2 (besselMeasure1DSub α)) :
    ⇑((gammaToBesselEquiv α hα).symm f) =ᵐ[gammaMeasure ((α + 1) / 2) 1]
      fun u : ℝ ↦
        if hu : 0 < u then
          ((Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
            f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
        else 0 :=
  MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp f))

/-- Complete orthonormal Hilbert basis of `Lp ℂ 2 (besselMeasure1DSub α)` formed by the
normalized 1D Laguerre–Bessel functions `ℓ_n^{(α)}`. -/
def laguerreBesselBasis (α : ℝ) (hα : -1 < α) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (besselMeasure1DSub α)) :=
  (Polynomial.laguerreHilbertBasis ℂ (by linarith : (0 : ℝ) < (α + 1) / 2) one_pos).mapₗᵢ
    (gammaToBesselEquiv α hα)

/-- Element-level characterization of `laguerreBesselBasis α hα n`: it is represented a.e. by
`x ↦ (laguerreBesselFun α n x.val : ℂ)`. -/
theorem coeFn_laguerreBesselBasis {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ⇑(laguerreBesselBasis α hα n) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ (laguerreBesselFun α n x.val : ℂ) := by
  have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
  have hmap : laguerreBesselBasis α hα n =
      gammaToBesselEquiv α hα (Polynomial.laguerreHilbertBasis ℂ hr one_pos n) := by
    simp [laguerreBesselBasis]
  rw [hmap]
  filter_upwards [coeFn_gammaToBesselEquiv hα (Polynomial.laguerreHilbertBasis ℂ hr one_pos n),
    ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos
      (Polynomial.coeFn_laguerreHilbertBasis ℂ hr one_pos n)] with x hx1 hx2
  rw [hx1, hx2, laguerreBesselFun_def, Complex.coe_algebraMap]
  simp only [Complex.ofReal_mul]
  ring

/-- `MemLp` of `laguerreBesselFun α n` in `Lp ℂ 2 (besselMeasure1DSub α)`. -/
theorem memLp_laguerreBesselFun {α : ℝ} (hα : -1 < α) (n : ℕ) :
    MemLp (fun x : PosHalfLine ↦ (laguerreBesselFun α n x.val : ℂ)) 2 (besselMeasure1DSub α) :=
  (Lp.memLp (laguerreBesselBasis α hα n)).ae_eq (coeFn_laguerreBesselBasis hα n)

/-! ### 3. `N`-Dimensional Product Laguerre–Bessel Basis -/

/-- Multidimensional product Laguerre–Bessel function `∏_{j=1}^N ℓ_{n_j}^{(α_j)}(x_j)`. -/
@[expose] def laguerreBesselFunPi {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) (x : PosOrthant N) : ℝ :=
  ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j)

/-- Definitional unfolding of `laguerreBesselFunPi`. -/
theorem laguerreBesselFunPi_def {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) (x : PosOrthant N) :
    laguerreBesselFunPi α n x = ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j) := rfl

/-- In dimension `0`, the empty product `laguerreBesselFunPi` equals `1`. -/
@[simp] theorem laguerreBesselFunPi_zero_dim (α : Fin 0 → ℝ) (n : Fin 0 → ℕ)
    (x : PosOrthant 0) : laguerreBesselFunPi α n x = 1 := by
  rw [laguerreBesselFunPi_def, Finset.univ_eq_empty, Finset.prod_empty]

/-- Measurability of `laguerreBesselFunPi α n`. -/
@[fun_prop] theorem measurable_laguerreBesselFunPi {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) :
    Measurable (laguerreBesselFunPi α n) := by
  have heq : laguerreBesselFunPi α n =
      fun x : PosOrthant N ↦ ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j) :=
    funext fun x ↦ laguerreBesselFunPi_def α n x
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_laguerreBesselFun (α j) (n j)).comp
      ((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).measurable

private theorem measurePreserving_posOrthant {N : ℕ} (α : Fin N → ℝ) :
    MeasurePreserving (posOrthantMeasurableEquiv N)
      (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) (besselMeasure α) :=
  ⟨(posOrthantMeasurableEquiv N).measurable, by rw [besselMeasure_def]⟩

/-- Unitary equivalence between `L²` of the product measure `Measure.pi (besselMeasure1DSub ∘ α)`
and `L²(besselMeasure α)` via `posOrthantMeasurableEquiv N`. -/
def besselPiEquiv {N : ℕ} (α : Fin N → ℝ) :
    Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (besselMeasure α) :=
  let e := posOrthantMeasurableEquiv N
  let hmp := measurePreserving_posOrthant α
  Lp.compMeasurePreservingₗᵢEquiv ℂ (hmp.symm e) hmp
    (Filter.Eventually.of_forall e.symm_apply_apply)

/-- Element-level formula for `besselPiEquiv`. -/
theorem coeFn_besselPiEquiv {N : ℕ} (α : Fin N → ℝ)
    (g : Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))) :
    ⇑(besselPiEquiv α g) =ᵐ[besselMeasure α] fun x : PosOrthant N ↦
      g ((posOrthantMeasurableEquiv N).symm x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ g

/-- Complete orthonormal Hilbert basis of `Lp ℂ 2 (besselMeasure α)` indexed by `Fin N → ℕ`
consisting of the product Laguerre–Bessel functions `∏_j ℓ_{n_j}^{(α_j)}(x_j)`. -/
def laguerreBesselBasisPi {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    HilbertBasis (Fin N → ℕ) ℂ (Lp ℂ 2 (besselMeasure α)) :=
  have (j : Fin N) : SigmaFinite (besselMeasure1DSub (α j)) :=
    sigmaFinite_besselMeasure1DSub (hα j)
  (TauCeti.piHilbertBasis fun j ↦ laguerreBesselBasis (α j) (hα j)).mapₗᵢ (besselPiEquiv α)

/-- Element-level characterization of `laguerreBesselBasisPi α hα n`: it is represented a.e. by
`x ↦ (laguerreBesselFunPi α n x : ℂ)`. -/
theorem coeFn_laguerreBesselBasisPi {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    ⇑(laguerreBesselBasisPi α hα n) =ᵐ[besselMeasure α]
      fun x : PosOrthant N ↦ (laguerreBesselFunPi α n x : ℂ) := by
  have (j : Fin N) : SigmaFinite (besselMeasure1DSub (α j)) :=
    sigmaFinite_besselMeasure1DSub (hα j)
  let e := posOrthantMeasurableEquiv N
  have hmps := (measurePreserving_posOrthant α).symm e
  have hmap : laguerreBesselBasisPi α hα n =
      besselPiEquiv α (TauCeti.piHilbertBasis (fun j ↦ laguerreBesselBasis (α j) (hα j)) n) := by
    simp [laguerreBesselBasisPi]
  rw [hmap]
  filter_upwards [coeFn_besselPiEquiv α _,
    hmps.quasiMeasurePreserving.ae
      (TauCeti.coeFn_piHilbertBasis_of_ae_eq (fun j ↦ laguerreBesselBasis (α j) (hα j))
        fun j ↦ coeFn_laguerreBesselBasis (hα j) (n j))] with x hx1 hx2
  rw [hx1, hx2, laguerreBesselFunPi_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [posOrthantMeasurableEquiv_symm_apply_val]

end MeasureTheory
