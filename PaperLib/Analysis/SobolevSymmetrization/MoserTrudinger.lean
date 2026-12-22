/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Sharp Subcritical Moser–Trudinger Inequality in `W^{1,n}_0(Ω)`

This module establishes the sharp subcritical `n`-dimensional Moser–Trudinger inequality
(`n ≥ 2`) on bounded open domains `Ω ⊆ ℝⁿ` via Schwarz symmetrization (`PolyaSzego`),
radial `W^{1,n}_0` calculus (`RadialPLaplacian`), 1D Hölder estimates, and Fatou's lemma,
together with subcritical exponential Vitali convergence:

1. **Sharp Moser–Trudinger constants**: `unitSphereArea n = ω_{n-1}`,
   `moserAlpha n = (n^{n-1} ω_{n-1})^{1/n}`, and the sharp critical exponent
   `moserCritExp n = α_n = n ω_{n-1}^{1/(n-1)}` (with `moserCritExp 2 = 4π`).
2. **Sharp subcritical Moser–Trudinger inequality**: for `2 ≤ n`, bounded open `Ω ⊆ ℝⁿ`,
   `0 ≤ β < α_n`, `0 < M`, and `u ∈ W^{1,n}_0(Ω)` with `‖∇ u‖_{L^n(Ω)} ≤ M`,
   `∫_Ω exp(β (|u| / M)^{n/(n-1)}) ≤ |Ω| / (1 - β / α_n)` in both `ℝ≥0∞` (`∫⁻`) and
   Bochner (`∫`) forms, specialized to `M = ‖∇ u‖_{L^n(Ω)}` and `M = 1`.
3. **Subcritical exponential Vitali convergence**: for continuous `Φ` with subcritical
   exponential growth `|Φ(t)| ≤ C exp(c t^{1/(n-1)})` (`0 ≤ c < α_n`), any a.e.-convergent
   sequence in the unit gradient ball of `W^{1,n}_0(Ω)` satisfies
   `∫_Ω Φ(|u_k|^n) → ∫_Ω Φ(|u₀|^n)`.
4. **Non-vacuity witness**: in dimension `n = 2` on the unit disk `B_1(0)`, the truncated-log
   Moser function `moserLogW1p0` has nonzero gradient norm and strictly positive subcritical
   exponential integral bounded by `2π`.

## Main declarations

* `TauCeti.unitSphereArea`, `TauCeti.unitSphereArea_pos`,
  `TauCeti.unitSphereArea_eq_roundSphereVolume`, `TauCeti.unitSphereArea_two`.
* `TauCeti.moserAlpha`, `TauCeti.moserAlpha_pos`, `TauCeti.moserAlpha_rpow_nat`,
  `TauCeti.moserCritExp`, `TauCeti.moserCritExp_pos`,
  `TauCeti.moserAlpha_rpow_eq_moserCritExp`, `TauCeti.moserCritExp_two`.
* `TauCeti.setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le`,
  `TauCeti.setLIntegral_exp_moserTrudinger_le`,
  `TauCeti.integrableOn_exp_moserTrudinger`,
  `TauCeti.setIntegral_exp_moserTrudinger_le`,
  `TauCeti.setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one`,
  `TauCeti.integrableOn_exp_moserTrudinger_of_norm_gradient_le_one`,
  `TauCeti.setIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one`.
* `TauCeti.integrableOn_comp_of_moserTrudinger`,
  `TauCeti.tendsto_setIntegral_comp_of_moserTrudinger`.
* `TauCeti.exists_moserTrudinger_witness_dim_two`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal NNReal

/-! ### 1. Sharp Moser–Trudinger Constants -/

section MoserConstants

/-- Surface area `ω_{n-1} = n · vol(B_1(0) ⊆ ℝⁿ)` of the Euclidean unit sphere `S^{n-1} ⊆ ℝⁿ`,
vanishing at `n = 0`. -/
def unitSphereArea (n : ℕ) : ℝ :=
  (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Definitional formula for `unitSphereArea`. -/
theorem unitSphereArea_def (n : ℕ) :
    unitSphereArea n = (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rfl

/-- In dimension `0`, `unitSphereArea 0 = 0`. -/
@[simp, grind =]
theorem unitSphereArea_zero : unitSphereArea 0 = 0 := by
  simp [unitSphereArea_def]

/-- For every `n > 0`, the unit sphere area `unitSphereArea n` is strictly positive. -/
theorem unitSphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < unitSphereArea n :=
  mul_pos (Nat.cast_pos.2 hn)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

/-- For every `n : ℕ`, `unitSphereArea n` is nonnegative. -/
theorem unitSphereArea_nonneg (n : ℕ) : 0 ≤ unitSphereArea n :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦ (unitSphereArea_pos hn).le

/-- For `n > 0`, `unitSphereArea n` agrees with `TauCeti.roundSphereVolume (n - 1)`. -/
theorem unitSphereArea_eq_roundSphereVolume {n : ℕ} (hn : 0 < n) :
    unitSphereArea n = roundSphereVolume (n - 1) := by
  have h1 : (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (roundSphereVolume (n - 1)) := by
    have hts := Measure.toSphere_apply_univ (volume : Measure (EuclideanSpace ℝ (Fin n)))
    rw [finrank_euclideanSpace_fin] at hts
    rw [← hts, toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_sub hn, Nat.cast_one,
      sub_add_cancel]
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (roundSphereVolume_pos (n - 1)).le] at h2
  exact h2

/-- In dimension `n = 2`, the unit circle circumference is `unitSphereArea 2 = 2π`. -/
@[simp, grind =]
theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  rw [unitSphereArea_eq_roundSphereVolume (by decide),
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num

/-- The Moser–Trudinger radial scaling constant
`moserAlpha n = (n^{n-1} · unitSphereArea n)^{1/n}`. -/
def moserAlpha (n : ℕ) : ℝ :=
  ((n : ℝ) ^ (n - 1) * unitSphereArea n) ^ ((n : ℝ)⁻¹)

/-- Definitional formula for `moserAlpha`. -/
theorem moserAlpha_def (n : ℕ) :
    moserAlpha n = ((n : ℝ) ^ (n - 1) * unitSphereArea n) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- For `n > 0`, `moserAlpha n` is strictly positive. -/
theorem moserAlpha_pos {n : ℕ} (hn : 0 < n) : 0 < moserAlpha n := by
  rw [moserAlpha_def]
  exact Real.rpow_pos_of_pos (mul_pos (pow_pos (Nat.cast_pos.2 hn) _) (unitSphereArea_pos hn)) _

/-- Raising `moserAlpha n` to the power `n` recovers `n^{n-1} · unitSphereArea n` (`0 < n`). -/
theorem moserAlpha_rpow_nat {n : ℕ} (hn : 0 < n) :
    moserAlpha n ^ (n : ℝ) = (n : ℝ) ^ (n - 1) * unitSphereArea n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [moserAlpha_def,
    ← Real.rpow_mul (mul_nonneg (pow_nonneg hn_pos.le _) (unitSphereArea_nonneg n)),
    inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]

/-- The sharp Moser–Trudinger critical exponent
`α_n = n · (unitSphereArea n)^{1 / (n - 1)}`. -/
def moserCritExp (n : ℕ) : ℝ :=
  (n : ℝ) * (unitSphereArea n) ^ (((n : ℝ) - 1)⁻¹)

/-- Definitional formula for `moserCritExp`. -/
theorem moserCritExp_def (n : ℕ) :
    moserCritExp n = (n : ℝ) * (unitSphereArea n) ^ (((n : ℝ) - 1)⁻¹) := by
  rfl

/-- For `n > 0`, the Moser–Trudinger critical exponent `moserCritExp n` is strictly positive. -/
theorem moserCritExp_pos {n : ℕ} (hn : 0 < n) : 0 < moserCritExp n := by
  rw [moserCritExp_def]
  exact mul_pos (Nat.cast_pos.2 hn) (Real.rpow_pos_of_pos (unitSphereArea_pos hn) _)

/-- For `2 ≤ n`, `moserAlpha n ^ (n / (n - 1)) = moserCritExp n`. -/
theorem moserAlpha_rpow_eq_moserCritExp {n : ℕ} (hn : 2 ≤ n) :
    moserAlpha n ^ ((n : ℝ) / ((n : ℝ) - 1)) = moserCritExp n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hω : 0 < unitSphereArea n := unitSphereArea_pos (by omega)
  rw [moserAlpha_def, moserCritExp_def,
    ← Real.rpow_mul (mul_nonneg (pow_nonneg hn_pos.le _) hω.le),
    show (n : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) = ((n : ℝ) - 1)⁻¹ by
      field_simp [hn_pos.ne', hn1.ne'],
    Real.mul_rpow (pow_nonneg hn_pos.le _) hω.le, ← Real.rpow_natCast (n : ℝ) (n - 1),
    ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    mul_inv_cancel₀ hn1.ne', Real.rpow_one]

/-- In dimension `n = 2`, the sharp Moser–Trudinger exponent is `moserCritExp 2 = 4π`. -/
@[simp, grind =]
theorem moserCritExp_two : moserCritExp 2 = 4 * Real.pi := by
  rw [moserCritExp_def, unitSphereArea_two]
  norm_num
  ring

end MoserConstants

/-! ### 2. Sharp Subcritical Moser–Trudinger Inequality -/

section MoserTrudingerInequality

private lemma nontrivial_euclideanSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma ae_hasDerivAt_of_lipschitzOn_Icc {K R : ℝ≥0} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Icc 0 (R : ℝ))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 (R : ℝ)), HasDerivAt g (deriv g r) r := by
  have hAC : AbsolutelyContinuousOnInterval g 0 (R : ℝ) :=
    (hg_lip.mono (by rw [uIcc_of_le R.coe_nonneg])).absolutelyContinuousOnInterval
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hAC.ae_differentiableAt] with r hr hr_mem
  exact (hr (by rw [uIcc_of_le R.coe_nonneg]; exact Ioo_subset_Icc_self hr_mem)).hasDerivAt

private lemma abs_deriv_le_of_lipschitzOn_Icc {K R : ℝ≥0} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Icc 0 (R : ℝ))) {r : ℝ} (hr : r ∈ Ioo 0 (R : ℝ)) :
    |deriv g r| ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g r
  · have htend : Tendsto (fun t : ℝ ↦ (t - r)⁻¹ * (g t - g r)) (𝓝[≠] r) (𝓝 (deriv g r)) := by
      have h0 : Tendsto (fun t : ℝ ↦ slope g r t) (𝓝[≠] r) (𝓝 (deriv g r)) :=
        hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
      simp_rw [slope_def_field, div_eq_inv_mul] at h0
      exact h0
    refine le_of_tendsto htend.abs ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin]
      with t ht htr
    have hdist : |g t - g r| ≤ (K : ℝ) * |t - r| := by
      simpa [Real.dist_eq] using
        hg_lip.dist_le_mul t (Ioo_subset_Icc_self ht) r (Ioo_subset_Icc_self hr)
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 htr)), mul_comm]
    exact hdist
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact K.coe_nonneg

private lemma integral_radial_deriv_rpow_eq_gradient {n : ℕ} (hn : 2 ≤ n)
    [Fact (1 ≤ (n : ℝ≥0∞))] {R : ℝ} (hR : 0 < R) {B : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    (w : W1p volume B (n : ℝ≥0∞))
    (hw_val : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖) :
    unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient w x‖ ^ (n : ℝ) := by
  have hB_eq : B = ⟨ball 0 R, isOpen_ball⟩ := Opens.ext hB
  subst hB_eq
  have hderiv := ae_hasDerivAt_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hg_lip
  let wRad : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞) :=
    PDE.radialW1p0OfLipschitz (by omega : 0 < n) hR (ENNReal.natCast_ne_top n) hg_lip hg_zero hderiv
  have hw_eq : w =
      (wRad : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞)) :=
    W1p.ext_value (Lp.ext (hw_val.trans
      (PDE.value_radialW1p0OfLipschitz_ae (by omega : 0 < n) hR (ENNReal.natCast_ne_top n)
        hg_lip hg_zero hderiv).symm))
  rw [hw_eq, unitSphereArea_def]
  have hE := PDE.integral_norm_gradient_rpow_radialW1p0OfLipschitz (by omega : 0 < n) hR
    (ENNReal.natCast_ne_top n) hg_lip hg_zero hderiv
  rw [ENNReal.toReal_natCast] at hE
  exact hE.symm

/-- One-dimensional radial Moser–Trudinger pointwise estimate via FTC and Hölder's inequality. -/
private lemma radial_pointwise_bound {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    g r ≤ (∫ t in Ioc 0 R, |deriv g t| ^ (n : ℝ) * t ^ (n - 1)) ^ ((n : ℝ)⁻¹) *
      (Real.log (R / r)) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 hn_gt1
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hpq : (n : ℝ).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hn_gt1, ?_⟩
    dsimp only [q]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hAC : AbsolutelyContinuousOnInterval g r R :=
    (hg_lip.mono (by rw [uIcc_of_le hr.2.le]; exact Icc_subset_Icc hr.1.le le_rfl))
      |>.absolutelyContinuousOnInterval
  have hgr_le : g r ≤ ∫ t in Ioc r R, |deriv g t| := by
    have hftc : ∫ t in Ioc r R, deriv g t = -g r := by
      rw [← intervalIntegral.integral_of_le hr.2.le, hAC.integral_deriv_eq_sub, hg_zero, zero_sub]
    calc g r = -(∫ t in Ioc r R, deriv g t) := by rw [hftc, neg_neg]
      _ ≤ |∫ t in Ioc r R, deriv g t| := neg_le_abs _
      _ ≤ ∫ t in Ioc r R, |deriv g t| := abs_integral_le_integral_abs
  let f₁ : ℝ → ℝ := fun t ↦ |deriv g t| * t ^ (((n : ℝ) - 1) / (n : ℝ))
  let f₂ : ℝ → ℝ := fun t ↦ t ^ (-(((n : ℝ) - 1) / (n : ℝ)))
  have hprod : ∀ t ∈ Ioc r R, f₁ t * f₂ t = |deriv g t| := fun t ht ↦ by
    dsimp only [f₁, f₂]
    rw [mul_assoc, ← Real.rpow_add (hr.1.trans ht.1), add_neg_cancel, Real.rpow_zero, mul_one]
  have hf₁_pow : ∀ t ∈ Ioc r R, f₁ t ^ (n : ℝ) = |deriv g t| ^ (n : ℝ) * t ^ (n - 1) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := hr.1.trans ht.1
      dsimp only [f₁]
      rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ _ hn_pos.ne',
        ← Real.rpow_natCast t (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hf₂_pow : ∀ t ∈ Ioc r R, f₂ t ^ q = t⁻¹ := fun t ht ↦ by
    dsimp only [f₂, q]
    rw [← Real.rpow_mul (hr.1.trans ht.1).le,
      show -(((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) = -1 by
        field_simp [hn_pos.ne', hn1_pos.ne'],
      Real.rpow_neg_one]
  have hmeas_abs_deriv : Measurable fun t : ℝ ↦ |deriv g t| :=
    continuous_abs.measurable.comp (measurable_deriv g)
  have : IsFiniteMeasure (volume.restrict (Ioc r R)) := ⟨by simp⟩
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal n) (volume.restrict (Ioc r R)) := by
    refine MemLp.of_bound (hmeas_abs_deriv.mul (measurable_id.pow_const _)).aestronglyMeasurable
      ((K : ℝ) * R ^ (((n : ℝ) - 1) / (n : ℝ))) ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := hr.1.trans ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    exact mul_le_mul (abs_deriv_le_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hg_lip ⟨ht_pos, ht.2⟩)
      (Real.rpow_le_rpow ht_pos.le ht.2.le (div_nonneg hn1_pos.le hn_pos.le))
      (Real.rpow_nonneg ht_pos.le _) K.coe_nonneg
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal q) (volume.restrict (Ioc r R)) := by
    refine MemLp.of_bound (measurable_id.pow_const _).aestronglyMeasurable
      (r ^ (-(((n : ℝ) - 1) / (n : ℝ)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr.1.trans ht.1).le _)]
    exact Real.rpow_le_rpow_of_nonpos hr.1 ht.1.le (neg_nonpos.2 (div_nonneg hn1_pos.le hn_pos.le))
  have hf₁_nn : 0 ≤ᵐ[volume.restrict (Ioc r R)] f₁ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hr.1.trans ht.1).le _)
  have hf₂_nn : 0 ≤ᵐ[volume.restrict (Ioc r R)] f₂ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Real.rpow_nonneg (hr.1.trans ht.1).le _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf₁_nn hf₂_nn hf₁_mem hf₂_mem
  have hlog : ∫ t in Ioc r R, t⁻¹ = Real.log (R / r) := by
    rw [← intervalIntegral.integral_of_le hr.2.le, integral_inv_of_pos hr.1 hR]
  rw [setIntegral_congr_fun measurableSet_Ioc hprod,
    setIntegral_congr_fun measurableSet_Ioc hf₁_pow,
    setIntegral_congr_fun measurableSet_Ioc hf₂_pow, hlog, one_div,
    show 1 / q = ((n : ℝ) - 1) / (n : ℝ) by dsimp only [q]; rw [one_div_div]] at hholder
  have hint_full : IntegrableOn (fun t : ℝ ↦ |deriv g t| ^ (n : ℝ) * t ^ (n - 1)) (Ioc 0 R) := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 R)) := ⟨by simp⟩
    refine Integrable.of_bound
      ((hmeas_abs_deriv.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable
      ((K : ℝ) ^ (n : ℝ) * R ^ (n - 1)) ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg ht.1.le _))]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_deriv_le_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hg_lip ht) hn_pos.le)
      (pow_le_pow_left₀ ht.1.le ht.2.le _) (pow_nonneg ht.1.le _) (Real.rpow_nonneg K.coe_nonneg _)
  have hmono : ∫ t in Ioc r R, |deriv g t| ^ (n : ℝ) * t ^ (n - 1) ≤
      ∫ t in Ioc 0 R, |deriv g t| ^ (n : ℝ) * t ^ (n - 1) :=
    setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg ht.1.le _))
      (Eventually.of_forall (Ioc_subset_Ioc_left hr.1.le))
  refine hgr_le.trans (hholder.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioc fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (hr.1.trans ht.1).le _))
      hmono (inv_nonneg.2 hn_pos.le))
    (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)) _)))

/-- Polar-coordinate Moser–Trudinger exponential bound for a radial Lipschitz profile on
`B(0, R) ⊆ ℝⁿ`. -/
private lemma radial_exp_setLIntegral_le {n : ℕ} (hn : 2 ≤ n) {R β M : ℝ} (hR : 0 < R)
    (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (hM : 0 < M)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_nn : ∀ r, 0 ≤ g r) (hg_anti : Antitone g)
    (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    (henergy : unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) ≤
      M ^ (n : ℝ)) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (Real.exp (β * (g ‖x‖ / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) /
        (1 - β / moserCritExp n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hα_pos : 0 < moserCritExp n := moserCritExp_pos (by omega)
  have hω_pos : 0 < unitSphereArea n := unitSphereArea_pos (by omega)
  set θ : ℝ := β / moserCritExp n
  have hθ1 : θ < 1 := (div_lt_one hα_pos).2 hβ
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have hpt_exp : ∀ r ∈ Ioo 0 R,
      Real.exp (β * (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤ (R / r) ^ ((n : ℝ) * θ) := by
    intro r hr
    have hInt_le : ∫ t in Ioc 0 R, |deriv g t| ^ (n : ℝ) * t ^ (n - 1) ≤
        M ^ (n : ℝ) / unitSphereArea n := (le_div_iff₀' hω_pos).2 henergy
    have hInt_nn : 0 ≤ ∫ t in Ioc 0 R, |deriv g t| ^ (n : ℝ) * t ^ (n - 1) :=
      setIntegral_nonneg measurableSet_Ioc fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg ht.1.le _)
    have hgr_bound : g r / M ≤
        unitSphereArea n ^ (-(n : ℝ)⁻¹) * (Real.log (R / r)) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      have h1 := (radial_pointwise_bound hn hR hg_lip hg_zero hr).trans
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hInt_nn hInt_le (inv_nonneg.2 hn_pos.le))
          (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)) _))
      rw [Real.div_rpow (Real.rpow_nonneg hM.le _) hω_pos.le, ← Real.rpow_mul hM.le,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hω_pos.le] at h1
      rw [div_le_iff₀' hM]; linarith
    have hpow_bound :
        (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤
          unitSphereArea n ^ (-(((n : ℝ) - 1)⁻¹)) * Real.log (R / r) := by
      have h2 := Real.rpow_le_rpow (div_nonneg (hg_nn r) hM.le) hgr_bound
        (div_nonneg hn_pos.le hn1_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hω_pos.le _)
          (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)) _),
        ← Real.rpow_mul hω_pos.le,
        ← Real.rpow_mul (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)),
        show -(n : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) = -(((n : ℝ) - 1)⁻¹) by
          field_simp [hn_pos.ne', hn1_pos.ne'],
        show ((n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) = 1 by
          field_simp [hn_pos.ne', hn1_pos.ne'],
        Real.rpow_one] at h2
      exact h2
    have hcoeff : β * unitSphereArea n ^ (-(((n : ℝ) - 1)⁻¹)) = (n : ℝ) * θ := by
      dsimp only [θ]
      rw [moserCritExp_def, Real.rpow_neg hω_pos.le]
      have hωr_pos : 0 < unitSphereArea n ^ (((n : ℝ) - 1)⁻¹) := Real.rpow_pos_of_pos hω_pos _
      field_simp [hn_pos.ne', hωr_pos.ne']
    have hexp_le : β * (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤
        Real.log ((R / r) ^ ((n : ℝ) * θ)) := by
      rw [Real.log_rpow (div_pos hR hr.1), ← hcoeff, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_bound hβ0
    exact (Real.exp_le_exp.2 hexp_le).trans_eq
      (Real.exp_log (Real.rpow_pos_of_pos (div_pos hR hr.1) _))
  have hg_meas : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (β * (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((hg_anti.measurable.div_const M).pow_const _)))
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1))
      (Ioc 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by nlinarith))).const_mul _
  have hrad_val : ∫ r in Ioc 0 R, R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1) =
      R ^ (n : ℝ) / ((n : ℝ) * (1 - θ)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by nlinarith)), Real.zero_rpow (by nlinarith), sub_zero,
      show (n : ℝ) * (1 - θ) - 1 + 1 = (n : ℝ) * (1 - θ) by ring, mul_div_assoc',
      ← Real.rpow_add hR, show (n : ℝ) * θ + (n : ℝ) * (1 - θ) = (n : ℝ) by ring]
  have hvol_eq : unitSphereArea n * (R ^ (n : ℝ) / ((n : ℝ) * (1 - θ))) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / (1 - θ) := by
    rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), finrank_euclideanSpace_fin,
      unitSphereArea_def, Real.rpow_natCast]
    field_simp [hn_pos.ne', h1θ_pos.ne']
  have hω_enn : (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (unitSphereArea n) := by
    rw [unitSphereArea_def, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [setLIntegral_fun_norm_ball (by omega : 0 < n) R hg_meas, hω_enn]
  calc ENNReal.ofReal (unitSphereArea n) *
        ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal (Real.exp (β * (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      = ENNReal.ofReal (unitSphereArea n) *
          ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (Real.exp (β * (g r / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    _ ≤ ENNReal.ofReal (unitSphereArea n) *
          ∫⁻ r in Ioo 0 R, ENNReal.ofReal (R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_) _
          rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_eq : r ^ (n - 1) * (R / r) ^ ((n : ℝ) * θ) =
              R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1) := by
            rw [Real.div_rpow hR.le hr.1.le, ← Real.rpow_natCast r (n - 1), div_eq_mul_inv,
              ← Real.rpow_neg hr.1.le,
              show r ^ ((n - 1 : ℕ) : ℝ) * (R ^ ((n : ℝ) * θ) * r ^ (-((n : ℝ) * θ))) =
                R ^ ((n : ℝ) * θ) * (r ^ ((n - 1 : ℕ) : ℝ) * r ^ (-((n : ℝ) * θ))) by ring,
              ← Real.rpow_add hr.1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            congr 2; ring
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left (hpt_exp r hr) (pow_nonneg hr.1.le _)
    _ = ENNReal.ofReal (unitSphereArea n) *
          ∫⁻ r in Ioc 0 R, ENNReal.ofReal (R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1)) := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    _ = ENNReal.ofReal (unitSphereArea n) *
          ENNReal.ofReal (∫ r in Ioc 0 R, R ^ ((n : ℝ) * θ) * r ^ ((n : ℝ) * (1 - θ) - 1)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hrpow_int]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hr.1.le _)
    _ = ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) /
          (1 - β / moserCritExp n)) := by
          rw [hrad_val, ← ENNReal.ofReal_mul hω_pos.le, hvol_eq]

/-- Test-function case of the sharp subcritical Moser–Trudinger inequality. -/
private lemma setLIntegral_exp_moserTrudinger_le_ofTestFunction {n : ℕ} (hn : 2 ≤ n)
    [Fact (1 ≤ (n : ℝ≥0∞))] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (hM : 0 < M) (φ : 𝓓(Ω, ℝ))
    (hφ : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ)‖ ≤ M) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (β *
          (|W1p.value (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ) x| / M) ^
            ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
        (1 - β / moserCritExp n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  rcases eq_or_ne (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) 0 with hΩ0 | hΩ_ne
  · rw [setLIntegral_measure_zero _ _ hΩ0]; exact zero_le
  have hΩ_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := pos_iff_ne_zero.2 hΩ_ne
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ ∞ := hΩ.measure_lt_top.ne
  set R : ℝ := symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hR_pos : 0 < R := symmetrizedRadius_pos volume hΩ_pos hΩ_fin
  have hB : symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R :=
    symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ_fin
  have hp1 : (1 : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n)
  have hp_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  let uφ : W1p0 volume Ω (n : ℝ≥0∞) :=
    ⟨W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let uS : W1p0 volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞) :=
    W1p0.schwarzSymmetrization hΩ hp1 hp_top uφ
  obtain ⟨K, g, hg_nn, hg_anti, hg_lip_Ici, hg_zero, hval_ae⟩ :=
    W1p0.exists_lipschitz_radial_profile_ofTestFunction (μ := volume) hΩ hp1 hp_top φ
  have hg_lip : LipschitzOnWith K g (Icc 0 R) := hg_lip_Ici.mono fun _ hx ↦ hx.1
  have hval_ae' : ⇑(W1p.value (uS : W1p volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞)))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖ := by rwa [← hB]
  let F : ℝ≥0∞ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (β * (t.toReal / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((ENNReal.measurable_toReal.div_const M).pow_const _)))
  have htransfer :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (Real.exp (β *
            (|W1p.value (uφ : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^
              ((n : ℝ) / ((n : ℝ) - 1))))) =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (Real.exp (β * (g ‖x‖ / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) := by
    have h1 : ∀ y : ℝ, ENNReal.ofReal (Real.exp (β * (|y| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) =
        F ‖y‖ₑ := fun y ↦ by
      simp [F, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg y)]
    simp_rw [h1]
    rw [← W1p0.setLIntegral_comp_enorm_schwarzSymmetrization hΩ hp1 hp_top uφ hF_meas, hB]
    refine lintegral_congr_ae ?_
    filter_upwards [hval_ae'] with x hx
    rw [hx, ← h1 (g ‖x‖), abs_of_nonneg (hg_nn ‖x‖)]
  have henergy :
      unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) ≤ M ^ (n : ℝ) := by
    rw [integral_radial_deriv_rpow_eq_gradient hn hR_pos
      (by rw [coe_symmetrizedBallOpens, hB]) hg_lip (hg_zero R le_rfl)
      (uS : W1p volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞)) hval_ae']
    have hps := W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le hΩ hp1 hp_top uφ
    rw [ENNReal.toReal_natCast, ← coe_symmetrizedBallOpens] at hps
    have hgrad_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞)) x‖ ^ (n : ℝ) =
        ‖W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞))‖ ^ (n : ℝ) := by
      simpa [ENNReal.toReal_natCast] using Lp.integral_norm_rpow_eq_norm_rpow
        (zero_lt_one.trans hp1).ne' hp_top (W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞)))
    exact hps.trans (hgrad_int.le.trans (Real.rpow_le_rpow (norm_nonneg _) hφ (Nat.cast_nonneg n)))
  have hΩ_ball : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    dsimp only [R]
    rw [Measure.real_def, Measure.real_def, addHaar_ball_symmetrizedRadius volume hΩ_fin]
  rw [htransfer, ← hΩ_ball]
  exact radial_exp_setLIntegral_le hn hR_pos hβ0 hβ hM hg_nn hg_anti hg_lip (hg_zero R le_rfl)
    henergy

variable {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))] {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Sharp subcritical Moser–Trudinger inequality (`ℝ≥0∞` form with gradient upper bound `M`).**
For `2 ≤ n`, a bounded open domain `Ω ⊆ ℝⁿ`, `0 ≤ β < moserCritExp n`, `0 < M`, and any
`u ∈ W^{1,n}_0(Ω)` satisfying `‖∇ u‖_{L^n(Ω)} ≤ M`,
`∫⁻ x in Ω, ENNReal.ofReal (exp (β (|u x| / M)^{n/(n-1)})) ≤ ENNReal.ofReal (|Ω| / (1 - β / α_n))`.
-/
theorem setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (hM : 0 < M)
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (β *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
        (1 - β / moserCritExp n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    (show (u : W1p volume Ω (n : ℝ≥0∞)) ∈
        closure (range (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞))) by
      rw [← coe_w1p0Submodule]; exact u.property)
  choose φ hφ using hv_range
  have hval_lim : Tendsto (fun k ↦ W1p.value (v_seq k)) atTop
      (𝓝 (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)))) :=
    (W1p.value.continuous.tendsto _).comp hv_lim
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  let M_seq : ℕ → ℝ := fun k ↦ max M ‖W1p.gradient (v_seq (ψ k))‖
  have hM_pos : ∀ k, 0 < M_seq k := fun k ↦ hM.trans_le (le_max_left _ _)
  have hM_lim : Tendsto M_seq atTop (𝓝 M) := by
    have hgrad_lim : Tendsto (fun k ↦ ‖W1p.gradient (v_seq (ψ k))‖) atTop
        (𝓝 ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖) :=
      ((W1p.gradient.continuous.norm.tendsto _).comp hv_lim).comp hψ_mono.tendsto_atTop
    simpa [M_seq, max_eq_left hu] using (tendsto_const_nhds (x := M)).max hgrad_lim
  let F_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (Real.exp (β *
      (|W1p.value (v_seq (ψ k)) x| / M_seq k) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  let F_lim : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (β *
      (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  have hF_meas : ∀ k, AEMeasurable (F_seq k) (volume.restrict (Ω : Set _)) := fun k ↦
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_id.div_const (M_seq k)).pow_const _)))).comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).aemeasurable
  have hF_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      F_lim x = liminf (fun k ↦ F_seq k x) atTop := by
    filter_upwards [hψ_ae] with x hx
    have hpow : Tendsto
        (fun k ↦ (|W1p.value (v_seq (ψ k)) x| / M_seq k) ^ ((n : ℝ) / ((n : ℝ) - 1))) atTop
        (𝓝 ((|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg hn_pos.le hn1_pos.le)).tendsto _).comp
        (hx.abs.div hM_lim hM.ne')
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (hpow.const_mul β))).liminf_eq.symm
  have hstep : ∀ k, ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_seq k x ≤
      ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
        (1 - β / moserCritExp n)) := fun k ↦ by
    have hgrad_le : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) (φ (ψ k)))‖ ≤
        M_seq k := by rw [hφ (ψ k)]; exact le_max_right _ _
    simpa only [F_seq, hφ (ψ k)] using setLIntegral_exp_moserTrudinger_le_ofTestFunction
      hn hΩ hβ0 hβ (hM_pos k) (φ (ψ k)) hgrad_le
  calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_lim x
      = ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), liminf (fun k ↦ F_seq k x) atTop :=
          lintegral_congr_ae hF_ae
    _ ≤ liminf (fun k ↦ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_seq k x) atTop :=
          lintegral_liminf_le' hF_meas
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (1 - β / moserCritExp n))) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (1 - β / moserCritExp n)) := liminf_const _

/-- **Sharp subcritical Moser–Trudinger inequality (`ℝ≥0∞` form, normalized gradient).**
For `2 ≤ n`, bounded open `Ω ⊆ ℝⁿ`, `0 ≤ β < moserCritExp n`, and `u ∈ W^{1,n}_0(Ω)` with
`‖∇ u‖_{L^n(Ω)} ≠ 0`,
`∫⁻ x in Ω, ENNReal.ofReal (exp (β (|u x| / ‖∇ u‖)^{n/(n-1)}))` is bounded by
`ENNReal.ofReal (|Ω| / (1 - β / α_n))`. -/
theorem setLIntegral_exp_moserTrudinger_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≠ 0) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (β *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| /
            ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖) ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
        (1 - β / moserCritExp n)) :=
  setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ
    (lt_of_le_of_ne (norm_nonneg _) hu.symm) u le_rfl

/-- **Exponential integrability (`IntegrableOn`) from the sharp subcritical Moser–Trudinger
inequality (gradient upper bound `M`).** -/
theorem integrableOn_exp_moserTrudinger_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (hM : 0 < M)
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    IntegrableOn (fun x ↦ Real.exp (β *
        (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Real.exp (β *
        (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (volume.restrict (Ω : Set _)) :=
    ((Real.measurable_exp.comp
      (measurable_const.mul ((measurable_id.div_const M).pow_const _))).comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)).aemeasurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact (setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ hM u hu).trans_lt
    ENNReal.ofReal_lt_top

/-- **Exponential integrability (`IntegrableOn`) from the sharp subcritical Moser–Trudinger
inequality (normalized gradient).** -/
theorem integrableOn_exp_moserTrudinger (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≠ 0) :
    IntegrableOn (fun x ↦ Real.exp (β *
        (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| /
          ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  integrableOn_exp_moserTrudinger_of_norm_gradient_le hn hΩ hβ0 hβ
    (lt_of_le_of_ne (norm_nonneg _) hu.symm) u le_rfl

/-- **Sharp subcritical Moser–Trudinger inequality (Bochner integral form with gradient upper
bound `M`).** -/
theorem setIntegral_exp_moserTrudinger_le_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (hM : 0 < M)
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (β *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (1 - β / moserCritExp n) := by
  have hint := integrableOn_exp_moserTrudinger_of_norm_gradient_le hn hΩ hβ0 hβ hM u hu
  have hlint := setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ hM u hu
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hlint
  have hrhs_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
      (1 - β / moserCritExp n) :=
    div_nonneg measureReal_nonneg (sub_pos.2 ((div_lt_one (moserCritExp_pos (by omega))).2 hβ)).le
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hlint

/-- **Sharp subcritical Moser–Trudinger inequality (Bochner integral form, normalized gradient).**
-/
theorem setIntegral_exp_moserTrudinger_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≠ 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (β *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| /
            ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖) ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (1 - β / moserCritExp n) :=
  setIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ
    (lt_of_le_of_ne (norm_nonneg _) hu.symm) u le_rfl

/-- **Sharp subcritical Moser–Trudinger inequality (`ℝ≥0∞` form on the unit gradient ball
`‖∇ u‖_{L^n(Ω)} ≤ 1`).** -/
theorem setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (β *
          |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
        (1 - β / moserCritExp n)) := by
  simpa only [div_one] using
    setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ zero_lt_one u hu

/-- **Exponential integrability (`IntegrableOn`) on the unit gradient ball
`‖∇ u‖_{L^n(Ω)} ≤ 1`.** -/
theorem integrableOn_exp_moserTrudinger_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    IntegrableOn (fun x ↦ Real.exp (β *
        |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [div_one] using
    integrableOn_exp_moserTrudinger_of_norm_gradient_le hn hΩ hβ0 hβ zero_lt_one u hu

/-- **Sharp subcritical Moser–Trudinger inequality (Bochner integral form on the unit gradient
ball `‖∇ u‖_{L^n(Ω)} ≤ 1`).** -/
theorem setIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < moserCritExp n) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (β *
          |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (1 - β / moserCritExp n) := by
  simpa only [div_one] using
    setIntegral_exp_moserTrudinger_le_of_norm_gradient_le hn hΩ hβ0 hβ zero_lt_one u hu

end MoserTrudingerInequality

/-! ### 3. Subcritical Exponential Vitali Convergence -/

section ExponentialVitali

private lemma abs_sub_clamp_le_rpow {q M : ℝ} (hq : 1 < q) (hM : 0 < M) (y : ℝ) :
    |y - max (-M) (min M y)| ≤ M ^ (1 - q) * |y| ^ q := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  by_cases hy : |y| ≤ M
  · have h1 : -M ≤ y ∧ y ≤ M := abs_le.1 hy
    rw [min_eq_right h1.2, max_eq_right h1.1, sub_self, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg y) _)
  · push Not at hy
    have hdiff : |y - max (-M) (min M y)| ≤ |y| := by
      rcases lt_or_ge y 0 with hy_neg | hy_nn
      · have hy_lt : y < -M := by linarith [abs_of_neg hy_neg]
        rw [min_eq_right (by linarith), max_eq_left hy_lt.le,
          abs_of_nonpos (by linarith), abs_of_neg hy_neg]
        linarith
      · have hM_lt : M < y := by linarith [abs_of_nonneg hy_nn]
        rw [min_eq_left hM_lt.le, max_eq_right (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg hy_nn]
        linarith
    calc |y - max (-M) (min M y)|
        ≤ |y| * 1 := by simpa using hdiff
      _ ≤ |y| * (|y| / M) ^ (q - 1) := mul_le_mul_of_nonneg_left
            (Real.one_le_rpow ((one_le_div hM).2 hy.le) hq1.le) (abs_nonneg y)
      _ = M ^ (1 - q) * |y| ^ q := by
          rw [Real.div_rpow (abs_nonneg y) hM.le, div_eq_mul_inv,
            ← Real.rpow_neg hM.le, show -(q - 1) = 1 - q by ring,
            show |y| * (|y| ^ (q - 1) * M ^ (1 - q)) = M ^ (1 - q) * (|y| * |y| ^ (q - 1)) by ring,
            ← Real.rpow_one_add' (abs_nonneg y) (by linarith), show 1 + (q - 1) = q by ring]

private lemma integrable_of_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} {q : ℝ} (hq : 1 < q) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hh_meas : AEStronglyMeasurable h ν) (hh_bound : ∫⁻ x, ‖h x‖ₑ ^ q ∂ν ≤ B) :
    Integrable h ν := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  have hmem : MemLp h (ENNReal.ofReal q) ν := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hh_meas, ENNReal.toReal_ofReal hq0.le]
    exact hh_bound.trans_lt hB.lt_top
  exact hmem.integrable (ENNReal.one_le_ofReal.2 hq.le)

private lemma abs_integral_sub_clamp_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} {q M : ℝ} (hq : 1 < q) (hM : 0 < M) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hh_meas : AEStronglyMeasurable h ν) (hh_bound : ∫⁻ x, ‖h x‖ₑ ^ q ∂ν ≤ B) :
    |∫ x, h x ∂ν - ∫ x, max (-M) (min M (h x)) ∂ν| ≤ M ^ (1 - q) * B.toReal := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hh_int : Integrable h ν := integrable_of_lintegral_rpow_le hq hB hh_meas hh_bound
  have hclamp_cont : Continuous (fun y : ℝ ↦ max (-M) (min M y)) := by fun_prop
  have hclamp_int : Integrable (fun x ↦ max (-M) (min M (h x))) ν := by
    refine Integrable.of_bound (hclamp_cont.comp_aestronglyMeasurable hh_meas) M
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hpow_int : Integrable (fun x ↦ |h x| ^ q) ν := by
    have hpow_meas : AEStronglyMeasurable (fun x ↦ |h x| ^ q) ν :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hh_meas)
    refine ⟨hpow_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have hpt : ∀ x, ENNReal.ofReal (|h x| ^ q) = ‖h x‖ₑ ^ q := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    simp_rw [hpt]
    exact hh_bound.trans_lt hB.lt_top
  have hpow_le : ∫ x, |h x| ^ q ∂ν ≤ B.toReal := by
    have h1 : ENNReal.ofReal (∫ x, |h x| ^ q ∂ν) = ∫⁻ x, ‖h x‖ₑ ^ q ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hpow_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [← ENNReal.ofReal_toReal hB] at hh_bound
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 (h1.trans_le hh_bound)
  calc |∫ x, h x ∂ν - ∫ x, max (-M) (min M (h x)) ∂ν|
      = |∫ x, (h x - max (-M) (min M (h x))) ∂ν| := by rw [integral_sub hh_int hclamp_int]
    _ ≤ ∫ x, |h x - max (-M) (min M (h x))| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, M ^ (1 - q) * |h x| ^ q ∂ν :=
          integral_mono (hh_int.sub hclamp_int).abs (hpow_int.const_mul _)
            (fun x ↦ abs_sub_clamp_le_rpow hq hM (h x))
    _ = M ^ (1 - q) * ∫ x, |h x| ^ q ∂ν := integral_const_mul _ _
    _ ≤ M ^ (1 - q) * B.toReal := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hM.le _)

/-- Vitali convergence on a finite measure space from a uniform `L^q` bound (`q > 1`) via
truncation and dominated convergence. -/
private lemma tendsto_integral_of_ae_tendsto_of_lintegral_rpow_le
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : ℕ → α → ℝ} {g : α → ℝ} {q : ℝ} (hq : 1 < q) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) ν)
    (hf_bound : ∀ k, ∫⁻ x, ‖f k x‖ₑ ^ q ∂ν ≤ B)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k ↦ ∫ x, f k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hg_meas : AEStronglyMeasurable g ν := aestronglyMeasurable_of_tendsto_ae atTop hf_meas hlim
  have hg_bound : ∫⁻ x, ‖g x‖ₑ ^ q ∂ν ≤ B := by
    have hlim_enorm : ∀ᵐ x ∂ν, ‖g x‖ₑ ^ q = liminf (fun k ↦ ‖f k x‖ₑ ^ q) atTop := by
      filter_upwards [hlim] with x hx
      exact (((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm
    calc ∫⁻ x, ‖g x‖ₑ ^ q ∂ν
        = ∫⁻ x, liminf (fun k ↦ ‖f k x‖ₑ ^ q) atTop ∂ν := lintegral_congr_ae hlim_enorm
      _ ≤ liminf (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ q ∂ν) atTop :=
            lintegral_liminf_le' fun k ↦ (hf_meas k).eNorm.pow_const q
      _ ≤ liminf (fun _ : ℕ ↦ B) atTop := liminf_le_liminf (Eventually.of_forall hf_bound)
      _ = B := liminf_const B
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_exists : ∃ M : ℝ, 0 < M ∧ M ^ (1 - q) * B.toReal < ε / 3 := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := B)) with hB0 | hB_pos
    · exact ⟨1, zero_lt_one, by rw [← hB0, mul_zero]; linarith⟩
    · have htend : Tendsto (fun M : ℝ ↦ M ^ (1 - q) * B.toReal) atTop (𝓝 (0 * B.toReal)) :=
        ((tendsto_rpow_neg_atTop (sub_pos.2 hq)).congr fun M ↦ by congr 1; ring).mul_const B.toReal
      rw [zero_mul] at htend
      obtain ⟨M, hM1, hM2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (htend.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)))).exists
      exact ⟨M, hM1, hM2⟩
  obtain ⟨M, hM_pos, hM_small⟩ := hM_exists
  have hclamp_cont : Continuous (fun y : ℝ ↦ max (-M) (min M y)) := by fun_prop
  have hdct : Tendsto (fun k ↦ ∫ x, max (-M) (min M (f k x)) ∂ν) atTop
      (𝓝 (∫ x, max (-M) (min M (g x)) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ hclamp_cont.comp_aestronglyMeasurable (hf_meas k))
      (integrable_const M) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (hlim.mono fun _ hx ↦ (hclamp_cont.tendsto _).comp hx)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdct (ε / 3) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := abs_integral_sub_clamp_le hq hM_pos hB (hf_meas k) (hf_bound k)
  have h2 : |∫ x, max (-M) (min M (f k x)) ∂ν - ∫ x, max (-M) (min M (g x)) ∂ν| < ε / 3 := by
    simpa [Real.dist_eq] using hN k hk
  have h3 := abs_integral_sub_clamp_le hq hM_pos hB hg_meas hg_bound
  rw [Real.dist_eq]
  have htri₁ := abs_add_le
    (∫ x, f k x ∂ν - ∫ x, max (-M) (min M (f k x)) ∂ν)
    (∫ x, max (-M) (min M (f k x)) ∂ν - ∫ x, g x ∂ν)
  have htri₂ := abs_add_le
    (∫ x, max (-M) (min M (f k x)) ∂ν - ∫ x, max (-M) (min M (g x)) ∂ν)
    (∫ x, max (-M) (min M (g x)) ∂ν - ∫ x, g x ∂ν)
  rw [sub_add_sub_cancel] at htri₁ htri₂
  rw [abs_sub_comm (∫ x, max (-M) (min M (g x)) ∂ν)] at htri₂
  linarith

variable {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))] {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Subcritical exponential growth implies integrability of `x ↦ Φ(|u x|^n)` on `Ω` whenever
`‖∇ u‖_{L^n(Ω)} ≤ 1`. -/
theorem integrableOn_comp_of_moserTrudinger (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {c C : ℝ} (hc0 : 0 ≤ c) (hc : c < moserCritExp n)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_bound : ∀ t : ℝ, 0 ≤ t → |Φ t| ≤ C * Real.exp (c * t ^ (((n : ℝ) - 1)⁻¹)))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    IntegrableOn (fun x ↦ Φ (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Φ (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ)))
      (volume.restrict (Ω : Set _)) :=
    (hΦ_cont.comp (continuous_id.rpow_const fun _ ↦ Or.inr hn_pos.le)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hdom :=
    (integrableOn_exp_moserTrudinger_of_norm_gradient_le_one hn hΩ hc0 hc u hu).const_mul C
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hpow : (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ)) ^ (((n : ℝ) - 1)⁻¹) =
      |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [← Real.rpow_mul (abs_nonneg _), div_eq_mul_inv]
  rw [← hpow]
  exact hΦ_bound _ (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Subcritical exponential Vitali convergence theorem.** Let `2 ≤ n`, `Ω ⊆ ℝⁿ` bounded open,
`0 ≤ c < moserCritExp n`, and `Φ : ℝ → ℝ` continuous with subcritical exponential growth
`|Φ t| ≤ C · exp(c · t^{1/(n-1)})` for all `t ≥ 0`. If `u : ℕ → W^{1,n}_0(Ω)` satisfies
`‖∇(u k)‖_{L^n(Ω)} ≤ 1` for all `k` and `u k → u₀` almost everywhere on `Ω`, then
`∫_Ω Φ(|u k|^n) → ∫_Ω Φ(|u₀|^n)`. -/
theorem tendsto_setIntegral_comp_of_moserTrudinger (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {c C : ℝ} (hc0 : 0 ≤ c) (hc : c < moserCritExp n)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_bound : ∀ t : ℝ, 0 ≤ t → |Φ t| ≤ C * Real.exp (c * t ^ (((n : ℝ) - 1)⁻¹)))
    {u : ℕ → W1p0 volume Ω (n : ℝ≥0∞)} {u₀ : W1p0 volume Ω (n : ℝ≥0∞)}
    (hgrad : ∀ k, ‖W1p.gradient (u k : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x) atTop
        (𝓝 (W1p.value (u₀ : W1p volume Ω (n : ℝ≥0∞)) x))) :
    Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Φ (|W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ))) atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Φ (|W1p.value (u₀ : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC0 : 0 ≤ C := by
    have h0 := hΦ_bound 0 le_rfl
    rw [Real.zero_rpow (inv_ne_zero hn1_pos.ne'), mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  obtain ⟨q, hq1, hqc0, hqc_lt⟩ : ∃ q : ℝ, 1 < q ∧ 0 ≤ q * c ∧ q * c < moserCritExp n := by
    rcases hc0.eq_or_lt with rfl | hc_pos
    · exact ⟨2, one_lt_two, by simp, by simpa using moserCritExp_pos (by omega : 0 < n)⟩
    · have h1 : 1 < moserCritExp n / c := (one_lt_div hc_pos).2 hc
      exact ⟨(1 + moserCritExp n / c) / 2, by linarith, by positivity,
        (lt_div_iff₀ hc_pos).1 (by linarith)⟩
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set B : ℝ≥0∞ := ENNReal.ofReal (C ^ q) *
    ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
      (1 - q * c / moserCritExp n))
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine tendsto_integral_of_ae_tendsto_of_lintegral_rpow_le hq1 hB
    (fun k ↦ (hΦ_cont.comp (continuous_id.rpow_const fun _ ↦ Or.inr hn_pos.le))
      |>.comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
    (fun k ↦ ?_)
    (hae.mono fun _ hx ↦
      ((hΦ_cont.comp (continuous_id.rpow_const fun _ ↦ Or.inr hn_pos.le)).tendsto _).comp hx.abs)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖Φ (|W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ))‖ₑ ^ q ≤
        ENNReal.ofReal (C ^ q) *
          ENNReal.ofReal (Real.exp ((q * c) *
            |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)))) :=
    fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC0 q)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (|W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ)) ^ (((n : ℝ) - 1)⁻¹) =
          |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [← Real.rpow_mul (abs_nonneg _), div_eq_mul_inv]
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (hΦ_bound (|W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ))
          (Real.rpow_nonneg (abs_nonneg _) _)) hq0.le
      rw [Real.mul_rpow hC0 (Real.exp_pos _).le, ← Real.exp_mul, hpow,
        show c * |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)) * q =
          q * c * |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)) by
            ring] at h1
      exact h1
  calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖Φ (|W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ (n : ℝ))‖ₑ ^ q
      ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (C ^ q) *
            ENNReal.ofReal (Real.exp ((q * c) *
              |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (C ^ q) *
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ENNReal.ofReal (Real.exp ((q * c) *
              |W1p.value (u k : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ B := mul_le_mul_right
          (setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one hn hΩ hqc0 hqc_lt
            (u k) (hgrad k)) _

end ExponentialVitali

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness in dimension `n = 2`**: on the unit disk `B_1(0) ⊆ ℝ²`, the truncated-log
Moser function `moserLogW1p0` has nonzero `L²` gradient norm and satisfies the sharp subcritical
Moser–Trudinger inequality at `β = 2π < 4π = moserCritExp 2` with strictly positive exponential
integral bounded above by `2π`. -/
theorem exists_moserTrudinger_witness_dim_two :
    let _ : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ u : W1p0 volume Ω ((2 : ℕ) : ℝ≥0∞),
      ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖ ≠ 0 ∧
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Real.exp ((2 * Real.pi) *
          (|W1p.value (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x| /
            ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Real.exp ((2 * Real.pi) *
          (|W1p.value (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x| /
            ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ≤
        2 * Real.pi := by
  intro _ Ω
  let u : W1p0 volume Ω ((2 : ℕ) : ℝ≥0∞) :=
    PDE.moserLogW1p0 (n := 2) (R := 1) (by decide) (Real.exp_pos (-1)) (by simp)
  have hu_energy :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x‖ ^ (2 : ℝ) = 2 * Real.pi :=
    PDE.integral_norm_gradient_sq_moserLogW1p0_two_exp
  have hu_ne : ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖ ≠ 0 := by
    intro h0
    have hnorm := Lp.integral_norm_rpow_eq_norm_rpow
      (by norm_num : ((2 : ℕ) : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top 2)
      (W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)))
    rw [ENNReal.toReal_natCast, h0] at hnorm
    have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x‖ ^ (2 : ℝ) = 0 := by
      simpa only [Ω, Opens.coe_mk, Nat.cast_ofNat, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        using hnorm
    linarith [Real.pi_pos]
  have hβ0 : 0 ≤ 2 * Real.pi := by positivity
  have hβ : 2 * Real.pi < moserCritExp 2 := by rw [moserCritExp_two]; linarith [Real.pi_pos]
  have hvol_ball : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    have h2 := unitSphereArea_two
    rw [unitSphereArea_def, Nat.cast_ofNat] at h2
    rw [Measure.real_def]
    linarith
  have hupper := setIntegral_exp_moserTrudinger_le (n := 2) le_rfl (Ω := Ω) isBounded_ball
    hβ0 hβ u hu_ne
  have hrhs : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
      (1 - 2 * Real.pi / moserCritExp 2) = 2 * Real.pi := by
    change volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) /
      (1 - 2 * Real.pi / moserCritExp 2) = 2 * Real.pi
    rw [hvol_ball, moserCritExp_two]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  have hint := integrableOn_exp_moserTrudinger (n := 2) le_rfl (Ω := Ω) isBounded_ball
    hβ0 hβ u hu_ne
  have hpos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Real.exp ((2 * Real.pi) *
        (|W1p.value (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x| /
          ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) := by
    have hconst : (0 : ℝ) < ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      rw [hvol_ball]
      exact Real.pi_pos
    refine hconst.trans_le (setIntegral_mono (integrableOn_const measure_ball_lt_top.ne) hint ?_)
    intro x
    exact Real.one_le_exp (mul_nonneg hβ0 (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
      (norm_nonneg _)) _))
  exact ⟨u, hu_ne, hpos, hupper.trans_eq hrhs⟩

end Witness

end TauCeti

end
