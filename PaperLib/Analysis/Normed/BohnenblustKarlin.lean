/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.NumericalRange

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Bohnenblust–Karlin Numerical-Radius Equivalence and Faithful Spatial Numerical Radii

This module proves the Bohnenblust–Karlin numerical-radius inequalities on complex Banach spaces
and unital complex Banach algebras, establishes the unconditional seminorm laws for
`NormedSpace.spatialNumericalRadius`, and introduces the faithfulness class
`NormedSpace.IsNumericalRadiusNorm` characterizing spaces on which vanishing spatial numerical
radius forces an operator to be zero.

## Main declarations

* `NormedSpace.norm_exp_le_of_spatialNumericalRadius`,
  `NormedSpace.norm_le_exp_one_mul_spatialNumericalRadius`: exponential growth bound
  `‖exp (z • T)‖ ≤ Real.exp (‖z‖ * spatialNumericalRadius ℂ T)` and Bohnenblust–Karlin inequality
  `‖T‖ ≤ Real.exp 1 * spatialNumericalRadius ℂ T` on a complex Banach space.
* `NormedSpace.norm_exp_le_of_algNumericalRadius`,
  `NormedSpace.norm_le_exp_one_mul_algNumericalRadius`: algebraic counterparts in a unital complex
  Banach algebra with `‖(1 : A)‖ = 1`.
* `NormedSpace.spatialNumericalRadius_zero`, `NormedSpace.spatialNumericalRadius_smul`,
  `NormedSpace.spatialNumericalRadius_neg`, `NormedSpace.spatialNumericalRadius_add_le`,
  `NormedSpace.spatialNumericalRadius_id`: seminorm and normalization laws for the spatial
  numerical radius.
* `NormedSpace.IsNumericalRadiusNorm`: mixin `Prop` class asserting that every continuous linear
  endomorphism with zero spatial numerical radius vanishes, together with
  `LinearIsometryEquiv.spatialNumericalRadius_conj` and
  `LinearIsometryEquiv.isNumericalRadiusNorm_iff`.
* `NormedSpace.instIsNumericalRadiusNormComplex`,
  `NormedSpace.instIsNumericalRadiusNormSubsingleton`,
  `NormedSpace.isNumericalRadiusNorm_of_finrank_le_one`,
  `NormedSpace.instIsNumericalRadiusNormReal`,
  `NormedSpace.spatialNumericalRadius_pi_eq_opNorm`,
  `NormedSpace.instIsNumericalRadiusNormPi`,
  `NormedSpace.instIsNumericalRadiusNormProd`,
  `NormedSpace.not_isNumericalRadiusNorm_euclidean_fin_two_real`: positive instances on complex
  Banach spaces, subsingleton spaces, spaces of dimension at most one, finite `ℓ^∞` products, and
  `𝕜 × 𝕜`, contrasted with failure on the real Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

## References

* Arpita Mal, *Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux
  derivative*, arXiv:2507.04700 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology

namespace NormedSpace

/-! ### Bohnenblust–Karlin Numerical-Radius Inequalities -/

section BohnenblustKarlin

private lemma norm_exp_le_one_of_eventually_norm_one_add_smul_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {c : B}
    (hev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(1 : B) + h • c‖ ≤ 1 + ε * h) :
    ‖NormedSpace.exp c‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hbound : ∀ ε : ℝ, 0 < ε → ‖NormedSpace.exp c‖ ≤ Real.exp (2 * ε) := fun ε hε ↦ by
    have hlo : (fun h : ℝ ↦ NormedSpace.exp (h • c) - (1 + h • c)) =o[𝓝 0] fun h : ℝ ↦ h := by
      have hd : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp (h • c)) c 0 := by
        simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const c (0 : ℝ)
      simpa [sub_sub] using hasDerivAt_iff_isLittleO_nhds_zero.mp hd
    have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖NormedSpace.exp (h • c) - (1 + h • c)‖ ≤ ε * ‖h‖ :=
      (hlo.bound hε).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖NormedSpace.exp (h • c)‖ ≤ Real.exp (2 * ε * h) := by
      filter_upwards [hev hε, h2, self_mem_nhdsWithin] with h hh1 hh2 (hh0 : 0 < h)
      rw [Real.norm_eq_abs, abs_of_pos hh0] at hh2
      have htri :
          ‖NormedSpace.exp (h • c)‖ ≤
            ‖(1 : B) + h • c‖ + ‖NormedSpace.exp (h • c) - (1 + h • c)‖ := by
        simpa using norm_add_le ((1 : B) + h • c) (NormedSpace.exp (h • c) - (1 + h • c))
      exact (htri.trans (by linarith : _ ≤ 2 * ε * h + 1)).trans (Real.add_one_le_exp _)
    have hseq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity))
    obtain ⟨N, hN⟩ := (hseq.eventually h3).exists
    set m : ℕ := N + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hexp_pow : NormedSpace.exp c = NormedSpace.exp ((1 / (m : ℝ)) • c) ^ m := by
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hm_pos.ne',
        one_smul]
    have hN' : ‖NormedSpace.exp ((1 / (m : ℝ)) • c)‖ ≤ Real.exp (2 * ε * (1 / (m : ℝ))) := by
      simpa [m] using hN
    rw [hexp_pow]
    exact (norm_pow_le' _ (Nat.succ_pos N)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hN' m).trans_eq
        ((Real.exp_natCast_mul m _).symm.trans (by congr 1; field_simp)))
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (2 * (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (Real.exp (2 * 0))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rw [mul_zero, Real.exp_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbound (1 / ((n : ℝ) + 1)) (by positivity))

private lemma norm_exp_le_one_of_dualitySet_re_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {c : E →L[ℂ] E}
    (hc : ∀ x : E, ‖x‖ = 1 → ∀ f ∈ TauCeti.dualitySet ℂ x, (f (c x)).re ≤ 0) :
    ‖NormedSpace.exp c‖ ≤ 1 := by
  have hlower : ∀ {h : ℝ}, 0 < h → ∀ u : E, ‖u‖ ≤ ‖((1 : E →L[ℂ] E) - h • c) u‖ := by
    intro h hh u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set x : E := (‖u‖ : ℂ)⁻¹ • u
    have hx_norm : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℂ x
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hx_norm, RCLike.ofReal_one, one_pow] at hfx
    rw [hx_norm] at hfn
    have hre_nonpos : (f (c x)).re ≤ 0 := hc x hx_norm f hf
    have h1 : 1 ≤ ‖((1 : E →L[ℂ] E) - h • c) x‖ := by
      have hval : (f (((1 : E →L[ℂ] E) - h • c) x)).re = 1 - h * (f (c x)).re := by
        simp only [sub_apply, one_apply_eq_self, smul_apply,
          ← Complex.coe_smul, map_sub, map_smul, smul_eq_mul, hfx, Complex.sub_re,
          Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
      have hge : 1 ≤ (f (((1 : E →L[ℂ] E) - h • c) x)).re := by
        rw [hval]; nlinarith
      exact hge.trans <| (Complex.re_le_norm _).trans <|
        (f.le_opNorm _).trans (by rw [hfn, one_mul])
    have hu_eq : u = (‖u‖ : ℂ) • x := by
      have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      simp [x, smul_smul, mul_inv_cancel₀ hne]
    calc ‖u‖ = ‖u‖ * 1 := (mul_one _).symm
      _ ≤ ‖u‖ * ‖((1 : E →L[ℂ] E) - h • c) x‖ :=
          mul_le_mul_of_nonneg_left h1 hu_pos.le
      _ = ‖((1 : E →L[ℂ] E) - h • c) u‖ := by
          conv_rhs =>
            rw [hu_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  refine norm_exp_le_one_of_eventually_norm_one_add_smul_le fun {ε} hε ↦ ?_
  have ht1 : ∀ᶠ h : ℝ in 𝓝[>] 0, h * ‖c‖ < 1 := by
    have hc1 : Tendsto (fun h : ℝ ↦ h * ‖c‖) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (zero_mul _)
    exact (hc1.eventually (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have ht2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h * ‖c‖ ^ 2 ≤ ε := by
    have hc2 : Tendsto (fun h : ℝ ↦ h * ‖c‖ ^ 2) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (zero_mul _)
    exact (hc2.eventually (ge_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht1, ht2] with h (hh : 0 < h) hh1 hh2
  have hnorm_lt : ‖h • c‖ < 1 := by
    rwa [norm_smul, Real.norm_of_nonneg hh.le]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm_lt
  set R : E →L[ℂ] E := ↑u⁻¹
  have hmul_R : ((1 : E →L[ℂ] E) - h • c) * R = 1 := by
    rw [← hu, Units.mul_inv]
  have hR_norm : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul]
    have hv : ((1 : E →L[ℂ] E) - h • c) (R v) = v := by
      change (((1 : E →L[ℂ] E) - h • c) * R) v = v
      rw [hmul_R, one_apply_eq_self]
    simpa [hv] using hlower hh (R v)
  have hprod : ((1 : E →L[ℂ] E) + h • c) * ((1 : E →L[ℂ] E) - h • c) = 1 - (h • c) ^ 2 := by
    simpa [one_pow] using (Commute.one_left (h • c)).sq_sub_sq.symm
  have hident : (1 : E →L[ℂ] E) + h • c = R - (h • c) ^ 2 * R := by
    calc (1 : E →L[ℂ] E) + h • c
        = ((1 : E →L[ℂ] E) + h • c) * (((1 : E →L[ℂ] E) - h • c) * R) := by rw [hmul_R, mul_one]
      _ = (((1 : E →L[ℂ] E) + h • c) * ((1 : E →L[ℂ] E) - h • c)) * R := (mul_assoc _ _ _).symm
      _ = (1 - (h • c) ^ 2) * R := by rw [hprod]
      _ = R - (h • c) ^ 2 * R := by rw [sub_mul, one_mul]
  calc ‖(1 : E →L[ℂ] E) + h • c‖
      = ‖R - (h • c) ^ 2 * R‖ := by rw [hident]
    _ ≤ ‖R‖ + ‖(h • c) ^ 2 * R‖ := norm_sub_le _ _
    _ ≤ 1 + ‖(h • c) ^ 2‖ * ‖R‖ :=
        add_le_add hR_norm (norm_mul_le _ _)
    _ ≤ 1 + (h * ‖c‖) ^ 2 * 1 := by
        refine add_le_add le_rfl ?_
        refine mul_le_mul ?_ hR_norm (norm_nonneg _) (sq_nonneg _)
        calc ‖(h • c) ^ 2‖ = ‖(h • c) * (h • c)‖ := by rw [sq]
          _ ≤ ‖h • c‖ * ‖h • c‖ := norm_mul_le _ _
          _ = (h * ‖c‖) ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hh.le, sq]
    _ = 1 + (h * ‖c‖ ^ 2) * h := by ring
    _ ≤ 1 + ε * h := by gcongr

private lemma norm_le_exp_one_mul_of_norm_exp_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (b : B) {w : ℝ} (hw : 0 ≤ w)
    (hexp : ∀ z : ℂ, ‖NormedSpace.exp (z • b)‖ ≤ Real.exp (‖z‖ * w)) :
    ‖b‖ ≤ Real.exp 1 * w := by
  let F : ℂ → B := fun z ↦ NormedSpace.exp (z • b)
  have hF_diff : Differentiable ℂ F := differentiable_exp_smul_const ℂ b
  have hF_deriv : deriv F 0 = b := by
    have hd : HasDerivAt F b 0 := by
      simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const b (0 : ℂ)
    exact hd.deriv
  have hca : ∀ {R : ℝ}, 0 < R → ‖b‖ ≤ Real.exp (R * w) / R := fun {R} hR ↦ by
    rw [← hF_deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hF_diff.diffContOnCl fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hz
    simpa [F, hz] using hexp z
  rcases hw.eq_or_lt with rfl | hw_pos
  · rw [mul_zero]
    refine ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat ?_
    exact Eventually.of_forall fun n ↦ by
      simpa using hca (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  · have hR_pos : 0 < w⁻¹ := inv_pos.mpr hw_pos
    simpa [inv_mul_cancel₀ hw_pos.ne', div_inv_eq_mul] using hca hR_pos

/-- On a complex Banach space `E`, every `T : E →L[ℂ] E` and `z : ℂ` satisfy
`‖exp (z • T)‖ ≤ Real.exp (‖z‖ * spatialNumericalRadius ℂ T)`. -/
theorem norm_exp_le_of_spatialNumericalRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (z : ℂ) :
    ‖NormedSpace.exp (z • T)‖ ≤ Real.exp (‖z‖ * spatialNumericalRadius ℂ T) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  set w : ℝ := spatialNumericalRadius ℂ T
  set r : ℝ := ‖z‖ * w
  set c : E →L[ℂ] E := z • T - r • (1 : E →L[ℂ] E)
  have hc_re : ∀ x : E, ‖x‖ = 1 → ∀ f ∈ TauCeti.dualitySet ℂ x, (f (c x)).re ≤ 0 := by
    intro x hx f hf
    have hfx : f x = 1 := by
      have h1 := (TauCeti.mem_dualitySet_iff.mp hf).1
      rwa [hx, RCLike.ofReal_one, one_pow] at h1
    have hmem : f (T x) ∈ spatialNumericalRange ℂ T :=
      mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩
    have hle : ‖f (T x)‖ ≤ w := norm_le_spatialNumericalRadius hmem
    have hval : (f (c x)).re = (z * f (T x)).re - r := by
      simp only [c, sub_apply, smul_apply, one_apply_eq_self,
        ← Complex.coe_smul, map_sub, map_smul, smul_eq_mul, hfx, mul_one, Complex.sub_re,
        Complex.ofReal_re]
    rw [hval, sub_nonpos]
    exact (Complex.re_le_norm _).trans <| by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg z)
  have hexp_c : ‖NormedSpace.exp c‖ ≤ 1 := norm_exp_le_one_of_dualitySet_re_nonpos hc_re
  have hsplit : z • T = c + r • (1 : E →L[ℂ] E) := by simp [c]
  have hcomm : Commute c (r • (1 : E →L[ℂ] E)) := (Commute.one_right c).smul_right r
  have hexp_eq : NormedSpace.exp (z • T) = Real.exp r • NormedSpace.exp c := by
    rw [hsplit, exp_add_of_commute hcomm, exp_real_smul_one, mul_smul_comm, mul_one]
  rw [hexp_eq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg r)]
  exact mul_le_of_le_one_right (Real.exp_nonneg r) hexp_c

/-- **Bohnenblust–Karlin numerical-radius inequality** on a complex Banach space: for every
continuous linear endomorphism `T : E →L[ℂ] E`, `‖T‖ ≤ Real.exp 1 * spatialNumericalRadius ℂ T`. -/
theorem norm_le_exp_one_mul_spatialNumericalRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    ‖T‖ ≤ Real.exp 1 * spatialNumericalRadius ℂ T :=
  norm_le_exp_one_mul_of_norm_exp_le T (spatialNumericalRadius_nonneg T)
    (norm_exp_le_of_spatialNumericalRadius T)

/-- In a unital complex Banach algebra `A` with `‖(1 : A)‖ = 1`, every `a : A` and `z : ℂ`
satisfy `‖exp (z • a)‖ ≤ Real.exp (‖z‖ * algNumericalRadius ℂ a)`. -/
theorem norm_exp_le_of_algNumericalRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] (a : A) (z : ℂ) :
    ‖NormedSpace.exp (z • a)‖ ≤ Real.exp (‖z‖ * algNumericalRadius ℂ a) := by
  let L : A →L[ℂ] (A →L[ℂ] A) := ContinuousLinearMap.mul ℂ A
  have hL_pow : ∀ (b : A) (n : ℕ), L (b ^ n) = L b ^ n := by
    intro b n
    induction n with
    | zero => ext x; simp [L]
    | succ n hn =>
      rw [pow_succ', pow_succ', ← hn]
      ext x
      simp [L, mul_apply_eq_comp, mul_assoc]
  have hL_exp : L (NormedSpace.exp (z • a)) = NormedSpace.exp (z • L a) := by
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) (z • a)).mapL L
    have h2 := exp_series_hasSum_exp' (𝕂 := ℂ) (z • L a)
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    simp [map_smul, hL_pow]
  have hw_le : spatialNumericalRadius ℂ (L a) ≤ algNumericalRadius ℂ a := by
    rw [spatialNumericalRadius_def]
    refine Real.sSup_le ?_ (algNumericalRadius_nonneg a)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hw
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hx, RCLike.ofReal_one, one_pow] at hfx
    rw [hx] at hfn
    let g : StrongDual ℂ A := f.comp ((ContinuousLinearMap.mul ℂ A).flip x)
    have hg_state : StrongDual.toWeakDual g ∈ algStateSpace ℂ A := by
      rw [mem_algStateSpace_iff, StrongDual.toStrongDual_toWeakDual]
      refine ⟨g.opNorm_le_bound zero_le_one fun b ↦ ?_, by change f (1 * x) = 1; rw [one_mul, hfx]⟩
      calc ‖f (b * x)‖ ≤ ‖f‖ * ‖b * x‖ := f.le_opNorm (b * x)
        _ ≤ 1 * (‖b‖ * ‖x‖) := by
            rw [hfn]
            exact mul_le_mul_of_nonneg_left (norm_mul_le b x) zero_le_one
        _ = 1 * ‖b‖ := by rw [hx, mul_one]
    exact norm_le_algNumericalRadius (mem_algNumericalRange_iff.mpr ⟨_, hg_state, rfl⟩)
  calc ‖NormedSpace.exp (z • a)‖
      = ‖L (NormedSpace.exp (z • a)) 1‖ := by simp [L]
    _ ≤ ‖L (NormedSpace.exp (z • a))‖ * ‖(1 : A)‖ := (L _).le_opNorm 1
    _ = ‖NormedSpace.exp (z • L a)‖ := by rw [norm_one, mul_one, hL_exp]
    _ ≤ Real.exp (‖z‖ * spatialNumericalRadius ℂ (L a)) :=
        norm_exp_le_of_spatialNumericalRadius (L a) z
    _ ≤ Real.exp (‖z‖ * algNumericalRadius ℂ a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le (norm_nonneg z))

/-- **Bohnenblust–Karlin numerical-radius inequality** in a unital complex Banach algebra `A`
with `‖(1 : A)‖ = 1`: every `a : A` satisfies `‖a‖ ≤ Real.exp 1 * algNumericalRadius ℂ a`. -/
theorem norm_le_exp_one_mul_algNumericalRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] (a : A) :
    ‖a‖ ≤ Real.exp 1 * algNumericalRadius ℂ a :=
  norm_le_exp_one_mul_of_norm_exp_le a (algNumericalRadius_nonneg a)
    (norm_exp_le_of_algNumericalRadius a)

end BohnenblustKarlin

/-! ### Seminorm Laws and Faithful Spatial Numerical Radius Class -/

section SeminormLaws

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma spatialNumericalRadius_le_iff {T : E →L[𝕜] E} {r : ℝ} (hr : 0 ≤ r) :
    spatialNumericalRadius 𝕜 T ≤ r ↔
      ∀ x : E, ‖x‖ = 1 → ∀ f ∈ TauCeti.dualitySet 𝕜 x, ‖f (T x)‖ ≤ r := by
  refine ⟨fun h x hx f hf ↦ (norm_le_spatialNumericalRadius
      (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)).trans h, fun h ↦ ?_⟩
  rw [spatialNumericalRadius_def]
  refine Real.sSup_le ?_ hr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  exact h x hx f hf

/-- The spatial numerical radius of the zero operator is `0`. -/
@[simp]
theorem spatialNumericalRadius_zero : spatialNumericalRadius 𝕜 (0 : E →L[𝕜] E) = 0 :=
  le_antisymm (by simpa using spatialNumericalRadius_le_norm (𝕜 := 𝕜) (0 : E →L[𝕜] E))
    (spatialNumericalRadius_nonneg 0)

/-- Homogeneous scaling `spatialNumericalRadius 𝕜 (c • T) = ‖c‖ * spatialNumericalRadius 𝕜 T` of
the spatial numerical radius. -/
@[simp]
theorem spatialNumericalRadius_smul (c : 𝕜) (T : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜 (c • T) = ‖c‖ * spatialNumericalRadius 𝕜 T := by
  have hle : ∀ (a : 𝕜) (S : E →L[𝕜] E),
      spatialNumericalRadius 𝕜 (a • S) ≤ ‖a‖ * spatialNumericalRadius 𝕜 S := fun a S ↦ by
    rw [spatialNumericalRadius_le_iff
      (mul_nonneg (norm_nonneg a) (spatialNumericalRadius_nonneg S))]
    intro x hx f hf
    rw [smul_apply, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_le_spatialNumericalRadius (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩))
      (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hinv := hle c⁻¹ (c • T)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation invariance `spatialNumericalRadius 𝕜 (-T) = spatialNumericalRadius 𝕜 T` of the
spatial numerical radius. -/
@[simp]
theorem spatialNumericalRadius_neg (T : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜 (-T) = spatialNumericalRadius 𝕜 T := by
  simpa using spatialNumericalRadius_smul (-1 : 𝕜) T

/-- Triangle inequality `spatialNumericalRadius 𝕜 (T + S) ≤ spatialNumericalRadius 𝕜 T +
spatialNumericalRadius 𝕜 S` for the spatial numerical radius. -/
theorem spatialNumericalRadius_add_le (T S : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜 (T + S) ≤
      spatialNumericalRadius 𝕜 T + spatialNumericalRadius 𝕜 S := by
  rw [spatialNumericalRadius_le_iff
    (add_nonneg (spatialNumericalRadius_nonneg T) (spatialNumericalRadius_nonneg S))]
  intro x hx f hf
  rw [add_apply, map_add]
  exact (norm_add_le _ _).trans <| add_le_add
    (norm_le_spatialNumericalRadius (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩))
    (norm_le_spatialNumericalRadius (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩))

end SeminormLaws

section SpatialId

/-- On a nontrivial normed `𝕜`-space `E`, the identity operator `ContinuousLinearMap.id 𝕜 E` has
spatial numerical radius `1`. -/
@[simp]
theorem spatialNumericalRadius_id {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] :
    spatialNumericalRadius 𝕜 (ContinuousLinearMap.id 𝕜 E) = 1 := by
  refine le_antisymm
    ((spatialNumericalRadius_le_norm (ContinuousLinearMap.id 𝕜 E)).trans
      ContinuousLinearMap.norm_id_le) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := (‖v‖ : 𝕜)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  have hfx : f x = 1 := by
    have h1 := (TauCeti.mem_dualitySet_iff.mp hf).1
    rwa [hx, RCLike.ofReal_one, one_pow] at h1
  have hmem : (1 : 𝕜) ∈ spatialNumericalRange 𝕜 (ContinuousLinearMap.id 𝕜 E) :=
    mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, hfx⟩
  simpa using norm_le_spatialNumericalRadius hmem

end SpatialId

/-- A `𝕜`-seminormed space `E` has a *faithful spatial numerical radius* if every continuous
`𝕜`-linear endomorphism `T : E →L[𝕜] E` with vanishing spatial numerical radius is zero, so that
`NormedSpace.spatialNumericalRadius 𝕜` is a genuine norm on `E →L[𝕜] E`. -/
@[mk_iff]
class IsNumericalRadiusNorm (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop where
  /-- Any operator with zero spatial numerical radius vanishes. -/
  eq_zero_of_spatialNumericalRadius_eq_zero :
    ∀ T : E →L[𝕜] E, spatialNumericalRadius 𝕜 T = 0 → T = 0

section IsNumericalRadiusNormAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Under `IsNumericalRadiusNorm 𝕜 E`, `spatialNumericalRadius 𝕜 T = 0` holds if and only if
`T = 0`. -/
@[simp]
theorem spatialNumericalRadius_eq_zero_iff [IsNumericalRadiusNorm 𝕜 E] {T : E →L[𝕜] E} :
    spatialNumericalRadius 𝕜 T = 0 ↔ T = 0 :=
  ⟨IsNumericalRadiusNorm.eq_zero_of_spatialNumericalRadius_eq_zero T, fun h ↦ by simp [h]⟩

/-- Under `IsNumericalRadiusNorm 𝕜 E`, `0 < spatialNumericalRadius 𝕜 T` holds if and only if
`T ≠ 0`. -/
theorem spatialNumericalRadius_pos_iff [IsNumericalRadiusNorm 𝕜 E] {T : E →L[𝕜] E} :
    0 < spatialNumericalRadius 𝕜 T ↔ T ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ lt_of_le_of_ne (spatialNumericalRadius_nonneg T)
      (Ne.symm (mt spatialNumericalRadius_eq_zero_iff.mp h))⟩

end IsNumericalRadiusNormAPI

end NormedSpace

section LinearIsometryEquiv

open NormedSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma spatialNumericalRange_conj_subset (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    spatialNumericalRange 𝕜
        (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap) ⊆
      spatialNumericalRange 𝕜 T := by
  rintro z hz
  obtain ⟨y, hy, g, hg, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  obtain ⟨hgy, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
  let x : E := e.symm y
  have hx : ‖x‖ = 1 := (e.symm.norm_map y).trans hy
  let f : StrongDual 𝕜 E := g.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : f ∈ TauCeti.dualitySet 𝕜 x := by
    rw [TauCeti.mem_dualitySet_iff_norm_le, hx, RCLike.ofReal_one, one_pow]
    refine ⟨?_, f.opNorm_le_bound zero_le_one fun v ↦ ?_⟩
    · change g (e (e.symm y)) = 1
      rw [e.apply_symm_apply, hgy, hy, RCLike.ofReal_one, one_pow]
    · calc ‖g (e v)‖ ≤ ‖g‖ * ‖e v‖ := g.le_opNorm (e v)
        _ = 1 * ‖v‖ := by rw [hgn, hy, e.norm_map]
  refine mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, ?_⟩
  rfl

/-- Conjugating `T : E →L[𝕜] E` by a linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` preserves the
spatial numerical radius. -/
theorem LinearIsometryEquiv.spatialNumericalRadius_conj (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜
        (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      spatialNumericalRadius 𝕜 T := by
  set T' : F →L[𝕜] F :=
    e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hback :
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T' ∘L
          e.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap = T := by
    ext v
    simp [T']
  have hrange : spatialNumericalRange 𝕜 T' = spatialNumericalRange 𝕜 T :=
    subset_antisymm (spatialNumericalRange_conj_subset e T)
      (hback ▸ spatialNumericalRange_conj_subset e.symm T')
  rw [spatialNumericalRadius_def, spatialNumericalRadius_def, hrange]

private lemma isNumericalRadiusNorm_of_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F)
    [IsNumericalRadiusNorm 𝕜 E] : IsNumericalRadiusNorm 𝕜 F := by
  refine ⟨fun S hS ↦ ?_⟩
  set T : E →L[𝕜] E :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
      e.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hT0 : T = 0 :=
    spatialNumericalRadius_eq_zero_iff.mp ((e.symm.spatialNumericalRadius_conj S).trans hS)
  ext y
  have hy : e (T (e.symm y)) = 0 := by rw [hT0]; simp
  simpa [T] using hy

/-- Linear isometric equivalences preserve `NormedSpace.IsNumericalRadiusNorm`. -/
theorem LinearIsometryEquiv.isNumericalRadiusNorm_iff (e : E ≃ₗᵢ[𝕜] F) :
    IsNumericalRadiusNorm 𝕜 E ↔ IsNumericalRadiusNorm 𝕜 F :=
  ⟨fun _ ↦ isNumericalRadiusNorm_of_linearIsometryEquiv e,
    fun _ ↦ isNumericalRadiusNorm_of_linearIsometryEquiv e.symm⟩

end LinearIsometryEquiv

namespace NormedSpace

/-! ### Canonical Instances and Sharpness on the Real Euclidean Plane -/

/-- Every complex Banach space has a faithful spatial numerical radius, as an immediate
consequence of the Bohnenblust–Karlin inequality `‖T‖ ≤ e * spatialNumericalRadius ℂ T`. -/
instance instIsNumericalRadiusNormComplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] : IsNumericalRadiusNorm ℂ E where
  eq_zero_of_spatialNumericalRadius_eq_zero T hT :=
    norm_le_zero_iff.mp <|
      (norm_le_exp_one_mul_spatialNumericalRadius T).trans_eq (by rw [hT, mul_zero])

/-- Every subsingleton seminormed space trivially has a faithful spatial numerical radius. -/
instance instIsNumericalRadiusNormSubsingleton {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E] :
    IsNumericalRadiusNorm 𝕜 E where
  eq_zero_of_spatialNumericalRadius_eq_zero T _ := Subsingleton.elim T 0

/-- Every finite-dimensional normed `𝕜`-space `E` of dimension `Module.finrank 𝕜 E ≤ 1` has a
faithful spatial numerical radius. -/
theorem isNumericalRadiusNorm_of_finrank_le_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (h : Module.finrank 𝕜 E ≤ 1) : IsNumericalRadiusNorm 𝕜 E := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · infer_instance
  refine ⟨fun T hT ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hspan_fin : Module.finrank 𝕜 (Submodule.span 𝕜 ({u} : Set E)) = 1 :=
    finrank_span_singleton hu
  have hfin_eq : Module.finrank 𝕜 E = 1 :=
    le_antisymm h (hspan_fin ▸ Submodule.finrank_le (Submodule.span 𝕜 ({u} : Set E)))
  have htop : Submodule.span 𝕜 ({u} : Set E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_fin.trans hfin_eq.symm)
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, c • u = T u :=
    Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top)
  have hT_eq : T = c • ContinuousLinearMap.id 𝕜 E := by
    ext x
    obtain ⟨a, rfl⟩ : ∃ a : 𝕜, a • u = x :=
      Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top)
    rw [map_smul, ← hc, smul_comm, smul_apply, ContinuousLinearMap.id_apply]
  rw [hT_eq, spatialNumericalRadius_smul, spatialNumericalRadius_id, mul_one, norm_eq_zero] at hT
  simp [hT_eq, hT]

/-- The ground field `ℝ` viewed as a 1-dimensional real normed space has a faithful spatial
numerical radius. -/
instance instIsNumericalRadiusNormReal : IsNumericalRadiusNorm ℝ ℝ :=
  isNumericalRadiusNorm_of_finrank_le_one (by simp)

/-- On the finite `ℓ^∞` product space `ι → 𝕜`, the spatial numerical radius of every continuous
`𝕜`-linear operator coincides with its operator norm: `spatialNumericalRadius 𝕜 T = ‖T‖`. -/
theorem spatialNumericalRadius_pi_eq_opNorm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (T : (ι → 𝕜) →L[𝕜] (ι → 𝕜)) : spatialNumericalRadius 𝕜 T = ‖T‖ := by
  classical
  refine le_antisymm (spatialNumericalRadius_le_norm T) ?_
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [Subsingleton.elim T 0, spatialNumericalRadius_zero, norm_zero]
  refine T.opNorm_le_bound (spatialNumericalRadius_nonneg T) fun y ↦ ?_
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (spatialNumericalRadius_nonneg T) (norm_nonneg y))).mpr fun i ↦ ?_
  let a : ι → 𝕜 := fun j ↦ T (Pi.single j 1) i
  let x : ι → 𝕜 := fun j ↦ if a j = 0 then 1 else star (a j / (‖a j‖ : 𝕜))
  have hx_coord : ∀ j : ι, ‖x j‖ = 1 := fun j ↦ by
    dsimp only [x]
    split_ifs with hj
    · exact norm_one
    · have hpos : 0 < ‖a j‖ := norm_pos_iff.mpr hj
      rw [norm_star, norm_div, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']
  have hx_norm : ‖x‖ = 1 := by
    obtain ⟨i₀⟩ := hne
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ (hx_coord j).le) ?_
    simpa [hx_coord i₀] using norm_le_pi_norm x i₀
  let f : StrongDual 𝕜 (ι → 𝕜) := star (x i) • ContinuousLinearMap.proj (R := 𝕜) i
  have hf_mem : f ∈ TauCeti.dualitySet 𝕜 x := by
    rw [TauCeti.mem_dualitySet_iff_norm_le, hx_norm, RCLike.ofReal_one, one_pow]
    refine ⟨?_, f.opNorm_le_bound zero_le_one fun z ↦ ?_⟩
    · change star (x i) * x i = 1
      rw [RCLike.star_def, RCLike.conj_mul, hx_coord i, RCLike.ofReal_one, one_pow]
    · change ‖star (x i) * z i‖ ≤ 1 * ‖z‖
      rw [norm_mul, norm_star, hx_coord i, one_mul, one_mul]
      exact norm_le_pi_norm z i
  have hsum_apply : ∀ z : ι → 𝕜, T z i = ∑ j : ι, z j * a j := fun z ↦ by
    have hz : z = ∑ j : ι, z j • Pi.single j (1 : 𝕜) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    simp [a, Finset.sum_apply]
  have hxa : ∀ j : ι, x j * a j = (‖a j‖ : 𝕜) := fun j ↦ by
    dsimp only [x]
    split_ifs with hj
    · simp [hj]
    · have hne_a : (‖a j‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal, div_mul_eq_mul_div,
        RCLike.conj_mul, sq, mul_div_cancel_right₀ _ hne_a]
  have hfTx_norm : ‖f (T x)‖ = ∑ j : ι, ‖a j‖ := by
    change ‖star (x i) * T x i‖ = ∑ j : ι, ‖a j‖
    rw [norm_mul, norm_star, hx_coord i, one_mul, hsum_apply x]
    have hcast : (∑ j : ι, x j * a j) = ((∑ j : ι, ‖a j‖ : ℝ) : 𝕜) := by
      simp [hxa]
    rw [hcast, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg (a j))]
  have hsum_le_w : (∑ j : ι, ‖a j‖) ≤ spatialNumericalRadius 𝕜 T := by
    rw [← hfTx_norm]
    exact norm_le_spatialNumericalRadius
      (mem_spatialNumericalRange_iff.mpr ⟨x, hx_norm, f, hf_mem, rfl⟩)
  calc ‖T y i‖ = ‖∑ j : ι, y j * a j‖ := by rw [hsum_apply y]
    _ ≤ ∑ j : ι, ‖y j * a j‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖a j‖ * ‖y j‖ := by simp_rw [norm_mul, mul_comm]
    _ ≤ ∑ j : ι, ‖a j‖ * ‖y‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg (a j))
    _ = (∑ j : ι, ‖a j‖) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ spatialNumericalRadius 𝕜 T * ‖y‖ :=
        mul_le_mul_of_nonneg_right hsum_le_w (norm_nonneg y)

/-- Every finite `ℓ^∞` product space `ι → 𝕜` has a faithful spatial numerical radius. -/
instance instIsNumericalRadiusNormPi {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] :
    IsNumericalRadiusNorm 𝕜 (ι → 𝕜) where
  eq_zero_of_spatialNumericalRadius_eq_zero T hT :=
    norm_eq_zero.mp ((spatialNumericalRadius_pi_eq_opNorm T).symm.trans hT)

private def finTwoArrowLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] :
    (Fin 2 → 𝕜) ≃ₗᵢ[𝕜] 𝕜 × 𝕜 :=
  { LinearEquiv.finTwoArrow 𝕜 𝕜 with
    norm_map' := fun f ↦ by
      change max ‖f 0‖ ‖f 1‖ = ‖f‖
      refine le_antisymm (max_le (norm_le_pi_norm f 0) (norm_le_pi_norm f 1)) ?_
      refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (f 0)) (le_max_left _ _))).mpr
        fun i ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _ }

/-- The `ℓ^∞` Cartesian square `𝕜 × 𝕜` has a faithful spatial numerical radius over any
`RCLike 𝕜`. -/
instance instIsNumericalRadiusNormProd {𝕜 : Type*} [RCLike 𝕜] :
    IsNumericalRadiusNorm 𝕜 (𝕜 × 𝕜) :=
  ((finTwoArrowLinearIsometryEquiv 𝕜).isNumericalRadiusNorm_iff).mp inferInstance

/-- The real Euclidean plane `EuclideanSpace ℝ (Fin 2)` does not have a faithful spatial numerical
radius, witnessed by the `90°` skew-symmetric planar rotation. -/
theorem not_isNumericalRadiusNorm_euclidean_fin_two_real :
    ¬ IsNumericalRadiusNorm ℝ (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  obtain ⟨R, hR_ne, hR_rad⟩ := ContinuousLinearMap.exists_ne_zero_numericalRadius_eq_zero_real
  have hrange : spatialNumericalRange ℝ R = R.numericalRange := by
    ext r
    rw [spatialNumericalRange_eq_inner_image, ContinuousLinearMap.mem_numericalRange_iff]
    simp only [Set.mem_ofPred_eq, exists_prop]
  have hsp : spatialNumericalRadius ℝ R = 0 := by
    rw [spatialNumericalRadius_def, hrange, ← ContinuousLinearMap.numericalRadius_def, hR_rad]
  exact hR_ne (spatialNumericalRadius_eq_zero_iff.mp hsp)

end NormedSpace
