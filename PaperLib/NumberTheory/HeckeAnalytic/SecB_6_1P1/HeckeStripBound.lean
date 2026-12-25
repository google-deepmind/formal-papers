/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.Hecke.HeckeBoundary
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic

import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.UnitaryHeckeContinuation
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.GammaStripBounds
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Global meromorphic continuation, symmetries, and vertical-strip bounds for Hecke L-functions

For every number field `K` (universe-polymorphic `K : Type*`) and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), this file specializes the canonical global finite Hecke
L-function `unitaryHeckeLFunctionC χ hχ : ℂ → ℂ` from `PaperLib.NumberTheory.Hecke.finiteHeckeL`,
exposes its holomorphy, symmetries (Dedekind zeta at `1`, imaginary norm-power shifts, functional
conjugation `χ⁻¹` at `conj s`, and coincidence with primitive ray class L-functions), and derives
polynomial vertical-strip bounds on `-1/2 ≤ Re s ≤ 3/2` via Phragmén–Lindelöf interpolation.

## Main declarations

* `HeckeAnalytic.unitaryHeckeLFunctionC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_eq_finiteHeckeL`
* `HeckeAnalytic.unitaryHeckeLFunctionC_def`
* `HeckeAnalytic.meromorphicNFOn_unitaryHeckeLFunctionC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_congr_char`
* `HeckeAnalytic.unitaryHeckeLFunctionC_eq_LSeries`
* `HeckeAnalytic.unitaryHeckeLFunctionC_mul_normPow`
* `HeckeAnalytic.differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow`
* `HeckeAnalytic.analyticAt_unitaryHeckeLFunctionC_of_ne_pole`
* `HeckeAnalytic.unitaryHeckeLFunctionC_one_eq_dedekindZetaC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_inv_conj`
* `HeckeAnalytic.unitaryHeckeLFunctionC_ofRayClassCharacter`
* `HeckeAnalytic.exists_strip_poly_bound_normalized`
* `HeckeAnalytic.exists_strip_poly_bound_unitary`
* `HeckeAnalytic.exists_strip_poly_bound_entire`
* `HeckeAnalytic.exists_halfPlane_poly_bound_entire`
-/

public noncomputable section

open Asymptotics Bornology Complex Filter IsDedekindDomain NumberField Set TauCeti
  TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace HeckeAnalytic

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Canonical global finite Hecke L-function, holomorphy, and symmetries -/

/-- **The canonical global finite Hecke L-function** of a unitary Hecke character `χ`
(`χ.shift = 0`), specialized from `PaperLib.NumberTheory.Hecke.finiteHeckeL`. -/
def unitaryHeckeLFunctionC (χ : HeckeCharacter K) (_hχ : χ.shift = 0) : ℂ → ℂ :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL χ

/-- Identification of `unitaryHeckeLFunctionC` with the canonical general carrier
`PaperLib.NumberTheory.Hecke.finiteHeckeL`. -/
theorem unitaryHeckeLFunctionC_eq_finiteHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionC χ hχ = PaperLib.NumberTheory.Hecke.finiteHeckeL χ := by
  rfl

/-- The defining equation of `unitaryHeckeLFunctionC`. -/
theorem unitaryHeckeLFunctionC_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionC χ hχ = TauCeti.meromorphicContinuation 1
      (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ

/-- Every unitary Hecke L-function is in meromorphic normal form on the complex plane. -/
theorem meromorphicNFOn_unitaryHeckeLFunctionC (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    MeromorphicNFOn (unitaryHeckeLFunctionC χ hχ) univ :=
  PaperLib.NumberTheory.Hecke.meromorphicNFOn_finiteHeckeL χ

/-- Congruence of `unitaryHeckeLFunctionC` in the unitary Hecke character argument. -/
theorem unitaryHeckeLFunctionC_congr_char {χ₁ χ₂ : HeckeCharacter K}
    (h : χ₁ = χ₂) (h₁ : χ₁.shift = 0) (h₂ : χ₂.shift = 0) :
    unitaryHeckeLFunctionC χ₁ h₁ = unitaryHeckeLFunctionC χ₂ h₂ := by
  subst h; rfl

/-- On `Re s > 1`, `unitaryHeckeLFunctionC χ hχ` agrees with the Dirichlet series of
`unitaryHeckeWeight χ hχ`. -/
theorem unitaryHeckeLFunctionC_eq_LSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunctionC χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_eq_LSeries_of_shift_eq_zero hχ hs

/-- **Shift symmetry under imaginary norm powers**: twisting `χ` by `|·|^{i t}` shifts the
argument of `unitaryHeckeLFunctionC` by `+ i t` on the entire complex plane. -/
theorem unitaryHeckeLFunctionC_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    unitaryHeckeLFunctionC (χ * normPow K (I * (t : ℂ))) (shift_mul_normPow_I_mul hχ t) s =
      unitaryHeckeLFunctionC χ hχ (s + I * (t : ℂ)) :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_mul_normPow χ (I * (t : ℂ)) s

/-- **Entireness for non-norm-power unitary Hecke characters**: if `χ` is not of the form
`normPow K (I * t)`, then `unitaryHeckeLFunctionC χ hχ` is differentiable on all of `ℂ`. -/
theorem differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    Differentiable ℂ (unitaryHeckeLFunctionC χ hχ) :=
  PaperLib.NumberTheory.Hecke.differentiable_finiteHeckeL_of_shift_eq_zero hχ hnt

/-- **Analyticity away from the possible pole**: `unitaryHeckeLFunctionC χ hχ` is analytic at `s`
whenever `s ≠ 1 - I * t` for any `t : ℝ` with `χ = normPow K (I * t)`. -/
theorem analyticAt_unitaryHeckeLFunctionC_of_ne_pole
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ}
    (hs : ∀ t : ℝ, χ = normPow K (I * (t : ℂ)) → s ≠ 1 - I * (t : ℂ)) :
    AnalyticAt ℂ (unitaryHeckeLFunctionC χ hχ) s := by
  refine PaperLib.NumberTheory.Hecke.analyticAt_finiteHeckeL_of_ne_normPow_pole χ fun z hz ↦ ?_
  have hz_re : z.re = 0 := by
    have hsh := congrArg HeckeCharacter.shift hz
    rw [hχ, HeckeCharacter.shift_normPow] at hsh
    exact hsh.symm
  have hz_eq : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz_re]
  rw [hz_eq] at hz ⊢
  exact hs z.im hz

/-- For the trivial character `1`, `unitaryHeckeLFunctionC` equals the continued Dedekind zeta
function `dedekindZetaC K`. -/
theorem unitaryHeckeLFunctionC_one_eq_dedekindZetaC :
    unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one = dedekindZetaC K :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_one

/-- **Conjugation symmetry**: the Hecke L-function of `χ⁻¹` at `conj s` is the complex conjugate of
the Hecke L-function of `χ` at `s`, on the entire complex plane. -/
theorem unitaryHeckeLFunctionC_inv_conj (χ : HeckeCharacter K) (hχ : χ.shift = 0) (s : ℂ) :
    unitaryHeckeLFunctionC χ⁻¹ (by rw [shift_inv, hχ, neg_zero]) (starRingEnd ℂ s) =
      starRingEnd ℂ (unitaryHeckeLFunctionC χ hχ s) :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_inv_conj_of_shift_eq_zero hχ s

/-- **Agreement with primitive ray class L-functions**: for any ray class character `η` of modulus
`𝔪`, the global Hecke L-function of `ofRayClassCharacter 𝔪 η` equals `heckeLFunctionC` of the
underlying primitive ray class character `PrimitiveRayClassCharacter.of η`. -/
theorem unitaryHeckeLFunctionC_ofRayClassCharacter {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    unitaryHeckeLFunctionC (ofRayClassCharacter 𝔪 η) (shift_ofRayClassCharacter η) =
      heckeLFunctionC (PrimitiveRayClassCharacter.of η).character :=
  PaperLib.NumberTheory.Hecke.finiteHeckeL_ofRayClassCharacter η

/-! ### 2. Polynomial vertical-strip bounds on `-1/2 ≤ Re s ≤ 3/2` -/

private theorem unitaryHeckeLFunction_eq_finiteHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunction χ hχ = PaperLib.NumberTheory.Hecke.finiteHeckeL χ :=
  (unitaryHeckeLFunction_def χ hχ).trans
    (PaperLib.NumberTheory.Hecke.finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ).symm

/-- **Polynomial vertical-strip bound for normalized unitary Hecke L-functions**: for every
unitary Hecke character `χ₀` with `heckeAvgImShift χ₀ = 0`,
`‖(s - 1) * L_f(s, χ₀)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on `-1/2 ≤ Re s ≤ 3/2`. -/
theorem exists_strip_poly_bound_normalized (χ₀ : HeckeCharacter K) (hχ₀ : χ₀.shift = 0)
    (havg : heckeAvgImShift χ₀ = 0) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖(s - 1) * unitaryHeckeLFunctionC χ₀ hχ₀ s‖ ≤
        C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  obtain ⟨G, hG_diff, hG_FO, hG_eq'⟩ :=
    exists_entire_finiteOrder_pole_cleared_unitaryHeckeLFunction χ₀ hχ₀
  have hG_eq (s : ℂ) (hs : s ≠ 1) : G s = (s - 1) * unitaryHeckeLFunctionC χ₀ hχ₀ s := by
    have hs' : s ≠ 1 - I * (heckeAvgImShift χ₀ : ℂ) := by simpa [havg] using hs
    have h := hG_eq' s hs'
    simp only [havg, ofReal_zero, mul_zero, sub_zero] at h
    simpa only [unitaryHeckeLFunction_eq_finiteHeckeL,
      unitaryHeckeLFunctionC_eq_finiteHeckeL] using h
  set N : ℕ := Module.finrank ℚ K + 1
  let h : ℂ → ℂ := fun s ↦ G s / (s + 2) ^ N
  have hden_ge (w : ℂ) (hw : -1 / 2 ≤ w.re) : 3 / 2 ≤ ‖w + 2‖ :=
    (by simp; linarith : (3 / 2 : ℝ) ≤ (w + 2).re).trans <|
      (le_abs_self _).trans (abs_re_le_norm _)
  have hdiff : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2)) := by
    have hdiff_on : DifferentiableOn ℂ h {z : ℂ | -1 / 2 ≤ z.re} := fun z hz ↦
      (hG_diff z).differentiableWithinAt.div
        ((differentiableAt_id.add (differentiableAt_const 2)).pow N).differentiableWithinAt
        (pow_ne_zero N fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this; linarith [mem_ofPred.mp hz])
    exact ⟨hdiff_on.mono fun _ hz ↦ le_of_lt hz.1,
      hdiff_on.continuousOn.mono (closure_minimal (fun _ hz ↦ le_of_lt hz.1)
        (isClosed_le continuous_const continuous_re))⟩
  have hgrowth : ∃ A B : ℝ, h =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2))]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hG_FO
    refine ⟨A + 1, 1, (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
      (by simpa only [one_mul] using (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left)⟩
    filter_upwards [(eventually_mem_principal _).filter_mono inf_le_right] with w hw
    dsimp only [h]
    rw [one_mul, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [hden_ge w hw.1.le]))
  set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hright (s : ℂ) (hs : s.re = 3 / 2) : ‖h s‖ ≤ Z32 + 1 := by
    have hs1 : s ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hs; norm_num at hs
    have hs1_le : ‖s - 1‖ ≤ ‖s + 2‖ := le_of_sq_le_sq (by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp [hs]; nlinarith)
      (norm_nonneg _)
    have hs2_ge1 : 1 ≤ ‖s + 2‖ := by linarith [hden_ge s (by linarith)]
    dsimp only [h]
    rw [hG_eq s hs1, unitaryHeckeLFunctionC_eq_LSeries χ₀ hχ₀ (by rw [hs]; norm_num),
      norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos (by linarith) N)]
    have hL := norm_LSeries_unitary_le_of_re_ge χ₀ hχ₀ (by norm_num) hs.ge
    have hpow : ‖s + 2‖ ≤ ‖s + 2‖ ^ N := le_self_pow₀ hs2_ge1 (Nat.succ_ne_zero _)
    calc ‖s - 1‖ * ‖LSeries _ s‖ ≤ ‖s + 2‖ * Z32 :=
          mul_le_mul hs1_le hL (norm_nonneg _) (by linarith)
      _ ≤ ‖s + 2‖ ^ N * Z32 := mul_le_mul_of_nonneg_right hpow hZ32_nn
      _ ≤ (Z32 + 1) * ‖s + 2‖ ^ N := by nlinarith
  obtain ⟨C_L0, hCL0, T_L, hTL, hL_bd⟩ :=
    exists_unitaryHeckeLFunction_left_halfPlane_bound χ₀ hχ₀
      (le_refl (-1 / 2 : ℝ)) (by norm_num)
  have h_cont : Continuous fun t : ℝ ↦ ‖h ((-1 / 2 : ℝ) + (t : ℂ) * I)‖ :=
    Continuous.norm <| (hG_diff.continuous.comp (by fun_prop)).div
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).add
        continuous_const).pow N) fun t ↦ pow_ne_zero N fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this; norm_num at this
  obtain ⟨C_cpt, hC_cpt⟩ :=
    (isCompact_Icc (a := -T_L) (b := T_L)).bddAbove_image h_cont.continuousOn
  set C_left : ℝ := max C_cpt 0 + C_L0 * 6 ^ N + 1
  have hleft (s : ℂ) (hs : s.re = -1 / 2) : ‖h s‖ ≤ C_left := by
    have hs_eq : s = ((-1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp [hs]
    by_cases hst : |s.im| ≤ T_L
    · have h1 : ‖h s‖ ≤ C_cpt := hs_eq ▸ hC_cpt ⟨s.im, abs_le.mp hst, rfl⟩
      have : 0 ≤ C_L0 * 6 ^ N := by positivity
      dsimp only [C_left]; linarith [le_max_left C_cpt 0]
    · push Not at hst
      have hs1 : s ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hs; norm_num at hs
      have hLw : ‖unitaryHeckeLFunctionC χ₀ hχ₀ s‖ ≤ C_L0 * |s.im| ^ (Module.finrank ℚ K) := by
        have h1 := hL_bd (-1 / 2) (left_mem_Icc.mpr le_rfl) s.im hst.le
        rw [← hs_eq, unitaryHeckeLFunction_eq_finiteHeckeL,
          ← unitaryHeckeLFunctionC_eq_finiteHeckeL χ₀ hχ₀] at h1
        have hexp : (Module.finrank ℚ K : ℝ) * (1 / 2 - -1 / 2) = (Module.finrank ℚ K : ℝ) := by
          ring
        rwa [hexp, Real.rpow_natCast] at h1
      have hs1_bd : ‖s - 1‖ ≤ |s.im| + 3 := by
        have hre : |(s - 1).re| = 3 / 2 := by simp [hs]; norm_num
        have him : |(s - 1).im| = |s.im| := by simp
        linarith [norm_le_abs_re_add_abs_im (s - 1)]
      have hGs_bd : ‖G s‖ ≤ C_L0 * (|s.im| + 3) ^ N := by
        rw [hG_eq s hs1, norm_mul]
        calc ‖s - 1‖ * ‖unitaryHeckeLFunctionC χ₀ hχ₀ s‖
            ≤ (|s.im| + 3) * (C_L0 * |s.im| ^ (Module.finrank ℚ K)) :=
              mul_le_mul hs1_bd hLw (norm_nonneg _) (by positivity)
          _ ≤ (|s.im| + 3) * (C_L0 * (|s.im| + 3) ^ (Module.finrank ℚ K)) := by
              gcongr; linarith
          _ = C_L0 * (|s.im| + 3) ^ N := by dsimp only [N]; rw [pow_succ]; ring
      have hs2_ge : (|s.im| + 3) / 6 ≤ ‖s + 2‖ := by
        have h1 : 3 / 2 ≤ ‖s + 2‖ := hden_ge s hs.ge
        have h2 : |s.im| ≤ ‖s + 2‖ := by
          simpa only [add_im, im_ofNat, add_zero] using abs_im_le_norm (s + 2)
        linarith
      have hs2_pos : 0 < ‖s + 2‖ := by linarith [abs_nonneg s.im]
      dsimp only [h]; rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hs2_pos N)]
      have hpow_bd : (|s.im| + 3) ^ N ≤ 6 ^ N * ‖s + 2‖ ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) N
      calc ‖G s‖ ≤ C_L0 * (|s.im| + 3) ^ N := hGs_bd
        _ ≤ C_L0 * (6 ^ N * ‖s + 2‖ ^ N) := mul_le_mul_of_nonneg_left hpow_bd hCL0.le
        _ ≤ C_left * ‖s + 2‖ ^ N := by
            dsimp only [C_left]
            have : 0 ≤ max C_cpt 0 := le_max_right _ _
            nlinarith [pow_nonneg hs2_pos.le N]
  set C_edge : ℝ := max (Z32 + 1) C_left
  have hC_edge_pos : 0 < C_edge := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hstrip (s : ℂ) (hs1 : -1 / 2 ≤ s.re) (hs2 : s.re ≤ 3 / 2) : ‖h s‖ ≤ C_edge :=
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : (-1 / 2 : ℝ) < 3 / 2)
      hdiff hgrowth (fun w hw ↦ (hleft w hw).trans (le_max_right _ _))
      (fun w hw ↦ (hright w hw).trans (le_max_left _ _)) ⟨hs1, hs2⟩
  refine ⟨C_edge * 2 ^ N, by positivity, fun s hs1 hs2 ↦ ?_⟩
  by_cases hs1_eq : s = 1
  · rw [hs1_eq, sub_self, zero_mul, norm_zero]; positivity
  · rw [← hG_eq s hs1_eq]
    have hhs := hstrip s hs1 hs2; dsimp only [h] at hhs; rw [norm_div, norm_pow] at hhs
    have hs2_pos : 0 < ‖s + 2‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) (hden_ge s hs1)
    rw [div_le_iff₀ (pow_pos hs2_pos N)] at hhs
    have hs2_le : ‖s + 2‖ ≤ 2 * (|s.im| + 3) := by
      have hre : |(s + 2).re| ≤ 7 / 2 := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      have him : |(s + 2).im| = |s.im| := by simp
      linarith [norm_le_abs_re_add_abs_im (s + 2), abs_nonneg s.im]
    exact hhs.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs2_pos.le hs2_le N)
      hC_edge_pos.le).trans_eq (by rw [mul_pow]; ring)

/-- **Polynomial vertical-strip bound for arbitrary unitary Hecke L-functions**: for every
unitary Hecke character `χ` (`χ.shift = 0`),
`‖(s - (1 - I * t₀)) * L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on `-1/2 ≤ Re s ≤ 3/2`,
where `t₀ = heckeAvgImShift χ`. -/
theorem exists_strip_poly_bound_unitary (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖(s - (1 - I * (heckeAvgImShift χ : ℂ))) * unitaryHeckeLFunctionC χ hχ s‖ ≤
        C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  set t₀ : ℝ := heckeAvgImShift χ; set χ₀ : HeckeCharacter K := χ * normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
  obtain ⟨C₀, hC₀, hbd⟩ := exists_strip_poly_bound_normalized χ₀ hχ₀
    (heckeAvgImShift_mul_normPow_neg χ)
  set N : ℕ := Module.finrank ℚ K + 1
  refine ⟨C₀ * (1 + |t₀|) ^ N, by positivity, fun s hs1 hs2 ↦ ?_⟩
  have hshift :
      unitaryHeckeLFunctionC χ hχ s = unitaryHeckeLFunctionC χ₀ hχ₀ (s + I * (t₀ : ℂ)) := by
    rw [unitaryHeckeLFunctionC_eq_finiteHeckeL, unitaryHeckeLFunctionC_eq_finiteHeckeL,
      ← PaperLib.NumberTheory.Hecke.finiteHeckeL_mul_normPow]
    simp only [χ₀, mul_assoc, ← normPow_add, neg_add_cancel, normPow_zero, mul_one]
  rw [hshift, show s - (1 - I * (t₀ : ℂ)) = (s + I * (t₀ : ℂ)) - 1 by ring]
  have hstep := hbd (s + I * (t₀ : ℂ)) (by simpa using hs1) (by simpa using hs2)
  simp only [add_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add] at hstep
  have htri : |s.im + t₀| + 3 ≤ (1 + |t₀|) * (|s.im| + 3) := by
    nlinarith [abs_add_le s.im t₀, abs_nonneg s.im, abs_nonneg t₀]
  exact hstep.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htri N)
    hC₀.le).trans_eq (by rw [mul_pow]; ring)

/-- **Polynomial vertical-strip bound for entire unitary Hecke L-functions**: if `χ` is not of
the form `normPow K (I * t)`, then `‖L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on
`-1/2 ≤ Re s ≤ 3/2`. -/
theorem exists_strip_poly_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖unitaryHeckeLFunctionC χ hχ s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_strip_poly_bound_unitary χ hχ
  set p₀ : ℂ := 1 - I * (heckeAvgImShift χ : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
    (differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt).continuous.continuousOn
  set C_ball : ℝ := max M 0
  refine ⟨max C₁ C_ball + 1, by positivity, fun s hs1 hs2 ↦ ?_⟩
  by_cases hdist : ‖s - p₀‖ < 1
  · exact (((hM s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.le)).trans
        (le_max_left _ _)).trans (by linarith [le_max_right C₁ C_ball])).trans <|
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg s.im]))
  · push Not at hdist; have h1 := hbd s hs1 hs2; rw [norm_mul] at h1
    exact ((le_mul_of_one_le_left (norm_nonneg _) hdist).trans h1).trans <|
      mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ C_ball]) (by positivity)

/-- **Polynomial half-plane bound for entire unitary Hecke L-functions**: if `χ` is not of
the form `normPow K (I * t)`, then `‖L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on the
entire right half-plane `-1/2 ≤ Re s`. -/
theorem exists_halfPlane_poly_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re →
      ‖unitaryHeckeLFunctionC χ hχ s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  obtain ⟨C₁, hC₁, hstrip⟩ := exists_strip_poly_bound_entire hχ hnt
  set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨max C₁ Z32 + 1, by positivity, fun s hs ↦ ?_⟩
  by_cases hs2 : s.re ≤ 3 / 2
  · exact (hstrip s hs hs2).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C₁ Z32]) (by positivity))
  · push Not at hs2; rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ (by linarith)]
    exact ((norm_LSeries_unitary_le_of_re_ge χ hχ (by norm_num : (1 : ℝ) < 3 / 2) hs2.le).trans
      (by linarith [le_max_right C₁ Z32])).trans <|
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg s.im]))

end HeckeAnalytic
