/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hadamard Evaluation of `ξ'/ξ` at `s = 1` and Paired Reciprocal Sums of Nontrivial Zeta Zeros

This module evaluates the logarithmic derivative of the entire Riemann completion
`ξ(s) = s (s - 1) Λ₀(s) + 1` (`TauCeti.LFunctions.zetaEntireCompletion`) at the reflection points
`s = 1` and `s = 0`, and combines this evaluation with the symmetric Hadamard partial-fraction
expansion from `HadamardZeta` to obtain the classical Hadamard--Edwards reciprocal-zero identities.

## Main results

* `Complex.deriv_zetaEntireCompletion_one`, `Complex.logDeriv_zetaEntireCompletion_one`,
  `Complex.deriv_zetaEntireCompletion_zero`, `Complex.logDeriv_zetaEntireCompletion_zero`:
  exact evaluation `(ξ'/ξ)(1) = -(ξ'/ξ)(0) = 1 + γ / 2 - (1 / 2) log (4 π)`.
* `Complex.hasSum_zetaZero_inv_add_one_sub`, `Complex.tsum_zetaZero_inv_add_one_sub`:
  unconditional paired sum `∑' i, (ρ_i⁻¹ + (1 - ρ_i)⁻¹) = 2 + γ - log (4 π)`.
* `Complex.summable_re_inv_zetaZeroVal`, `Complex.hasSum_re_inv_zetaZeroVal`,
  `Complex.tsum_re_inv_zetaZeroVal`: unconditional real-part sum
  `∑' i, Re(ρ_i⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`.
* `Complex.hasSum_upperHalf_zetaZero_inv_add_conj`,
  `Complex.tsum_upperHalf_zetaZero_inv_add_conj`: conjugate-paired upper-half-plane sum
  `∑'_{Im ρ > 0} (ρ⁻¹ + (conj ρ)⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`.
* `Complex.sum_zetaZero_inv_of_conj_invariant`, `Complex.tendsto_sum_zetaZero_inv_im_le`,
  `Complex.tendsto_sum_zetaZero_inv_norm_le`: symmetric height-truncated (`|Im ρ| ≤ T`) and
  norm-truncated (`‖ρ‖ ≤ R`) convergence to `1 + γ / 2 - (1 / 2) log (4 π)`.
* `Complex.zero_lt_one_add_half_eulerMascheroni_sub_half_log_four_pi`,
  `Complex.one_add_half_eulerMascheroni_sub_ne_two_add`, `Complex.nonempty_zetaZeroIdx`:
  strict positivity of the Hadamard constant (`0 < 1 + γ / 2 - (1 / 2) log (4 π)`), its
  non-equality with `2 + γ - log (4 π)`, and non-emptiness of the nontrivial zero index type.
-/

public section

open Complex ComplexConjugate Filter Real Set Topology
open scoped BigOperators

namespace Complex

/-! ### 1. Exact evaluation of `ξ'` and `ξ'/ξ` at `s = 1` and `s = 0` -/

/-- Exact value of the derivative of `ξ` at `s = 1`:
`ξ'(1) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem deriv_zetaEntireCompletion_one :
    deriv TauCeti.LFunctions.zetaEntireCompletion 1 =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2 := by
  have hfun : TauCeti.LFunctions.zetaEntireCompletion =
      fun s : ℂ ↦ s * (s - 1) * completedRiemannZeta₀ s + 1 :=
    funext TauCeti.LFunctions.zetaEntireCompletion_def
  have hpoly : HasDerivAt (fun s : ℂ ↦ s * (s - 1)) 1 1 := by
    have h := (hasDerivAt_id' (1 : ℂ)).mul ((hasDerivAt_id' (1 : ℂ)).sub_const (1 : ℂ))
    convert h using 1
    ring
  have hprod : HasDerivAt (fun s : ℂ ↦ s * (s - 1) * completedRiemannZeta₀ s + 1)
      (completedRiemannZeta₀ 1) 1 := by
    have h :=
      (hpoly.mul differentiable_completedZeta₀.differentiableAt.hasDerivAt).add_const (1 : ℂ)
    convert h using 1
    ring
  rw [hfun, hprod.deriv, completedRiemannZeta₀_one]
  ring

/-- Exact value of the logarithmic derivative of `ξ` at `s = 1`:
`(ξ'/ξ)(1) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem logDeriv_zetaEntireCompletion_one :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion 1 =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2 := by
  rw [logDeriv_apply, deriv_zetaEntireCompletion_one, TauCeti.LFunctions.zetaEntireCompletion_one,
    div_one]

/-- Exact value of the derivative of `ξ` at `s = 0`:
`ξ'(0) = -(1 + γ / 2 - (1 / 2) log (4 π))`. -/
theorem deriv_zetaEntireCompletion_zero :
    deriv TauCeti.LFunctions.zetaEntireCompletion 0 =
      -(1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2) := by
  have h := deriv_comp_const_sub (f := TauCeti.LFunctions.zetaEntireCompletion) (1 : ℂ) (1 : ℂ)
  rw [show (fun z ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z)) =
      TauCeti.LFunctions.zetaEntireCompletion from
      funext TauCeti.LFunctions.zetaEntireCompletion_one_sub, sub_self,
    deriv_zetaEntireCompletion_one] at h
  linear_combination h

/-- Exact value of the logarithmic derivative of `ξ` at `s = 0`:
`(ξ'/ξ)(0) = -(1 + γ / 2 - (1 / 2) log (4 π))`. -/
theorem logDeriv_zetaEntireCompletion_zero :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion 0 =
      -(1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2) := by
  rw [logDeriv_apply, deriv_zetaEntireCompletion_zero, TauCeti.LFunctions.zetaEntireCompletion_zero,
    div_one]

/-! ### 2. Paired reciprocal sums `∑_ρ (1/ρ + 1/(1 - ρ))` and real-part sum `∑_ρ Re(1/ρ)` -/

/-- Unconditional Hadamard paired reciprocal sum over all nontrivial zeros (with multiplicity):
`∑_ρ (ρ⁻¹ + (1 - ρ)⁻¹) = 2 + γ - log (4 π)`. -/
theorem hasSum_zetaZero_inv_add_one_sub :
    HasSum (fun i : ZetaZeroIdx ↦ (zetaZeroVal i)⁻¹ + (1 - zetaZeroVal i)⁻¹)
      (2 + (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * Real.pi)) := by
  have hξ1 : TauCeti.LFunctions.zetaEntireCompletion 1 ≠ 0 := by simp
  have hsum := (hasSum_logDeriv_zetaEntireCompletion hξ1).mul_left (2 : ℂ)
  rw [logDeriv_zetaEntireCompletion_one] at hsum
  have hval : (2 : ℂ) * (1 + (Real.eulerMascheroniConstant : ℂ) / 2 -
      Complex.log (4 * Real.pi) / 2) =
      2 + (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * Real.pi) := by
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  have h1 : (1 : ℂ) - (1 - zetaZeroVal i) = zetaZeroVal i := by ring
  rw [h1]
  ring

/-- Summability of the reflection-paired reciprocals `ρ⁻¹ + (1 - ρ)⁻¹`. -/
theorem summable_zetaZero_inv_add_one_sub :
    Summable (fun i : ZetaZeroIdx ↦ (zetaZeroVal i)⁻¹ + (1 - zetaZeroVal i)⁻¹) :=
  hasSum_zetaZero_inv_add_one_sub.summable

/-- Evaluation of the reflection-paired reciprocal `tsum` over all nontrivial zeros:
`∑' i, (ρ_i⁻¹ + (1 - ρ_i)⁻¹) = 2 + γ - log (4 π)`. -/
theorem tsum_zetaZero_inv_add_one_sub :
    ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹ + (1 - zetaZeroVal i)⁻¹) =
      2 + (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * Real.pi) :=
  hasSum_zetaZero_inv_add_one_sub.tsum_eq

/-- The real parts `Re(ρ_i⁻¹)` are summable over all nontrivial zeros of `ζ`. -/
theorem summable_re_inv_zetaZeroVal :
    Summable (fun i : ZetaZeroIdx ↦ ((zetaZeroVal i)⁻¹).re) := by
  refine summable_zetaZeroVal_inv_norm_sq.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Complex.inv_re]
    exact div_nonneg (zetaZeroVal_mem_criticalStrip i).1.le (Complex.normSq_nonneg _)
  · rw [Complex.inv_re, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
      (zetaZeroVal_mem_criticalStrip i).2.1.le

private lemma ofReal_log_four_pi :
    ((Real.log (4 * Real.pi) : ℝ) : ℂ) = Complex.log (4 * Real.pi) := by
  rw [Complex.ofReal_log (by positivity)]
  push_cast
  rfl

/-- Unconditional real-part reciprocal zero sum:
`∑_ρ Re(ρ⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem hasSum_re_inv_zetaZeroVal :
    HasSum (fun i : ZetaZeroIdx ↦ ((zetaZeroVal i)⁻¹).re)
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) := by
  have hre_pair : HasSum
      (fun i : ZetaZeroIdx ↦ ((zetaZeroVal i)⁻¹).re + ((1 - zetaZeroVal i)⁻¹).re)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
    have h := Complex.reCLM.hasSum hasSum_zetaZero_inv_add_one_sub
    have hval : Complex.reCLM
        (2 + (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * Real.pi)) =
        2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
      rw [← ofReal_log_four_pi]
      simp [Complex.reCLM_apply]
    rw [hval] at h
    exact h.congr_fun fun i ↦ by simp [Complex.reCLM_apply]
  have hsum1 := summable_re_inv_zetaZeroVal
  have hsum2 : Summable (fun i : ZetaZeroIdx ↦ ((1 - zetaZeroVal i)⁻¹).re) := by
    refine (hsum1.comp_injective zetaZeroOneSub.injective).congr fun i ↦ ?_
    simp [zetaZeroVal_zetaZeroOneSub]
  have htsum_eq : ∑' i : ZetaZeroIdx, ((1 - zetaZeroVal i)⁻¹).re =
      ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹).re := by
    rw [← zetaZeroOneSub.tsum_eq (fun i ↦ ((zetaZeroVal i)⁻¹).re)]
    congr 1
    ext i
    simp [zetaZeroVal_zetaZeroOneSub]
  have htsum_pair := hre_pair.tsum_eq
  rw [hsum1.tsum_add hsum2, htsum_eq] at htsum_pair
  have htsum : ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹).re =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
    linarith
  exact htsum ▸ hsum1.hasSum

/-- Evaluation of the real-part reciprocal `tsum` over all nontrivial zeros:
`∑' i, Re(ρ_i⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem tsum_re_inv_zetaZeroVal :
    ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹).re =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 :=
  hasSum_re_inv_zetaZeroVal.tsum_eq

/-! ### 3. Conjugate-paired upper-half-plane sum and symmetric truncations -/

private lemma zetaZeroVal_zetaZeroConj_symm (i : ZetaZeroIdx) :
    zetaZeroVal (zetaZeroConj.symm i) = conj (zetaZeroVal i) := by
  have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm i)
  rw [Equiv.apply_symm_apply] at h
  simpa using congrArg conj h.symm

private noncomputable def upperToLowerEquiv :
    {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} ≃
      {i : ZetaZeroIdx // ¬ 0 < (zetaZeroVal i).im} where
  toFun i := ⟨zetaZeroConj i.val, by
    rw [zetaZeroVal_zetaZeroConj, conj_im]
    linarith [i.property]⟩
  invFun i := ⟨zetaZeroConj.symm i.val, by
    rw [zetaZeroVal_zetaZeroConj_symm, conj_im]
    have hne := (zetaZeroVal_mem_criticalStrip i.val).2.2
    have hle : (zetaZeroVal i.val).im ≤ 0 := not_lt.mp i.property
    have hlt : (zetaZeroVal i.val).im < 0 := lt_of_le_of_ne hle hne
    linarith⟩
  left_inv i := Subtype.ext (zetaZeroConj.symm_apply_apply i.val)
  right_inv i := Subtype.ext (zetaZeroConj.apply_symm_apply i.val)

/-- Conjugate-paired upper-half-plane reciprocal zero sum (Hadamard--Edwards formula):
`∑_{Im ρ > 0} (ρ⁻¹ + (conj ρ)⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem hasSum_upperHalf_zetaZero_inv_add_conj :
    HasSum
      (fun i : {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} ↦
        (zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹)
      (1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2) := by
  let U : Set ZetaZeroIdx := {i : ZetaZeroIdx | 0 < (zetaZeroVal i).im}
  have hsum_U : Summable (fun i : U ↦ ((zetaZeroVal i.val)⁻¹).re) :=
    summable_re_inv_zetaZeroVal.subtype (· ∈ U)
  have hsum_Uc : Summable (fun i : (Uᶜ : Set ZetaZeroIdx) ↦ ((zetaZeroVal i.val)⁻¹).re) :=
    summable_re_inv_zetaZeroVal.subtype (· ∈ Uᶜ)
  have hsplit : (∑' i : U, ((zetaZeroVal i.val)⁻¹).re) +
      (∑' i : (Uᶜ : Set ZetaZeroIdx), ((zetaZeroVal i.val)⁻¹).re) =
      ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹).re :=
    Summable.tsum_add_tsum_compl (f := fun i : ZetaZeroIdx ↦ ((zetaZeroVal i)⁻¹).re) (s := U)
      hsum_U hsum_Uc
  have hsym : (∑' i : (Uᶜ : Set ZetaZeroIdx), ((zetaZeroVal i.val)⁻¹).re) =
      ∑' i : U, ((zetaZeroVal i.val)⁻¹).re := by
    change (∑' i : {i : ZetaZeroIdx // ¬ 0 < (zetaZeroVal i).im}, ((zetaZeroVal i.val)⁻¹).re) =
      ∑' i : {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im}, ((zetaZeroVal i.val)⁻¹).re
    rw [← upperToLowerEquiv.tsum_eq
      (fun i : {i : ZetaZeroIdx // ¬ 0 < (zetaZeroVal i).im} ↦ ((zetaZeroVal i.val)⁻¹).re)]
    congr 1
    ext i
    change ((zetaZeroVal (zetaZeroConj i.val))⁻¹).re = ((zetaZeroVal i.val)⁻¹).re
    rw [zetaZeroVal_zetaZeroConj, ← map_inv₀, conj_re]
  rw [hsym, tsum_re_inv_zetaZeroVal] at hsplit
  have htsum_two : ∑' i : U, (2 * ((zetaZeroVal i.val)⁻¹).re) =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
    rw [tsum_mul_left]
    linarith
  have hreal : HasSum (fun i : U ↦ 2 * ((zetaZeroVal i.val)⁻¹).re)
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) :=
    htsum_two ▸ (hsum_U.mul_left 2).hasSum
  have hcomplex := Complex.ofRealCLM.hasSum hreal
  have hval : Complex.ofRealCLM
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2 := by
    simp only [Complex.ofRealCLM_apply, ofReal_sub, ofReal_add, ofReal_one, ofReal_div,
      ofReal_ofNat, ofReal_log_four_pi]
  rw [hval] at hcomplex
  refine hcomplex.congr_fun fun i ↦ ?_
  rw [Complex.ofRealCLM_apply, ← map_inv₀, Complex.add_conj]

/-- Summability of the conjugate-paired upper-half-plane reciprocals `ρ⁻¹ + (conj ρ)⁻¹`. -/
theorem summable_upperHalf_zetaZero_inv_add_conj :
    Summable (fun i : {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} ↦
      (zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹) :=
  hasSum_upperHalf_zetaZero_inv_add_conj.summable

/-- Evaluation of the conjugate-paired upper-half-plane reciprocal `tsum`:
`∑' i, (ρ_i⁻¹ + (conj ρ_i)⁻¹) = 1 + γ / 2 - (1 / 2) log (4 π)`. -/
theorem tsum_upperHalf_zetaZero_inv_add_conj :
    ∑' i : {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im},
        ((zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹) =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2 :=
  hasSum_upperHalf_zetaZero_inv_add_conj.tsum_eq

/-- For any finite conjugation-invariant set `F` of nontrivial zeros, the sum of `ρ⁻¹` over `F`
equals the conjugate-paired sum over the upper-half-plane elements of `F`. -/
theorem sum_zetaZero_inv_of_conj_invariant (F : Finset ZetaZeroIdx)
    (hF : ∀ i : ZetaZeroIdx, i ∈ F ↔ zetaZeroConj i ∈ F) :
    ∑ i ∈ F, (zetaZeroVal i)⁻¹ =
      ∑ i ∈ F.subtype (fun i : ZetaZeroIdx ↦ 0 < (zetaZeroVal i).im),
        ((zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹) := by
  classical
  let Fpos := F.filter (fun i : ZetaZeroIdx ↦ 0 < (zetaZeroVal i).im)
  let Fneg := F.filter (fun i : ZetaZeroIdx ↦ ¬ 0 < (zetaZeroVal i).im)
  have hsplit : ∑ i ∈ F, (zetaZeroVal i)⁻¹ =
      (∑ i ∈ Fpos, (zetaZeroVal i)⁻¹) + ∑ i ∈ Fneg, (zetaZeroVal i)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not F (fun i : ZetaZeroIdx ↦ 0 < (zetaZeroVal i).im) _).symm
  have hneg : ∑ i ∈ Fneg, (zetaZeroVal i)⁻¹ =
      ∑ i ∈ Fpos, (starRingEnd ℂ (zetaZeroVal i))⁻¹ := by
    refine (Finset.sum_bij (fun i _ ↦ zetaZeroConj i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ zetaZeroConj.injective h) (fun j hj ↦ ?_) (fun i _ ↦ ?_)).symm
    · simp only [Fpos, Fneg, Finset.mem_filter] at hi ⊢
      refine ⟨(hF i).mp hi.1, ?_⟩
      rw [zetaZeroVal_zetaZeroConj, conj_im]
      linarith [hi.2]
    · simp only [Fpos, Fneg, Finset.mem_filter] at hj ⊢
      refine ⟨zetaZeroConj.symm j, ⟨?_, ?_⟩, zetaZeroConj.apply_symm_apply j⟩
      · exact (hF (zetaZeroConj.symm j)).mpr (by simpa using hj.1)
      · rw [zetaZeroVal_zetaZeroConj_symm, conj_im]
        have hne := (zetaZeroVal_mem_criticalStrip j).2.2
        have hlt : (zetaZeroVal j).im < 0 := lt_of_le_of_ne (not_lt.mp hj.2) hne
        linarith
    · rw [zetaZeroVal_zetaZeroConj]
  rw [hsplit, hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_subtype]
    exact (Finset.mem_filter.mp hi).1
  · refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩

/-- Symmetric height-truncated convergence of the reciprocal zero sum:
`∑_{|Im ρ| ≤ T} ρ⁻¹ → 1 + γ / 2 - (1 / 2) log (4 π)` as `T → ∞`. -/
theorem tendsto_sum_zetaZero_inv_im_le :
    Tendsto
      (fun T : ℝ ↦
        ∑ i ∈ (finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset, (zetaZeroVal i)⁻¹)
      atTop
      (𝓝 (1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2)) := by
  classical
  let G : ℝ → Finset {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} := fun T ↦
    (finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset.subtype (fun i ↦ 0 < (zetaZeroVal i).im)
  have hG_tendsto : Tendsto G atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    refine ⟨∑ i ∈ S, (zetaZeroVal i.val).im, fun T hT i hi ↦ ?_⟩
    have him_pos : 0 < (zetaZeroVal i.val).im := i.property
    have hle : (zetaZeroVal i.val).im ≤ ∑ j ∈ S, (zetaZeroVal j.val).im :=
      Finset.single_le_sum (fun j _ ↦ j.property.le) hi
    simp only [G, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hmain := hasSum_upperHalf_zetaZero_inv_add_conj.comp hG_tendsto
  refine hmain.congr fun T ↦ ?_
  symm
  refine sum_zetaZero_inv_of_conj_invariant _ fun i ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
    zetaZeroVal_zetaZeroConj, conj_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Symmetric norm-truncated convergence of the reciprocal zero sum:
`∑_{‖ρ‖ ≤ R} ρ⁻¹ → 1 + γ / 2 - (1 / 2) log (4 π)` as `R → ∞`. -/
theorem tendsto_sum_zetaZero_inv_norm_le :
    Tendsto
      (fun R : ℝ ↦
        ∑ i ∈ (finite_zetaZeroIdx_norm_le R).toFinset, (zetaZeroVal i)⁻¹)
      atTop
      (𝓝 (1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2)) := by
  classical
  let G : ℝ → Finset {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} := fun R ↦
    (finite_zetaZeroIdx_norm_le R).toFinset.subtype (fun i ↦ 0 < (zetaZeroVal i).im)
  have hG_tendsto : Tendsto G atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    refine ⟨∑ i ∈ S, ‖zetaZeroVal i.val‖, fun R hR i hi ↦ ?_⟩
    have hle : ‖zetaZeroVal i.val‖ ≤ ∑ j ∈ S, ‖zetaZeroVal j.val‖ :=
      Finset.single_le_sum (f := fun j : {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im} ↦
        ‖zetaZeroVal j.val‖) (fun j _ ↦ norm_nonneg _) hi
    simp only [G, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  have hmain := hasSum_upperHalf_zetaZero_inv_add_conj.comp hG_tendsto
  refine hmain.congr fun R ↦ ?_
  symm
  refine sum_zetaZero_inv_of_conj_invariant _ fun i ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, zetaZeroVal_zetaZeroConj,
    Complex.norm_conj]

/-! ### 4. Strict positivity of the Hadamard constant and non-vacuity witnesses -/

/-- The Hadamard constant `1 + γ / 2 - (1 / 2) log (4 π)` is strictly positive
(numerically `≈ 0.0230957`). -/
theorem zero_lt_one_add_half_eulerMascheroni_sub_half_log_four_pi :
    0 < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  have hlog16 : Real.log ((15 : ℕ) + 1 : ℝ) = 4 * Real.log 2 := by
    rw [show ((15 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hγ_gt : (27 : ℝ) / 50 < Real.eulerMascheroniConstant := by
    have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
    rw [Real.eulerMascheroniSeq, hlog16] at hseq
    have hharm : (harmonic 15 : ℝ) = 1195757 / 360360 := by
      norm_num [harmonic_succ, harmonic_zero]
    rw [hharm] at hseq
    linarith [Real.log_two_lt_d9]
  have hlog4pi_lt : Real.log (4 * Real.pi) < 127 / 50 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h4pi : 4 * Real.pi < 4 * (3.1416 : ℝ) := by linarith [Real.pi_lt_d4]
    have hexp : ∑ k ∈ Finset.range 8, (127 / 50 : ℝ) ^ k / (k.factorial : ℝ) ≤
        Real.exp (127 / 50) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 8
    have hnum : 4 * (3.1416 : ℝ) <
        ∑ k ∈ Finset.range 8, (127 / 50 : ℝ) ^ k / (k.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  linarith

/-- Non-equality witness distinguishing the Hadamard constant `1 + γ / 2 - (1 / 2) log (4 π)`
from twice its value `2 + γ - log (4 π)`. -/
theorem one_add_half_eulerMascheroni_sub_ne_two_add :
    (1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2) ≠
      2 + (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * Real.pi) := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [← ofReal_log_four_pi] at hre
  simp only [sub_re, add_re, one_re, div_ofNat_re, ofReal_re, re_ofNat] at hre
  linarith [zero_lt_one_add_half_eulerMascheroni_sub_half_log_four_pi]

/-- Non-vacuity witness: the Riemann zeta function has at least one nontrivial zero in the critical
strip, deduced immediately from strict positivity of `∑_ρ Re(ρ⁻¹)`. -/
theorem nonempty_zetaZeroIdx : Nonempty ZetaZeroIdx := by
  by_contra h
  have : IsEmpty ZetaZeroIdx := not_nonempty_iff.mp h
  have h0 : ∑' i : ZetaZeroIdx, ((zetaZeroVal i)⁻¹).re = 0 := tsum_empty
  rw [tsum_re_inv_zetaZeroVal] at h0
  linarith [zero_lt_one_add_half_eulerMascheroni_sub_half_log_four_pi]

end Complex
