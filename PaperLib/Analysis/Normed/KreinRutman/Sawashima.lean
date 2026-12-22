/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.SemiNonSupporting
public import PaperLib.Analysis.Spectral.CompactPerturbation

import PaperLib.Analysis.Spectral.CompactInvariance
import PaperLib.Analysis.Spectral.HilbertInertia
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.Analysis.Normed.Operator.Compact.Restriction
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Sawashima's Spectral Characterization of Semi-Non-Supporting Operators

Building on `PaperLib.Analysis.Normed.KreinRutman.SemiNonSupporting`, this module proves
Sawashima (1965) Theorem 2 (in its repaired formulation with cone preservation, non-support
points, and one-dimensional primal/dual eigenspaces) for compact and finite-dimensional
operators on real Banach spaces with a total cone:

1. **Forward implication (`spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact`)**:
   for a compact semi-non-supporting operator `T` on a total cone `K` with
   `r = gelfandRadius T > 0`, `(r : ℂ)` is a simple spectral pole of `T.complexify`,
   `HasAscent T.complexify (r : ℂ) 1`,
   `genEigenspace T.toLinearMap r 2 = eigenspace T.toLinearMap r`, `T` admits a non-support
   eigenvector `u` spanning `eigenspace T.toLinearMap r`, and `precomp ℝ T` admits a strictly
   positive dual eigenvector `φ` spanning `eigenspace (precomp ℝ T).toLinearMap r`.
2. **Backward implication (`ContinuousLinearMap.isSemiNonSupportingOp_of_isSimpleSpectralPole`)**:
   cone preservation together with `r > 0`, a simple spectral pole at `(r : ℂ)`, a
   one-dimensional non-support primal eigenspace, and a strictly positive dual eigenvector implies
   `IsSemiNonSupportingOp K T`.
3. **Equivalences**:
   - `ContinuousLinearMap.isSemiNonSupportingOp_iff_of_isCompactOperator` (compact operators with
     `r > 0`).
   - `ContinuousLinearMap.isSemiNonSupportingOp_iff_of_finiteDimensional` (finite-dimensional
     spaces without assuming `r > 0`).
4. **Sharpness witness**: `ContinuousLinearMap.sawashima_not_mapsTo_finTwo_witness` shows that
   omitting `MapsTo T K K` in the backward implication fails even for `2 × 2` matrices satisfying
   all remaining hypotheses.

## Main declarations

* `ContinuousLinearMap.spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact`
* `ContinuousLinearMap.isSemiNonSupportingOp_of_isSimpleSpectralPole`
* `ContinuousLinearMap.isSemiNonSupportingOp_iff_of_isCompactOperator`
* `ContinuousLinearMap.isSemiNonSupportingOp_iff_of_finiteDimensional`
* `ContinuousLinearMap.sawashima_not_mapsTo_finTwo_witness`

## References

* Alberto Cabada, Paula Cambeses-Franco, *Second order periodic boundary value problems with
  reflection and piecewise constant arguments*, arXiv:2601.13291 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace ContinuousLinearMap

/-! ### Part 1: Riesz projection positivity and eigenspace one-dimensionality helpers -/

section SawashimaHelpers

private lemma real_riesz_projection_mapsTo_and_ascent_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hSNS : IsSemiNonSupportingOp K T) (hr : 0 < gelfandRadius T)
    {φ : StrongDual ℝ E} (hφ_strict : IsStrictlyPositiveFunctional K φ)
    (hTφ : ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ) :
    HasAscent T (gelfandRadius T) 1 ∧
      ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute P T ∧ MapsTo P K K ∧
        P.range = Module.End.eigenspace T.toLinearMap (gelfandRadius T) := by
  set r : ℝ := gelfandRadius T
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT hr.ne'
  have hα_pos : 1 ≤ α := by
    by_contra hlt
    push Not at hlt
    have hα0 : α = 0 := by omega
    subst hα0
    obtain ⟨u, huK, hu_ne, hTu⟩ := kreinRutman_totalCone hK hT hSNS.mapsTo hr |>.1
    have hu_mem : u ∈ iteratedKernel T r 1 := by
      rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply, hTu, sub_self]
    rw [hα.1, iteratedKernel_zero, Submodule.mem_bot] at hu_mem
    exact hu_ne hu_mem
  obtain ⟨P, -, hP, hcomm, hP_range, hP_ker, -, -⟩ :=
    exists_rieszProjection_and_spectralGap_of_isCompactOperator hT hr.ne' hα
  have hPP : ∀ y : E, P (P y) = P y := fun y ↦
    (mul_apply_eq_comp P P y).symm.trans (DFunLike.congr_fun hP.eq y)
  obtain ⟨p, hp_stab, -, hc, _, hN_inv, -, hU⟩ :=
    hT.exists_stable_ker_range_restrictions_sub_smul hr.ne'
  let A : E →L[ℝ] E := T - r • (1 : E →L[ℝ] E)
  let N : Submodule ℝ E := P.ker
  have : CompleteSpace N := P.isClosed_ker.completeSpace_coe
  have hTN_inv : ∀ w ∈ N, T w ∈ N := fun w hw ↦ by
    change P (T w) = 0
    have heq := DFunLike.congr_fun hcomm.eq w
    change P (T w) = T (P w) at heq
    rw [heq, show P w = 0 from hw, map_zero]
  let T_N : N →L[ℝ] N := T.restrict hTN_inv
  have hN_eq_range_p : N = LinearMap.range ((A : E →ₗ[ℝ] E) ^ p) := by
    have hα_le_p : α ≤ p := by
      by_contra hlt
      have hp_lt : p < α := Nat.lt_of_not_ge hlt
      have hker_eq : ∀ k : ℕ,
          iteratedKernel T r k = LinearMap.ker ((A : E →ₗ[ℝ] E) ^ k) := fun k ↦ by
        rw [iteratedKernel_def]
        have hshift : shiftedCLM T r ^ k = (-1 : ℝ) ^ k • A ^ k := by
          rw [show shiftedCLM T r = (-1 : ℝ) • A by ext x; simp [A, shiftedCLM_apply], smul_pow]
        rw [hshift, toLinearMap_smul, toLinearMap_pow,
          LinearMap.ker_smul _ _ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))]
      exact (hα.2 p hp_lt).ne' (by rw [hker_eq, hker_eq]; exact (hp_stab (p + 1) (Nat.le_succ p)).1)
    have hshift_N : N = LinearMap.range ((A : E →ₗ[ℝ] E) ^ α) := by
      change P.ker = _
      rw [hP_ker]
      have hshift : shiftedCLM T r ^ α = (-1 : ℝ) ^ α • A ^ α := by
        rw [show shiftedCLM T r = (-1 : ℝ) • A by ext x; simp [A, shiftedCLM_apply], smul_pow]
      rw [hshift, toLinearMap_smul, toLinearMap_pow,
        LinearMap.range_smul _ _ (pow_ne_zero α (neg_ne_zero.mpr one_ne_zero))]
    rw [hshift_N]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hsum :
          x ∈ LinearMap.ker ((A : E →ₗ[ℝ] E) ^ p) ⊔ LinearMap.range ((A : E →ₗ[ℝ] E) ^ p) := by
        rw [hc.isCompl.codisjoint.eq_top]; trivial
      obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hsum
      have hm0 : ((A : E →ₗ[ℝ] E) ^ α) m = 0 := by
        have hm' : m ∈ iteratedKernel T r p := by
          rw [iteratedKernel_def]
          have hshift : shiftedCLM T r ^ p = (-1 : ℝ) ^ p • A ^ p := by
            rw [show shiftedCLM T r = (-1 : ℝ) • A by ext x; simp [A, shiftedCLM_apply], smul_pow]
          rw [hshift, toLinearMap_smul, toLinearMap_pow,
            LinearMap.ker_smul _ _ (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero))]
          exact hm
        rw [hα.iteratedKernel_eq_of_le hα_le_p] at hm'
        have hshift : shiftedCLM T r ^ α = (-1 : ℝ) ^ α • A ^ α := by
          rw [show shiftedCLM T r = (-1 : ℝ) • A by ext x; simp [A, shiftedCLM_apply], smul_pow]
        have hm'' := hm'
        rw [mem_iteratedKernel_iff, hshift, smul_apply, smul_eq_zero] at hm''
        have hm0' : (A ^ α) m = 0 :=
          hm''.resolve_left (pow_ne_zero α (neg_ne_zero.mpr one_ne_zero))
        rw [← toLinearMap_pow]
        exact hm0'
      have hn_ran : ((A : E →ₗ[ℝ] E) ^ α) n ∈ LinearMap.range ((A : E →ₗ[ℝ] E) ^ p) := by
        have hpow_inv : ∀ k : ℕ, ∀ w ∈ LinearMap.range ((A : E →ₗ[ℝ] E) ^ p),
            ((A : E →ₗ[ℝ] E) ^ k) w ∈ LinearMap.range ((A : E →ₗ[ℝ] E) ^ p) := fun k ↦ by
          induction k with
          | zero => exact fun _ hw ↦ by simpa using hw
          | succ k ih =>
            intro w hw
            rw [pow_succ', mul_apply_eq_comp]
            exact hN_inv _ (ih w hw)
        exact hpow_inv α n hn
      rw [map_add, hm0, zero_add]
      exact hn_ran
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hα_le_p
      exact ⟨((A : E →ₗ[ℝ] E) ^ d) x, by rw [hd, pow_add, mul_apply_eq_comp]⟩
  have hr_resN : r ∈ _root_.resolventSet ℝ T_N := by
    have hunit_neg : IsUnit (T_N - r • (1 : N →L[ℝ] N)) := by
      let e : N ≃L[ℝ] LinearMap.range ((A : E →ₗ[ℝ] E) ^ p) :=
        { toLinearEquiv := LinearEquiv.ofEq N _ hN_eq_range_p
          continuous_toFun := continuous_induced_rng.mpr continuous_subtypeVal
          continuous_invFun := continuous_induced_rng.mpr continuous_subtypeVal }
      have hconj :
          T_N - r • (1 : N →L[ℝ] N) = e.symm.conjContinuousAlgEquiv (A.restrict hN_inv) := by
        ext ⟨w, hw⟩
        rfl
      rw [hconj]
      exact hU.map e.symm.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom
    have hneg : algebraMap ℝ (N →L[ℝ] N) r - T_N = -(T_N - r • (1 : N →L[ℝ] N)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    rw [resolventSet, Set.mem_ofPred_eq, hneg]
    exact hunit_neg.neg
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_resolventSet ℝ T_N) r hr_resN
  let D : E →L[ℝ] E := A ∘L P
  have hDP : D ∘L P = D := by ext x; simp [D, comp_apply, hPP x]
  have hPD : P ∘L D = D := by
    ext x
    have hc := DFunLike.congr_fun hcomm.eq (P x)
    change P (T (P x)) = T (P (P x)) at hc
    simp only [D, comp_apply, A, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      hc, hPP x]
  have hD_pow_zero : D ^ α = 0 := by
    ext x
    have hpow : ∀ k : ℕ, 1 ≤ k → (D ^ k) x = (A ^ k) (P x) := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [D]
        · rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih (by omega)]
          change A (P ((A ^ k) (P x))) = A ((A ^ k) (P x))
          have hP_A : ∀ m : ℕ, P ((A ^ m) (P x)) = (A ^ m) (P x) := fun m ↦ by
            induction m with
            | zero => simp [hPP x]
            | succ m ihm =>
              rw [pow_succ', mul_apply_eq_comp]
              have hc : P (A ((A ^ m) (P x))) = A (P ((A ^ m) (P x))) := by
                have hcT := DFunLike.congr_fun hcomm.eq ((A ^ m) (P x))
                change P (T _) = T (P _) at hcT
                simp [A, map_sub, map_smul, hcT]
              rw [hc, ihm]
          rw [hP_A k]
    rw [hpow α hα_pos, zero_apply]
    have hmem : P x ∈ generalizedEigenspace T r α := hP_range ▸ ⟨x, rfl⟩
    have hshift : shiftedCLM T r ^ α = (-1 : ℝ) ^ α • A ^ α := by
      rw [show shiftedCLM T r = (-1 : ℝ) • A by ext y; simp [A, shiftedCLM_apply], smul_pow]
    rw [mem_generalizedEigenspace_iff, hshift, smul_apply, smul_eq_zero] at hmem
    exact hmem.resolve_left (pow_ne_zero α (neg_ne_zero.mpr one_ne_zero))
  let Q_N : E →L[ℝ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    rw [map_sub, hPP x, sub_self]
  let Φ : (N →L[ℝ] N) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E N E N.subtypeL).comp
      ((ContinuousLinearMap.compL ℝ E N N).flip Q_N)
  let H : ℝ → (E →L[ℝ] E) := fun z ↦ Φ (_root_.resolvent T_N z)
  have hH_cont : ContinuousAt H r :=
    Φ.continuous.continuousAt.comp
      (spectrum.hasDerivAt_resolvent_const_left hr_resN).continuousAt
  have hR_eq : ∀ z ∈ Set.Ioo r (r + δ),
      _root_.resolvent T z =
        (∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ (k + 1)) • ((D ^ k) ∘L P)) + H z := by
    intro z hz
    have hz_gt : r < z := hz.1
    have hz_ball : z ∈ Metric.ball r δ := by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2]
    have hz_resN : z ∈ _root_.resolventSet ℝ T_N := hδ_sub hz_ball
    have hz_resT : z ∈ _root_.resolventSet ℝ T :=
      (resolvent_eq_tsum_of_gelfandRadius_lt (by simpa [abs_of_pos (hr.trans hz_gt)] using hz_gt)).1
    let RP : E →L[ℝ] E := ∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ (k + 1)) • ((D ^ k) ∘L P)
    have hcomm_D : Commute D P := hDP.trans hPD.symm
    have hmul_RP : (algebraMap ℝ (E →L[ℝ] E) z - T) * RP = P := by
      have hzT_P : (algebraMap ℝ (E →L[ℝ] E) z - T) * P = (z - r) • P - D := by
        ext x
        simp [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, D, A, sub_smul]
      have hterm : (algebraMap ℝ (E →L[ℝ] E) z - T) * RP =
          (∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ k) • (D ^ k * P)) -
          (∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ (k + 1)) • (D ^ (k + 1) * P)) := by
        simp only [RP, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcomp_assoc : (algebraMap ℝ (E →L[ℝ] E) z - T) * ((D ^ k) ∘L P) =
            ((algebraMap ℝ (E →L[ℝ] E) z - T) * P) * D ^ k := by
          change _ * (D ^ k * P) = _
          rw [(hcomm_D.pow_left k).eq, ← mul_assoc]
        have hDP_pow : D * D ^ k = D ^ (k + 1) * P := by
          rw [← pow_succ', pow_succ, mul_assoc, show D * P = D from hDP]
        rw [mul_smul_comm, hcomp_assoc, hzT_P, sub_mul, smul_mul_assoc, smul_sub, smul_smul,
          pow_succ, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz_gt.ne'), mul_one,
          (hcomm_D.pow_left k).eq, hDP_pow]
      rw [hterm]
      have htel : (∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ k) • (D ^ k * P)) -
          (∑ k ∈ Finset.range α, ((z - r)⁻¹ ^ (k + 1)) • (D ^ (k + 1) * P)) =
          ((z - r)⁻¹ ^ 0) • (D ^ 0 * P) - ((z - r)⁻¹ ^ α) • (D ^ α * P) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_range_sub' (fun k ↦ ((z - r)⁻¹ ^ k) • (D ^ k * P)) α
      rw [htel, pow_zero, pow_zero, one_smul, one_mul, hD_pow_zero, zero_mul, smul_zero, sub_zero]
    have hmul_RN : (algebraMap ℝ (E →L[ℝ] E) z - T) * H z = 1 - P := by
      ext x
      change z • (_root_.resolvent T_N z (Q_N x) : E) -
        T (_root_.resolvent T_N z (Q_N x) : E) = x - P x
      have hres_mul := DFunLike.congr_fun
        (Ring.mul_inverse_cancel (algebraMap ℝ (N →L[ℝ] N) z - T_N) hz_resN) (Q_N x)
      have hval := congrArg Subtype.val hres_mul
      simpa [Algebra.algebraMap_eq_smul_one, resolvent, T_N, Q_N] using hval
    have hinv_id : (algebraMap ℝ (E →L[ℝ] E) z - T) * (RP + H z) = 1 := by
      rw [mul_add, hmul_RP, hmul_RN, add_sub_cancel]
    have hunit_eq : _root_.resolvent T z * (algebraMap ℝ (E →L[ℝ] E) z - T) = 1 :=
      Ring.inverse_mul_cancel _ hz_resT
    calc _root_.resolvent T z = _root_.resolvent T z * 1 := (mul_one _).symm
      _ = _root_.resolvent T z * ((algebraMap ℝ (E →L[ℝ] E) z - T) * (RP + H z)) := by
          rw [hinv_id]
      _ = (_root_.resolvent T z * (algebraMap ℝ (E →L[ℝ] E) z - T)) * (RP + H z) := by
          rw [mul_assoc]
      _ = RP + H z := by rw [hunit_eq, one_mul]
  let B : E →L[ℝ] E := (D ^ (α - 1)) ∘L P
  have hB_lim : Tendsto (fun z : ℝ ↦ (z - r) ^ α • _root_.resolvent T z) (𝓝[>] r) (𝓝 B) := by
    have hev : (fun z : ℝ ↦ (z - r) ^ α • _root_.resolvent T z) =ᶠ[𝓝[>] r]
        fun z : ℝ ↦ (∑ k ∈ Finset.range α, ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P)) +
          (z - r) ^ α • H z := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : r < r + δ)] with z hz
      rw [hR_eq z hz, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < α := Finset.mem_range.mp hk
      have hne : z - r ≠ 0 := sub_ne_zero.mpr hz.1.ne'
      rw [smul_smul, inv_pow, ← zpow_natCast (z - r) α, ← zpow_natCast (z - r) (k + 1),
        ← zpow_neg, ← zpow_add₀ hne,
        show (α : ℤ) + -((k + 1 : ℕ) : ℤ) = ((α - (k + 1) : ℕ) : ℤ) by omega, zpow_natCast]
    refine Tendsto.congr' hev.symm ?_
    have hsum_lim : Tendsto (fun z : ℝ ↦
        ∑ k ∈ Finset.range α, ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P)) (𝓝[>] r) (𝓝 B) := by
      have hsplit : (fun z : ℝ ↦
          ∑ k ∈ Finset.range α, ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P)) =
          fun z : ℝ ↦ (∑ k ∈ Finset.range (α - 1),
            ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P)) + B := by
        ext z
        rw [← Nat.sub_add_cancel hα_pos, Finset.sum_range_succ, Nat.sub_add_cancel hα_pos,
          Nat.sub_self, pow_zero, one_smul]
      rw [hsplit]
      have h0 : Tendsto (fun z : ℝ ↦
          ∑ k ∈ Finset.range (α - 1), ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P))
          (𝓝[>] r) (𝓝 0) := by
        suffices ∀ s : Finset ℕ, s ⊆ Finset.range (α - 1) →
            Tendsto (fun z : ℝ ↦
              ∑ k ∈ s, ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P)) (𝓝[>] r) (𝓝 0) from
          this _ Subset.rfl
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hks ih =>
          have hk_lt : k < α - 1 := Finset.mem_range.mp (hs (Finset.mem_insert_self k s))
          have hpow_lim : Tendsto (fun z : ℝ ↦ (z - r) ^ (α - (k + 1))) (𝓝[>] r) (𝓝 0) := by
            have hc : ContinuousAt (fun z : ℝ ↦ (z - r) ^ (α - (k + 1))) r :=
              ((continuousAt_id.sub continuousAt_const).pow _)
            have h00 : (r - r) ^ (α - (k + 1)) = 0 := by rw [sub_self, zero_pow (by omega)]
            exact h00 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
          have hkt : Tendsto (fun z : ℝ ↦ ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P))
              (𝓝[>] r) (𝓝 0) := by simpa using hpow_lim.smul_const ((D ^ k) ∘L P)
          have hsum_eq :
              (fun z : ℝ ↦ ∑ j ∈ insert k s, ((z - r) ^ (α - (j + 1))) • ((D ^ j) ∘L P)) =
              fun z : ℝ ↦ ((z - r) ^ (α - (k + 1))) • ((D ^ k) ∘L P) +
                ∑ j ∈ s, ((z - r) ^ (α - (j + 1))) • ((D ^ j) ∘L P) :=
            funext fun z ↦ Finset.sum_insert hks
          rw [hsum_eq, ← zero_add (0 : E →L[ℝ] E)]
          exact hkt.add (ih (fun j hj ↦ hs (Finset.mem_insert_of_mem hj)))
      simpa [B] using h0.add tendsto_const_nhds
    have hH_lim : Tendsto (fun z : ℝ ↦ (z - r) ^ α • H z) (𝓝[>] r) (𝓝 0) := by
      have hpow_lim : Tendsto (fun z : ℝ ↦ (z - r) ^ α) (𝓝[>] r) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℝ ↦ (z - r) ^ α) r :=
          ((continuousAt_id.sub continuousAt_const).pow _)
        have h00 : (r - r) ^ α = 0 := by rw [sub_self, zero_pow (by omega)]
        exact h00 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hpow_lim.smul (hH_cont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using hsum_lim.add hH_lim
  have hB_maps : MapsTo B K K := fun x hxK ↦ by
    have heval : Tendsto (fun z : ℝ ↦ ((z - r) ^ α • _root_.resolvent T z) x)
        (𝓝[>] r) (𝓝 (B x)) :=
      ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto B).comp hB_lim
    refine hK.1.isClosed.mem_of_tendsto heval ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : r < r + δ)] with z hz
    have hz_pos : 0 < (z - r) ^ α := pow_pos (sub_pos.mpr hz.1) α
    exact hK.1.smul_mem hz_pos.le (resolvent_mapsTo_of_gelfandRadius_lt hK.1 hSNS.mapsTo hz.1 hxK)
  have hα_eq_one : α = 1 := by
    by_contra hne1
    have hα_ge2 : 2 ≤ α := by omega
    have hB_ne : B ≠ 0 := by
      intro hB0
      have hsub : iteratedKernel T r α ≤ iteratedKernel T r (α - 1) := by
        intro w hw
        have hwP : w ∈ P.range := by
          rw [hP_range, generalizedEigenspace_def]
          exact hw
        obtain ⟨x, rfl⟩ := hwP
        have hBx := DFunLike.congr_fun hB0 x
        dsimp only [B] at hBx
        have hpow_rw : (D ^ (α - 1)) ∘L P =
            (-1 : ℝ) ^ (α - 1) • ((shiftedCLM T r ^ (α - 1)) ∘L P) := by
          ext y
          have hP_pow : ∀ k : ℕ, 1 ≤ k → (D ^ k) (P y) =
              ((-1 : ℝ) ^ k) • (shiftedCLM T r ^ k) (P y) := fun k hk ↦ by
            induction k with
            | zero => omega
            | succ k ih =>
              rcases eq_or_ne k 0 with rfl | hk0
              · simp [D, A, shiftedCLM_apply, hPP y]
              · rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
                conv_rhs => rw [pow_succ', pow_succ', mul_apply_eq_comp]
                have hP_shift : P ((shiftedCLM T r ^ k) (P y)) = (shiftedCLM T r ^ k) (P y) := by
                  have hc : Commute P (shiftedCLM T r) :=
                    ((Commute.one_right P).smul_right r).sub_right hcomm
                  have := DFunLike.congr_fun (hc.pow_right k).eq (P y)
                  change P ((shiftedCLM T r ^ k) (P y)) = (shiftedCLM T r ^ k) (P (P y)) at this
                  rw [this, hPP y]
                change A (P (((-1 : ℝ) ^ k) • (shiftedCLM T r ^ k) (P y))) = _
                rw [map_smul, hP_shift, map_smul]
                have hA_eq : A ((shiftedCLM T r ^ k) (P y)) =
                    (-1 : ℝ) • shiftedCLM T r ((shiftedCLM T r ^ k) (P y)) := by
                  simp [A, shiftedCLM_apply]
                rw [hA_eq, smul_smul, mul_comm ((-1 : ℝ) ^ k)]
          exact hP_pow (α - 1) (by omega)
        rw [hpow_rw, smul_apply, comp_apply, zero_apply, smul_eq_zero] at hBx
        exact hBx.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      exact (hα.2 (α - 1) (by omega)).not_ge (by
        rw [show α - 1 + 1 = α by omega]; exact hsub)
    obtain ⟨x, hxK, hx_ne⟩ := hK.exists_mem_cone_apply_ne_zero hB_ne
    have hBx_pos : 0 < φ (B x) := hφ_strict.apply_pos (hB_maps hxK) hx_ne
    have hBx_zero : φ (B x) = 0 := by
      have hfactor : B x = A (((D ^ (α - 2)) ∘L P) x) := by
        have hpow_rw : D ^ (α - 1) = D * D ^ (α - 2) := by
          rw [show α - 1 = (α - 2) + 1 by omega, pow_succ']
        change (D ^ (α - 1)) (P x) = _
        rw [hpow_rw, mul_apply_eq_comp]
        change A (P ((D ^ (α - 2)) (P x))) = A ((D ^ (α - 2)) (P x))
        rcases eq_or_ne (α - 2) 0 with h0 | hne0
        · rw [h0]; simp [hPP x]
        · have hPD_pow : P ∘L D ^ (α - 2) = D ^ (α - 2) := by
            rw [show α - 2 = (α - 3) + 1 by omega, pow_succ']
            change P * (D * D ^ (α - 3)) = D * D ^ (α - 3)
            rw [← mul_assoc, show P * D = D from hPD]
          have := DFunLike.congr_fun hPD_pow (P x)
          exact congrArg A this
      rw [hfactor]
      have h := DFunLike.congr_fun hTφ (((D ^ (α - 2)) ∘L P) x)
      simp only [precomp_apply, comp_apply, smul_apply, smul_eq_mul] at h
      simp [A, sub_apply, map_sub, map_smul, smul_eq_mul, h]
    linarith
  refine ⟨hα_eq_one ▸ hα, P, hP, hcomm, ?_, ?_⟩
  · have hB_eq_P : B = P := by ext y; simp [B, hα_eq_one]
    exact hB_eq_P ▸ hB_maps
  · rw [hP_range, hα_eq_one, generalizedEigenspace_one_eq_eigenspace]

private lemma finiteDimensional_cone_eigenspace_eq_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hSNS : IsSemiNonSupportingOp K T) {r : ℝ} (hr : 0 < r)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hP_maps : MapsTo P K K)
    (hP_range : P.range = Module.End.eigenspace T.toLinearMap r)
    {u : E} (huK : u ∈ K) (hu_ne : u ≠ 0) (hTu : T u = r • u) :
    Module.End.eigenspace T.toLinearMap r = Submodule.span ℝ {u} := by
  let M : Submodule ℝ E := Module.End.eigenspace T.toLinearMap r
  have hM_fin : FiniteDimensional ℝ M := hT.finiteDimensional_eigenspace hr.ne'
  let K_M : Set M := {y : M | (y : E) ∈ K}
  have hK_M_closed : IsClosed K_M := hK.1.isClosed.preimage continuous_subtypeVal
  have hK_M_conv : Convex ℝ K_M := fun _ hx _ hy a b ha hb _ ↦
    hK.1.add_mem (hK.1.smul_mem ha hx) (hK.1.smul_mem hb hy)
  have hK_M_zero : (0 : M) ∈ K_M := hK.1.zero_mem
  have hK_M_smul : ∀ (c : ℝ), 0 ≤ c → ∀ y ∈ K_M, c • y ∈ K_M := fun c hc y hy ↦
    hK.1.smul_mem hc hy
  have hK_M_pointed : ∀ y ∈ K_M, -y ∈ K_M → y = 0 := fun y hy hny ↦
    Subtype.ext (hK.1.eq_zero_of_neg_mem hy hny)
  let P_M : E →L[ℝ] M := P.codRestrict M fun x ↦
    show P x ∈ Module.End.eigenspace T.toLinearMap r from hP_range ▸ ⟨x, rfl⟩
  have hP_M_self : ∀ y : M, P_M (y : E) = y := fun y ↦ by
    apply Subtype.ext
    have hy_ran : (y : E) ∈ P.range := hP_range.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy_ran
    change P (y : E) = y
    rw [← hx]
    exact (mul_apply_eq_comp P P x).symm.trans (DFunLike.congr_fun hP.eq x)
  have hspan_top : Submodule.span ℝ K_M = ⊤ := by
    let V : Submodule ℝ M := Submodule.span ℝ K_M
    have hV_closed : IsClosed (V : Set M) := V.isClosed_of_finiteDimensional
    have hsub : {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} ⊆ P_M ⁻¹' (V : Set M) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mem_preimage, SetLike.mem_coe, map_sub]
      exact V.sub_mem (Submodule.subset_span (hP_maps hx)) (Submodule.subset_span (hP_maps hy))
    have huniv : P_M ⁻¹' (V : Set M) = Set.univ :=
      Set.eq_univ_of_subset (closure_minimal hsub (hV_closed.preimage P_M.continuous))
        hK.dense_sub.closure_eq
    rw [eq_top_iff]
    intro y _
    have hy_mem : (y : E) ∈ P_M ⁻¹' (V : Set M) := huniv.symm ▸ Set.mem_univ (y : E)
    rwa [mem_preimage, hP_M_self y] at hy_mem
  have hK_M_int : (interior K_M).Nonempty := by
    have hle_top : ⊤ ≤ Submodule.span ℝ K_M := le_of_eq hspan_top.symm
    classical
    let b₀ := Module.Basis.ofSpan hle_top
    let _ : Fintype _ := @Fintype.ofFinite _ b₀.linearIndependent.finite
    have hb₀ : ∀ i, b₀ i ∈ K_M := fun i ↦
      Module.Basis.ofSpan_subset hle_top (Set.mem_range_self i)
    let e := b₀.equivFunL
    let V : Set M := ⋂ i, {w : M | (0 : ℝ) < b₀.equivFun w i}
    have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp e.continuous)
    have hpre_sub : V ⊆ K_M := by
      intro w hw
      rw [mem_iInter] at hw
      rw [← b₀.sum_equivFun w]
      have hsum_mem : ∀ s : Finset _, (∑ i ∈ s, b₀.equivFun w i • b₀ i) ∈ K_M := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hK_M_zero
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi]
          exact hK.1.add_mem (hK_M_smul _ (mem_ofPred.mp (hw i)).le (b₀ i) (hb₀ i)) ih
      exact hsum_mem Finset.univ
    have hsum_mem_V : (∑ i, b₀ i) ∈ V := by
      rw [mem_iInter]
      intro i
      change (0 : ℝ) < b₀.equivFun (∑ j, b₀ j) i
      simp only [map_sum, Module.Basis.equivFun_self, Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    exact ⟨∑ i, b₀ i, interior_maximal hpre_sub hV_open hsum_mem_V⟩
  have hnonzero_int : ∀ y ∈ K_M, y ≠ 0 → y ∈ interior K_M := by
    intro y hyK hy_ne
    by_contra hy_notInt
    obtain ⟨f, hf_ne, hf_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hK_M_conv hy_notInt hK_M_int
    have hfy0 : f y = 0 := by
      have h0 := hf_le 0 hK_M_zero
      have h2 := hf_le ((2 : ℝ) • y) (hK_M_smul 2 (by norm_num) y hyK)
      rw [map_zero] at h0
      rw [map_smul, smul_eq_mul] at h2
      linarith
    have hf_nonpos : ∀ a ∈ K_M, f a ≤ 0 := fun a ha ↦ by simpa [hfy0] using hf_le a ha
    let ψ : StrongDual ℝ E := (-f).comp P_M
    have hψK : ψ ∈ dualCone K := fun x hxK ↦ by
      change 0 ≤ -f (P_M x)
      exact neg_nonneg.mpr (hf_nonpos (P_M x) (hP_maps hxK))
    have hψ_ne : ψ ≠ 0 := by
      intro hψ0
      apply hf_ne
      ext z
      have hz := DFunLike.congr_fun hψ0 (z : E)
      simp only [ψ, ContinuousLinearMap.comp_apply, neg_apply, hP_M_self z, zero_apply,
        neg_eq_zero] at hz
      exact hz
    have hψy : ψ (y : E) = 0 := by
      change -f (P_M (y : E)) = 0
      rw [hP_M_self y, hfy0, neg_zero]
    have hy_eig : T (y : E) = r • (y : E) := Module.End.mem_eigenspace_iff.mp y.property
    have hy_coe_ne : (y : E) ≠ 0 := fun h0 ↦ hy_ne (Subtype.ext h0)
    have hy_ns := hSNS.nonSupportPoint_of_eigenvector hr hyK hy_coe_ne hy_eig
    linarith [hy_ns.dual_pos hψK hψ_ne]
  let u_M : M := ⟨u, Module.End.mem_eigenspace_iff.mpr hTu⟩
  have hu_M_ne : u_M ≠ 0 := fun h0 ↦ hu_ne (congrArg Subtype.val h0)
  have hu_M_int : u_M ∈ interior K_M := hnonzero_int u_M huK hu_M_ne
  have hcase : ∀ w : M, -w ∉ K_M → ∃ c : ℝ, w = c • u_M := by
    intro w hnw
    let S : Set ℝ := {t : ℝ | u_M - t • w ∈ K_M}
    have h0S : (0 : ℝ) ∈ S := by simpa [S, K_M, u_M] using huK
    have hS_bdd : BddAbove S := by
      by_contra hnot
      rw [bddAbove_def] at hnot
      push Not at hnot
      have hseq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) + 1 < t ∧ u_M - t • w ∈ K_M := fun n ↦ by
        obtain ⟨y, hyS, hgt⟩ := hnot ((n : ℝ) + 1)
        exact ⟨y, hgt, hyS⟩
      choose t ht_gt ht_mem using hseq
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ lt_trans (by positivity) (ht_gt n)
      have hdiv_mem : ∀ n : ℕ, (t n)⁻¹ • u_M - w ∈ K_M := fun n ↦ by
        have h := hK_M_smul (t n)⁻¹ (inv_nonneg.mpr (ht_pos n).le) _ (ht_mem n)
        rwa [smul_sub, inv_smul_smul₀ (ht_pos n).ne'] at h
      have ht_top : Tendsto t atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (ht_gt n).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n ↦ (t n)⁻¹ • u_M - w) atTop (𝓝 (-w)) := by
        have h0 : Tendsto (fun n ↦ (t n)⁻¹ • u_M) atTop (𝓝 (0 : M)) := by
          simpa using (tendsto_inv_atTop_zero.comp ht_top).smul_const u_M
        simpa using h0.sub tendsto_const_nhds
      exact hnw (hK_M_closed.mem_of_tendsto hlim (Eventually.of_forall hdiv_mem))
    let t₀ : ℝ := sSup S
    have ht₀_mem : u_M - t₀ • w ∈ K_M := by
      have hcl : t₀ ∈ closure S := csSup_mem_closure ⟨0, h0S⟩ hS_bdd
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨tn, htnS, htn_lim⟩ := hcl
      have hlim : Tendsto (fun n ↦ u_M - tn n • w) atTop (𝓝 (u_M - t₀ • w)) :=
        tendsto_const_nhds.sub (htn_lim.smul_const w)
      exact hK_M_closed.mem_of_tendsto hlim (Eventually.of_forall htnS)
    have ht₀_notInt : u_M - t₀ • w ∉ interior K_M := by
      intro hint
      obtain ⟨δ, hδ, hmem⟩ := exists_pos_smul_sub_mem_of_mem_interior hint w
      have hmem' : u_M - (t₀ + δ) • w ∈ K_M := by
        rw [add_smul, sub_add_eq_sub_sub]
        exact hmem
      have hle : t₀ + δ ≤ t₀ := le_csSup hS_bdd hmem'
      linarith
    have hdiff_zero : u_M - t₀ • w = 0 := by
      by_contra hne
      exact ht₀_notInt (hnonzero_int _ ht₀_mem hne)
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_zero] at hdiff_zero
      exact hu_M_ne hdiff_zero
    refine ⟨t₀⁻¹, ?_⟩
    have hu_eq : u_M = t₀ • w := sub_eq_zero.mp hdiff_zero
    rw [hu_eq, inv_smul_smul₀ ht₀_ne]
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    let v_M : M := ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
    by_cases hv0 : v_M = 0
    · exact ⟨0, by simpa using (congrArg Subtype.val hv0).symm⟩
    · by_cases hnv : -v_M ∉ K_M
      · obtain ⟨c, hc⟩ := hcase v_M hnv
        exact ⟨c, (congrArg Subtype.val hc).symm⟩
      · push Not at hnv
        have hv_notK : -(-v_M) ∉ K_M := by
          rw [neg_neg]
          exact fun hvK ↦ hv0 (hK_M_pointed v_M hvK hnv)
        obtain ⟨c, hc⟩ := hcase (-v_M) hv_notK
        have hc' : v_M = (-c) • u_M := by rw [neg_smul, ← hc, neg_neg]
        exact ⟨-c, (congrArg Subtype.val hc').symm⟩
  · rintro ⟨c, rfl⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, hTu, smul_comm]

end SawashimaHelpers

/-! ### Part 2: Sawashima (1965) Theorem 2 (repaired) -/

section SawashimaMain

/-- **Sawashima (1965) Theorem 2 (forward implication)**: let `K` be a total cone in a real
Banach space `E`, and let `T : E →L[ℝ] E` be a compact semi-non-supporting operator with
`r = gelfandRadius T > 0`. Then `(r : ℂ)` is a simple spectral pole of `T.complexify`,
`HasAscent T.complexify (r : ℂ) 1`, `genEigenspace T.toLinearMap r 2 = eigenspace T.toLinearMap r`,
`T` admits a non-support eigenvector `u` spanning `eigenspace T.toLinearMap r`, and
`precomp ℝ T` admits a strictly positive dual eigenvector `φ` spanning
`eigenspace (precomp ℝ T).toLinearMap r`. -/
theorem spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hSNS : IsSemiNonSupportingOp K T)
    (hr : 0 < gelfandRadius T) :
    LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤) (gelfandRadius T : ℂ) ∧
      HasAscent T.complexify (gelfandRadius T : ℂ) 1 ∧
      Module.End.genEigenspace T.toLinearMap (gelfandRadius T) 2 =
        Module.End.eigenspace T.toLinearMap (gelfandRadius T) ∧
      (∃ u : E, IsNonSupportPoint K u ∧ T u = gelfandRadius T • u ∧
        Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
      (∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
        ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ ∧
        Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap (gelfandRadius T) =
          Submodule.span ℝ {φ}) := by
  set r : ℝ := gelfandRadius T
  obtain ⟨⟨u, huK, hu_ne, hTu⟩, ⟨φ, hφK, hφ_ne, hTφ⟩⟩ :=
    kreinRutman_totalCone hK hT hSNS.mapsTo hr
  have hu_ns : IsNonSupportPoint K u :=
    hSNS.nonSupportPoint_of_eigenvector hr huK hu_ne hTu
  have hφ_strict : IsStrictlyPositiveFunctional K φ :=
    hSNS.strictlyPositiveFunctional_of_precomp_eigenvector hr hφK hφ_ne hTφ
  obtain ⟨hreal_ascent, P, hP, _, hP_maps, hP_range⟩ :=
    real_riesz_projection_mapsTo_and_ascent_one hK hT hSNS hr hφ_strict hTφ
  have heig_u : Module.End.eigenspace T.toLinearMap r = Submodule.span ℝ {u} :=
    finiteDimensional_cone_eigenspace_eq_span hK hT hSNS hr hP hP_maps hP_range huK hu_ne hTu
  have hgen2 : Module.End.genEigenspace T.toLinearMap r 2 =
      Module.End.eigenspace T.toLinearMap r := by
    have h2 : iteratedKernel T r 2 = iteratedKernel T r 1 := hreal_ascent.1
    rw [iteratedKernel_eq_genEigenspace, iteratedKernel_eq_genEigenspace] at h2
    simpa [Module.End.eigenspace_def] using h2
  have hfin_u : Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) = 1 := by
    rw [heig_u, finrank_span_singleton hu_ne]
  have heig_φ :
      Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap r =
        Submodule.span ℝ {φ} := by
    have hfin_pre :
        Module.finrank ℝ
          (Module.End.eigenspace
            (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).toLinearMap
            r) = 1 := by
      have h := finrank_iteratedKernel_precomp hT hr.ne' 1
      rw [iteratedKernel_eq_genEigenspace, iteratedKernel_eq_genEigenspace, Nat.cast_one,
        Module.End.genEigenspace_one, Module.End.genEigenspace_one,
        ← Module.End.eigenspace_def, ← Module.End.eigenspace_def] at h
      simpa [hfin_u] using h
    have _ : FiniteDimensional ℝ
        (Module.End.eigenspace
          (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).toLinearMap
          r) := by
      rw [Module.End.eigenspace_def, ← Module.End.genEigenspace_one, ← Nat.cast_one]
      exact hT.precomp.finiteDimensional_genEigenspace_nat hr.ne' 1
    have hle : Submodule.span ℝ {φ} ≤
        Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap r :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Module.End.mem_eigenspace_iff.mpr hTφ))
    exact (Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_singleton hφ_ne, hfin_pre])).symm
  have hC_ascent : HasAscent T.complexify (r : ℂ) 1 := by
    have hkerC : ∀ k : ℕ, Module.finrank ℂ (iteratedKernel T.complexify (r : ℂ) k) =
        Module.finrank ℝ (iteratedKernel T r k) := fun k ↦ by
      rw [iteratedKernel_eq_genEigenspace, iteratedKernel_eq_genEigenspace]
      simpa using finrank_genEigenspace_complexify_ofReal T r k
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT.complexify
      (Complex.ofReal_ne_zero.mpr hr.ne')
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT hr.ne'
    have hstep : ∀ k : ℕ,
        iteratedKernel T.complexify (r : ℂ) (k + 1) = iteratedKernel T.complexify (r : ℂ) k ↔
          iteratedKernel T r (k + 1) = iteratedKernel T r k := fun k ↦
      ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq (iteratedKernel_mono T r (Nat.le_succ k))
          (by rw [← hkerC k, ← hkerC (k + 1), h])).symm,
       fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (iteratedKernel_mono T.complexify (r : ℂ) (Nat.le_succ k))
          (by rw [hkerC k, hkerC (k + 1), h])).symm⟩
    rw [hasAscent_iff] at hreal_ascent ⊢
    exact ⟨(hstep 1).mpr hreal_ascent.1, fun k hk ↦ mt (hstep k).mp (hreal_ascent.2 k hk)⟩
  have hr_spec : (r : ℂ) ∈ spectrum ℂ T.complexify := by
    rw [ofReal_mem_spectrum_complexify_iff]
    exact (hT.hasEigenvalue_iff_mem_spectrum hr.ne').mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hTu, hu_ne⟩))
  have hsp : LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤) (r : ℂ) :=
    (ContinuousLinearMap.isSimpleSpectralPole_of_hasAscent_one hT.complexify
      (Complex.ofReal_ne_zero.mpr hr.ne') hr_spec hC_ascent).1
  exact ⟨hsp, hC_ascent, hgen2, ⟨u, hu_ns, hTu, heig_u⟩, ⟨φ, hφ_strict, hTφ, heig_φ⟩⟩

/-- **Sawashima (1965) Theorem 2 (backward implication)**: if `T : E →L[ℝ] E` on a real Banach
space preserves `K`, has `r = gelfandRadius T > 0` as a simple spectral pole of `T.complexify`,
admits a non-support point `u` spanning `eigenspace T.toLinearMap r`, and admits a strictly
positive dual eigenvector `φ` for `r`, then `T` is semi-non-supporting with respect to `K`. -/
theorem isSemiNonSupportingOp_of_isSimpleSpectralPole {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} {T : E →L[ℝ] E} (hpos : MapsTo T K K)
    (hr : 0 < gelfandRadius T)
    (hsp : LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
      (gelfandRadius T : ℂ))
    (hu : ∃ u : E, IsNonSupportPoint K u ∧
      Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u})
    (hφ : ∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
      ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ) :
    IsSemiNonSupportingOp K T := by
  set r : ℝ := gelfandRadius T
  obtain ⟨u, hu_ns, heig⟩ := hu
  obtain ⟨φ, hφ_sp, hTφ⟩ := hφ
  set A := T.complexify.toLinearMap.toPMap ⊤
  set P := A.pointRieszProjection (r : ℂ)
  have hP_ne : P ≠ 0 := LinearPMap.pointRieszProjection_ne_zero hsp.isIsolated
  have hu_ne : u ≠ 0 := by
    intro hu0
    have heig_bot : Module.End.eigenspace T.toLinearMap r = ⊥ := by
      rw [heig, hu0, Submodule.span_singleton_eq_bot.mpr rfl]
    apply hP_ne
    apply ContinuousLinearMap.ext
    intro z
    have hPz_eig : P z ∈ Module.End.eigenspace T.complexify.toLinearMap (r : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (hsp.apply_pointRieszProjection z)
    rw [mem_eigenspace_complexify_ofReal_iff, heig_bot, Submodule.mem_bot,
      Submodule.mem_bot] at hPz_eig
    apply TauCeti.Complexification.ext
    · simpa using hPz_eig.1
    · simpa using hPz_eig.2
  have hTu : T u = r • u :=
    Module.End.mem_eigenspace_iff.mp (heig ▸ Submodule.subset_span (mem_singleton u))
  have hφu_pos : 0 < φ u := hφ_sp.apply_pos hu_ns.mem_cone hu_ne
  obtain ⟨δ, hδ, hiso⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hsp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ :=
    LinearPMap.exists_analyticOnNhd_resolvent_eq_simplePole hsp hδ hiso
  have hre_res_eq : ∀ (z : ℝ) (hz : r < z) (y : E),
      (z : ℂ) ∈ A.continuousResolventSet ∧
        (A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re = _root_.resolvent T z y := by
    intro z hz y
    have hz_norm : gelfandRadius T.complexify < ‖(z : ℂ)‖ := by
      rw [gelfandRadius_complexify, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans hz)]
      exact hz
    have hz_resC : (z : ℂ) ∈ _root_.resolventSet ℂ T.complexify :=
      (resolvent_eq_tsum_of_gelfandRadius_lt hz_norm).1
    have hz_resA : (z : ℂ) ∈ A.continuousResolventSet :=
      (ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff T.complexify (z : ℂ)).mpr
        hz_resC
    have hz_resR : z ∈ _root_.resolventSet ℝ T :=
      (resolvent_eq_tsum_of_gelfandRadius_lt
        (by simpa [Real.norm_eq_abs, abs_of_pos (hr.trans hz)] using hz)).1
    refine ⟨hz_resA, ?_⟩
    have hsmul_sub : (z : ℂ) • A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y) -
        T.complexify (A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)) =
        TauCeti.Complexification.ofReal y :=
      LinearPMap.smul_sub_apply_resolvent hz_resA (TauCeti.Complexification.ofReal y)
    have hre := congrArg TauCeti.Complexification.re hsmul_sub
    rw [TauCeti.Complexification.sub_re, Complex.coe_smul,
      TauCeti.Complexification.real_smul_re,
      ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.ofReal_re] at hre
    have hmul := DFunLike.congr_fun (Ring.inverse_mul_cancel (algebraMap ℝ (E →L[ℝ] E) z - T)
      hz_resR) ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re)
    simpa [Algebra.algebraMap_eq_smul_one, resolvent, hre] using hmul.symm
  have hP_re : ∀ y : E, (P (TauCeti.Complexification.ofReal y)).re = (φ y / φ u) • u := by
    intro y
    have hPy_eig : (P (TauCeti.Complexification.ofReal y)).re ∈
        Module.End.eigenspace T.toLinearMap r := by
      have hC : P (TauCeti.Complexification.ofReal y) ∈
          Module.End.eigenspace T.complexify.toLinearMap (r : ℂ) :=
        Module.End.mem_eigenspace_iff.mpr (hsp.apply_pointRieszProjection _)
      exact ((mem_eigenspace_complexify_ofReal_iff T r _).mp hC).1
    rw [heig, Submodule.mem_span_singleton] at hPy_eig
    obtain ⟨c, hc⟩ := hPy_eig
    have hc_eq : c = φ y / φ u := by
      have hφ_lim : Tendsto (fun z : ℝ ↦
          (z - r) * φ ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re))
          (𝓝[>] r) (𝓝 (φ ((P (TauCeti.Complexification.ofReal y)).re))) := by
        have hev : (fun z : ℝ ↦
            (z - r) * φ ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re)) =ᶠ[𝓝[>] r]
            fun z : ℝ ↦ φ ((P (TauCeti.Complexification.ofReal y)).re) +
              (z - r) * φ ((H (z : ℂ) (TauCeti.Complexification.ofReal y)).re) := by
          filter_upwards [Ioo_mem_nhdsGT (by linarith : r < r + δ)] with z hz
          have hz_mem : (z : ℂ) ∈ Metric.ball (r : ℂ) δ \ {(r : ℂ)} := by
            refine ⟨?_, fun h ↦ hz.1.ne' (Complex.ofReal_injective h)⟩
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz.1)]
            linarith [hz.2]
          have hdec := congrArg (fun L ↦ (L (TauCeti.Complexification.ofReal y)).re)
            (hdecomp (z : ℂ) hz_mem)
          simp only [add_apply, smul_apply, TauCeti.Complexification.add_re] at hdec
          have hinv_re : (((z : ℂ) - (r : ℂ))⁻¹ • P (TauCeti.Complexification.ofReal y)).re =
              (z - r)⁻¹ • (P (TauCeti.Complexification.ofReal y)).re := by
            rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.coe_smul,
              TauCeti.Complexification.real_smul_re]
          rw [hdec, hinv_re, map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc,
            mul_inv_cancel₀ (sub_ne_zero.mpr hz.1.ne'), one_mul]
        refine Tendsto.congr' hev.symm ?_
        have hH_cont : ContinuousAt (fun z : ℝ ↦
            (z - r) * φ ((H (z : ℂ) (TauCeti.Complexification.ofReal y)).re)) r := by
          have hH0 : ContinuousAt (fun z : ℝ ↦
              H (z : ℂ) (TauCeti.Complexification.ofReal y)) r :=
            ((ContinuousLinearMap.apply ℂ _ _).continuous.continuousAt.comp
              ((hH (r : ℂ) (Metric.mem_ball_self hδ)).continuousAt.comp
                Complex.continuous_ofReal.continuousAt))
          have hre_cont : ContinuousAt (fun z : ℝ ↦
              (H (z : ℂ) (TauCeti.Complexification.ofReal y)).re) r := by
            have hre0 := (TauCeti.Complexification.reCLM E).continuous.continuousAt.comp hH0
            simpa only [Function.comp_def, TauCeti.Complexification.reCLM_apply] using hre0
          exact (continuousAt_id.sub continuousAt_const).mul
            (φ.continuous.continuousAt.comp hre_cont)
        have hH_lim : Tendsto (fun z : ℝ ↦
            (z - r) * φ ((H (z : ℂ) (TauCeti.Complexification.ofReal y)).re))
            (𝓝[>] r) (𝓝 0) := by
          simpa using hH_cont.tendsto.mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add hH_lim
      have hφ_const : (fun z : ℝ ↦
          (z - r) * φ ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re)) =ᶠ[𝓝[>] r]
          fun _ ↦ φ y := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : r < z)
        obtain ⟨hz_resA, _⟩ := hre_res_eq z hz y
        have hsmul_sub : (z : ℂ) • A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y) -
            T.complexify (A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)) =
            TauCeti.Complexification.ofReal y :=
          LinearPMap.smul_sub_apply_resolvent hz_resA (TauCeti.Complexification.ofReal y)
        have hsmul := congrArg TauCeti.Complexification.re hsmul_sub
        rw [TauCeti.Complexification.sub_re, Complex.coe_smul,
          TauCeti.Complexification.real_smul_re,
          ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.ofReal_re] at hsmul
        have hφ_eval := congrArg φ hsmul
        have hpre := DFunLike.congr_fun hTφ
          ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal y)).re)
        simp only [precomp_apply, comp_apply, smul_apply, smul_eq_mul] at hpre
        rw [map_sub, map_smul, smul_eq_mul, hpre] at hφ_eval
        linarith
      have hφP_eq : φ ((P (TauCeti.Complexification.ofReal y)).re) = φ y :=
        tendsto_nhds_unique hφ_lim (tendsto_const_nhds.congr' hφ_const.symm)
      rw [← hc, map_smul, smul_eq_mul] at hφP_eq
      exact (eq_div_iff hφu_pos.ne').mpr hφP_eq
    rw [← hc, hc_eq]
  rw [isSemiNonSupportingOp_iff]
  refine ⟨hpos, fun x hxK hx_ne f hfK hf_ne ↦ ?_⟩
  have hφTx : 0 < φ (T x) := by
    have h := DFunLike.congr_fun hTφ x
    simp only [precomp_apply, comp_apply, smul_apply, smul_eq_mul] at h
    rw [h]
    exact mul_pos hr (hφ_sp.apply_pos hxK hx_ne)
  have hfu : 0 < f u := hu_ns.dual_pos hfK hf_ne
  have hf_lim : Tendsto (fun z : ℝ ↦
      (z - r) * f ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re))
      (𝓝[>] r) (𝓝 ((φ (T x) / φ u) * f u)) := by
    have hev : (fun z : ℝ ↦
        (z - r) * f ((A.resolvent (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re)) =ᶠ[𝓝[>] r]
        fun z : ℝ ↦ f ((P (TauCeti.Complexification.ofReal (T x))).re) +
          (z - r) * f ((H (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re) := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : r < r + δ)] with z hz
      have hz_mem : (z : ℂ) ∈ Metric.ball (r : ℂ) δ \ {(r : ℂ)} := by
        refine ⟨?_, fun h ↦ hz.1.ne' (Complex.ofReal_injective h)⟩
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2]
      have hdec := congrArg (fun L ↦ (L (TauCeti.Complexification.ofReal (T x))).re)
        (hdecomp (z : ℂ) hz_mem)
      simp only [add_apply, smul_apply, TauCeti.Complexification.add_re] at hdec
      have hinv_re : (((z : ℂ) - (r : ℂ))⁻¹ • P (TauCeti.Complexification.ofReal (T x))).re =
          (z - r)⁻¹ • (P (TauCeti.Complexification.ofReal (T x))).re := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.coe_smul,
          TauCeti.Complexification.real_smul_re]
      rw [hdec, hinv_re, map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hz.1.ne'), one_mul]
    refine Tendsto.congr' hev.symm ?_
    have hH_cont : ContinuousAt (fun z : ℝ ↦
        (z - r) * f ((H (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re)) r := by
      have hH0 : ContinuousAt (fun z : ℝ ↦
          H (z : ℂ) (TauCeti.Complexification.ofReal (T x))) r :=
        ((ContinuousLinearMap.apply ℂ _ _).continuous.continuousAt.comp
          ((hH (r : ℂ) (Metric.mem_ball_self hδ)).continuousAt.comp
            Complex.continuous_ofReal.continuousAt))
      have hre_cont : ContinuousAt (fun z : ℝ ↦
          (H (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re) r := by
        have hre0 := (TauCeti.Complexification.reCLM E).continuous.continuousAt.comp hH0
        simpa only [Function.comp_def, TauCeti.Complexification.reCLM_apply] using hre0
      exact (continuousAt_id.sub continuousAt_const).mul
        (f.continuous.continuousAt.comp hre_cont)
    have hH_lim : Tendsto (fun z : ℝ ↦
        (z - r) * f ((H (z : ℂ) (TauCeti.Complexification.ofReal (T x))).re))
        (𝓝[>] r) (𝓝 0) := by
      simpa using hH_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hconst : f ((P (TauCeti.Complexification.ofReal (T x))).re) = (φ (T x) / φ u) * f u := by
      rw [hP_re (T x), map_smul, smul_eq_mul]
    rw [← hconst]
    simpa using tendsto_const_nhds.add hH_lim
  have htarget_pos : 0 < (φ (T x) / φ u) * f u := mul_pos (div_pos hφTx hφu_pos) hfu
  obtain ⟨z, hz_pos, hz_gt⟩ :=
    ((hf_lim.eventually (eventually_gt_nhds htarget_pos)).and self_mem_nhdsWithin).exists
  have hf_res_pos : 0 < f (_root_.resolvent T z (T x)) := by
    rw [← (hre_res_eq z hz_gt (T x)).2]
    exact pos_of_mul_pos_right hz_pos (sub_pos.mpr hz_gt).le
  obtain ⟨_, hsum⟩ := resolvent_eq_tsum_of_gelfandRadius_lt (T := T) (z := z)
    (by rw [Real.norm_eq_abs, abs_of_pos (hr.trans hz_gt)]; exact hz_gt)
  have hf_sum : HasSum (fun n : ℕ ↦ z⁻¹ ^ (n + 1) * f ((T ^ (n + 1)) x))
      (f (_root_.resolvent T z (T x))) := by
    have h1 := hsum.map (f.comp (ContinuousLinearMap.apply ℝ E (T x)))
      (f.continuous.comp (ContinuousLinearMap.apply ℝ E (T x)).continuous)
    refine h1.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul, pow_succ,
      mul_apply_eq_comp]
  by_contra hnone
  push Not at hnone
  have hle0 : f (_root_.resolvent T z (T x)) ≤ 0 := by
    rw [← hf_sum.tsum_eq]
    exact tsum_nonpos fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (inv_nonneg.mpr (hr.trans hz_gt).le) (n + 1)) (hnone (n + 1) (Nat.succ_pos n))
  linarith

/-- **Sawashima (1965) Theorem 2 (full equivalence for compact operators with `r > 0`)**:
for a compact cone-preserving operator `T` on a real Banach space with a total cone `K` and
`r = gelfandRadius T > 0`, `T` is semi-non-supporting if and only if `(r : ℂ)` is a simple
spectral pole of `T.complexify`, `eigenspace T.toLinearMap r` is spanned by a non-support point
of `K`, and `eigenspace (precomp ℝ T).toLinearMap r` is spanned by a strictly positive
functional on `K`. -/
theorem isSemiNonSupportingOp_iff_of_isCompactOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hpos : MapsTo T K K) (hr : 0 < gelfandRadius T) :
    IsSemiNonSupportingOp K T ↔
      LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
        (gelfandRadius T : ℂ) ∧
        (∃ u : E, IsNonSupportPoint K u ∧
          Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
        (∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
          Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap (gelfandRadius T) =
            Submodule.span ℝ {φ}) := by
  constructor
  · intro hSNS
    obtain ⟨hsp, _, _, ⟨u, hu_ns, _, heig_u⟩, ⟨φ, hφ_sp, _, heig_φ⟩⟩ :=
      spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact hK hT hSNS hr
    exact ⟨hsp, ⟨u, hu_ns, heig_u⟩, ⟨φ, hφ_sp, heig_φ⟩⟩
  · rintro ⟨hsp, hu, ⟨φ, hφ_sp, heig_φ⟩⟩
    have hTφ : ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ :=
      Module.End.mem_eigenspace_iff.mp (heig_φ ▸ Submodule.subset_span (mem_singleton φ))
    exact isSemiNonSupportingOp_of_isSimpleSpectralPole hpos hr hsp hu ⟨φ, hφ_sp, hTφ⟩

/-- **Finite-dimensional Sawashima equivalence**: on a nontrivial finite-dimensional real normed
space `E` with a total cone `K`, a cone-preserving operator `T : E →L[ℝ] E` is
semi-non-supporting if and only if `r = gelfandRadius T > 0`, `(r : ℂ)` is a simple spectral pole
of `T.complexify`, `eigenspace T.toLinearMap r` is spanned by a non-support point of `K`, and
`eigenspace (precomp ℝ T).toLinearMap r` is spanned by a strictly positive functional on `K`. -/
theorem isSemiNonSupportingOp_iff_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) :
    IsSemiNonSupportingOp K T ↔
      0 < gelfandRadius T ∧
        LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
          (gelfandRadius T : ℂ) ∧
        (∃ u : E, IsNonSupportPoint K u ∧
          Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
        (∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
          Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap (gelfandRadius T) =
            Submodule.span ℝ {φ}) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hT_cpt : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  constructor
  · intro hSNS
    have hr : 0 < gelfandRadius T := by
      by_contra hle
      push Not at hle
      have hr0 : gelfandRadius T = 0 := le_antisymm hle (gelfandRadius_nonneg T)
      have hmero0 : MeromorphicAt (T.complexify.toLinearMap.toPMap ⊤).resolvent 0 := by
        let S : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
          T.complexify + (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)
        have hfin_C : FiniteDimensional ℝ (TauCeti.Complexification E) :=
          (TauCeti.Complexification.equivProd E).toLinearEquiv.symm.finiteDimensional
        have hS_cpt : IsCompactOperator S := isCompactOperator_of_locallyCompactSpace_dom S
        obtain ⟨p, -, -, hc, hM_inv, hN_inv, -, hU⟩ :=
          hS_cpt.exists_stable_ker_range_restrictions_sub_smul (μ := (1 : ℂ)) one_ne_zero
        let A₀ : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
          S - (1 : ℂ) • (1 : _ →L[ℂ] _)
        have hA₀ : A₀ = T.complexify := by
          dsimp only [A₀, S]
          rw [one_smul, add_sub_cancel_right]
        let M := LinearMap.ker (A₀.toLinearMap ^ p)
        let N := LinearMap.range (A₀.toLinearMap ^ p)
        have : CompleteSpace N := hc.isClosed'.completeSpace_coe
        let P_M : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E := M.projectionL N hc
        have hP_M : IsIdempotentElem P_M := Submodule.isIdempotentElem_projectionL hc
        have hcomm_M : Commute P_M T.complexify := by
          rw [← hA₀, IsIdempotentElem.commute_iff hP_M, Submodule.range_projectionL hc,
            Submodule.ker_projectionL hc]
          exact ⟨fun _ hx ↦ hM_inv _ hx, fun _ hx ↦ hN_inv _ hx⟩
        let T_N : N →L[ℂ] N := A₀.restrict hN_inv
        have h0_resN : (0 : ℂ) ∈ _root_.resolventSet ℂ T_N := by
          have hneg : algebraMap ℂ (N →L[ℂ] N) 0 - T_N = -T_N := by
            rw [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
          rw [resolventSet, Set.mem_ofPred_eq, hneg]
          exact hU.neg
        obtain ⟨δ, hδ, hδ_sub⟩ :=
          Metric.isOpen_iff.mp (isOpen_resolventSet ℂ T_N) 0 h0_resN
        let Q_N : TauCeti.Complexification E →L[ℂ] N := (1 - P_M).codRestrict N fun x ↦ by
          dsimp only [N, A₀]
          rw [← Submodule.ker_projectionL hc]
          change P_M ((1 - P_M) x) = 0
          rw [sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp,
            DFunLike.congr_fun hP_M.eq x, sub_self]
        let Φ : (N →L[ℂ] N) →L[ℂ]
            (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
          (ContinuousLinearMap.compL ℂ _ N _ N.subtypeL).comp
            ((ContinuousLinearMap.compL ℂ _ N N).flip Q_N)
        let H : ℂ → (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
          fun z ↦ Φ (_root_.resolvent T_N z)
        have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 δ) := fun z hz ↦
          (Φ.differentiableAt.comp _ (spectrum.hasDerivAt_resolvent_const_left
            (hδ_sub hz)).differentiableAt).differentiableWithinAt
        have hH_an : AnalyticAt ℂ H 0 := hH_diff.analyticAt (Metric.ball_mem_nhds 0 hδ)
        let RP : ℂ → (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
          fun z ↦ ∑ k ∈ Finset.range p, z ^ (-((k : ℤ) + 1)) • (T.complexify ^ k * P_M)
        have hRP_mero : MeromorphicAt RP 0 := by
          refine MeromorphicAt.fun_sum fun k _ ↦ ?_
          exact ((MeromorphicAt.id (0 : ℂ)).zpow (-((k : ℤ) + 1))).fun_smul
            (MeromorphicAt.const (T.complexify ^ k * P_M) (0 : ℂ))
        have hTP : T.complexify ^ p * P_M = 0 := by
          apply ContinuousLinearMap.ext
          intro x
          have hxM : P_M x ∈ LinearMap.ker ((S - (1 : ℂ) • 1).toLinearMap ^ p) := by
            rw [← Submodule.range_projectionL hc]
            exact ⟨x, rfl⟩
          rw [← hA₀, mul_apply_eq_comp, ← coe_coe, toLinearMap_pow]
          dsimp only [A₀]
          exact hxM
        have hsum_mero : MeromorphicAt (fun z ↦ RP z + H z) 0 :=
          hRP_mero.add hH_an.meromorphicAt
        refine hsum_mero.congr ?_
        have hnhds : Metric.ball (0 : ℂ) δ \ {0} ∈ 𝓝[≠] 0 :=
          sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ) {0}
        filter_upwards [hnhds] with z hz
        have hz0 : z ≠ 0 := hz.2
        have hz_resN : z ∈ _root_.resolventSet ℂ T_N := hδ_sub hz.1
        have hRP_right :
            (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) * RP z = P_M := by
          simp only [RP, Algebra.algebraMap_eq_smul_one, sub_mul, Finset.mul_sum]
          have h1 : ∀ k ∈ Finset.range p,
              (z • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)) *
                (z ^ (-((k : ℤ) + 1)) • (T.complexify ^ k * P_M)) =
              z ^ (-(k : ℤ)) • (T.complexify ^ k * P_M) := fun k _ ↦ by
            rw [smul_mul_assoc, one_mul, smul_smul,
              ← zpow_one_add₀ hz0, show (1 : ℤ) + -((k : ℤ) + 1) = -(k : ℤ) by ring]
          have h2 : ∀ k ∈ Finset.range p,
              T.complexify * (z ^ (-((k : ℤ) + 1)) • (T.complexify ^ k * P_M)) =
              z ^ (-((k : ℤ) + 1)) • (T.complexify ^ (k + 1) * P_M) := fun k _ ↦ by
            rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
          have htel :=
            Finset.sum_range_sub' (fun k ↦ z ^ (-(k : ℤ)) • (T.complexify ^ k * P_M)) p
          simp only [Nat.cast_add, Nat.cast_one] at htel
          rw [Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
            ← Finset.sum_sub_distrib, htel]
          simp [hTP]
        have hRP_left :
            RP z * (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) = P_M := by
          have hcomm_RP :
              Commute (RP z) (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
                TauCeti.Complexification E) z - T.complexify) := by
            simp only [RP, Algebra.algebraMap_eq_smul_one]
            refine Commute.sum_left _ _ _ fun k _ ↦ Commute.smul_left ?_ _
            refine ((Commute.one_right _).smul_right z).sub_right ?_
            exact (Commute.pow_self T.complexify k).mul_left hcomm_M
          rw [hcomm_RP.eq, hRP_right]
        have hH_right :
            (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) * H z = 1 - P_M := by
          rw [← hA₀]
          apply ContinuousLinearMap.ext
          intro x
          change z • (_root_.resolvent T_N z (Q_N x) : TauCeti.Complexification E) -
            A₀ (_root_.resolvent T_N z (Q_N x) : TauCeti.Complexification E) =
            x - P_M x
          have hmul := congrArg Subtype.val <| DFunLike.congr_fun
            (Ring.mul_inverse_cancel (algebraMap ℂ (N →L[ℂ] N) z - T_N) hz_resN) (Q_N x)
          simpa [Algebra.algebraMap_eq_smul_one, resolvent, T_N, Q_N] using hmul
        have hH_left :
            H z * (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) = 1 - P_M := by
          rw [← hA₀]
          apply ContinuousLinearMap.ext
          intro x
          have hQ_sub :
              Q_N ((algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
                TauCeti.Complexification E) z - A₀) x) =
              (algebraMap ℂ (N →L[ℂ] N) z - T_N) (Q_N x) := Subtype.ext <| by
            have hcomm_A₀ : Commute P_M A₀ := hA₀.symm ▸ hcomm_M
            have h1P : (1 - P_M) (A₀ x) = A₀ ((1 - P_M) x) := by
              have hc' := DFunLike.congr_fun hcomm_A₀.eq x
              change P_M (A₀ x) = A₀ (P_M x) at hc'
              simp [map_sub, hc']
            simp [Q_N, T_N, Algebra.algebraMap_eq_smul_one, map_sub, map_smul, h1P]
          change (_root_.resolvent T_N z
            (Q_N ((algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - A₀) x)) :
            TauCeti.Complexification E) = x - P_M x
          rw [hQ_sub]
          have hmul := congrArg Subtype.val <| DFunLike.congr_fun
            (Ring.inverse_mul_cancel (algebraMap ℂ (N →L[ℂ] N) z - T_N) hz_resN) (Q_N x)
          simpa [Algebra.algebraMap_eq_smul_one, resolvent, Q_N] using hmul
        have hright_id :
            (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) * (RP z + H z) = 1 := by
          rw [mul_add, hRP_right, hH_right, add_sub_cancel]
        have hleft_id :
            (RP z + H z) * (algebraMap ℂ (TauCeti.Complexification E →L[ℂ]
              TauCeti.Complexification E) z - T.complexify) = 1 := by
          rw [add_mul, hRP_left, hH_left, add_sub_cancel]
        have hz_resC : z ∈ _root_.resolventSet ℂ T.complexify :=
          ⟨⟨algebraMap ℂ _ z - T.complexify, RP z + H z, hright_id, hleft_id⟩, rfl⟩
        rw [ContinuousLinearMap.resolvent_toPMap_top T.complexify hz_resC]
        have hinv_eq : _root_.resolvent T.complexify z = RP z + H z := by
          calc _root_.resolvent T.complexify z = _root_.resolvent T.complexify z * 1 :=
                (mul_one _).symm
            _ = _root_.resolvent T.complexify z *
                  ((algebraMap ℂ _ z - T.complexify) * (RP z + H z)) := by rw [hright_id]
            _ = (_root_.resolvent T.complexify z * (algebraMap ℂ _ z - T.complexify)) *
                  (RP z + H z) := by rw [mul_assoc]
            _ = RP z + H z := by
                rw [_root_.resolvent, Ring.inverse_mul_cancel _ hz_resC, one_mul]
        exact hinv_eq.symm
      exact (lt_irrefl 0) (hr0 ▸ gelfandRadius_pos_of_isSemiNonSupportingOp_of_meromorphicAt hK hSNS
        (by simpa [hr0] using hmero0))
    exact ⟨hr, (isSemiNonSupportingOp_iff_of_isCompactOperator hK hT_cpt hpos hr).mp hSNS⟩
  · rintro ⟨hr, hsp, hu, hφ⟩
    exact (isSemiNonSupportingOp_iff_of_isCompactOperator hK hT_cpt hpos hr).mpr ⟨hsp, hu, hφ⟩

end SawashimaMain

/-! ### Part 3: Sawashima backward sharpness witness -/

section SawashimaWitness

/-- Sharpness witness for Sawashima's backward implication: on `Fin 2 → ℝ`, the matrix
`[[5, 3], [9, -1]]` has simple dominant spectral radius `8`, interior primal eigenvector
`![1, 1]`, and strictly positive dual eigenvector `(x₀, x₁) ↦ 3 x₀ + x₁`, yet fails
cone preservation (`T ![0, 1] = ![3, -1]`) and is therefore not semi-non-supporting. -/
theorem sawashima_not_mapsTo_finTwo_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      0 < gelfandRadius T ∧
      LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤) (gelfandRadius T : ℂ) ∧
      (∃ u : Fin 2 → ℝ, IsNonSupportPoint K u ∧
        Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
      (∃ φ : StrongDual ℝ (Fin 2 → ℝ), IsStrictlyPositiveFunctional K φ ∧
        Module.End.eigenspace (precomp ℝ T).toLinearMap (gelfandRadius T) =
          Submodule.span ℝ {φ}) ∧
      ¬ MapsTo T K K ∧ ¬ IsSemiNonSupportingOp K T := by
  intro K
  let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![5 * v 0 + 3 * v 1, 9 * v 0 - v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hT_sq : T ^ 2 = (4 : ℝ) • T + (32 : ℝ) • 1 := by
    ext v i
    rw [sq, mul_apply_eq_comp]
    fin_cases i <;> simp [T] <;> ring
  have h1C : (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).complexify = 1 := by
    ext w <;> simp
  have hTC_sq : T.complexify ^ 2 = (4 : ℂ) • T.complexify + (32 : ℂ) • 1 := by
    rw [← complexify_pow, hT_sq, complexify_add, complexify_smul, complexify_smul, h1C,
      ← Complex.coe_smul, ← Complex.coe_smul]
    norm_num
  have hTC_apply_sq : ∀ w : TauCeti.Complexification (Fin 2 → ℝ),
      T.complexify (T.complexify w) = (4 : ℂ) • T.complexify w + (32 : ℂ) • w := fun w ↦ by
    have h := DFunLike.congr_fun hTC_sq w
    simpa [sq, mul_apply_eq_comp] using h
  have hres_ne : ∀ z : ℂ, z ≠ 8 → z ≠ -4 → z ∈ _root_.resolventSet ℂ T.complexify := by
    intro z hz8 hz4
    have hden : (z - 8) * (z + 4) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hz8) (by
      intro h; apply hz4; linear_combination h)
    let R := ((z - 8) * (z + 4))⁻¹ • ((z - 4 : ℂ) • (1 : _ →L[ℂ] _) + T.complexify)
    have hmul_id : (algebraMap ℂ (TauCeti.Complexification (Fin 2 → ℝ) →L[ℂ]
        TauCeti.Complexification (Fin 2 → ℝ)) z - T.complexify) *
        ((z - 4 : ℂ) • (1 : _ →L[ℂ] _) + T.complexify) = ((z - 8) * (z + 4)) • 1 := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, add_apply,
        smul_apply, one_apply_eq_self, map_add, map_smul, hTC_apply_sq w]
      module
    have hleft_id : ((z - 4 : ℂ) • (1 : _ →L[ℂ] _) + T.complexify) *
        (algebraMap ℂ _ z - T.complexify) = ((z - 8) * (z + 4)) • 1 := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, add_apply,
        smul_apply, one_apply_eq_self, map_sub, map_smul, hTC_apply_sq w]
      module
    refine ⟨⟨algebraMap ℂ _ z - T.complexify, R, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hmul_id, smul_smul, inv_mul_cancel₀ hden, one_smul]
    · rw [smul_mul_assoc, hleft_id, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hT11 : T ![1, 1] = (8 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;> simp [T] <;> norm_num
  have h11_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
  have h11C_ne : TauCeti.Complexification.ofReal (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
    h11_ne (by simpa using congrArg TauCeti.Complexification.re h0)
  have h11C_eig : T.complexify (TauCeti.Complexification.ofReal ![1, 1]) =
      (8 : ℂ) • TauCeti.Complexification.ofReal ![1, 1] := by
    rw [complexify_ofReal, hT11]; ext <;> simp
  have h8_spec : (8 : ℂ) ∈ spectrum ℂ T.complexify :=
    ((isCompactOperator_of_locallyCompactSpace_dom T).complexify.hasEigenvalue_iff_mem_spectrum
      (by norm_num : (8 : ℂ) ≠ 0)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr
          ⟨Module.End.mem_eigenspace_iff.mpr h11C_eig, h11C_ne⟩))
  have hgr : gelfandRadius T = 8 := by
    have hge : 8 ≤ gelfandRadius T := by
      simpa using norm_le_gelfandRadius_of_eigenvalue_complexify h11C_ne h11C_eig
    have : Nontrivial (TauCeti.Complexification (Fin 2 → ℝ) →L[ℂ]
        TauCeti.Complexification (Fin 2 → ℝ)) :=
      ⟨⟨1, 0, fun h10 ↦ h11C_ne <| by
        simpa using DFunLike.congr_fun h10 (TauCeti.Complexification.ofReal ![1, 1])⟩⟩
    obtain ⟨μ, hμ_spec, hμ_enorm⟩ := spectrum.exists_eNorm_eq_spectralRadius T.complexify
    rw [spectralRadius_complexify_eq_gelfandRadius] at hμ_enorm
    have hμ_norm : ‖μ‖ = gelfandRadius T := by
      have h := congrArg ENNReal.toReal hμ_enorm
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ gelfandRadius T)] using h
    have hμ_cases : μ = 8 ∨ μ = -4 := by
      by_contra hnot
      push Not at hnot
      exact hμ_spec (hres_ne μ hnot.1 hnot.2)
    have hle : gelfandRadius T ≤ 8 := by
      rw [← hμ_norm]
      rcases hμ_cases with rfl | rfl <;> norm_num
    exact le_antisymm hle hge
  have hgr_pos : 0 < gelfandRadius T := by rw [hgr]; norm_num
  have hC_ascent : HasAscent T.complexify (8 : ℂ) 1 := by
    rw [hasAscent_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · refine le_antisymm ?_ (iteratedKernel_mono _ _ (by norm_num))
      intro v hv
      rw [mem_iteratedKernel_iff, pow_two, mul_apply_eq_comp] at hv
      rw [mem_iteratedKernel_iff, pow_one]
      let w := shiftedCLM T.complexify (8 : ℂ) v
      have hw8 : T.complexify w = (8 : ℂ) • w := by
        have h0 : shiftedCLM T.complexify (8 : ℂ) w = 0 := hv
        rw [shiftedCLM_apply, sub_eq_zero] at h0
        exact h0.symm
      have hw4 : T.complexify w = (-4 : ℂ) • w := by
        have hrel : (T.complexify + (4 : ℂ) • 1) w = 0 := by
          have hfac : (T.complexify + (4 : ℂ) • 1) * shiftedCLM T.complexify (8 : ℂ) = 0 := by
            apply ContinuousLinearMap.ext
            intro x
            simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self,
              shiftedCLM_apply, map_sub, map_smul, zero_apply]
            rw [hTC_apply_sq x]
            module
          have hfx := DFunLike.congr_fun hfac v
          simpa [w, mul_apply_eq_comp] using hfx
        simp only [add_apply, smul_apply, one_apply_eq_self] at hrel
        have heq : T.complexify w = -((4 : ℂ) • w) := eq_neg_of_add_eq_zero_left hrel
        simpa [neg_smul] using heq
      have hw0 : w = 0 := by
        have h12 : (12 : ℂ) • w = 0 := by
          calc (12 : ℂ) • w = (8 : ℂ) • w - (-4 : ℂ) • w := by module
            _ = T.complexify w - T.complexify w := by rw [← hw8, ← hw4]
            _ = 0 := sub_self _
        exact (smul_eq_zero.mp h12).resolve_left (by norm_num)
      exact hw0
    · have hk0 : k = 0 := by omega
      subst hk0
      intro heq
      simp only [zero_add] at heq
      have h11_mem : TauCeti.Complexification.ofReal (![1, 1] : Fin 2 → ℝ) ∈
          iteratedKernel T.complexify (8 : ℂ) 1 := by
        rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply, h11C_eig, sub_self]
      rw [heq, iteratedKernel_zero, Submodule.mem_bot] at h11_mem
      exact h11C_ne h11_mem
  have hsp : LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
      (gelfandRadius T : ℂ) := by
    rw [hgr]
    exact (ContinuousLinearMap.isSimpleSpectralPole_of_hasAscent_one
      (isCompactOperator_of_locallyCompactSpace_dom T).complexify (by norm_num) h8_spec
      hC_ascent).1
  have hu_ns : IsNonSupportPoint K ![1, 1] := by
    have h11_int : (![1, 1] : Fin 2 → ℝ) ∈ interior K := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨1, zero_lt_one, fun (y : Fin 2 → ℝ) hy i ↦ ?_⟩
      rw [mem_ball, dist_eq_norm] at hy
      have hle : |y i - (![1, 1] : Fin 2 → ℝ) i| ≤ ‖y - ![1, 1]‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y - ![1, 1]) i)
      have hval : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
      have hlt := hle.trans_lt hy
      rw [hval] at hlt
      linarith [(abs_lt.mp hlt).1]
    exact IsNonSupportPoint.of_mem_interior h11_int
  have heig_u : Module.End.eigenspace T.toLinearMap (gelfandRadius T) =
      Submodule.span ℝ {![1, 1]} := by
    rw [hgr]
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Module.End.mem_eigenspace_iff.mpr hT11)))
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) hv
    simp [T] at hv0
    have hv_eq : v = v 0 • ![1, 1] := by
      ext i
      fin_cases i
      · simp
      · simp; linarith
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  let φ : StrongDual ℝ (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ 3 * x 0 + x 1
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun r v ↦ by simp; ring }
  have hφ_sp : IsStrictlyPositiveFunctional K φ := by
    rw [isStrictlyPositiveFunctional_iff]
    refine ⟨fun x hx ↦ by change 0 ≤ 3 * x 0 + x 1; linarith [hx 0, hx 1], fun x hx hx0 ↦ ?_⟩
    change 0 < 3 * x 0 + x 1
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by linarith [hx 0, hx 1]
    have h1 : x 1 = 0 := by linarith [hx 0, hx 1]
    exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
  have hTφ : precomp ℝ T φ = (8 : ℝ) • φ := by
    ext x
    simp [precomp_apply, φ, T]
    ring
  have heig_φ : Module.End.eigenspace (precomp ℝ T).toLinearMap (gelfandRadius T) =
      Submodule.span ℝ {φ} := by
    rw [hgr]
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Module.End.mem_eigenspace_iff.mpr hTφ)))
    intro ψ hψ
    rw [Module.End.mem_eigenspace_iff] at hψ
    have h0 := DFunLike.congr_fun hψ ![1, 0]
    change ψ (T ![1, 0]) = 8 * ψ ![1, 0] at h0
    have hT10 : T ![1, 0] = (5 : ℝ) • ![1, 0] + (9 : ℝ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [T]
    rw [hT10, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    have hrel : ψ ![1, 0] = 3 * ψ ![0, 1] := by linarith
    have hψ_eq : ψ = (ψ ![0, 1]) • φ := by
      ext x
      have hx_dec : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hx_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hrel]
      simp [φ]
      ring
    rw [hψ_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  have hnot_maps : ¬ MapsTo T K K := by
    intro hmaps
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ K := fun i ↦ by fin_cases i <;> norm_num
    have hneg : (0 : ℝ) ≤ (T ![0, 1]) 1 := hmaps h01 1
    norm_num [T] at hneg
  exact ⟨T, hgr_pos, hsp, ⟨![1, 1], hu_ns, heig_u⟩, ⟨φ, hφ_sp, heig_φ⟩, hnot_maps,
    fun hSNS ↦ hnot_maps hSNS.mapsTo⟩

end SawashimaWitness

end ContinuousLinearMap

end
