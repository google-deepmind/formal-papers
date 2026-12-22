/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.BFredholmRight

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Atkinson-Type Theorem for Right B-Fredholm Operators

Atkinson-type characterization of right B-Fredholm operators on Banach spaces modulo the
two-sided ideal of finite-rank operators (Berkani 1999; Berkani--Sarih 2001; Hamdan--Berkani 2024):

* `ContinuousLinearMap.isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk`:
  $T \in \mathcal{B}(X)$ is right B-Fredholm iff $\pi(T) \in \mathcal{B}(X)/\mathcal{F}(X)$ is
  right Drazin invertible.

## Main declarations

* `ContinuousLinearMap.isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter GeneralizedInverse Module Submodule Topology

namespace ContinuousLinearMap

private lemma fin_sup_submodules {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (n : ℕ) (U : ℕ → Submodule 𝕜 X) (hU : ∀ j, Module.Finite 𝕜 (U j)) :
    Module.Finite 𝕜 ((Finset.range n).sup U : Submodule 𝕜 X) := by
  induction n with
  | zero =>
    have : (Finset.range 0).sup U = ⊥ := rfl
    rw [this]; exact inferInstance
  | succ n ihn =>
    rw [Finset.range_add_one, Finset.sup_insert]
    have : Module.Finite 𝕜 (U n) := hU n
    exact Submodule.finiteDimensional_sup (U n) ((Finset.range n).sup U)

section RightBFredholmAtkinson

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma exists_isRightDrazinInverseOf_finiteRankMk_zero
    [CompleteSpace 𝕜] (T : X →L[𝕜] X)
    (hclosed : IsClosed ((T.range ⊔ (T ^ 0).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ 0).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ 0).range : Submodule 𝕜 X).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsRightDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) 0 := by
  have hrange_eq : T.range = T.range ⊔ (T ^ 0).ker := by
    ext x
    simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker]
    exact ⟨fun hx ↦ ⟨x, hx, 0, rfl, add_zero x⟩, fun ⟨y, hy, z, hz, hyz⟩ ↦ by
      have hz0 : z = 0 := hz
      rw [← hyz, hz0, add_zero]; exact hy⟩
  have hR_closed : IsClosed (T.range : Set X) := hrange_eq ▸ hclosed
  have hR_cofg : T.range.CoFG := hrange_eq ▸ hcofg
  have hker_eq : T.ker = T.ker ⊓ (T ^ 0).range := by ext x; simp [pow_zero]
  have hker_compl : T.ker.ClosedComplemented := hker_eq ▸ hcompl
  obtain ⟨W, hKW⟩ := hker_compl.exists_isTopCompl
  have hW_closed : IsClosed (W : Set X) := hKW.symm.closedComplemented.isClosed
  have hW_banach : CompleteSpace W := hW_closed.completeSpace_coe
  have hR_banach : CompleteSpace T.range := hR_closed.completeSpace_coe
  let Tw : W →L[𝕜] T.range :=
    { toFun := fun w ↦ ⟨T w.val, ⟨w.val, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.val)
      cont := (T.continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hTw_ker : LinearMap.ker (Tw : W →ₗ[𝕜] T.range) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hTw0 : T w.val = 0 := congrArg Subtype.val hw
    have hsub : w.val ∈ T.ker ⊓ W := ⟨hTw0, w.property⟩
    rw [hKW.isCompl.inf_eq_bot, Submodule.mem_bot] at hsub
    exact Subtype.ext hsub
  have hTw_range : LinearMap.range (Tw : W →ₗ[𝕜] T.range) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, ⟨x, rfl⟩⟩ _
    have hxKW : x ∈ T.ker ⊔ W := by rw [hKW.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hxKW with ⟨k, hk, w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change T w = T (k + w)
    rw [map_add, show T k = 0 from hk, zero_add]
  let eW : W ≃L[𝕜] T.range := ContinuousLinearEquiv.ofBijective Tw hTw_ker hTw_range
  obtain ⟨ZR, hRZR⟩ := T.range.exists_isCompl
  have : FiniteDimensional 𝕜 (X ⧸ T.range) := hR_cofg
  have : FiniteDimensional 𝕜 ZR :=
    (Submodule.quotientEquivOfIsCompl T.range ZR hRZR).finiteDimensional
  have hRZR_top : T.range.IsTopCompl ZR :=
    hRZR.isTopCompl_of_isClosed hR_closed ZR.isClosed_of_finiteDimensional
  let PR : X →L[𝕜] T.range := T.range.projectionOntoL ZR hRZR_top
  let S : X →L[𝕜] X := W.subtypeL.comp (eW.symm.toContinuousLinearMap.comp PR)
  have hTS_ideal : T * S - 1 ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [mem_finiteRankTwoSidedIdeal_iff]
    have hle : (T * S - 1).range ≤ ZR := by
      rintro _ ⟨x, rfl⟩
      have hxRZ : x ∈ T.range ⊔ ZR := by rw [hRZR.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hxRZ with ⟨r, hr, z, hz, rfl⟩
      have hPR_r : PR r = ⟨r, hr⟩ :=
        Subtype.ext ((Submodule.projectionL_eq_self_iff hRZR_top r).mpr hr)
      have hPR_z : PR z = 0 :=
        Subtype.ext ((Submodule.projectionL_apply_eq_zero_iff hRZR_top).mpr hz)
      have hPR_rz : PR (r + z) = ⟨r, hr⟩ := by rw [map_add, hPR_r, hPR_z, add_zero]
      have hTS_rz : (T * S) (r + z) = r := by
        change T (W.subtypeL (eW.symm (PR (r + z)))) = r
        rw [hPR_rz]
        have heq := congrArg Subtype.val (eW.apply_symm_apply ⟨r, hr⟩)
        exact heq
      change (T * S) (r + z) - (r + z) ∈ ZR
      rw [hTS_rz]
      have heq : r - (r + z) = -z := by abel
      rw [heq]
      exact ZR.neg_mem hz
    have hfin_range : FiniteDimensional 𝕜 (T * S - 1).range :=
      Submodule.finiteDimensional_of_le hle
    exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)
  have hTS_quot : finiteRankMk 𝕜 X T * finiteRankMk 𝕜 X S = 1 := by
    rw [← map_mul, ← map_one (finiteRankMk 𝕜 X), finiteRankMk_eq_iff]
    exact hTS_ideal
  refine ⟨S, ?_⟩
  rw [isRightDrazinInverseOf_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hTS_quot, one_mul, sq, mul_assoc, hTS_quot, mul_one]
  · rw [sq, ← mul_assoc, hTS_quot, one_mul]
  · simpa using hTS_quot

omit [CompleteSpace X] in
private lemma rightBFredholm_err1_finiteRank (k : ℕ) (T S : X →L[𝕜] X)
    (Rd W : Submodule 𝕜 X) (PR : X →L[𝕜] Rd) (PW : X →L[𝕜] W)
    (TR : Rd →L[𝕜] Rd) (BW : W →L[𝕜] Rd) (TW : W →L[𝕜] W) (SR : Rd →L[𝕜] Rd)
    (hdecomp : ∀ x : X, (PR x : X) + (PW x : X) = x)
    (hPR_T : ∀ x : X, PR (T x) = TR (PR x) + BW (PW x))
    (hPW_T : ∀ x : X, PW (T x) = TW (PW x))
    (hPW_T_pow : ∀ r : ℕ, ∀ x : X, PW ((T ^ r) x) = (TW ^ r) (PW x))
    (hPR_T_pow : ∀ r : ℕ, ∀ x : X, PR ((T ^ r) x) = (TR ^ r) (PR x) +
      ∑ j ∈ Finset.range r, (TR ^ j) (BW ((TW ^ (r - 1 - j)) (PW x))))
    (hTW_d : TW ^ (k + 1) = 0)
    (hPW_S : ∀ x : X, PW (S x) = 0)
    (hPR_S : ∀ x : X, PR (S x) = SR (PR x) +
      ∑ j ∈ Finset.range (k + 1), (SR ^ (j + 2)) (BW ((TW ^ j) (PW x))))
    (hTR_SR : TR * SR - 1 ∈ finiteRankTwoSidedIdeal 𝕜 Rd) :
    T * S * T - T ^ 2 * S ∈ finiteRankTwoSidedIdeal 𝕜 X := by
  rw [mem_finiteRankTwoSidedIdeal_iff]
  let F_R : Rd →L[𝕜] Rd := TR * SR - 1
  have hFR_fin : FiniteDimensional 𝕜 F_R.range := by
    rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hTR_SR
    exact Module.Finite.iff_fg.mpr hTR_SR
  have hfin_map : ∀ (L : Rd →ₗ[𝕜] X), FiniteDimensional 𝕜 (Submodule.map L F_R.range) := by
    intro L
    have : Module.Finite 𝕜 F_R.range := hFR_fin
    exact Module.Finite.map F_R.range L
  let W_err1 : Submodule 𝕜 X :=
    Submodule.map (Rd.subtypeL.comp TR : Rd →ₗ[𝕜] X) F_R.range ⊔
      Submodule.map (Rd.subtypeL : Rd →ₗ[𝕜] X) F_R.range
  have hW_err1_fin : FiniteDimensional 𝕜 W_err1 := by
    have h1 := hfin_map (Rd.subtypeL.comp TR : Rd →ₗ[𝕜] X)
    have h2 := hfin_map (Rd.subtypeL : Rd →ₗ[𝕜] X)
    exact Submodule.finiteDimensional_sup _ _
  have hle1 : (T * S * T - T ^ 2 * S).range ≤ W_err1 := by
    rintro _ ⟨x, rfl⟩
    have hPW_diff : PW ((T * S * T - T ^ 2 * S) x) = 0 := by
      change PW (T (S (T x)) - (T ^ 2) (S x)) = 0
      rw [map_sub, hPW_T, hPW_S, map_zero, hPW_T_pow 2, hPW_S, map_zero, sub_self]
    have hsplit : (T * S * T - T ^ 2 * S) x = (PR ((T * S * T - T ^ 2 * S) x) : X) := by
      have hd0 := hdecomp ((T * S * T - T ^ 2 * S) x)
      rw [hPW_diff, Submodule.coe_zero, add_zero] at hd0
      exact hd0.symm
    change (T * S * T - T ^ 2 * S) x ∈ W_err1
    rw [hsplit]
    have hPR_1 : PR (T (S (T x))) = TR (SR (TR (PR x))) + TR (SR (BW (PW x))) +
        ∑ j ∈ Finset.range (k + 1), TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x)))) := by
      rw [hPR_T, hPW_S, map_zero, add_zero, hPR_S, hPR_T, hPW_T]
      simp only [map_add, map_sum, add_assoc]
      congr 2
    have hPR_2 : PR ((T ^ 2) (S x)) = (TR ^ 2) (SR (PR x)) +
        ∑ j ∈ Finset.range (k + 1), (TR ^ 2) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) := by
      rw [hPR_T_pow, hPW_S]
      have hzero : ∑ j ∈ Finset.range 2, (TR ^ j) (BW ((TW ^ (2 - 1 - j)) 0)) = 0 :=
        Finset.sum_eq_zero (fun j _ ↦ by simp)
      rw [hzero, add_zero, hPR_S, map_add, map_sum]
    have hsum_shift :
        TR (SR (BW (PW x))) +
          ∑ j ∈ Finset.range (k + 1), TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x)))) =
        (TR (SR (BW (PW x))) +
          ∑ j ∈ Finset.range k, TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x))))) := by
      rw [Finset.sum_range_succ]
      have hlast : TR ((SR ^ (k + 2)) (BW ((TW ^ (k + 1)) (PW x)))) = 0 := by
        rw [hTW_d, zero_apply, map_zero, map_zero, map_zero]
      rw [hlast, add_zero]
    have hsum2_split :
        ∑ j ∈ Finset.range (k + 1), (TR ^ 2) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) =
        (TR ^ 2) ((SR ^ 2) (BW (PW x))) +
          ∑ j ∈ Finset.range k, (TR ^ 2) ((SR ^ (j + 3)) (BW ((TW ^ (j + 1)) (PW x)))) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_apply_eq_self, zero_add]
      rw [add_comm]
    have hPR_diff : PR ((T * S * T - T ^ 2 * S) x) =
        (TR (SR (TR (PR x))) - (TR ^ 2) (SR (PR x))) +
        (TR (SR (BW (PW x))) - (TR ^ 2) ((SR ^ 2) (BW (PW x)))) +
        ∑ j ∈ Finset.range k,
          (TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x)))) -
            (TR ^ 2) ((SR ^ (j + 3)) (BW ((TW ^ (j + 1)) (PW x))))) := by
      have hsub_sum :
          (∑ j ∈ Finset.range k, TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x))))) -
            (∑ j ∈ Finset.range k, (TR ^ 2) ((SR ^ (j + 3)) (BW ((TW ^ (j + 1)) (PW x))))) =
          ∑ j ∈ Finset.range k,
            (TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x)))) -
              (TR ^ 2) ((SR ^ (j + 3)) (BW ((TW ^ (j + 1)) (PW x))))) :=
        (Finset.sum_sub_distrib _ _).symm
      change PR (T (S (T x)) - (T ^ 2) (S x)) = _
      rw [map_sub, hPR_1, hPR_2, add_assoc (TR (SR (TR (PR x)))), hsum_shift, hsum2_split,
        ← hsub_sum]
      abel
    have hmem1 : ((TR (SR (TR (PR x))) - (TR ^ 2) (SR (PR x)) : Rd) : X) ∈ W_err1 := by
      have heq : TR (SR (TR (PR x))) - (TR ^ 2) (SR (PR x)) =
          F_R (TR (PR x)) - TR (F_R (PR x)) := by
        dsimp only [F_R]
        have h2 : (TR ^ 2) (SR (PR x)) = TR (TR (SR (PR x))) := by
          rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [h2]
        change TR (SR (TR (PR x))) - TR (TR (SR (PR x))) =
          (TR (SR (TR (PR x))) - TR (PR x)) - TR (TR (SR (PR x)) - PR x)
        rw [map_sub]
        abel
      rw [heq, Submodule.coe_sub]
      exact W_err1.sub_mem
        (Submodule.mem_sup_right ⟨F_R (TR (PR x)), ⟨TR (PR x), rfl⟩, rfl⟩)
        (Submodule.mem_sup_left ⟨F_R (PR x), ⟨PR x, rfl⟩, rfl⟩)
    have hmem2 : ((TR (SR (BW (PW x))) - (TR ^ 2) ((SR ^ 2) (BW (PW x))) : Rd) : X) ∈ W_err1 := by
      have heq : TR (SR (BW (PW x))) - (TR ^ 2) ((SR ^ 2) (BW (PW x))) =
          - TR (F_R (SR (BW (PW x)))) := by
        dsimp only [F_R]
        have h2 : (TR ^ 2) ((SR ^ 2) (BW (PW x))) = TR (TR (SR (SR (BW (PW x))))) := by
          rw [sq TR, sq SR, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        rw [h2]
        change TR (SR (BW (PW x))) - TR (TR (SR (SR (BW (PW x))))) =
          - TR (TR (SR (SR (BW (PW x)))) - SR (BW (PW x)))
        rw [map_sub]
        abel
      rw [heq, Submodule.coe_neg]
      exact W_err1.neg_mem
        (Submodule.mem_sup_left ⟨F_R (SR (BW (PW x))), ⟨SR (BW (PW x)), rfl⟩, rfl⟩)
    have hmem3 : ((∑ j ∈ Finset.range k,
        (TR ((SR ^ (j + 2)) (BW ((TW ^ (j + 1)) (PW x)))) -
          (TR ^ 2) ((SR ^ (j + 3)) (BW ((TW ^ (j + 1)) (PW x))))) : Rd) : X) ∈ W_err1 := by
      rw [Submodule.coe_sum]
      refine Submodule.sum_mem W_err1 (fun j _ ↦ ?_)
      set z := BW ((TW ^ (j + 1)) (PW x))
      have hterm : TR ((SR ^ (j + 2)) z) - (TR ^ 2) ((SR ^ (j + 3)) z) =
          - TR (F_R ((SR ^ (j + 2)) z)) := by
        have h2 : (TR ^ 2) ((SR ^ (j + 3)) z) = TR (TR (SR ((SR ^ (j + 2)) z))) := by
          rw [sq TR, pow_succ' SR (j + 2), ContinuousLinearMap.mul_def,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply]
        rw [h2]
        dsimp only [F_R]
        change TR ((SR ^ (j + 2)) z) - TR (TR (SR ((SR ^ (j + 2)) z))) =
          - TR (TR (SR ((SR ^ (j + 2)) z)) - (SR ^ (j + 2)) z)
        rw [map_sub]
        abel
      rw [hterm, Submodule.coe_neg]
      exact W_err1.neg_mem
        (Submodule.mem_sup_left ⟨F_R ((SR ^ (j + 2)) z), ⟨(SR ^ (j + 2)) z, rfl⟩, rfl⟩)
    rw [hPR_diff, Submodule.coe_add, Submodule.coe_add]
    exact W_err1.add_mem (W_err1.add_mem hmem1 hmem2) hmem3
  have hfin_range : FiniteDimensional 𝕜 (T * S * T - T ^ 2 * S).range :=
    Submodule.finiteDimensional_of_le hle1
  exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)

omit [CompleteSpace X] in
private lemma rightBFredholm_err2_finiteRank (k : ℕ) (T S : X →L[𝕜] X)
    (Rd W : Submodule 𝕜 X) (PR : X →L[𝕜] Rd) (PW : X →L[𝕜] W)
    (TR : Rd →L[𝕜] Rd) (BW : W →L[𝕜] Rd) (TW : W →L[𝕜] W) (SR : Rd →L[𝕜] Rd)
    (hdecomp : ∀ x : X, (PR x : X) + (PW x : X) = x)
    (hPW_T_pow : ∀ r : ℕ, ∀ x : X, PW ((T ^ r) x) = (TW ^ r) (PW x))
    (hPR_T_pow : ∀ r : ℕ, ∀ x : X, PR ((T ^ r) x) = (TR ^ r) (PR x) +
      ∑ j ∈ Finset.range r, (TR ^ j) (BW ((TW ^ (r - 1 - j)) (PW x))))
    (hTW_d : TW ^ (k + 1) = 0)
    (hPW_S : ∀ x : X, PW (S x) = 0)
    (hPR_S : ∀ x : X, PR (S x) = SR (PR x) +
      ∑ j ∈ Finset.range (k + 1), (SR ^ (j + 2)) (BW ((TW ^ j) (PW x))))
    (hTR_SR : TR * SR - 1 ∈ finiteRankTwoSidedIdeal 𝕜 Rd) :
    T ^ (k + 2) * S - T ^ (k + 1) ∈ finiteRankTwoSidedIdeal 𝕜 X := by
  rw [mem_finiteRankTwoSidedIdeal_iff]
  let F_R : Rd →L[𝕜] Rd := TR * SR - 1
  have hFR_fin : FiniteDimensional 𝕜 F_R.range := by
    rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hTR_SR
    exact Module.Finite.iff_fg.mpr hTR_SR
  have hfin_map : ∀ (L : Rd →ₗ[𝕜] X), FiniteDimensional 𝕜 (Submodule.map L F_R.range) := by
    intro L
    have : Module.Finite 𝕜 F_R.range := hFR_fin
    exact Module.Finite.map F_R.range L
  have hTR_SR_step : ∀ (a b : ℕ) (u : Rd),
      (TR ^ (a + 1)) ((SR ^ (b + 1)) u) - (TR ^ a) ((SR ^ b) u) =
        (TR ^ a) (F_R ((SR ^ b) u)) := by
    intro a b u
    have h1 : (TR ^ (a + 1)) ((SR ^ (b + 1)) u) = (TR ^ a) (TR (SR ((SR ^ b) u))) := by
      rw [pow_succ TR a, pow_succ' SR b, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [h1, ← map_sub]
    rfl
  have hTR_coe_pow : ∀ (r : ℕ) (u : Rd), ((TR : Rd →ₗ[𝕜] Rd) ^ r) u = (TR ^ r) u := by
    intro r
    induction r with
    | zero => intro u; rfl
    | succ r ihr =>
      intro u
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ihr]
      rfl
  have hTR_chain : ∀ (m r : ℕ) (u : Rd),
      (TR ^ (m + r)) ((SR ^ r) u) - (TR ^ m) u ∈
        ((Finset.range r).sup (fun i ↦
          Submodule.map (TR ^ (m + i) : Rd →ₗ[𝕜] Rd) F_R.range) : Submodule 𝕜 Rd) := by
    intro m r
    induction r with
    | zero => intro u; simp
    | succ r ihr =>
      intro u
      have hstep : (TR ^ (m + (r + 1))) ((SR ^ (r + 1)) u) - (TR ^ m) u =
          ((TR ^ (m + r + 1)) ((SR ^ (r + 1)) u) - (TR ^ (m + r)) ((SR ^ r) u)) +
            ((TR ^ (m + r)) ((SR ^ r) u) - (TR ^ m) u) := by
        rw [Nat.add_assoc]; abel
      rw [hstep, hTR_SR_step (m + r) r u, Finset.range_add_one, Finset.sup_insert]
      refine Submodule.add_mem_sup ?_ (ihr u)
      exact ⟨F_R ((SR ^ r) u), ⟨(SR ^ r) u, rfl⟩, hTR_coe_pow (m + r) (F_R ((SR ^ r) u))⟩
  let W_term2 : ℕ → ℕ → Submodule 𝕜 X := fun j i ↦
    Submodule.map (Rd.subtypeL.comp (TR ^ (k - j + i)) : Rd →ₗ[𝕜] X) F_R.range
  let W_err2 : Submodule 𝕜 X :=
    Submodule.map (Rd.subtypeL.comp (TR ^ (k + 1)) : Rd →ₗ[𝕜] X) F_R.range ⊔
      ((Finset.range (k + 1)).sup (fun j ↦
        ((Finset.range (j + 2)).sup (W_term2 j) : Submodule 𝕜 X)) : Submodule 𝕜 X)
  have hW_err2_fin : FiniteDimensional 𝕜 W_err2 := by
    have h1 := hfin_map (Rd.subtypeL.comp (TR ^ (k + 1)) : Rd →ₗ[𝕜] X)
    have h2 : FiniteDimensional 𝕜
        ((Finset.range (k + 1)).sup (fun j ↦
          ((Finset.range (j + 2)).sup (W_term2 j) : Submodule 𝕜 X)) : Submodule 𝕜 X) :=
      fin_sup_submodules (k + 1) _ (fun j ↦ fin_sup_submodules (j + 2) _ (fun i ↦ hfin_map _))
    exact Submodule.finiteDimensional_sup _ _
  have hle2 : (T ^ (k + 2) * S - T ^ (k + 1)).range ≤ W_err2 := by
    rintro _ ⟨x, rfl⟩
    have hPW_diff : PW ((T ^ (k + 2) * S - T ^ (k + 1)) x) = 0 := by
      change PW ((T ^ (k + 2)) (S x) - (T ^ (k + 1)) x) = 0
      rw [map_sub, hPW_T_pow (k + 2), hPW_S, map_zero, hPW_T_pow (k + 1),
        hTW_d, zero_apply, sub_self]
    have hsplit : (T ^ (k + 2) * S - T ^ (k + 1)) x =
        (PR ((T ^ (k + 2) * S - T ^ (k + 1)) x) : X) := by
      have hd0 := hdecomp ((T ^ (k + 2) * S - T ^ (k + 1)) x)
      rw [hPW_diff, Submodule.coe_zero, add_zero] at hd0
      exact hd0.symm
    change (T ^ (k + 2) * S - T ^ (k + 1)) x ∈ W_err2
    rw [hsplit]
    have hPR_TS : PR ((T ^ (k + 2)) (S x)) =
        (TR ^ (k + 2)) (SR (PR x)) +
          ∑ j ∈ Finset.range (k + 1),
            (TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) := by
      rw [hPR_T_pow, hPW_S]
      have hzero : ∑ j ∈ Finset.range (k + 2), (TR ^ j) (BW ((TW ^ (k + 2 - 1 - j)) 0)) = 0 :=
        Finset.sum_eq_zero (fun j _ ↦ by simp)
      rw [hzero, add_zero, hPR_S, map_add, map_sum]
    have hPR_Td : PR ((T ^ (k + 1)) x) = (TR ^ (k + 1)) (PR x) +
        ∑ j ∈ Finset.range (k + 1), (TR ^ (k - j)) (BW ((TW ^ j) (PW x))) := by
      rw [hPR_T_pow]
      congr 1
      rw [← Finset.sum_flip]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - (k - j) = j := by omega
      rw [hexp]
    have hPR_diff : PR ((T ^ (k + 2) * S - T ^ (k + 1)) x) =
        ((TR ^ (k + 2)) (SR (PR x)) - (TR ^ (k + 1)) (PR x)) +
          ∑ j ∈ Finset.range (k + 1),
            ((TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) -
              (TR ^ (k - j)) (BW ((TW ^ j) (PW x)))) := by
      have hsub_sum :
          (∑ j ∈ Finset.range (k + 1), (TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x))))) -
            (∑ j ∈ Finset.range (k + 1), (TR ^ (k - j)) (BW ((TW ^ j) (PW x)))) =
          ∑ j ∈ Finset.range (k + 1),
            ((TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) -
              (TR ^ (k - j)) (BW ((TW ^ j) (PW x)))) :=
        (Finset.sum_sub_distrib _ _).symm
      change PR ((T ^ (k + 2)) (S x) - (T ^ (k + 1)) x) = _
      rw [map_sub, hPR_TS, hPR_Td, ← hsub_sum]
      abel
    have hmem1 : (((TR ^ (k + 2)) (SR (PR x)) - (TR ^ (k + 1)) (PR x) : Rd) : X) ∈ W_err2 := by
      have heq : (TR ^ (k + 2)) (SR (PR x)) - (TR ^ (k + 1)) (PR x) =
          (TR ^ (k + 1)) (F_R (PR x)) := by
        have h1 : (TR ^ (k + 2)) (SR (PR x)) = (TR ^ (k + 1)) (TR (SR (PR x))) := by
          rw [pow_succ TR (k + 1), ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [h1, ← map_sub]
        rfl
      rw [heq]
      exact Submodule.mem_sup_left ⟨F_R (PR x), ⟨PR x, rfl⟩, rfl⟩
    have hmem2 : ((∑ j ∈ Finset.range (k + 1),
        ((TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) -
          (TR ^ (k - j)) (BW ((TW ^ j) (PW x)))) : Rd) : X) ∈ W_err2 := by
      rw [Submodule.coe_sum]
      refine Submodule.sum_mem W_err2 (fun j hj ↦ Submodule.mem_sup_right ?_)
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      have hexp : k - j + (j + 2) = k + 2 := by omega
      have hchain := hTR_chain (k - j) (j + 2) (BW ((TW ^ j) (PW x)))
      rw [hexp] at hchain
      have hmap_in : (Rd.subtypeL : Rd →ₗ[𝕜] X)
          ((TR ^ (k + 2)) ((SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))) -
            (TR ^ (k - j)) (BW ((TW ^ j) (PW x)))) ∈
          Submodule.map (Rd.subtypeL : Rd →ₗ[𝕜] X)
            ((Finset.range (j + 2)).sup (fun i ↦
              Submodule.map (TR ^ (k - j + i) : Rd →ₗ[𝕜] Rd) F_R.range)) :=
        Submodule.mem_map_of_mem hchain
      have hmap_le :
          Submodule.map (Rd.subtypeL : Rd →ₗ[𝕜] X)
            ((Finset.range (j + 2)).sup (fun i ↦
              Submodule.map (TR ^ (k - j + i) : Rd →ₗ[𝕜] Rd) F_R.range)) ≤
          ((Finset.range (k + 1)).sup (fun j' ↦
            ((Finset.range (j' + 2)).sup (W_term2 j') : Submodule 𝕜 X)) : Submodule 𝕜 X) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Finset.sup_le (fun i hi ↦ ?_)
        rintro _ ⟨v, hv, rfl⟩
        refine (Finset.le_sup
          (f := fun j' ↦ ((Finset.range (j' + 2)).sup (W_term2 j') : Submodule 𝕜 X)) hj) ?_
        refine (Finset.le_sup (f := W_term2 j) hi) ?_
        refine ⟨v, hv, ?_⟩
        simp only [hTR_coe_pow]
        rfl
      exact hmap_le hmap_in
    rw [hPR_diff, Submodule.coe_add]
    exact W_err2.add_mem hmem1 hmem2
  have hfin_range : FiniteDimensional 𝕜 (T ^ (k + 2) * S - T ^ (k + 1)).range :=
    Submodule.finiteDimensional_of_le hle2
  exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)

private lemma exists_isRightDrazinInverseOf_finiteRankMk_succ
    [CompleteSpace 𝕜] (k : ℕ) (T : X →L[𝕜] X)
    (hk1 : k + 1 ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ (k + 1)).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ (k + 1)).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsRightDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) (k + 1) := by
  set d := k + 1
  let Rd : Submodule 𝕜 X := (T ^ d).range
  have hRd_compl : Rd.ClosedComplemented :=
    closedComplemented_range_pow_of_rightBFredholm T hk1 hclosed hcofg hcompl
  obtain ⟨W, hRW⟩ := hRd_compl.exists_isTopCompl
  have hRd_banach : CompleteSpace Rd := hRd_compl.isClosed.completeSpace_coe
  have hW_banach : CompleteSpace W := hRW.symm.closedComplemented.isClosed.completeSpace_coe
  let PR : X →L[𝕜] Rd := Rd.projectionOntoL W hRW
  let PW : X →L[𝕜] W := W.projectionOntoL Rd hRW.symm
  have hdecomp : ∀ x : X, (PR x : X) + (PW x : X) = x := by
    intro x
    have hx : x ∈ Rd ⊔ W := by rw [hRW.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨r, hr, w, hw, rfl⟩
    have hPR_r : PR (r + w) = ⟨r, hr⟩ := Subtype.ext <| by
      have h1 : Rd.projectionL W hRW r = r := (Submodule.projectionL_eq_self_iff hRW r).mpr hr
      have h2 : Rd.projectionL W hRW w = 0 :=
        (Submodule.projectionL_apply_eq_zero_iff hRW).mpr hw
      change Rd.projectionL W hRW (r + w) = r
      rw [map_add, h1, h2, add_zero]
    have hPW_w : PW (r + w) = ⟨w, hw⟩ := Subtype.ext <| by
      have h1 : W.projectionL Rd hRW.symm r = 0 :=
        (Submodule.projectionL_apply_eq_zero_iff hRW.symm).mpr hr
      have h2 : W.projectionL Rd hRW.symm w = w :=
        (Submodule.projectionL_eq_self_iff hRW.symm w).mpr hw
      change W.projectionL Rd hRW.symm (r + w) = w
      rw [map_add, h1, h2, zero_add]
    rw [hPR_r, hPW_w]
  let TR : Rd →L[𝕜] Rd := T.restrict (T.mapsTo_range_pow d)
  let BW : W →L[𝕜] Rd := PR.comp (T.comp W.subtypeL)
  let TW : W →L[𝕜] W := PW.comp (T.comp W.subtypeL)
  have hPR_T : ∀ x : X, PR (T x) = TR (PR x) + BW (PW x) := by
    intro x
    apply Subtype.ext
    have h1 : T x = T (PR x : X) + T (PW x : X) := by rw [← map_add, hdecomp x]
    have hPR_TR : PR (T (PR x : X)) = TR (PR x) := Subtype.ext <| by
      change Rd.projectionL W hRW (T (PR x : X)) = T (PR x : X)
      exact (Submodule.projectionL_eq_self_iff hRW _).mpr (TR (PR x)).property
    change (PR (T x) : X) = (TR (PR x) : X) + (BW (PW x) : X)
    rw [h1, map_add, hPR_TR]; rfl
  have hPW_T : ∀ x : X, PW (T x) = TW (PW x) := by
    intro x
    apply Subtype.ext
    have h1 : T x = T (PR x : X) + T (PW x : X) := by rw [← map_add, hdecomp x]
    have hPW_R : PW (T (PR x : X)) = 0 := Subtype.ext <| by
      change W.projectionL Rd hRW.symm (T (PR x : X)) = 0
      exact (Submodule.projectionL_apply_eq_zero_iff hRW.symm).mpr (TR (PR x)).property
    change (PW (T x) : X) = (TW (PW x) : X)
    rw [h1, map_add, hPW_R, zero_add]; rfl
  have hPW_T_pow : ∀ r : ℕ, ∀ x : X, PW ((T ^ r) x) = (TW ^ r) (PW x) := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ihr =>
      intro x
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPW_T, ihr,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rfl
  have hTW_d : TW ^ d = 0 := by
    ext w
    have hPW_w : PW w.val = w := Subtype.ext <|
      (Submodule.projectionL_eq_self_iff hRW.symm w.val).mpr w.property
    have hTd_mem : (T ^ d) w.val ∈ Rd := ⟨w.val, rfl⟩
    have hPW_Td : PW ((T ^ d) w.val) = 0 := Subtype.ext <|
      (Submodule.projectionL_apply_eq_zero_iff hRW.symm).mpr hTd_mem
    have hpow_eq := hPW_T_pow d w.val
    rw [hPW_w, hPW_Td] at hpow_eq
    exact congrArg Subtype.val hpow_eq.symm
  have hPR_T_pow : ∀ r : ℕ, ∀ x : X,
      PR ((T ^ r) x) = (TR ^ r) (PR x) +
        ∑ j ∈ Finset.range r, (TR ^ j) (BW ((TW ^ (r - 1 - j)) (PW x))) := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ihr =>
      intro x
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPR_T, ihr,
        hPW_T_pow, map_add, map_sum, Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_apply_eq_self]
      have hfirst : TR ((TR ^ r) (PR x)) = (TR ^ (r + 1)) (PR x) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hsum : ∑ j ∈ Finset.range r, TR ((TR ^ j) (BW ((TW ^ (r - 1 - j)) (PW x)))) =
          ∑ j ∈ Finset.range r, (TR ^ (j + 1)) (BW ((TW ^ (r - (j + 1))) (PW x))) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hj_exp : r - 1 - j = r - (j + 1) := by omega
        rw [hj_exp, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
      rw [hfirst, hsum]
      abel
  have hTR_closed0 : IsClosed ((TR.range ⊔ (TR ^ 0).ker : Submodule 𝕜 Rd) : Set Rd) := by
    have hd1 : d + 1 ∈ T.stableIterationSet := stableIterationSet_upward hk1 (Nat.le_succ d)
    have hsup1 : T.range ⊔ (T ^ (d + 1)).ker = T.range ⊔ (T ^ d).ker :=
      range_sup_ker_pow_eq_of_mem_stableIterationSet hk1 (Nat.le_succ d)
    have hinf1 : T.ker ⊓ (T ^ (d + 1)).range = T.ker ⊓ (T ^ d).range :=
      (hk1 (d + 1) (Nat.le_succ d)).symm
    have hRd1_closed : IsClosed ((T ^ (d + 1)).range : Set X) :=
      isClosed_range_pow_of_rightBFredholm (d + 1) T hd1
        (hsup1 ▸ hclosed) (hsup1 ▸ hcofg) (hinf1 ▸ hcompl)
    have heq_range : (TR.range ⊔ (TR ^ 0).ker : Submodule 𝕜 Rd) =
        Submodule.comap Rd.subtype (T ^ (d + 1)).range := by
      have hker0 : (TR ^ 0).ker = ⊥ := by ext y; simp [pow_zero]
      rw [hker0, sup_bot_eq]
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_comap,
        Submodule.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz⟩
        rcases z.property with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hz_eq : T z.val = y.val := congrArg Subtype.val hz
        have hx' : (T ^ d) x = z.val := hx
        rw [← hz_eq, ← hx', ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← pow_succ']
      · rintro ⟨x, hx⟩
        refine ⟨⟨(T ^ d) x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
        change T ((T ^ d) x) = y.val
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
        exact hx
    rw [heq_range]
    exact hRd1_closed.preimage continuous_subtypeVal
  have hTR_cofg0 : (TR.range ⊔ (TR ^ 0).ker : Submodule 𝕜 Rd).CoFG := by
    let Mtop : Submodule 𝕜 X := T.range ⊔ (T ^ d).ker
    obtain ⟨Ztop, hZtop⟩ := Mtop.exists_isCompl
    have : FiniteDimensional 𝕜 (X ⧸ Mtop) := hcofg
    have : FiniteDimensional 𝕜 Ztop :=
      (Submodule.quotientEquivOfIsCompl Mtop Ztop hZtop).finiteDimensional
    let φZ : Ztop →ₗ[𝕜] Rd :=
      { toFun := fun z ↦ ⟨(T ^ d) z.val, ⟨z.val, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (T ^ d) a.val b.val)
        map_smul' := fun c a ↦ Subtype.ext (map_smul (T ^ d) c a.val) }
    let W_R : Submodule 𝕜 Rd := LinearMap.range φZ
    have : FiniteDimensional 𝕜 W_R := Module.Finite.range φZ
    have hsup_top : (TR.range ⊔ (TR ^ 0).ker : Submodule 𝕜 Rd) ⊔ W_R = ⊤ := by
      rw [eq_top_iff]
      rintro y _
      rcases y.property with ⟨x, hx_y⟩
      have hx : x ∈ Mtop ⊔ Ztop := by rw [hZtop.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨m, hm, z, hz, rfl⟩
      rcases Submodule.mem_sup.mp hm with ⟨y₁, ⟨u, hu⟩, n, hn, hyn⟩
      have hm_eq : m = T u + n := by rw [← hyn, ← hu]; rfl
      subst hm_eq
      have hTd_m : (T ^ d) (T u + n) = (T ^ (d + 1)) u := by
        rw [map_add, show (T ^ d) n = 0 from hn, add_zero, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← pow_succ]
      have hleft : (⟨(T ^ d) (T u + n), ⟨T u + n, rfl⟩⟩ : Rd) ∈
          (TR.range ⊔ (TR ^ 0).ker : Submodule 𝕜 Rd) := by
        refine Submodule.mem_sup_left ⟨⟨(T ^ d) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
        change T ((T ^ d) u) = (T ^ d) (T u + n)
        rw [hTd_m, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
      have hright : (⟨(T ^ d) z, ⟨z, rfl⟩⟩ : Rd) ∈ W_R := ⟨⟨z, hz⟩, rfl⟩
      have hy_eq : y =
          (⟨(T ^ d) (T u + n), ⟨T u + n, rfl⟩⟩ : Rd) + (⟨(T ^ d) z, ⟨z, rfl⟩⟩ : Rd) :=
        Subtype.ext (hx_y ▸ map_add (T ^ d) (T u + n) z)
      rw [hy_eq]
      exact Submodule.add_mem_sup hleft hright
    exact coFG_of_sup_finiteDimensional hsup_top
  have hTR_compl0 : (TR.ker ⊓ (TR ^ 0).range : Submodule 𝕜 Rd).ClosedComplemented := by
    obtain ⟨Z₁, hI₁Z₁⟩ := hcompl.exists_isTopCompl
    have hZ₁_closed : IsClosed (Z₁ : Set X) := hI₁Z₁.symm.closedComplemented.isClosed
    have htr0 : (TR ^ 0).range = ⊤ := by ext y; simp [pow_zero]
    let I₁_sub : Submodule 𝕜 Rd := TR.ker ⊓ (TR ^ 0).range
    let Z₁_sub : Submodule 𝕜 Rd := Submodule.comap Rd.subtype Z₁
    have hI₁_closed : IsClosed (I₁_sub : Set Rd) := by
      have hI₁_eq : I₁_sub = TR.ker := by dsimp [I₁_sub]; rw [htr0, inf_top_eq]
      rw [hI₁_eq]
      exact ContinuousLinearMap.isClosed_ker TR
    have hZ₁_sub_closed : IsClosed (Z₁_sub : Set Rd) := hZ₁_closed.preimage continuous_subtypeVal
    have hcompl_sub : IsCompl I₁_sub Z₁_sub := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · ext y
        simp only [Submodule.mem_inf, Submodule.mem_bot, I₁_sub, Z₁_sub, htr0, inf_top_eq,
          LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_comap,
          Submodule.coe_subtype]
        refine ⟨fun ⟨hy_ker, hy_Z⟩ ↦ ?_, fun h ↦ by simp [h]⟩
        have hy_inf : y.val ∈ (T.ker ⊓ Rd) ⊓ Z₁ := ⟨⟨congrArg Subtype.val hy_ker, y.property⟩, hy_Z⟩
        rw [hI₁Z₁.isCompl.inf_eq_bot, Submodule.mem_bot] at hy_inf
        exact Subtype.ext hy_inf
      · rw [eq_top_iff]
        intro y _
        have hy_top : y.val ∈ (T.ker ⊓ Rd) ⊔ Z₁ := by rw [hI₁Z₁.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_top with ⟨i, hi, z, hz, hiz⟩
        have hz_Rd : z ∈ Rd := by
          have : (i + z) - i ∈ Rd := Submodule.sub_mem Rd (hiz ▸ y.property) hi.2
          simpa using this
        have hsum : y = ⟨i, hi.2⟩ + ⟨z, hz_Rd⟩ := Subtype.ext hiz.symm
        rw [hsum]
        refine Submodule.add_mem_sup ⟨Subtype.ext hi.1, by simp [pow_zero]⟩ hz
    exact (hcompl_sub.isTopCompl_of_isClosed hI₁_closed hZ₁_sub_closed).closedComplemented
  obtain ⟨SR, hSR_inv⟩ :=
    exists_isRightDrazinInverseOf_finiteRankMk_zero TR hTR_closed0 hTR_cofg0 hTR_compl0
  rw [isRightDrazinInverseOf_iff] at hSR_inv
  have hTR_SR : TR * SR - 1 ∈ finiteRankTwoSidedIdeal 𝕜 Rd := by
    rw [← finiteRankMk_eq_zero_iff, map_sub, map_mul, map_one]
    have h1 : finiteRankMk 𝕜 Rd TR * finiteRankMk 𝕜 Rd SR = 1 := by simpa using hSR_inv.2.2
    rw [h1, sub_self]
  let S : X →L[𝕜] X :=
    Rd.subtypeL.comp (SR.comp PR +
      ∑ j ∈ Finset.range d, (SR ^ (j + 2)).comp (BW.comp ((TW ^ j).comp PW)))
  have hSx_eq : ∀ x : X, S x =
      ((SR (PR x) : Rd) : X) +
        ((∑ j ∈ Finset.range d, (SR ^ (j + 2)) (BW ((TW ^ j) (PW x))) : Rd) : X) := by
    intro x
    simp only [S, ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, FunLike.coe_sum, Finset.sum_apply,
      Submodule.coe_add, Submodule.coe_sum]
  have hS_mem : ∀ x : X, S x ∈ Rd := fun x ↦ by
    rw [hSx_eq x]
    exact Rd.add_mem (SR (PR x)).property
      (Submodule.coe_mem (∑ j ∈ Finset.range d, (SR ^ (j + 2)) (BW ((TW ^ j) (PW x)))))
  have hPW_S : ∀ x : X, PW (S x) = 0 := by
    intro x
    apply Subtype.ext
    change (W.projectionL Rd hRW.symm (S x) : X) = 0
    exact (Submodule.projectionL_apply_eq_zero_iff hRW.symm).mpr (hS_mem x)
  have hPR_S : ∀ x : X,
      PR (S x) = SR (PR x) + ∑ j ∈ Finset.range d, (SR ^ (j + 2)) (BW ((TW ^ j) (PW x))) := by
    intro x
    apply Subtype.ext
    change (Rd.projectionL W hRW (S x) : X) = _
    rw [(Submodule.projectionL_eq_self_iff hRW (S x)).mpr (hS_mem x), hSx_eq x, Submodule.coe_add]
  have h1_sr : finiteRankMk 𝕜 X T * finiteRankMk 𝕜 X S * finiteRankMk 𝕜 X T =
      finiteRankMk 𝕜 X T ^ 2 * finiteRankMk 𝕜 X S := by
    rw [← map_mul, ← map_mul, ← map_pow, ← map_mul, finiteRankMk_eq_iff]
    exact rightBFredholm_err1_finiteRank k T S Rd W PR PW TR BW TW SR
      hdecomp hPR_T hPW_T hPW_T_pow hPR_T_pow hTW_d hPW_S hPR_S hTR_SR
  have h2_sr : finiteRankMk 𝕜 X T ^ (d + 1) * finiteRankMk 𝕜 X S =
      finiteRankMk 𝕜 X T ^ d := by
    rw [← map_pow, ← map_mul, ← map_pow, finiteRankMk_eq_iff]
    exact rightBFredholm_err2_finiteRank k T S Rd W PR PW TR BW TW SR
      hdecomp hPW_T_pow hPR_T_pow hTW_d hPW_S hPR_S hTR_SR
  refine ⟨T ^ d * S ^ (d + 1), ?_⟩
  simpa only [map_mul, map_pow] using isRightDrazinInverseOf_pow_succ_mul h1_sr h2_sr

private lemma exists_isRightDrazinInverseOf_finiteRankMk_aux
    [CompleteSpace 𝕜] (d : ℕ) (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ d).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsRightDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) d :=
  match d with
  | 0 => exists_isRightDrazinInverseOf_finiteRankMk_zero T hclosed hcofg hcompl
  | k + 1 => exists_isRightDrazinInverseOf_finiteRankMk_succ k T hd hclosed hcofg hcompl

private lemma isRightBFredholm_of_isRightDrazinInvertible_finiteRankMk
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] {T : X →L[𝕜] X}
    (hR : IsRightDrazinInvertible (finiteRankMk 𝕜 X T)) :
    T.IsRightBFredholm := by
  rw [isRightDrazinInvertible_iff] at hR
  obtain ⟨qS, n, hR_inv⟩ := hR
  obtain ⟨S, rfl⟩ := finiteRankMk_surjective qS
  rw [isRightDrazinInverseOf_iff] at hR_inv
  rcases hR_inv with ⟨hcomm, hidem, hpow⟩
  set a := finiteRankMk 𝕜 X T
  set c := finiteRankMk 𝕜 X S
  have hF1_mem : T ^ (n + 1) * S - T ^ n ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [← finiteRankMk_eq_iff, map_mul, map_pow, map_pow]
    exact hpow
  have hF1_fin : FiniteDimensional 𝕜 (T ^ (n + 1) * S - T ^ n).range := by
    rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hF1_mem
    exact Module.Finite.iff_fg.mpr hF1_mem
  have hMn_cofg : (T.range ⊔ (T ^ n).ker).CoFG := by
    obtain ⟨W', hW'_fin, hW'_le⟩ :=
      comap_pow_finiteDimensional_le T n (W := (T ^ (n + 1) * S - T ^ n).range)
    have hsup_top : (T.range ⊔ (T ^ n).ker) ⊔ W' = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hcomap : x - T (S x) ∈
          Submodule.comap ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X)
            (T ^ (n + 1) * S - T ^ n).range := by
        refine ⟨-x, ?_⟩
        rw [map_neg]
        have hpow_S : (T ^ (n + 1)) (S x) = (T ^ n) (T (S x)) := by
          rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        simp only [ContinuousLinearMap.coe_coe, sub_apply, mul_apply_eq_comp, hpow_S, map_sub]
        abel
      have hsub := hW'_le hcomap
      rcases Submodule.mem_sup.mp hsub with ⟨k, hk, w, hw, hkw⟩
      have hsplit : x = (T (S x) + k) + w := calc
        x = T (S x) + (x - T (S x)) := (add_sub_cancel _ _).symm
        _ = T (S x) + (k + w) := by rw [← hkw]
        _ = (T (S x) + k) + w := (add_assoc _ _ _).symm
      rw [hsplit]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨S x, rfl⟩ hk) hw
    exact coFG_of_sup_finiteDimensional hsup_top
  let M_chain : ℕ → Submodule 𝕜 X := fun r ↦ T.range ⊔ (T ^ (n + r)).ker
  have hM_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → M_chain r₁ ≤ M_chain r₂ := by
    intro r₁ r₂ hr
    exact sup_le_sup_left (ker_pow_monotone T (by omega)) T.range
  let Q_chain : ℕ → Submodule 𝕜 (X ⧸ M_chain 0) := fun r ↦
    Submodule.map (M_chain 0).mkQ (M_chain r)
  have hM0_eq : M_chain 0 = T.range ⊔ (T ^ n).ker := by simp [M_chain]
  have : FiniteDimensional 𝕜 (X ⧸ M_chain 0) := hM0_eq ▸ hMn_cofg
  let g : ℕ → ℕ := fun r ↦
    Module.finrank 𝕜 (X ⧸ M_chain 0) - Module.finrank 𝕜 (Q_chain r)
  have hg_anti : Antitone g := fun r₁ r₂ hr ↦ by
    have hQ_le : Q_chain r₁ ≤ Q_chain r₂ := Submodule.map_mono (hM_mono hr)
    exact Nat.sub_le_sub_left (Submodule.finrank_mono hQ_le) _
  obtain ⟨v₀, ⟨r₀, hr₀_eq⟩, hr₀_min⟩ :=
    WellFounded.has_min wellFounded_lt (Set.range g) ⟨g 0, 0, rfl⟩
  have hM_stab : ∀ r : ℕ, M_chain (r₀ + r) = M_chain r₀ := by
    intro r
    have hle_M : M_chain r₀ ≤ M_chain (r₀ + r) := hM_mono (Nat.le_add_right r₀ r)
    have hle_Q : Q_chain r₀ ≤ Q_chain (r₀ + r) := Submodule.map_mono hle_M
    have hfin_Q : Module.finrank 𝕜 (Q_chain (r₀ + r)) = Module.finrank 𝕜 (Q_chain r₀) := by
      have hg_le : g (r₀ + r) ≤ g r₀ := hg_anti (Nat.le_add_right r₀ r)
      have hg_ge : g r₀ ≤ g (r₀ + r) :=
        not_lt.mp fun hlt ↦ hr₀_min (g (r₀ + r)) ⟨r₀ + r, rfl⟩ (hr₀_eq ▸ hlt)
      have hbd1 : Module.finrank 𝕜 (Q_chain r₀) ≤ Module.finrank 𝕜 (X ⧸ M_chain 0) :=
        Submodule.finrank_le (Q_chain r₀)
      have hbd2 : Module.finrank 𝕜 (Q_chain (r₀ + r)) ≤ Module.finrank 𝕜 (X ⧸ M_chain 0) :=
        Submodule.finrank_le (Q_chain (r₀ + r))
      dsimp only [g] at hg_le hg_ge
      omega
    have hQ_eq : Q_chain (r₀ + r) = Q_chain r₀ :=
      (Submodule.eq_of_le_of_finrank_eq hle_Q hfin_Q.symm).symm
    refine le_antisymm ?_ hle_M
    intro x hx
    have hqx : (M_chain 0).mkQ x ∈ Q_chain r₀ := hQ_eq ▸ Submodule.mem_map_of_mem hx
    rcases Submodule.mem_map.mp hqx with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ M_chain 0 :=
      (Submodule.Quotient.mk_eq_zero (M_chain 0)).mp (by
        change (M_chain 0).mkQ (x - y) = 0
        rw [map_sub, sub_eq_zero, hyx])
    have hsum : x = y + (x - y) := by abel
    rw [hsum]
    exact Submodule.add_mem _ hy (hM_mono (Nat.zero_le r₀) hdiff)
  have hstab : n + r₀ ∈ T.stableIterationSet := by
    intro m hm
    refine le_antisymm ?_ (inf_le_inf_left _ (range_pow_antitone T hm))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hstep : ∀ t : ℕ, y ∈ (T ^ (n + r₀ + t)).range := by
      intro t
      induction t with
      | zero => exact hy.2
      | succ t iht =>
        rcases iht with ⟨x, hx⟩
        have hTx0 : (T ^ (n + r₀ + t + 1)) x = 0 := by
          have : T ((T ^ (n + r₀ + t)) x) = 0 := hx.symm ▸ hy.1
          rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ'] at this
        have hx_M : x ∈ M_chain (r₀ + (t + 1)) := by
          change x ∈ T.range ⊔ (T ^ (n + (r₀ + (t + 1)))).ker
          rw [show n + (r₀ + (t + 1)) = n + r₀ + t + 1 by omega]
          exact Submodule.mem_sup_right hTx0
        rw [hM_stab (t + 1)] at hx_M
        rcases Submodule.mem_sup.mp hx_M with ⟨y₁, ⟨u, hu⟩, z, hz, hyz⟩
        have hx_eq : x = T u + z := by rw [← hyz, ← hu]; rfl
        refine ⟨u, ?_⟩
        have hz_t : (T ^ (n + r₀ + t)) z = 0 :=
          ker_pow_monotone T (Nat.le_add_right (n + r₀) t) hz
        have hx' : (T ^ (n + r₀ + t)) (T u + z) = y := hx_eq ▸ hx
        change (T ^ (n + r₀ + (t + 1))) u = y
        rw [← Nat.add_assoc, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ← hx']
        change T ((T ^ (n + r₀ + t)) u) = (T ^ (n + r₀ + t)) (T u + z)
        rw [map_add, hz_t, add_zero, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← pow_succ', pow_succ,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hstep k
  have hne_set : T.stableIterationSet.Nonempty := ⟨n + r₀, hstab⟩
  have hdeg_ne_top : T.stableIterationDegree ≠ ⊤ := by
    classical
    rw [stableIterationDegree_eq_natFind hne_set]
    exact WithTop.coe_ne_top
  set d := T.stableIterationDegree.toNat
  have hd_eq : T.stableIterationDegree = d := (ENat.natCast_toNat hdeg_ne_top).symm
  have hd_set : d ∈ T.stableIterationSet := mem_stableIterationSet_of_stableIterationDegree_eq hd_eq
  set m := max n d
  have hm_set : m ∈ T.stableIterationSet := stableIterationSet_upward hd_set (le_max_right n d)
  have hnm : n ≤ m := le_max_left n d
  have hdm : d ≤ m := le_max_right n d
  have hMd_cofg : (T.range ⊔ (T ^ d).ker).CoFG := by
    rw [← range_sup_ker_pow_eq_of_mem_stableIterationSet hd_set hdm]
    have hle : T.range ⊔ (T ^ n).ker ≤ T.range ⊔ (T ^ m).ker :=
      sup_le_sup_left (ker_pow_monotone T hnm) T.range
    let f : (X ⧸ (T.range ⊔ (T ^ n).ker)) →ₗ[𝕜] (X ⧸ (T.range ⊔ (T ^ m).ker)) :=
      Submodule.factor hle
    have : Module.Finite 𝕜 (X ⧸ (T.range ⊔ (T ^ n).ker)) := hMn_cofg
    exact Module.Finite.of_surjective f (Submodule.factor_surjective hle)
  have hac_pow : a ^ (m + 1) * c = a ^ m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
    rw [hk]
    calc a ^ (n + k + 1) * c
        = a ^ k * (a ^ (n + 1) * c) := by
          rw [show n + k + 1 = k + (n + 1) by omega, pow_add, mul_assoc]
      _ = a ^ k * a ^ n := by rw [hpow]
      _ = a ^ (n + k) := by rw [Nat.add_comm n k, pow_add]
  have hac_collapse : ∀ k : ℕ, a ^ (k + 1) * c ^ (k + 1) = a * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      calc a ^ (k + 2) * c ^ (k + 2)
          = a ^ (k + 1) * (a * c ^ 2) * c ^ k := by
            rw [pow_succ a (k + 1), show k + 2 = 2 + k by omega, pow_add c 2 k]
            simp only [mul_assoc]
        _ = a ^ (k + 1) * c ^ (k + 1) := by rw [hidem, mul_assoc, ← pow_succ' c k]
        _ = a * c := ihk
  have hac_a_pow : ∀ r : ℕ, (a * c) * a ^ r = a ^ (r + 1) * c := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc (a * c) * a ^ (r + 1)
          = ((a * c) * a ^ r) * a := by rw [pow_succ, ← mul_assoc]
        _ = (a ^ (r + 1) * c) * a := by rw [ihr]
        _ = a ^ r * (a * c * a) := by rw [pow_succ a r]; simp only [mul_assoc]
        _ = a ^ r * (a ^ 2 * c) := by rw [hcomm]
        _ = a ^ (r + 2) * c := by
          rw [sq, ← mul_assoc, ← mul_assoc, ← pow_succ a r, ← pow_succ a (r + 1)]
  have har_cr_ar : ∀ r : ℕ, m ≤ r → (a ^ r * c ^ r) * a ^ r = a ^ r := by
    intro r hmr
    have har_pow : a ^ (r + 1) * c = a ^ r := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmr
      calc a ^ (m + j + 1) * c
          = a ^ j * (a ^ (m + 1) * c) := by
            rw [show m + j + 1 = j + (m + 1) by omega, pow_add, mul_assoc]
        _ = a ^ j * a ^ m := by rw [hac_pow]
        _ = a ^ (m + j) := by rw [Nat.add_comm m j, pow_add]
    rcases r with _ | r'
    · simp
    · rw [hac_collapse r', hac_a_pow (r' + 1), har_pow]
  have hrange_pow_compl : ∀ r : ℕ, m ≤ r → ((T ^ r).range).ClosedComplemented := by
    intro r hmr
    rcases Nat.eq_zero_or_pos r with rfl | _
    · have : (T ^ 0).range = ⊤ := by ext x; simp [pow_zero]
      rw [this]; exact Submodule.closedComplemented_top
    · let Er : X →L[𝕜] X := T ^ r * S ^ r
      have har := har_cr_ar r hmr
      have hEr_idem : Er ^ 2 - Er ∈ finiteRankTwoSidedIdeal 𝕜 X := by
        rw [← finiteRankMk_eq_zero_iff, map_sub, map_pow, map_mul, map_pow, map_pow]
        calc (a ^ r * c ^ r) ^ 2 - a ^ r * c ^ r
            = ((a ^ r * c ^ r) * a ^ r) * c ^ r - a ^ r * c ^ r := by
              rw [sq]; simp only [mul_assoc]
          _ = a ^ r * c ^ r - a ^ r * c ^ r := by rw [har]
          _ = 0 := sub_self _
      have hKEr_compl : (1 - Er).ker.ClosedComplemented :=
        closedComplemented_of_almost_idempotent hEr_idem
      obtain ⟨Z_Er, hKEr_ZEr⟩ := hKEr_compl.exists_isTopCompl
      have hKEr_le : (1 - Er).ker ≤ (T ^ r).range := by
        intro y hy
        have hyE : y - (T ^ r) ((S ^ r) y) = 0 := hy
        exact ⟨(S ^ r) y, (sub_eq_zero.mp hyE).symm⟩
      have h1Er_Tr : (1 - Er) * T ^ r ∈ finiteRankTwoSidedIdeal 𝕜 X := by
        rw [← finiteRankMk_eq_zero_iff, map_mul, map_sub, map_one, map_pow, sub_mul, one_mul]
        simp only [Er, map_mul, map_pow]
        rw [har, sub_self]
      have h1Er_Tr_fin : FiniteDimensional 𝕜 ((1 - Er) * T ^ r).range := by
        rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at h1Er_Tr
        exact Module.Finite.iff_fg.mpr h1Er_Tr
      let Wr : Submodule 𝕜 X := (T ^ r).range ⊓ Z_Er
      let φr : Wr →ₗ[𝕜] ((1 - Er) * T ^ r).range :=
        { toFun := fun w ↦ ⟨(1 - Er) w.val, by
            rcases w.property.1 with ⟨x, hx_eq⟩
            refine ⟨x, ?_⟩
            rw [← hx_eq]; rfl⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (1 - Er) a.val b.val)
          map_smul' := fun s a ↦ Subtype.ext (map_smul (1 - Er) s a.val) }
      have hφr_inj : Function.Injective φr := by
        intro w₁ w₂ hw
        have hdiff_ker : (w₁ : X) - (w₂ : X) ∈ (1 - Er).ker := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hw
        have hdiff_inf : (w₁ : X) - (w₂ : X) ∈ (1 - Er).ker ⊓ Z_Er :=
          ⟨hdiff_ker, Submodule.sub_mem Z_Er w₁.property.2 w₂.property.2⟩
        rw [hKEr_ZEr.isCompl.inf_eq_bot, Submodule.mem_bot] at hdiff_inf
        exact Subtype.ext (sub_eq_zero.mp hdiff_inf)
      have : FiniteDimensional 𝕜 Wr := FiniteDimensional.of_injective φr hφr_inj
      have hTr_eq : (T ^ r).range = (1 - Er).ker ⊔ Wr := by
        refine le_antisymm ?_ (sup_le hKEr_le inf_le_left)
        intro y hy
        have hy_split : y ∈ (1 - Er).ker ⊔ Z_Er := by rw [hKEr_ZEr.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_split with ⟨u, hu, z, hz, rfl⟩
        have hz_range : z ∈ (T ^ r).range := by
          have : (u + z) - u ∈ (T ^ r).range := Submodule.sub_mem (T ^ r).range hy (hKEr_le hu)
          simpa using this
        exact Submodule.add_mem_sup hu ⟨hz_range, hz⟩
      have hTr_closed : IsClosed ((T ^ r).range : Set X) := by
        rw [hTr_eq]
        exact Submodule.isClosed_sup_finiteDimensional (1 - Er).ker Wr hKEr_compl.isClosed
      have : FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 X) := inferInstance
      exact closedComplemented_of_near hTr_closed hKEr_compl
        (W₁ := Wr) (W₂ := ⊥) (hTr_eq ▸ le_rfl) (hKEr_le.trans le_sup_left)
  have hMd_closed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) := by
    rw [← range_sup_ker_pow_eq_of_mem_stableIterationSet hd_set hdm]
    have hRm1_closed : IsClosed ((T ^ (m + 1)).range : Set X) :=
      (hrange_pow_compl (m + 1) (by omega)).isClosed
    have hpre : ((T.range ⊔ (T ^ m).ker : Submodule 𝕜 X) : Set X) =
        (T ^ m) ⁻¹' ((T ^ (m + 1)).range : Set X) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_sup, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
        refine ⟨y, ?_⟩
        rw [map_add, show (T ^ m) z = 0 from hz, add_zero,
          ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
      · rintro ⟨y, hy⟩
        refine ⟨T y, ⟨y, rfl⟩, x - T y, ?_, add_sub_cancel _ _⟩
        change (T ^ m) (x - T y) = 0
        rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← pow_succ, hy, sub_self]
    rw [hpre]
    exact hRm1_closed.preimage (T ^ m).continuous
  have hcompl_inf : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented := by
    rw [hd_set m hdm]
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]
      have hker_eq : T.ker ⊓ (T ^ 0).range = T.ker := by ext x; simp [pow_zero]
      rw [hker_eq]
      have hac0 : a * c = 1 := by simpa [hm0] using hac_pow
      have hca_idem : c * a * (c * a) = c * a := by
        calc c * a * (c * a) = c * (a * c) * a := by simp only [mul_assoc]
          _ = c * a := by rw [hac0, mul_one]
      let E₀ : X →L[𝕜] X := 1 - S * T
      have hE₀_idem : E₀ ^ 2 - E₀ ∈ finiteRankTwoSidedIdeal 𝕜 X := by
        rw [← finiteRankMk_eq_zero_iff, map_sub, map_pow, map_sub, map_one, map_mul, sq]
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        rw [hca_idem]
        abel
      have hST_compl : (S * T).ker.ClosedComplemented := by
        have heq : (1 - E₀ : X →L[𝕜] X) = S * T := sub_sub_cancel 1 (S * T)
        simpa [heq] using closedComplemented_of_almost_idempotent hE₀_idem
      have hTST_fin : FiniteDimensional 𝕜 (T - T * S * T).range := by
        have hmem : T - T * S * T ∈ finiteRankTwoSidedIdeal 𝕜 X := by
          rw [← finiteRankMk_eq_zero_iff, map_sub, map_mul, map_mul, hac0, one_mul, sub_self]
        rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hmem
        exact Module.Finite.iff_fg.mpr hmem
      let U₀ : Submodule 𝕜 X := (S * T).ker
      have hT_le_U₀ : T.ker ≤ U₀ := by
        intro x hx
        change S (T x) = 0
        rw [show T x = 0 from hx, map_zero]
      obtain ⟨W₀, hTW₀⟩ := T.ker.exists_isCompl
      let W₁ : Submodule 𝕜 X := W₀ ⊓ U₀
      let ψ₀ : W₁ →ₗ[𝕜] (T - T * S * T).range :=
        { toFun := fun w ↦ ⟨T w.val, ⟨w.val, by
            change T w.val - T (S (T w.val)) = T w.val
            rw [show S (T w.val) = 0 from w.property.2, map_zero, sub_zero]⟩⟩
          map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
          map_smul' := fun s a ↦ Subtype.ext (map_smul T s a.val) }
      have hψ₀_inj : Function.Injective ψ₀ := by
        intro w₁ w₂ hw
        have hw_sub : w₁.val - w₂.val ∈ T.ker ⊓ W₀ :=
          ⟨by change T (w₁.val - w₂.val) =
              0; rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hw,
            W₀.sub_mem w₁.property.1 w₂.property.1⟩
        rw [hTW₀.inf_eq_bot, Submodule.mem_bot] at hw_sub
        exact Subtype.ext (sub_eq_zero.mp hw_sub)
      have : FiniteDimensional 𝕜 W₁ := FiniteDimensional.of_injective ψ₀ hψ₀_inj
      have hU₀_eq : U₀ = T.ker ⊔ W₁ := by
        refine le_antisymm ?_ (sup_le hT_le_U₀ inf_le_right)
        intro u hu
        have hu_top : u ∈ T.ker ⊔ W₀ := by rw [hTW₀.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hu_top with ⟨k, hk, w, hw, rfl⟩
        have hwU : w ∈ U₀ := by
          have : (k + w) - k ∈ U₀ := U₀.sub_mem hu (hT_le_U₀ hk)
          simpa using this
        exact Submodule.add_mem_sup hk ⟨hw, hwU⟩
      have : FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 X) := inferInstance
      exact closedComplemented_of_near (M := T.ker) (A := U₀) (W₁ := ⊥) (W₂ := W₁)
        (ContinuousLinearMap.isClosed_ker T) hST_compl
        (hT_le_U₀.trans le_sup_left) (hU₀_eq ▸ le_rfl)
    · let Rm : Submodule 𝕜 X := (T ^ m).range
      have hRm_compl : Rm.ClosedComplemented := hrange_pow_compl m le_rfl
      have hRm_banach : CompleteSpace Rm := hRm_compl.isClosed.completeSpace_coe
      let TR : Rm →L[𝕜] Rm := T.restrict (T.mapsTo_range_pow m)
      let U₀ : X →L[𝕜] X := T ^ m * S ^ (m + 1)
      have hU₀_mem : ∀ x : X, U₀ x ∈ Rm := fun x ↦ ⟨(S ^ (m + 1)) x, rfl⟩
      let UR : Rm →L[𝕜] Rm :=
        { toFun := fun y ↦ ⟨U₀ y.val, hU₀_mem y.val⟩
          map_add' := fun a b ↦ Subtype.ext (map_add U₀ a.val b.val)
          map_smul' := fun s a ↦ Subtype.ext (map_smul U₀ s a.val)
          cont := (U₀.continuous.comp continuous_subtypeVal).subtype_mk (fun y ↦ hU₀_mem y.val) }
      let FR : Rm →L[𝕜] Rm := TR * UR - 1
      have hFR_fin : FiniteDimensional 𝕜 FR.range := by
        have hquo : a ^ (m + 1) * c ^ (m + 1) * a ^ m = a ^ m := by
          calc a ^ (m + 1) * c ^ (m + 1) * a ^ m
              = (a * c) * a ^ m := by rw [hac_collapse m]
            _ = a ^ (m + 1) * c := hac_a_pow m
            _ = a ^ m := hac_pow
        have hmem_X : (T * U₀ - 1) * T ^ m ∈ finiteRankTwoSidedIdeal 𝕜 X := by
          rw [← finiteRankMk_eq_zero_iff, map_mul, map_sub, map_one, map_pow]
          simp only [U₀, map_mul, map_pow]
          rw [sub_mul, one_mul, ← mul_assoc a (a ^ m), ← pow_succ']
          rw [hquo, sub_self]
        have hfin_X : FiniteDimensional 𝕜 ((T * U₀ - 1) * T ^ m).range := by
          rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hmem_X
          exact Module.Finite.iff_fg.mpr hmem_X
        let ι : FR.range →ₗ[𝕜] ((T * U₀ - 1) * T ^ m).range :=
          { toFun := fun z ↦ ⟨z.val.val, by
              rcases z.property with ⟨y, hy⟩
              rcases y.property with ⟨x, hx⟩
              refine ⟨x, ?_⟩
              change (T (U₀ ((T ^ m) x)) - (T ^ m) x) = z.val.val
              have hy_val : (FR y : X) = z.val.val := congrArg (fun u : Rm ↦ (u : X)) hy
              have hx' : (T ^ m) x = y.val := hx
              rw [← hy_val, hx']
              rfl⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact FiniteDimensional.of_injective ι
          (fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h)))
      let K₀ : Submodule 𝕜 Rm := FR.ker
      have hK₀_closed : IsClosed (K₀ : Set Rm) := ContinuousLinearMap.isClosed_ker FR
      have hK₀_cofg : K₀.CoFG := by
        change Module.Finite 𝕜 (Rm ⧸ LinearMap.ker (FR : Rm →ₗ[𝕜] Rm))
        exact Module.Finite.equiv (LinearMap.quotKerEquivRange (FR : Rm →ₗ[𝕜] Rm)).symm
      let K₁ : Submodule 𝕜 Rm := Submodule.comap (TR : Rm →ₗ[𝕜] Rm) K₀
      have hK₁_cofg : K₁.CoFG := by
        let f : (Rm ⧸ K₁) →ₗ[𝕜] (Rm ⧸ K₀) :=
          Submodule.mapQ K₁ K₀ (TR : Rm →ₗ[𝕜] Rm) le_rfl
        have hf_inj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro q hq
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) K₁ q
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
          exact (Submodule.Quotient.mk_eq_zero K₁).mpr hq
        have : FiniteDimensional 𝕜 (Rm ⧸ K₀) := hK₀_cofg
        exact FiniteDimensional.of_injective f hf_inj
      let W₀ : Submodule 𝕜 Rm :=
        Submodule.comap (TR : Rm →ₗ[𝕜] Rm) K₀ ⊓ (UR * TR - 1).ker
      have hW₀_closed : IsClosed (W₀ : Set Rm) :=
        (hK₀_closed.preimage TR.continuous).inter (ContinuousLinearMap.isClosed_ker _)
      have hTR_UR_fix : ∀ k ∈ K₀, TR (UR k) = k := by
        intro k hk
        have hfk : TR (UR k) - k = 0 := hk
        exact sub_eq_zero.mp hfk
      have hdisj_TR_W₀ : Disjoint TR.ker W₀ := by
        rw [disjoint_iff]
        ext u
        simp only [Submodule.mem_inf, Submodule.mem_bot, W₀, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
        refine ⟨fun ⟨hu_ker, _, hu_fix⟩ ↦ ?_, fun h ↦ by simp [h]⟩
        have hu_eq : UR (TR u) = u := by
          change (UR * TR) u = (1 : Rm →L[𝕜] Rm) u at hu_fix
          simpa [one_apply_eq_self] using hu_fix
        rw [← hu_eq, hu_ker, map_zero]
      have hsup_TR_W₀ : TR.ker ⊔ W₀ = K₁ := by
        refine le_antisymm (sup_le ?_ inf_le_left) ?_
        · intro u hu
          change TR u ∈ K₀
          rw [show TR u = 0 from hu]
          exact K₀.zero_mem
        · intro u hu
          have hTRu : TR u ∈ K₀ := hu
          let w : Rm := UR (TR u)
          have hw_W₀ : w ∈ W₀ := by
            refine ⟨?_, ?_⟩
            · change TR (UR (TR u)) ∈ K₀
              rw [hTR_UR_fix (TR u) hTRu]
              exact hTRu
            · change UR (TR (UR (TR u))) - UR (TR u) = 0
              rw [hTR_UR_fix (TR u) hTRu, sub_self]
          have huw_ker : u - w ∈ TR.ker := by
            change TR (u - w) = 0
            rw [map_sub, show TR w = TR (UR (TR u)) from rfl, hTR_UR_fix (TR u) hTRu, sub_self]
          have hsplit : u = (u - w) + w := by abel
          rw [hsplit]
          exact Submodule.add_mem_sup huw_ker hw_W₀
      obtain ⟨V₁, hK₁V₁⟩ := K₁.exists_isCompl
      have : FiniteDimensional 𝕜 (Rm ⧸ K₁) := hK₁_cofg
      have : FiniteDimensional 𝕜 V₁ :=
        (Submodule.quotientEquivOfIsCompl K₁ V₁ hK₁V₁).finiteDimensional
      let W_tot : Submodule 𝕜 Rm := W₀ ⊔ V₁
      have hW_tot_closed : IsClosed (W_tot : Set Rm) :=
        Submodule.isClosed_sup_finiteDimensional W₀ V₁ hW₀_closed
      have hcompl_TR : IsCompl TR.ker W_tot := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · ext u
          simp only [Submodule.mem_inf, Submodule.mem_bot, W_tot, Submodule.mem_sup]
          refine ⟨fun ⟨hu_ker, w₀, hw₀, v₁, hv₁, hwv⟩ ↦ ?_,
            fun h ↦ ⟨h ▸ TR.ker.zero_mem, 0, W₀.zero_mem, 0, V₁.zero_mem,
              (add_zero (0 : Rm)).trans h.symm⟩⟩
          have hv₁_K₁ : v₁ ∈ K₁ ⊓ V₁ := by
            refine ⟨?_, hv₁⟩
            have heq : v₁ = u - w₀ := by rw [← hwv]; abel
            rw [heq, ← hsup_TR_W₀]
            exact Submodule.sub_mem _ (Submodule.mem_sup_left hu_ker)
              (Submodule.mem_sup_right hw₀)
          rw [hK₁V₁.inf_eq_bot, Submodule.mem_bot] at hv₁_K₁
          subst hv₁_K₁
          rw [add_zero] at hwv
          have hw_inf : w₀ ∈ TR.ker ⊓ W₀ := ⟨hwv ▸ hu_ker, hw₀⟩
          rw [hdisj_TR_W₀.eq_bot, Submodule.mem_bot] at hw_inf
          rw [← hwv, hw_inf]
        · rw [← sup_assoc, hsup_TR_W₀, hK₁V₁.sup_eq_top]
      obtain ⟨Z_R, hRmZR⟩ := hRm_compl.exists_isTopCompl
      have hZ_R_closed : IsClosed (Z_R : Set X) := hRmZR.symm.closedComplemented.isClosed
      have hZ_R_banach : CompleteSpace Z_R := hZ_R_closed.completeSpace_coe
      let W_X : Submodule 𝕜 X := Submodule.map Rm.subtype W_tot
      let I_m : Submodule 𝕜 X := T.ker ⊓ Rm
      have hI_m_closed : IsClosed (I_m : Set X) :=
        (ContinuousLinearMap.isClosed_ker T).inter hRm_compl.isClosed
      let W_all : Submodule 𝕜 X := W_X ⊔ Z_R
      have hcompl_all : IsCompl I_m W_all := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · ext x
          simp only [Submodule.mem_inf, Submodule.mem_bot, W_all, Submodule.mem_sup,
            W_X, Submodule.mem_map, Submodule.coe_subtype]
          refine ⟨fun ⟨hxIm, _, ⟨w, hwW, rfl⟩, z, hzZ, hwz⟩ ↦ ?_,
            fun h ↦ ⟨h ▸ I_m.zero_mem, 0, ⟨0, W_tot.zero_mem, rfl⟩, 0, Z_R.zero_mem,
              (add_zero (0 : X)).trans h.symm⟩⟩
          have hz_inf : z ∈ Rm ⊓ Z_R := by
            refine ⟨?_, hzZ⟩
            have heq : z = x - w.val := by rw [← hwz]; abel
            rw [heq]
            exact Rm.sub_mem hxIm.2 w.property
          rw [hRmZR.isCompl.inf_eq_bot, Submodule.mem_bot] at hz_inf
          subst hz_inf
          rw [add_zero] at hwz
          have hw_ker : w ∈ TR.ker ⊓ W_tot := by
            refine ⟨?_, hwW⟩
            apply Subtype.ext
            change T w.val = 0
            rw [hwz]
            exact hxIm.1
          rw [hcompl_TR.inf_eq_bot, Submodule.mem_bot] at hw_ker
          rw [← hwz, hw_ker, Submodule.coe_zero]
        · rw [eq_top_iff]
          intro x _
          have hx_top : x ∈ Rm ⊔ Z_R := by rw [hRmZR.isCompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hx_top with ⟨r, hr, z, hz, rfl⟩
          have hr_split : (⟨r, hr⟩ : Rm) ∈ TR.ker ⊔ W_tot := by
            rw [hcompl_TR.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hr_split with ⟨k, hk, w, hw, hkw⟩
          have hxeq : r + z = k.val + (w.val + z) := by
            have hr_eq : r = k.val + w.val := congrArg Subtype.val hkw.symm
            rw [hr_eq, add_assoc]
          rw [hxeq]
          exact Submodule.add_mem_sup ⟨Subtype.ext_iff.mp hk, k.property⟩
            (Submodule.add_mem_sup ⟨w, hw, rfl⟩ hz)
      have hW_all_closed : IsClosed (W_all : Set X) := by
        let Φ_all : Rm × Z_R →L[𝕜] X := Rm.subtypeL.coprod Z_R.subtypeL
        have hΦ_ker : LinearMap.ker (Φ_all : Rm × Z_R →ₗ[𝕜] X) = ⊥ := by
          rw [eq_bot_iff]
          rintro ⟨r, z⟩ hrz
          have heq0 : r.val + z.val = 0 := hrz
          have hr_inf : r.val ∈ Rm ⊓ Z_R :=
            ⟨r.property, by rw [eq_neg_of_add_eq_zero_left heq0]; exact Z_R.neg_mem z.property⟩
          rw [hRmZR.isCompl.inf_eq_bot, Submodule.mem_bot] at hr_inf
          have hr0 : r = 0 := Subtype.ext hr_inf
          subst hr0
          simp only [Submodule.coe_zero, zero_add] at heq0
          exact Prod.ext rfl (Subtype.ext heq0)
        have hΦ_range : LinearMap.range (Φ_all : Rm × Z_R →ₗ[𝕜] X) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hx : x ∈ Rm ⊔ Z_R := by rw [hRmZR.isCompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hx with ⟨r, hr, z, hz, rfl⟩
          exact ⟨⟨⟨r, hr⟩, ⟨z, hz⟩⟩, rfl⟩
        let eAll : (Rm × Z_R) ≃L[𝕜] X :=
          ContinuousLinearEquiv.ofBijective Φ_all hΦ_ker hΦ_range
        have himg : (W_all : Set X) = eAll '' ((W_tot : Set Rm) ×ˢ (Set.univ : Set Z_R)) := by
          ext x
          simp only [SetLike.mem_coe, W_all, Submodule.mem_sup, W_X, Submodule.mem_map,
            Submodule.coe_subtype, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, z, hz, rfl⟩
            exact ⟨(w, ⟨z, hz⟩), hw, rfl⟩
          · rintro ⟨⟨w, z⟩, hw, rfl⟩
            exact ⟨w.val, ⟨w, hw, rfl⟩, z.val, z.property, rfl⟩
        rw [himg]
        exact eAll.toHomeomorph.isClosed_image.mpr (hW_tot_closed.prod isClosed_univ)
      exact (hcompl_all.isTopCompl_of_isClosed hI_m_closed hW_all_closed).closedComplemented
  rw [isRightBFredholm_iff]
  exact ⟨d, hd_eq, hMd_closed, hMd_cofg, hcompl_inf⟩

/-- Hamdan--Berkani Atkinson-type theorem for right B-Fredholm operators: a bounded linear
operator $T \in \mathcal{B}(X)$ on a Banach space $X$ is right B-Fredholm if and only if its
image $\pi(T)$ in the quotient algebra $\mathcal{B}(X)/\mathcal{F}(X)$ is right Drazin
invertible. -/
theorem isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] (T : X →L[𝕜] X) :
    T.IsRightBFredholm ↔ IsRightDrazinInvertible (finiteRankMk 𝕜 X T) := by
  refine ⟨fun hR ↦ ?_, isRightBFredholm_of_isRightDrazinInvertible_finiteRankMk⟩
  rw [isRightBFredholm_iff] at hR
  rcases hR with ⟨d, hd_eq, hclosed, hcofg, hcompl⟩
  have hd_set : d ∈ T.stableIterationSet := mem_stableIterationSet_of_stableIterationDegree_eq hd_eq
  obtain ⟨S, hS⟩ := exists_isRightDrazinInverseOf_finiteRankMk_aux d T hd_set hclosed hcofg hcompl
  rw [isRightDrazinInvertible_iff]
  exact ⟨finiteRankMk 𝕜 X S, d, hS⟩

end RightBFredholmAtkinson

end ContinuousLinearMap

end
