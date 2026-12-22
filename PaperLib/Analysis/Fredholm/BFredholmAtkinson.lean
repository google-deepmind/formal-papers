/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.BFredholmDecomposition

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Atkinson-Type Theorem for Left B-Fredholm Operators

Atkinson-type characterization of left B-Fredholm operators on Banach spaces modulo the two-sided
ideal of finite-rank operators (Berkani 1999; Hamdan--Berkani 2024):

* `ContinuousLinearMap.isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk`:
  $T \in \mathcal{B}(X)$ is left B-Fredholm iff $\pi(T) \in \mathcal{B}(X)/\mathcal{F}(X)$ is
  left Drazin invertible.

## Main declarations

* `ContinuousLinearMap.isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter GeneralizedInverse Module Submodule Topology

namespace ContinuousLinearMap

section LeftBFredholmAtkinson

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma exists_isLeftDrazinInverseOf_finiteRankMk_zero
    [IsRCLikeNormedField 𝕜] (T : X →L[𝕜] X)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ 0).range : Submodule 𝕜 X))
    (hcompl : (T.range ⊔ (T ^ 0).ker).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsLeftDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) 0 := by
  have hker_fin : FiniteDimensional 𝕜 T.ker := by
    have heq : T.ker = T.ker ⊓ (T ^ 0).range := by
      ext x; simp [pow_zero]
    rw [heq]; exact hfin
  have hrange_compl : T.range.ClosedComplemented := by
    have heq : T.range = T.range ⊔ (T ^ 0).ker := by
      ext x
      simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker]
      exact ⟨fun hx ↦ ⟨x, hx, 0, rfl, add_zero x⟩, fun ⟨y, hy, z, hz, hyz⟩ ↦ by
        have hz0 : z = 0 := hz
        rw [← hyz, hz0, add_zero]; exact hy⟩
    rw [heq]; exact hcompl
  obtain ⟨W, hKW⟩ := (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isTopCompl
  have hW_closed : IsClosed (W : Set X) := hKW.symm.closedComplemented.isClosed
  have hW_banach : CompleteSpace W := hW_closed.completeSpace_coe
  have hR_closed : IsClosed (T.range : Set X) := hrange_compl.isClosed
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
  obtain ⟨ZR, hRZR⟩ := hrange_compl.exists_isTopCompl
  let PR : X →L[𝕜] T.range := T.range.projectionOntoL ZR hRZR
  let S : X →L[𝕜] X := W.subtypeL.comp (eW.symm.toContinuousLinearMap.comp PR)
  have hST_ideal : S * T - 1 ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [mem_finiteRankTwoSidedIdeal_iff]
    have hle : (S * T - 1).range ≤ T.ker := by
      rintro _ ⟨x, rfl⟩
      have hxKW : x ∈ T.ker ⊔ W := by rw [hKW.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hxKW with ⟨k, hk, w, hw, rfl⟩
      have hTw_eq : eW ⟨w, hw⟩ = ⟨T (k + w), ⟨k + w, rfl⟩⟩ := Subtype.ext <| by
        change T w = T (k + w)
        rw [map_add, show T k = 0 from hk, zero_add]
      have hPR : PR (T (k + w)) = ⟨T (k + w), ⟨k + w, rfl⟩⟩ :=
        Subtype.ext ((Submodule.projectionL_eq_self_iff hRZR (T (k + w))).mpr ⟨k + w, rfl⟩)
      have hSTx : (S * T) (k + w) = w := by
        change W.subtypeL (eW.symm (PR (T (k + w)))) = w
        rw [hPR, ← hTw_eq]
        exact congrArg Subtype.val (eW.symm_apply_apply ⟨w, hw⟩)
      change (S * T) (k + w) - (k + w) ∈ T.ker
      rw [hSTx]
      have heq : w - (k + w) = -k := by abel
      rw [heq]
      exact T.ker.neg_mem hk
    have hfin_range : FiniteDimensional 𝕜 (S * T - 1).range :=
      Submodule.finiteDimensional_of_le hle
    exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)
  have hST_quot : finiteRankMk 𝕜 X S * finiteRankMk 𝕜 X T = 1 := by
    rw [← map_mul, ← map_one (finiteRankMk 𝕜 X), finiteRankMk_eq_iff]
    exact hST_ideal
  refine ⟨S, ?_⟩
  rw [isLeftDrazinInverseOf_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, hST_quot, mul_one, sq, ← mul_assoc, hST_quot, one_mul]
  · rw [sq, mul_assoc, hST_quot, mul_one]
  · simpa using hST_quot

private lemma exists_isLeftDrazinInverseOf_finiteRankMk_succ
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ) (T : X →L[𝕜] X)
    (hk1 : k + 1 ∈ T.stableIterationSet)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X))
    (hcompl : (T.range ⊔ (T ^ (k + 1)).ker).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsLeftDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) (k + 1) := by
    set d := k + 1
    let N : Submodule 𝕜 X := (T ^ d).ker
    have hN_compl : N.ClosedComplemented :=
      closedComplemented_ker_pow_of_leftBFredholm T hk1 hfin hcompl
    obtain ⟨M₀, hNM₀⟩ := hN_compl.exists_isTopCompl
    have hN_banach : CompleteSpace N := hN_compl.isClosed.completeSpace_coe
    have hM₀_banach : CompleteSpace M₀ := hNM₀.symm.closedComplemented.isClosed.completeSpace_coe
    let PN : X →L[𝕜] N := N.projectionOntoL M₀ hNM₀
    let PM : X →L[𝕜] M₀ := M₀.projectionOntoL N hNM₀.symm
    have hdecomp : ∀ x : X, (PN x : X) + (PM x : X) = x := by
      intro x
      have hx : x ∈ N ⊔ M₀ := by rw [hNM₀.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨n, hn, m, hm, rfl⟩
      have hPN_n : PN (n + m) = ⟨n, hn⟩ := Subtype.ext <| by
        have h1 : N.projectionL M₀ hNM₀ n = n := (Submodule.projectionL_eq_self_iff hNM₀ n).mpr hn
        have h2 : N.projectionL M₀ hNM₀ m = 0 :=
          (Submodule.projectionL_apply_eq_zero_iff hNM₀).mpr hm
        change N.projectionL M₀ hNM₀ (n + m) = n
        rw [map_add, h1, h2, add_zero]
      have hPM_m : PM (n + m) = ⟨m, hm⟩ := Subtype.ext <| by
        have h1 : M₀.projectionL N hNM₀.symm n = 0 :=
          (Submodule.projectionL_apply_eq_zero_iff hNM₀.symm).mpr hn
        have h2 : M₀.projectionL N hNM₀.symm m = m :=
          (Submodule.projectionL_eq_self_iff hNM₀.symm m).mpr hm
        change M₀.projectionL N hNM₀.symm (n + m) = m
        rw [map_add, h1, h2, zero_add]
      rw [hPN_n, hPM_m]
    have hTN_mem : ∀ n : N, T n.val ∈ N := fun n ↦ by
      change (T ^ d) (T n.val) = 0
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        show (T ^ d) n.val = 0 from n.property, map_zero]
    let TN : N →L[𝕜] N :=
      { toFun := fun n ↦ ⟨T n.val, hTN_mem n⟩
        map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
        map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.val)
        cont := (T.continuous.comp continuous_subtypeVal).subtype_mk hTN_mem }
    have hTN_pow : ∀ r : ℕ, ∀ n : N, ((TN ^ r) n : X) = (T ^ r) n.val := by
      intro r
      induction r with
      | zero => intro n; rfl
      | succ r ihr =>
        intro n
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change T ((TN ^ r) n : X) = (T ^ (r + 1)) n.val
        rw [ihr, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hTN_d : TN ^ d = 0 := by
      ext n
      have hn0 : (T ^ d) n.val = 0 := n.property
      exact (hTN_pow d n).trans hn0
    let BM : M₀ →L[𝕜] N := PN.comp (T.comp M₀.subtypeL)
    let TM : M₀ →L[𝕜] M₀ := PM.comp (T.comp M₀.subtypeL)
    have hPN_T : ∀ x : X, PN (T x) = TN (PN x) + BM (PM x) := by
      intro x
      apply Subtype.ext
      have h1 : T x = T (PN x : X) + T (PM x : X) := by rw [← map_add, hdecomp x]
      have hPN_TN : PN (T (PN x : X)) = TN (PN x) := Subtype.ext <| by
        change N.projectionL M₀ hNM₀ (T (PN x : X)) = T (PN x : X)
        exact (Submodule.projectionL_eq_self_iff hNM₀ _).mpr (TN (PN x)).property
      change (PN (T x) : X) = (TN (PN x) : X) + (BM (PM x) : X)
      rw [h1, map_add, hPN_TN]; rfl
    have hPM_T : ∀ x : X, PM (T x) = TM (PM x) := by
      intro x
      apply Subtype.ext
      have h1 : T x = T (PN x : X) + T (PM x : X) := by rw [← map_add, hdecomp x]
      have hPM_N : PM (T (PN x : X)) = 0 := Subtype.ext <| by
        change M₀.projectionL N hNM₀.symm (T (PN x : X)) = 0
        exact (Submodule.projectionL_apply_eq_zero_iff hNM₀.symm).mpr (TN (PN x)).property
      change (PM (T x) : X) = (TM (PM x) : X)
      rw [h1, map_add, hPM_N, zero_add]; rfl
    have hPM_T_pow : ∀ r : ℕ, ∀ x : X, PM ((T ^ r) x) = (TM ^ r) (PM x) := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ihr =>
        intro x
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPM_T, ihr,
          pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rfl
    have hPN_T_pow : ∀ r : ℕ, ∀ x : X,
        PN ((T ^ r) x) = (TN ^ r) (PN x) +
          ∑ j ∈ Finset.range r, (TN ^ j) (BM ((TM ^ (r - 1 - j)) (PM x))) := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ihr =>
        intro x
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPN_T, ihr,
          hPM_T_pow, map_add, map_sum, Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_apply_eq_self]
        have hfirst : TN ((TN ^ r) (PN x)) = (TN ^ (r + 1)) (PN x) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        have hsum : ∑ j ∈ Finset.range r, TN ((TN ^ j) (BM ((TM ^ (r - 1 - j)) (PM x)))) =
            ∑ j ∈ Finset.range r, (TN ^ (j + 1)) (BM ((TM ^ (r - (j + 1))) (PM x))) := by
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          have hj_exp : r - 1 - j = r - (j + 1) := by omega
          rw [hj_exp, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
        rw [hfirst, hsum]
        abel
    have hTM_ker_fin : FiniteDimensional 𝕜 TM.ker := by
      let φ : TM.ker →ₗ[𝕜] (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) :=
        { toFun := fun m ↦ ⟨(T ^ d) m.val.val, by
            refine ⟨?_, ⟨m.val.val, rfl⟩⟩
            have hTm_N : T m.val.val ∈ N := by
              have hPM0 : (PM (T m.val.val) : X) = 0 := congrArg Subtype.val m.property
              have hd := hdecomp (T m.val.val)
              rw [hPM0, add_zero] at hd
              rw [← hd]; exact (PN (T m.val.val)).property
            change T ((T ^ d) m.val.val) = 0
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
              pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            exact hTm_N⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add (T ^ d) _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul (T ^ d) _ _) }
      have hφ_inj : Function.Injective φ := by
        intro m₁ m₂ h
        have hsub_N : m₁.val.val - m₂.val.val ∈ N ⊓ M₀ := by
          refine ⟨?_, M₀.sub_mem m₁.val.property m₂.val.property⟩
          change (T ^ d) (m₁.val.val - m₂.val.val) = 0
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val h
        rw [hNM₀.isCompl.inf_eq_bot, Submodule.mem_bot] at hsub_N
        exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hsub_N))
      exact FiniteDimensional.of_injective φ hφ_inj
    have hTM_ran_compl : TM.range.ClosedComplemented := by
      let M_top : Submodule 𝕜 X := T.range ⊔ N
      have hTM_eq : TM.range = Submodule.map (PM : X →ₗ[𝕜] M₀) M_top := by
        ext m
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map, M_top,
          Submodule.mem_sup]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, rfl⟩
          exact ⟨T u.val, ⟨T u.val, ⟨u.val, rfl⟩, 0, N.zero_mem, add_zero _⟩, rfl⟩
        · rintro ⟨y, ⟨_, ⟨x, rfl⟩, n, hn, rfl⟩, rfl⟩
          refine ⟨PM x, ?_⟩
          have hPM_n : PM n = 0 := Subtype.ext <|
            (Submodule.projectionL_apply_eq_zero_iff hNM₀.symm).mpr hn
          rw [map_add, hPM_n, add_zero, hPM_T]
      rw [hTM_eq]
      obtain ⟨Z_top, hMZ_top⟩ := hcompl.exists_isTopCompl
      let M' : Submodule 𝕜 M₀ := Submodule.map (PM : X →ₗ[𝕜] M₀) M_top
      let Z' : Submodule 𝕜 M₀ := Submodule.map (PM : X →ₗ[𝕜] M₀) Z_top
      have hPM_idem : ∀ y : M₀, PM y.val = y := fun y ↦ Subtype.ext <|
        (Submodule.projectionL_eq_self_iff hNM₀.symm y.val).mpr y.property
      have hPM_ker : LinearMap.ker (PM : X →ₗ[𝕜] M₀) = N := by
        ext x
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
          Submodule.coe_zero]
        exact Submodule.projectionL_apply_eq_zero_iff hNM₀.symm
      have hcompl' : IsCompl M' Z' := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · ext m
          simp only [Submodule.mem_inf, Submodule.mem_bot, M', Z', Submodule.mem_map]
          refine ⟨?_, fun h ↦ ⟨⟨0, M_top.zero_mem, by rw [map_zero]; exact h.symm⟩,
            ⟨0, Z_top.zero_mem, by rw [map_zero]; exact h.symm⟩⟩⟩
          rintro ⟨⟨a, haM, rfl⟩, ⟨b, hbZ, hba⟩⟩
          have hsub_N : a - b ∈ N := by
            rw [← hPM_ker, LinearMap.mem_ker, map_sub, hba, sub_self]
          have hb_M : b ∈ M_top ⊓ Z_top :=
            ⟨by have : a - (a - b) ∈ M_top :=
                  M_top.sub_mem haM (Submodule.mem_sup_right hsub_N)
                simpa using this, hbZ⟩
          rw [hMZ_top.isCompl.inf_eq_bot, Submodule.mem_bot] at hb_M
          subst hb_M
          rw [← hba, map_zero]
        · rw [eq_top_iff]
          intro m _
          have hm : m.val ∈ M_top ⊔ Z_top := by rw [hMZ_top.isCompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
          have hmeq : m = PM a + PM b := by
            rw [← map_add, hab, hPM_idem]
          rw [hmeq]
          exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have hM'_closed : IsClosed (M' : Set M₀) := by
        have hpre : M₀.subtype ⁻¹' (M_top : Set X) = (M' : Set M₀) := by
          ext m
          simp only [Set.mem_preimage, Submodule.coe_subtype, SetLike.mem_coe, M',
            Submodule.mem_map]
          refine ⟨fun hm ↦ ⟨m.val, hm, hPM_idem m⟩, fun ⟨a, ha, hma⟩ ↦ ?_⟩
          have hsub_N : m.val - a ∈ N := by
            rw [← hPM_ker, LinearMap.mem_ker, map_sub]
            have hdiff : PM m.val - (PM : X →ₗ[𝕜] M₀) a = 0 := by rw [hPM_idem m, hma, sub_self]
            exact hdiff
          have : a + (m.val - a) ∈ M_top := M_top.add_mem ha (Submodule.mem_sup_right hsub_N)
          simpa using this
        rw [← hpre]
        exact hcompl.isClosed.preimage continuous_subtypeVal
      have hZ'_closed : IsClosed (Z' : Set M₀) := by
        let PZ_top : X →L[𝕜] X := Z_top.projectionL M_top hMZ_top.symm
        have hpre : M₀.subtype ⁻¹' ((1 - PZ_top : X →L[𝕜] X) ⁻¹' (N : Set X)) = (Z' : Set M₀) := by
          ext m
          simp only [Set.mem_preimage, Submodule.coe_subtype, SetLike.mem_coe, Z',
            Submodule.mem_map]
          refine ⟨fun hm ↦ ⟨PZ_top m.val,
              (Z_top.projectionOntoL M_top hMZ_top.symm m.val).property, ?_⟩,
            fun ⟨b, hb, hmb⟩ ↦ ?_⟩
          · have hsub_N : PZ_top m.val - m.val ∈ N := by
              have : (1 - PZ_top) m.val ∈ N := hm
              change m.val - PZ_top m.val ∈ N at this
              exact neg_mem_iff.mp (by simpa using this)
            rw [← hPM_ker, LinearMap.mem_ker, map_sub] at hsub_N
            have hdiff : PM (PZ_top m.val) - PM m.val = 0 := hsub_N
            rw [hPM_idem m] at hdiff
            exact sub_eq_zero.mp hdiff
          · have hPZ_b : PZ_top b = b := (Submodule.projectionL_eq_self_iff hMZ_top.symm b).mpr hb
            have hsub_N : m.val - b ∈ N := by
              rw [← hPM_ker, LinearMap.mem_ker, map_sub]
              have hdiff : PM m.val - (PM : X →ₗ[𝕜] M₀) b = 0 := by rw [hPM_idem m, hmb, sub_self]
              exact hdiff
            have hPZ_sub : PZ_top (m.val - b) = 0 :=
              (Submodule.projectionL_apply_eq_zero_iff hMZ_top.symm).mpr
                (Submodule.mem_sup_right hsub_N)
            rw [map_sub, hPZ_b, sub_eq_zero] at hPZ_sub
            have hdiff_eq : (1 - PZ_top) m.val = m.val - b := by
              change m.val - PZ_top m.val = m.val - b
              rw [hPZ_sub]
            change (1 - PZ_top) m.val ∈ N
            rw [hdiff_eq]; exact hsub_N
        rw [← hpre]
        exact (hN_compl.isClosed.preimage (1 - PZ_top).continuous).preimage continuous_subtypeVal
      exact (hcompl'.isTopCompl_of_isClosed hM'_closed hZ'_closed).closedComplemented
    have hTM_fin0 : FiniteDimensional 𝕜 (TM.ker ⊓ (TM ^ 0).range : Submodule 𝕜 M₀) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have hTM_compl0 : (TM.range ⊔ (TM ^ 0).ker).ClosedComplemented := by
      have heq : TM.range ⊔ (TM ^ 0).ker = TM.range := by
        ext m
        simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          one_apply_eq_self]
        exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ by rw [← hyz, hz, add_zero]; exact hy,
          fun hm ↦ ⟨m, hm, 0, rfl, add_zero m⟩⟩
      rw [heq]; exact hTM_ran_compl
    obtain ⟨SM, hSM_inv⟩ :=
      exists_isLeftDrazinInverseOf_finiteRankMk_zero TM hTM_fin0 hTM_compl0
    rw [isLeftDrazinInverseOf_iff] at hSM_inv
    have hSM_TM : SM * TM - 1 ∈ finiteRankTwoSidedIdeal 𝕜 M₀ := by
      rw [← finiteRankMk_eq_zero_iff, map_sub, map_mul, map_one]
      have h1 : finiteRankMk 𝕜 M₀ SM * finiteRankMk 𝕜 M₀ TM = 1 := by simpa using hSM_inv.2.2
      rw [h1, sub_self]
    let S : X →L[𝕜] X :=
      N.subtypeL.comp (∑ j ∈ Finset.range d, (TN ^ j).comp (BM.comp ((SM ^ (j + 2)).comp PM))) +
        M₀.subtypeL.comp (SM.comp PM)
    have hSx_eq : ∀ x : X, S x =
        ((∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) (PM x))) : N) : X) +
          (SM (PM x) : X) := by
      intro x
      simp only [S, add_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        FunLike.coe_sum, Finset.sum_apply, Submodule.coe_sum]
    have hPM_S : ∀ x : X, PM (S x) = SM (PM x) := by
      intro x
      apply Subtype.ext
      have hN_zero :
          (PM ((∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) (PM x))) : N) : X) : X) = 0 :=
        (Submodule.projectionL_apply_eq_zero_iff hNM₀.symm).mpr (Submodule.coe_mem _)
      have hM_self : (PM (SM (PM x) : X) : X) = (SM (PM x) : X) :=
        (Submodule.projectionL_eq_self_iff hNM₀.symm _).mpr (SM (PM x)).property
      rw [hSx_eq x, map_add, Submodule.coe_add, hN_zero, hM_self, zero_add]
    have hPN_S : ∀ x : X,
        PN (S x) = ∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) (PM x))) := by
      intro x
      apply Subtype.ext
      have hN_self :
          (PN ((∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) (PM x))) : N) : X) : X) =
            ((∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) (PM x))) : N) : X) :=
        (Submodule.projectionL_eq_self_iff hNM₀ _).mpr (Submodule.coe_mem _)
      have hM_zero : (PN (SM (PM x) : X) : X) = 0 :=
        (Submodule.projectionL_apply_eq_zero_iff hNM₀).mpr (SM (PM x)).property
      rw [hSx_eq x, map_add, Submodule.coe_add, hN_self, hM_zero, add_zero]
    have hfin_sup : ∀ (n : ℕ) (W : ℕ → Submodule 𝕜 X),
        (∀ j, FiniteDimensional 𝕜 (W j)) →
        FiniteDimensional 𝕜 ((Finset.range n).sup W : Submodule 𝕜 X) := by
      intro n W hW
      induction n with
      | zero =>
        have : (Finset.range 0).sup W = ⊥ := rfl
        rw [this]
        exact inferInstance
      | succ n ihn =>
        rw [Finset.range_add_one, Finset.sup_insert]
        have : FiniteDimensional 𝕜 (W n) := hW n
        exact Submodule.finiteDimensional_sup (W n) ((Finset.range n).sup W)
    have h1_sr : finiteRankMk 𝕜 X T * finiteRankMk 𝕜 X S * finiteRankMk 𝕜 X T =
        finiteRankMk 𝕜 X S * finiteRankMk 𝕜 X T ^ 2 := by
      rw [← map_mul, ← map_mul, ← map_pow, ← map_mul, finiteRankMk_eq_iff,
        mem_finiteRankTwoSidedIdeal_iff]
      let F_M : M₀ →L[𝕜] M₀ := SM * TM - 1
      have hFM_fin : FiniteDimensional 𝕜 F_M.range := by
        rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hSM_TM
        exact Module.Finite.iff_fg.mpr hSM_TM
      have hSM_diff : ∀ r : ℕ, ∀ u : M₀,
          (SM ^ (r + 1)) (TM u) - (SM ^ (r + 2)) ((TM ^ 2) u) =
            -(SM ^ (r + 1)) (F_M (TM u)) := by
        intro r u
        have hstep : (SM ^ (r + 2)) ((TM ^ 2) u) = (SM ^ (r + 1)) (SM (TM (TM u))) := by
          rw [pow_succ, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        rw [hstep, ← map_sub, ← map_neg]
        refine congrArg (SM ^ (r + 1)) ?_
        dsimp only [F_M]
        change TM u - SM (TM (TM u)) = -(SM (TM (TM u)) - TM u)
        abel
      have hfin_map : ∀ (L : M₀ →ₗ[𝕜] X), FiniteDimensional 𝕜 (Submodule.map L F_M.range) := by
        intro L
        have : Module.Finite 𝕜 F_M.range := hFM_fin
        exact Module.Finite.map F_M.range L
      let W_term1 : ℕ → Submodule 𝕜 X := fun j ↦
        Submodule.map
          (N.subtypeL.comp ((TN ^ j).comp (BM.comp (SM ^ (j + 1)))) : M₀ →ₗ[𝕜] X) F_M.range
      let W_err : Submodule 𝕜 X :=
        Submodule.map (M₀.subtypeL.comp TM : M₀ →ₗ[𝕜] X) F_M.range ⊔
          Submodule.map (M₀.subtypeL : M₀ →ₗ[𝕜] X) F_M.range ⊔
          ((Finset.range d).sup W_term1 : Submodule 𝕜 X)
      have hW_err_fin : FiniteDimensional 𝕜 W_err := by
        have h1 := hfin_map (M₀.subtypeL.comp TM : M₀ →ₗ[𝕜] X)
        have h2 := hfin_map (M₀.subtypeL : M₀ →ₗ[𝕜] X)
        have h3 : FiniteDimensional 𝕜 ((Finset.range d).sup W_term1 : Submodule 𝕜 X) :=
          hfin_sup d W_term1 (fun j ↦ hfin_map _)
        exact Submodule.finiteDimensional_sup _ _
      have hle : (T * S * T - S * T ^ 2).range ≤ W_err := by
        rintro _ ⟨x, rfl⟩
        set u := PM x
        have hPM_diff : ((PM ((T * S * T - S * T ^ 2) x) : M₀) : X) =
            (TM (F_M u) : X) - (F_M (TM u) : X) := by
          have h1 : PM (T (S (T x))) = TM (SM (TM u)) := by
            rw [hPM_T, hPM_S, hPM_T]
          have h2 : PM (S ((T ^ 2) x)) = SM ((TM ^ 2) u) := by
            rw [hPM_S, hPM_T_pow]
          change (PM (T (S (T x)) - S ((T ^ 2) x)) : X) = _
          rw [map_sub, h1, h2]
          have h3 : TM (SM (TM u)) - SM ((TM ^ 2) u) = TM (F_M u) - F_M (TM u) := by
            dsimp only [F_M]
            change TM (SM (TM u)) - SM (TM (TM u)) = TM (SM (TM u) - u) - (SM (TM (TM u)) - TM u)
            rw [map_sub]
            abel
          exact congrArg Subtype.val h3
        have hPN_diff : ((PN ((T * S * T - S * T ^ 2) x) : N) : X) =
            ∑ j ∈ Finset.range d, (TN ^ j) (BM (-(SM ^ (j + 1)) (F_M (TM u)))) := by
          have h1 : PN (T (S (T x))) =
              ∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 1)) (TM u))) := by
            dsimp only [u]
            rw [hPN_T, hPN_S, hPM_S, hPM_T, map_sum, Finset.sum_range_succ]
            have hlast : TN ((TN ^ k) (BM ((SM ^ (k + 2)) (TM (PM x))))) = 0 := by
              rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
              change ((TN ^ d) (BM _)) = 0
              rw [hTN_d]; rfl
            rw [hlast, add_zero, Finset.sum_range_succ']
            congr 1
            · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
              have hj2 : j + 2 = (j + 1) + 1 := by omega
              rw [hj2, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                ← pow_succ']
          have h2 : PN (S ((T ^ 2) x)) =
              ∑ j ∈ Finset.range d, (TN ^ j) (BM ((SM ^ (j + 2)) ((TM ^ 2) u))) := by
            rw [hPN_S, hPM_T_pow]
          change (PN (T (S (T x)) - S ((T ^ 2) x)) : X) = _
          rw [map_sub, h1, h2, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          rw [← map_sub, ← map_sub, hSM_diff]
        change (T * S * T - S * T ^ 2) x ∈ W_err
        have hsplit_x : (T * S * T - S * T ^ 2) x =
            (PN ((T * S * T - S * T ^ 2) x) : X) + (PM ((T * S * T - S * T ^ 2) x) : X) :=
          (hdecomp ((T * S * T - S * T ^ 2) x)).symm
        rw [hsplit_x, hPN_diff, hPM_diff]
        have hmem_M1 : (TM (F_M u) : X) ∈ W_err :=
          Submodule.mem_sup_left (Submodule.mem_sup_left ⟨F_M u, ⟨u, rfl⟩, rfl⟩)
        have hmem_M2 : (F_M (TM u) : X) ∈ W_err :=
          Submodule.mem_sup_left (Submodule.mem_sup_right ⟨F_M (TM u), ⟨TM u, rfl⟩, rfl⟩)
        have hmem_N :
            ((∑ j ∈ Finset.range d, (TN ^ j) (BM (-(SM ^ (j + 1)) (F_M (TM u)))) : N) : X) ∈
              W_err := by
          rw [Submodule.coe_sum]
          refine Submodule.sum_mem W_err (fun j hj ↦ Submodule.mem_sup_right ?_)
          exact (Finset.le_sup (f := W_term1) hj)
            ⟨-(F_M (TM u)), F_M.range.neg_mem ⟨TM u, rfl⟩, by simp only [map_neg]; rfl⟩
        exact W_err.add_mem hmem_N (W_err.sub_mem hmem_M1 hmem_M2)
      have hfin_range : FiniteDimensional 𝕜 (T * S * T - S * T ^ 2).range :=
        Submodule.finiteDimensional_of_le hle
      exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)
    have h2_sr : finiteRankMk 𝕜 X S * finiteRankMk 𝕜 X T ^ (d + 1) =
        finiteRankMk 𝕜 X T ^ d := by
      rw [← map_pow, ← map_mul, ← map_pow, finiteRankMk_eq_iff,
        mem_finiteRankTwoSidedIdeal_iff]
      let F_M : M₀ →L[𝕜] M₀ := SM * TM - 1
      have hFM_fin : FiniteDimensional 𝕜 F_M.range := by
        rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hSM_TM
        exact Module.Finite.iff_fg.mpr hSM_TM
      have hfin_map : ∀ (L : M₀ →ₗ[𝕜] X), FiniteDimensional 𝕜 (Submodule.map L F_M.range) := by
        intro L
        have : Module.Finite 𝕜 F_M.range := hFM_fin
        exact Module.Finite.map F_M.range L
      have hSM_coe_pow : ∀ (r : ℕ) (w : M₀), ((SM : M₀ →ₗ[𝕜] M₀) ^ r) w = (SM ^ r) w := by
        intro r
        induction r with
        | zero => intro w; rfl
        | succ r ihr =>
          intro w
          rw [pow_succ', pow_succ', mul_apply_eq_comp, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ihr]
          rfl
      have hSM_reduce : ∀ (a b : ℕ) (u : M₀),
          (SM ^ (a + 1)) ((TM ^ (b + 1)) u) - (SM ^ a) ((TM ^ b) u) =
            (SM ^ a) (F_M ((TM ^ b) u)) := by
        intro a b u
        have h1 : (SM ^ (a + 1)) ((TM ^ (b + 1)) u) = (SM ^ a) (SM (TM ((TM ^ b) u))) := by
          rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        rw [h1, ← map_sub]
        rfl
      have hSM_chain : ∀ (m r : ℕ) (u : M₀),
          (SM ^ (m + r)) ((TM ^ r) u) - (SM ^ m) u ∈
            ((Finset.range r).sup (fun i ↦
              Submodule.map (SM ^ (m + i) : M₀ →ₗ[𝕜] M₀) F_M.range) : Submodule 𝕜 M₀) := by
        intro m r
        induction r with
        | zero => intro u; simp
        | succ r ihr =>
          intro u
          have hstep : (SM ^ (m + (r + 1))) ((TM ^ (r + 1)) u) - (SM ^ m) u =
              ((SM ^ (m + r + 1)) ((TM ^ (r + 1)) u) - (SM ^ (m + r)) ((TM ^ r) u)) +
                ((SM ^ (m + r)) ((TM ^ r) u) - (SM ^ m) u) := by
            rw [Nat.add_assoc]; abel
          rw [hstep, hSM_reduce (m + r) r u, Finset.range_add_one, Finset.sup_insert]
          refine Submodule.add_mem_sup ?_ (ihr u)
          exact ⟨F_M ((TM ^ r) u), ⟨(TM ^ r) u, rfl⟩, hSM_coe_pow (m + r) (F_M ((TM ^ r) u))⟩
      let W_term2 : ℕ → ℕ → Submodule 𝕜 X := fun j i ↦
        Submodule.map
          (N.subtypeL.comp ((TN ^ j).comp (BM.comp (SM ^ i))) : M₀ →ₗ[𝕜] X)
          F_M.range
      let W_err2 : Submodule 𝕜 X :=
        Submodule.map (M₀.subtypeL : M₀ →ₗ[𝕜] X) F_M.range ⊔
          ((Finset.range d).sup (fun j ↦
            ((Finset.range (j + 2)).sup (W_term2 j) : Submodule 𝕜 X)) : Submodule 𝕜 X)
      have hW_err2_fin : FiniteDimensional 𝕜 W_err2 := by
        have h1 := hfin_map (M₀.subtypeL : M₀ →ₗ[𝕜] X)
        have h2 : FiniteDimensional 𝕜
            ((Finset.range d).sup (fun j ↦
              ((Finset.range (j + 2)).sup (W_term2 j) : Submodule 𝕜 X)) : Submodule 𝕜 X) :=
          hfin_sup d _ (fun j ↦ hfin_sup (j + 2) _ (fun i ↦ hfin_map _))
        exact Submodule.finiteDimensional_sup _ _
      have hle : (S * T ^ (d + 1) - T ^ d).range ≤ W_err2 := by
        rintro _ ⟨x, rfl⟩
        set u := PM x
        have hPM_diff : ((PM ((S * T ^ (d + 1) - T ^ d) x) : M₀) : X) =
            (F_M ((TM ^ d) u) : X) := by
          change (PM (S ((T ^ (d + 1)) x) - (T ^ d) x) : X) = _
          rw [map_sub, hPM_S, hPM_T_pow, hPM_T_pow, pow_succ', ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply]
          rfl
        have hPN_Td : PN ((T ^ d) x) =
            ∑ j ∈ Finset.range d, (TN ^ j) (BM ((TM ^ (d - 1 - j)) u)) := by
          rw [hPN_T_pow, hTN_d, zero_apply, zero_add]
        have hPN_diff : ((PN ((S * T ^ (d + 1) - T ^ d) x) : N) : X) =
            ∑ j ∈ Finset.range d,
              ((TN ^ j) (BM ((SM ^ (j + 2)) ((TM ^ (d + 1)) u) - (TM ^ (d - 1 - j)) u)) : X) := by
          change (PN (S ((T ^ (d + 1)) x) - (T ^ d) x) : X) = _
          rw [map_sub, hPN_S, hPM_T_pow, hPN_Td, ← Finset.sum_sub_distrib,
            Submodule.coe_sum]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          rw [← map_sub, ← map_sub]
        change (S * T ^ (d + 1) - T ^ d) x ∈ W_err2
        have hsplit_x : (S * T ^ (d + 1) - T ^ d) x =
            (PN ((S * T ^ (d + 1) - T ^ d) x) : X) + (PM ((S * T ^ (d + 1) - T ^ d) x) : X) :=
          (hdecomp ((S * T ^ (d + 1) - T ^ d) x)).symm
        rw [hsplit_x, hPN_diff, hPM_diff]
        have hmem_M : (F_M ((TM ^ d) u) : X) ∈ W_err2 :=
          Submodule.mem_sup_left ⟨F_M ((TM ^ d) u), ⟨(TM ^ d) u, rfl⟩, rfl⟩
        have hmem_N :
            (∑ j ∈ Finset.range d,
              ((TN ^ j) (BM ((SM ^ (j + 2)) ((TM ^ (d + 1)) u) - (TM ^ (d - 1 - j)) u)) : X)) ∈
              W_err2 := by
          refine Submodule.sum_mem W_err2 (fun j hj ↦ Submodule.mem_sup_right ?_)
          have hj_lt : j < d := Finset.mem_range.mp hj
          have hexp1 : (d + 1) = (j + 2) + (d - 1 - j) := by omega
          have hTM_split : (TM ^ (d + 1)) u = (TM ^ (j + 2)) ((TM ^ (d - 1 - j)) u) := by
            rw [hexp1, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          have hterm_eq : (SM ^ (j + 2)) ((TM ^ (d + 1)) u) - (TM ^ (d - 1 - j)) u =
              (SM ^ (0 + (j + 2))) ((TM ^ (j + 2)) ((TM ^ (d - 1 - j)) u)) -
                (SM ^ 0) ((TM ^ (d - 1 - j)) u) := by
            rw [zero_add, pow_zero, one_apply_eq_self, hTM_split]
          have hchain := hSM_chain 0 (j + 2) ((TM ^ (d - 1 - j)) u)
          rw [← hterm_eq] at hchain
          let L_j : M₀ →ₗ[𝕜] X := N.subtypeL.comp ((TN ^ j).comp BM)
          have hmap_in : L_j ((SM ^ (j + 2)) ((TM ^ (d + 1)) u) - (TM ^ (d - 1 - j)) u) ∈
              Submodule.map L_j
                ((Finset.range (j + 2)).sup (fun i ↦
                  Submodule.map (SM ^ (0 + i) : M₀ →ₗ[𝕜] M₀) F_M.range)) :=
            Submodule.mem_map_of_mem hchain
          have hmap_le :
              Submodule.map L_j
                ((Finset.range (j + 2)).sup (fun i ↦
                  Submodule.map (SM ^ (0 + i) : M₀ →ₗ[𝕜] M₀) F_M.range)) ≤
              ((Finset.range d).sup (fun j' ↦
                ((Finset.range (j' + 2)).sup (W_term2 j') : Submodule 𝕜 X)) : Submodule 𝕜 X) := by
            rw [Submodule.map_le_iff_le_comap]
            refine Finset.sup_le (fun i hi ↦ ?_)
            rintro _ ⟨v, hv, rfl⟩
            refine (Finset.le_sup
              (f := fun j' ↦ ((Finset.range (j' + 2)).sup (W_term2 j') : Submodule 𝕜 X)) hj) ?_
            refine (Finset.le_sup (f := W_term2 j) hi) ?_
            refine ⟨v, hv, ?_⟩
            simp only [zero_add, hSM_coe_pow]
            rfl
          exact hmap_le hmap_in
        exact W_err2.add_mem hmem_N hmem_M
      have hfin_range : FiniteDimensional 𝕜 (S * T ^ (d + 1) - T ^ d).range :=
        Submodule.finiteDimensional_of_le hle
      exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hfin_range)
    refine ⟨S ^ (d + 1) * T ^ d, ?_⟩
    simpa only [map_mul, map_pow] using isLeftDrazinInverseOf_pow_succ_mul h1_sr h2_sr

private lemma exists_isLeftDrazinInverseOf_finiteRankMk_aux
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] (d : ℕ) (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X))
    (hcompl : (T.range ⊔ (T ^ d).ker).ClosedComplemented) :
    ∃ S : X →L[𝕜] X,
      IsLeftDrazinInverseOf (finiteRankMk 𝕜 X T) (finiteRankMk 𝕜 X S) d :=
  match d with
  | 0 => exists_isLeftDrazinInverseOf_finiteRankMk_zero T hfin hcompl
  | k + 1 => exists_isLeftDrazinInverseOf_finiteRankMk_succ k T hd hfin hcompl

private lemma isLeftBFredholm_of_isLeftDrazinInvertible_finiteRankMk
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] {T : X →L[𝕜] X}
    (hL : IsLeftDrazinInvertible (finiteRankMk 𝕜 X T)) :
    T.IsLeftBFredholm := by
  rw [isLeftDrazinInvertible_iff] at hL
  obtain ⟨qS, n, hL_inv⟩ := hL
  obtain ⟨S, rfl⟩ := finiteRankMk_surjective qS
  rw [isLeftDrazinInverseOf_iff] at hL_inv
  rcases hL_inv with ⟨hcomm, hidem, hpow⟩
  set a := finiteRankMk 𝕜 X T
  set c := finiteRankMk 𝕜 X S
  have hF1_mem : S * T ^ (n + 1) - T ^ n ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [← finiteRankMk_eq_iff, map_mul, map_pow, map_pow]
    exact hpow
  have hF1_fin : FiniteDimensional 𝕜 (S * T ^ (n + 1) - T ^ n).range := by
    rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hF1_mem
    exact Module.Finite.iff_fg.mpr hF1_mem
  have hKn_fin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) := by
    have hle : T.ker ⊓ (T ^ n).range ≤ (S * T ^ (n + 1) - T ^ n).range := by
      rintro y ⟨hy_ker, x, rfl⟩
      refine ⟨-x, ?_⟩
      have hTnx : (S * T ^ (n + 1) - T ^ n) x = -((T ^ n) x) := by
        change S ((T ^ (n + 1)) x) - (T ^ n) x = -((T ^ n) x)
        have hpow_x : (T ^ (n + 1)) x = T ((T ^ n) x) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [hpow_x, show T ((T ^ n) x) = 0 from hy_ker, map_zero, zero_sub]
      rw [map_neg]
      change -(S * T ^ (n + 1) - T ^ n) x = (T ^ n) x
      rw [hTnx, neg_neg]
    exact Submodule.finiteDimensional_of_le hle
  let f : ℕ → ℕ := fun r ↦ Module.finrank 𝕜 (T.ker ⊓ (T ^ (n + r)).range : Submodule 𝕜 X)
  have hf_anti : Antitone f := fun r₁ r₂ hr ↦ by
    have hle : T.ker ⊓ (T ^ (n + r₂)).range ≤ T.ker ⊓ (T ^ (n + r₁)).range :=
      inf_le_inf_left _ (range_pow_antitone T (by omega))
    have : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (n + r₁)).range : Submodule 𝕜 X) :=
      Submodule.finiteDimensional_of_le
        (inf_le_inf_left _ (range_pow_antitone T (Nat.le_add_right n r₁)))
    exact Submodule.finrank_mono hle
  obtain ⟨v₀, ⟨r₀, hr₀_eq⟩, hr₀_min⟩ :=
    WellFounded.has_min wellFounded_lt (Set.range f) ⟨f 0, 0, rfl⟩
  have hstab : n + r₀ ∈ T.stableIterationSet := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_assoc]
    have hle : T.ker ⊓ (T ^ (n + (r₀ + r))).range ≤ T.ker ⊓ (T ^ (n + r₀)).range :=
      inf_le_inf_left _ (range_pow_antitone T (by omega))
    have : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (n + r₀)).range : Submodule 𝕜 X) :=
      Submodule.finiteDimensional_of_le
        (inf_le_inf_left _ (range_pow_antitone T (Nat.le_add_right n r₀)))
    have hfin_eq : f (r₀ + r) = f r₀ :=
      le_antisymm (hf_anti (Nat.le_add_right r₀ r))
        (not_lt.mp fun hlt ↦ hr₀_min (f (r₀ + r)) ⟨r₀ + r, rfl⟩ (hr₀_eq ▸ hlt))
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm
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
  have hfin_d : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) := by
    rw [hd_set m hdm, ← hm_set m (le_refl m)]
    have hle : T.ker ⊓ (T ^ m).range ≤ T.ker ⊓ (T ^ n).range :=
      inf_le_inf_left _ (range_pow_antitone T hnm)
    exact Submodule.finiteDimensional_of_le hle
  have hca_pow : c * a ^ (m + 1) = a ^ m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
    rw [hk]
    calc c * a ^ (n + k + 1)
        = (c * a ^ (n + 1)) * a ^ k := by
          rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc]
      _ = a ^ n * a ^ k := by rw [hpow]
      _ = a ^ (n + k) := (pow_add a n k).symm
  have hc_pow_m : ∀ r : ℕ, c ^ r * a ^ (m + r) = a ^ m := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc c ^ (r + 1) * a ^ (m + (r + 1))
          = c ^ r * (c * a ^ (m + 1)) * a ^ r := by
            rw [pow_succ c r, show m + (r + 1) = (m + 1) + r by omega, pow_add a (m + 1) r]
            simp only [mul_assoc]
        _ = c ^ r * a ^ m * a ^ r := by rw [hca_pow]
        _ = c ^ r * a ^ (m + r) := by rw [mul_assoc, ← pow_add]
        _ = a ^ m := ihr
  have hca_collapse : ∀ k : ℕ, c ^ (k + 1) * a ^ (k + 1) = c * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      calc c ^ (k + 2) * a ^ (k + 2)
          = c ^ k * (c ^ 2 * a) * a ^ (k + 1) := by
            rw [pow_add c k 2, show k + 2 = 1 + (k + 1) by omega,
              pow_add a 1 (k + 1), pow_one]
            simp only [mul_assoc]
        _ = c ^ k * c * a ^ (k + 1) := by rw [hidem]
        _ = c ^ (k + 1) * a ^ (k + 1) := by rw [← pow_succ c k]
        _ = c * a := ihk
  have ha_ca_pow : ∀ r : ℕ, a ^ r * (c * a) = c * a ^ (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc a ^ (r + 1) * (c * a)
          = a * (a ^ r * (c * a)) := by rw [pow_succ', mul_assoc]
        _ = a * (c * a ^ (r + 1)) := by rw [ihr]
        _ = (a * c * a) * a ^ r := by rw [pow_succ', mul_assoc, mul_assoc]
        _ = (c * a ^ 2) * a ^ r := by rw [hcomm]
        _ = c * a ^ (r + 2) := by rw [mul_assoc, ← pow_add, show 2 + r = r + 2 by omega]
  have ham_cm_am : a ^ m * (c ^ m * a ^ m) = a ^ m := by
    rcases m with _ | k
    · simp
    · rw [hca_collapse k, ha_ca_pow (k + 1), hca_pow]
  let P : X →L[𝕜] X := S ^ m * T ^ m
  have hP_idem : (1 - P) ^ 2 - (1 - P) ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [← finiteRankMk_eq_iff, map_sub, map_pow, map_sub, map_one]
    have hp2 : (finiteRankMk 𝕜 X P) ^ 2 = finiteRankMk 𝕜 X P := by
      simp only [P, map_mul, map_pow, sq]
      calc c ^ m * a ^ m * (c ^ m * a ^ m)
          = c ^ m * (a ^ m * (c ^ m * a ^ m)) := by simp only [mul_assoc]
        _ = c ^ m * a ^ m := by rw [ham_cm_am]
    rw [sq]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    rw [← sq, hp2]
    abel
  have hPker_compl : P.ker.ClosedComplemented := by
    have heq : (1 - (1 - P) : X →L[𝕜] X) = P := sub_sub_cancel 1 P
    simpa [heq] using closedComplemented_of_almost_idempotent hP_idem
  have hTm_1P : T ^ m * (1 - P) ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    rw [← finiteRankMk_eq_zero_iff, map_mul, map_sub, map_one, map_pow]
    simp only [P, map_mul, map_pow, mul_sub, mul_one]
    rw [ham_cm_am, sub_self]
  have hTm_1P_fin : FiniteDimensional 𝕜 (T ^ m * (1 - P)).range := by
    rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hTm_1P
    exact Module.Finite.iff_fg.mpr hTm_1P
  obtain ⟨WP, hWP_fin, hWP_le⟩ :=
    comap_pow_finiteDimensional_le T m (W := (T ^ m * (1 - P)).range)
  have hPker_le : P.ker ≤ (T ^ m).ker ⊔ WP := by
    intro x hxP
    apply hWP_le
    change (T ^ m) x ∈ (T ^ m * (1 - P)).range
    refine ⟨x, ?_⟩
    change (T ^ m) ((1 - P) x) = (T ^ m) x
    have h1Px : (1 - P) x = x := by
      change x - P x = x
      rw [show P x = 0 from hxP, sub_zero]
    rw [h1Px]
  have hTmker_le_Pker : (T ^ m).ker ≤ P.ker := by
    intro x hx
    change (S ^ m) ((T ^ m) x) = 0
    rw [show (T ^ m) x = 0 from hx, map_zero]
  have hTmker_compl : (T ^ m).ker.ClosedComplemented := by
    have : FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 X) := inferInstance
    exact closedComplemented_of_near (ContinuousLinearMap.isClosed_ker (T ^ m))
      hPker_compl (W₁ := ⊥) (W₂ := WP) (hTmker_le_Pker.trans le_sup_left) hPker_le
  have hm_compl : (T.range ⊔ (T ^ m).ker).ClosedComplemented := by
    rcases hm_eq : m with _ | k
    · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hm_eq ▸ hnm)
      subst hn0
      have hca1 : c * a = 1 := by simpa using hpow
      let E : X →L[𝕜] X := T * S
      have hE_idem : E ^ 2 - E ∈ finiteRankTwoSidedIdeal 𝕜 X := by
        rw [← finiteRankMk_eq_zero_iff, map_sub, map_pow, map_mul]
        calc (a * c) ^ 2 - a * c
            = a * (c * a) * c - a * c := by rw [sq]; simp only [mul_assoc]
          _ = a * 1 * c - a * c := by rw [hca1]
          _ = 0 := by simp
      have hKE_compl : (1 - E).ker.ClosedComplemented :=
        closedComplemented_of_almost_idempotent hE_idem
      obtain ⟨Z_E, hKE_ZE⟩ := hKE_compl.exists_isTopCompl
      have hKE_le : (1 - E).ker ≤ T.range := by
        intro y hy
        have hyE : y - T (S y) = 0 := hy
        exact ⟨S y, (sub_eq_zero.mp hyE).symm⟩
      have hT_1ST : T - T * S * T ∈ finiteRankTwoSidedIdeal 𝕜 X := by
        rw [← finiteRankMk_eq_zero_iff, map_sub, map_mul, map_mul]
        rw [hcomm, sq, ← mul_assoc, hca1, one_mul, sub_self]
      have hT_1ST_fin : FiniteDimensional 𝕜 (T - T * S * T).range := by
        rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hT_1ST
        exact Module.Finite.iff_fg.mpr hT_1ST
      let W₀ : Submodule 𝕜 X := T.range ⊓ Z_E
      let φ : W₀ →ₗ[𝕜] (T - T * S * T).range :=
        { toFun := fun w ↦ ⟨(1 - E) w.val, by
            rcases w.property.1 with ⟨x, hx_eq⟩
            refine ⟨x, ?_⟩
            rw [← hx_eq]
            change (T - T * S * T) x = T x - T (S (T x))
            rfl⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (1 - E) a.val b.val)
          map_smul' := fun r a ↦ Subtype.ext (map_smul (1 - E) r a.val) }
      have hφ_inj : Function.Injective φ := by
        intro w₁ w₂ hw
        have hdiff_ker : (w₁ : X) - (w₂ : X) ∈ (1 - E).ker := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hw
        have hdiff_inf : (w₁ : X) - (w₂ : X) ∈ (1 - E).ker ⊓ Z_E :=
          ⟨hdiff_ker, Submodule.sub_mem Z_E w₁.property.2 w₂.property.2⟩
        rw [hKE_ZE.isCompl.inf_eq_bot, Submodule.mem_bot] at hdiff_inf
        exact Subtype.ext (sub_eq_zero.mp hdiff_inf)
      have : FiniteDimensional 𝕜 W₀ := FiniteDimensional.of_injective φ hφ_inj
      have hTrange_eq : T.range = (1 - E).ker ⊔ W₀ := by
        refine le_antisymm ?_ (sup_le hKE_le inf_le_left)
        intro y hy
        have hy_split : y ∈ (1 - E).ker ⊔ Z_E := by rw [hKE_ZE.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_split with ⟨u, hu, z, hz, rfl⟩
        have hz_range : z ∈ T.range := by
          have : (u + z) - u ∈ T.range := Submodule.sub_mem T.range hy (hKE_le hu)
          simpa using this
        exact Submodule.add_mem_sup hu ⟨hz_range, hz⟩
      have hTrange_closed : IsClosed (T.range : Set X) := by
        rw [hTrange_eq]
        exact Submodule.isClosed_sup_finiteDimensional (1 - E).ker W₀ hKE_compl.isClosed
      have hT0_eq : T.range ⊔ (T ^ 0).ker = T.range := by
        ext x
        simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker]
        exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ by
          have hz0 : z = 0 := hz; rw [← hyz, hz0, add_zero]; exact hy,
          fun hx ↦ ⟨x, hx, 0, rfl, add_zero x⟩⟩
      rw [hT0_eq]
      have : FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 X) := inferInstance
      exact closedComplemented_of_near hTrange_closed hKE_compl
        (W₁ := W₀) (W₂ := ⊥) (hTrange_eq ▸ le_rfl) (hKE_le.trans le_sup_left)
    · set m' := k + 1
      have hrange_pow_compl : ∀ r : ℕ, m ≤ r → ((T ^ r).range).ClosedComplemented := by
        intro r hmr
        have hcr_pow : c * a ^ (r + 1) = a ^ r := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmr
          calc c * a ^ (m + j + 1)
              = (c * a ^ (m + 1)) * a ^ j := by
                rw [show m + j + 1 = (m + 1) + j by omega, pow_add, mul_assoc]
            _ = a ^ m * a ^ j := by rw [hca_pow]
            _ = a ^ (m + j) := (pow_add a m j).symm
        have har_cr_ar : a ^ r * (c ^ r * a ^ r) = a ^ r := by
          rcases r with _ | r'
          · simp
          · rw [hca_collapse r', ha_ca_pow (r' + 1), hcr_pow]
        let Er : X →L[𝕜] X := T ^ r * S ^ r
        have hEr_idem : Er ^ 2 - Er ∈ finiteRankTwoSidedIdeal 𝕜 X := by
          rw [← finiteRankMk_eq_zero_iff, map_sub, map_pow, map_mul, map_pow, map_pow]
          calc (a ^ r * c ^ r) ^ 2 - a ^ r * c ^ r
              = (a ^ r * (c ^ r * a ^ r)) * c ^ r - a ^ r * c ^ r := by
                rw [sq]; simp only [mul_assoc]
            _ = a ^ r * c ^ r - a ^ r * c ^ r := by rw [har_cr_ar]
            _ = 0 := sub_self _
        have hKEr_compl : (1 - Er).ker.ClosedComplemented :=
          closedComplemented_of_almost_idempotent hEr_idem
        obtain ⟨Z_Er, hKEr_ZEr⟩ := hKEr_compl.exists_isTopCompl
        have hKEr_le : (1 - Er).ker ≤ (T ^ r).range := by
          intro y hy
          have hyE : y - (T ^ r) ((S ^ r) y) = 0 := hy
          exact ⟨(S ^ r) y, (sub_eq_zero.mp hyE).symm⟩
        have h1Er_Tr : (1 - Er) * T ^ r ∈ finiteRankTwoSidedIdeal 𝕜 X := by
          rw [← finiteRankMk_eq_zero_iff, map_mul, map_sub, map_one, map_pow,
            sub_mul, one_mul]
          simp only [Er, map_mul, map_pow]
          change a ^ r - (a ^ r * c ^ r) * a ^ r = 0
          rw [mul_assoc (a ^ r) (c ^ r) (a ^ r), har_cr_ar, sub_self]
        have h1Er_Tr_fin : FiniteDimensional 𝕜 ((1 - Er) * T ^ r).range := by
          rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at h1Er_Tr
          exact Module.Finite.iff_fg.mpr h1Er_Tr
        let Wr : Submodule 𝕜 X := (T ^ r).range ⊓ Z_Er
        let φr : Wr →ₗ[𝕜] ((1 - Er) * T ^ r).range :=
          { toFun := fun w ↦ ⟨(1 - Er) w.val, by
              rcases w.property.1 with ⟨x, hx_eq⟩
              refine ⟨x, ?_⟩
              rw [← hx_eq]
              rfl⟩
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
      let Rm : Submodule 𝕜 X := (T ^ m').range
      let Rm1 : Submodule 𝕜 X := (T ^ (m' + 1)).range
      let Km : Submodule 𝕜 X := (T ^ m').ker
      have hRm_compl : Rm.ClosedComplemented := hrange_pow_compl m' (hm_eq ▸ le_rfl)
      have hRm1_compl : Rm1.ClosedComplemented := hrange_pow_compl (m' + 1) (by omega)
      have hKm_compl : Km.ClosedComplemented := by
        dsimp only [Km]; rw [← hm_eq]; exact hTmker_compl
      obtain ⟨U, hKmU⟩ := hKm_compl.exists_isTopCompl
      have hU_closed : IsClosed (U : Set X) := hKmU.symm.closedComplemented.isClosed
      have hU_banach : CompleteSpace U := hU_closed.completeSpace_coe
      have hRm_banach : CompleteSpace Rm := hRm_compl.isClosed.completeSpace_coe
      let φU : U →L[𝕜] Rm :=
        { toFun := fun u ↦ ⟨(T ^ m') u.val, ⟨u.val, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (T ^ m') a.val b.val)
          map_smul' := fun s a ↦ Subtype.ext (map_smul (T ^ m') s a.val)
          cont := ((T ^ m').continuous.comp continuous_subtypeVal).subtype_mk _ }
      have hφU_ker : LinearMap.ker (φU : U →ₗ[𝕜] Rm) = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        have h0 : (T ^ m') u.val = 0 := congrArg Subtype.val hu
        have hinf : u.val ∈ Km ⊓ U := ⟨h0, u.property⟩
        rw [hKmU.isCompl.inf_eq_bot, Submodule.mem_bot] at hinf
        exact Subtype.ext hinf
      have hφU_range : LinearMap.range (φU : U →ₗ[𝕜] Rm) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨_, ⟨x, rfl⟩⟩ _
        have hx : x ∈ Km ⊔ U := by rw [hKmU.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨z, hz, u, hu, rfl⟩
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        change (T ^ m') u = (T ^ m') (z + u)
        rw [map_add, show (T ^ m') z = 0 from hz, zero_add]
      let eU : U ≃L[𝕜] Rm := ContinuousLinearEquiv.ofBijective φU hφU_ker hφU_range
      obtain ⟨VR, hRm1VR⟩ := hRm1_compl.exists_isTopCompl
      have hVR_closed : IsClosed (VR : Set X) := hRm1VR.symm.closedComplemented.isClosed
      let VR_sub : Submodule 𝕜 Rm := Submodule.comap Rm.subtype VR
      have hVR_sub_closed : IsClosed (VR_sub : Set Rm) := hVR_closed.preimage continuous_subtypeVal
      let WU_sub : Submodule 𝕜 U := Submodule.map eU.symm.toLinearMap VR_sub
      let WU : Submodule 𝕜 X := Submodule.map U.subtype WU_sub
      have hWU_closed : IsClosed (WU : Set X) := by
        have hWU_sub_closed : IsClosed (WU_sub : Set U) := by
          have himg : (WU_sub : Set U) = eU.symm '' (VR_sub : Set Rm) := rfl
          rw [himg]
          exact eU.symm.toHomeomorph.isClosed_image.mpr hVR_sub_closed
        have himg2 : (WU : Set X) = Subtype.val '' (WU_sub : Set U) := rfl
        rw [himg2]
        exact hU_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hWU_sub_closed
      let M_target : Submodule 𝕜 X := T.range ⊔ Km
      have hRm1_le_Rm : Rm1 ≤ Rm := range_pow_antitone T (Nat.le_succ m')
      have hdisj_M_WU : Disjoint M_target WU := by
        rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_bot, WU, Submodule.mem_map,
          Submodule.coe_subtype, WU_sub, LinearEquiv.coe_toLinearMap,
          ContinuousLinearEquiv.coe_toLinearEquiv, VR_sub,
          Submodule.mem_comap, Subtype.exists, exists_and_right, exists_eq_right]
        refine ⟨fun ⟨hxM, hxU, hxVR⟩ ↦ ?_,
          fun h ↦ ⟨h ▸ M_target.zero_mem, h ▸ U.zero_mem,
            ⟨0, Rm.zero_mem, VR.zero_mem, by
              have h0 : (⟨0, Rm.zero_mem⟩ : Rm) = 0 := rfl
              rw [h0, map_zero]; exact Subtype.ext h.symm⟩⟩⟩
        have hTm'x_Rm1 : (T ^ m') x ∈ Rm1 := by
          rcases Submodule.mem_sup.mp hxM with ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
          refine ⟨y, ?_⟩
          rw [map_add, show (T ^ m') z = 0 from hz, add_zero]
          change (T ^ m') (T y) = (T ^ (m' + 1)) y
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
        rcases hxVR with ⟨a, haRm, haVR, ha_eq⟩
        have ha_x : (⟨a, haRm⟩ : Rm) = eU ⟨x, hxU⟩ := by
          rw [← ha_eq, eU.apply_symm_apply]
        have ha_val : a = (T ^ m') x := congrArg Subtype.val ha_x
        have hinf : (T ^ m') x ∈ Rm1 ⊓ VR := ⟨hTm'x_Rm1, ha_val ▸ haVR⟩
        rw [hRm1VR.isCompl.inf_eq_bot, Submodule.mem_bot] at hinf
        have hu0 : (⟨x, hxU⟩ : U) = 0 :=
          eU.injective (Subtype.ext (hinf.trans (map_zero (T ^ m')).symm))
        exact congrArg Subtype.val hu0
      have hsup_M_WU : M_target ⊔ WU = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ Km ⊔ U := by rw [hKmU.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨z, hz, u, hu, rfl⟩
        have hTmu : (T ^ m') u ∈ Rm1 ⊔ VR := by rw [hRm1VR.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hTmu with ⟨_, ⟨y, rfl⟩, v, hv, huv⟩
        have hv_Rm : v ∈ Rm := by
          have hsub : (T ^ m') u - (T ^ (m' + 1)) y ∈ Rm :=
            Submodule.sub_mem Rm ⟨u, rfl⟩ (hRm1_le_Rm ⟨y, rfl⟩)
          rw [← huv] at hsub
          exact (add_sub_cancel_left _ v) ▸ hsub
        set w_u : U := eU.symm ⟨v, hv_Rm⟩
        have hTmw : (T ^ m') w_u.val = v := congrArg Subtype.val (eU.apply_symm_apply ⟨v, hv_Rm⟩)
        have hdiff_Km : u - T y - w_u.val ∈ Km := by
          change (T ^ m') (u - T y - w_u.val) = 0
          rw [map_sub, map_sub, hTmw]
          have hTmy : (T ^ m') (T y) = (T ^ (m' + 1)) y := by
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
          rw [hTmy]
          change (T ^ m') u - ((T ^ (m' + 1) : X →L[𝕜] X) : X →ₗ[𝕜] X) y - v = 0
          rw [← huv]
          abel
        have hsplit : z + u = (T y + (z + (u - T y - w_u.val))) + w_u.val := by abel
        rw [hsplit]
        refine Submodule.add_mem_sup
          (Submodule.add_mem_sup ⟨y, rfl⟩ (Km.add_mem hz hdiff_Km)) ?_
        refine ⟨w_u, ⟨⟨v, hv_Rm⟩, hv, rfl⟩, rfl⟩
      have hM_closed : IsClosed (M_target : Set X) := by
        have hpre : (M_target : Set X) = (T ^ m') ⁻¹' (Rm1 : Set X) := by
          ext x
          simp only [SetLike.mem_coe, Set.mem_preimage, M_target, Submodule.mem_sup,
            LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker, Rm1, Km]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
            refine ⟨y, ?_⟩
            rw [map_add, show (T ^ m') z = 0 from hz, add_zero,
              ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
          · rintro ⟨y, hy⟩
            refine ⟨T y, ⟨y, rfl⟩, x - T y, ?_, add_sub_cancel _ _⟩
            change (T ^ m') (x - T y) = 0
            rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
              ← pow_succ, hy, sub_self]
        rw [hpre]
        exact hRm1_compl.isClosed.preimage (T ^ m').continuous
      have hCompl_M_WU : IsCompl M_target WU := ⟨hdisj_M_WU, codisjoint_iff.mpr hsup_M_WU⟩
      exact (hCompl_M_WU.isTopCompl_of_isClosed hM_closed hWU_closed).closedComplemented
  have hd_compl : (T.range ⊔ (T ^ d).ker).ClosedComplemented := by
    rw [← range_sup_ker_pow_eq_of_mem_stableIterationSet hd_set hdm]
    exact hm_compl
  rw [isLeftBFredholm_iff]
  exact ⟨d, hd_eq, hfin_d, hd_compl⟩

/-- Hamdan–Berkani Atkinson-type theorem for left B-Fredholm operators: a bounded linear operator
$T \in \mathcal{B}(X)$ on a Banach space $X$ is left B-Fredholm if and only if its image $\pi(T)$ in
the quotient algebra $\mathcal{B}(X)/\mathcal{F}(X)$ is left Drazin invertible. -/
theorem isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] (T : X →L[𝕜] X) :
    T.IsLeftBFredholm ↔ IsLeftDrazinInvertible (finiteRankMk 𝕜 X T) := by
  refine ⟨fun hL ↦ ?_, isLeftBFredholm_of_isLeftDrazinInvertible_finiteRankMk⟩
  rw [isLeftBFredholm_iff] at hL
  rcases hL with ⟨d, hd_eq, hfin, hcompl⟩
  have hd_set : d ∈ T.stableIterationSet := mem_stableIterationSet_of_stableIterationDegree_eq hd_eq
  obtain ⟨S, hS⟩ := exists_isLeftDrazinInverseOf_finiteRankMk_aux d T hd_set hfin hcompl
  rw [isLeftDrazinInvertible_iff]
  exact ⟨finiteRankMk 𝕜 X S, d, hS⟩

end LeftBFredholmAtkinson

end ContinuousLinearMap

end
