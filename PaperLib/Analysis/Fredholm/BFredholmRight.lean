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
# Quotient Induction and Complemented Power Decompositions for Right B-Fredholm Operators

Structural Banach-space decompositions for right B-Fredholm operators of finite stable iteration
degree $d$ (Berkani 1999; Hamdan--Berkani 2024):

* `ContinuousLinearMap.kerQuotientOp_isRightBFredholm_step`: descent of the right B-Fredholm
  hypotheses from $T \in \mathcal{B}(X)$ of degree $k+1$ to the induced operator
  $\overline{T} \in \mathcal{B}(X/\ker(T))$ of degree $k$.
* `ContinuousLinearMap.isClosed_range_pow_of_rightBFredholm`: closedness of $\mathrm{ran}(T^d)$.
* `ContinuousLinearMap.closedComplemented_range_pow_sup_ker_pow_of_rightBFredholm`: closedness and
  topological complementability of $\mathrm{ran}(T^d) + \ker(T^d)$.
* `ContinuousLinearMap.coFG_range_pow_sup_ker_pow_of_rightBFredholm`: finite codimension of
  $\mathrm{ran}(T^d) + \ker(T^d)$.
* `ContinuousLinearMap.closedComplemented_ker_pow_inf_range_pow_of_rightBFredholm`: topological
  complementability of $\ker(T^j) \cap \mathrm{ran}(T^d)$ for every $j \in \mathbb{N}$.
* `ContinuousLinearMap.closedComplemented_range_pow_of_rightBFredholm`: topological
  complementability of $\mathrm{ran}(T^d)$ in $X$.

## Main declarations

* `ContinuousLinearMap.kerQuotientOp_isRightBFredholm_step`,
  `ContinuousLinearMap.isClosed_range_pow_of_rightBFredholm`,
  `ContinuousLinearMap.closedComplemented_range_pow_sup_ker_pow_of_rightBFredholm`,
  `ContinuousLinearMap.coFG_range_pow_sup_ker_pow_of_rightBFredholm`,
  `ContinuousLinearMap.closedComplemented_ker_pow_inf_range_pow_of_rightBFredholm`,
  `ContinuousLinearMap.closedComplemented_range_pow_of_rightBFredholm`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Module Submodule Topology

namespace ContinuousLinearMap

section RightQuotientInduction

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace X] in
private lemma kerQuotientOp_mem_stableIterationSet_of_succ {T : X →L[𝕜] X} {k : ℕ}
    (hk1 : k + 1 ∈ T.stableIterationSet) :
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    k ∈ (kerQuotientOp T).stableIterationSet := by
  dsimp only
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  intro m hkm
  refine le_antisymm ?_ (inf_le_inf_left _ (range_pow_antitone (kerQuotientOp T) hkm))
  intro q hxq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
  rw [kerQuotientOp_ker_inf_range_pow_iff] at hxq ⊢
  rcases hxq with ⟨hT2x, u, hu⟩
  refine ⟨hT2x, ?_⟩
  have hTx_in : T x ∈ T.ker ⊓ (T ^ (k + 1)).range := by
    refine ⟨?_, ?_⟩
    · change (T ^ 2) x = 0 at hT2x
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hT2x
      exact hT2x
    · have hTu_eq : T ((T ^ k) u) = T x := by
        have : T (x - (T ^ k) u) = 0 := hu
        rw [map_sub, sub_eq_zero] at this
        exact this.symm
      refine ⟨u, ?_⟩
      change (T ^ (k + 1)) u = T x
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hTu_eq
  rw [hk1 (m + 1) (Nat.add_le_add_right hkm 1)] at hTx_in
  rcases hTx_in.2 with ⟨v, hv⟩
  change (T ^ (m + 1)) v = T x at hv
  refine ⟨v, ?_⟩
  change T (x - (T ^ m) v) = 0
  rw [map_sub, sub_eq_zero]
  have hTv_eq : T ((T ^ m) v) = T x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
    exact hv
  exact hTv_eq.symm

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace X] in
private lemma kerQuotientOp_range_sup_ker_pow_eq_map {T : X →L[𝕜] X} (k : ℕ) :
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker : Submodule 𝕜 (X ⧸ T.ker)) =
      Submodule.map T.ker.mkQ (T.range ⊔ (T ^ (k + 1)).ker) := by
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
  rw [kerQuotientOp_range_sup_ker_pow_iff]
  simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨fun hx ↦ ⟨x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rw [sub_self]; exact Submodule.zero_mem T.ker
  · have hker_le : T.ker ≤ T.range ⊔ (T ^ (k + 1)).ker :=
      le_sup_of_le_right (ker_pow_monotone T (Nat.le_add_left 1 k))
    have : y - (y - x) ∈ T.range ⊔ (T ^ (k + 1)).ker :=
      Submodule.sub_mem _ hy (hker_le hyx)
    simpa using this

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] in
/-- Inductive step descending right B-Fredholm hypotheses from $T$ to `kerQuotientOp T`. -/
lemma kerQuotientOp_isRightBFredholm_step {T : X →L[𝕜] X} {k : ℕ}
    (hk1 : k + 1 ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ (k + 1)).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ (k + 1)).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X).ClosedComplemented) :
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    k ∈ (kerQuotientOp T).stableIterationSet ∧
      IsClosed (((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker :
        Submodule 𝕜 (X ⧸ T.ker)) : Set (X ⧸ T.ker)) ∧
      ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker).CoFG ∧
      ((kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range :
        Submodule 𝕜 (X ⧸ T.ker)).ClosedComplemented := by
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  have hk_set : k ∈ (kerQuotientOp T).stableIterationSet :=
    kerQuotientOp_mem_stableIterationSet_of_succ hk1
  have heq_map := kerQuotientOp_range_sup_ker_pow_eq_map (T := T) k
  have hclosed_q :
      IsClosed (((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker :
        Submodule 𝕜 (X ⧸ T.ker)) : Set (X ⧸ T.ker)) := by
    rw [heq_map]
    have hqmap : IsQuotientMap (T.ker.mkQ : X → X ⧸ T.ker) := Submodule.isQuotientMap_mkQ T.ker
    rw [← hqmap.isClosed_preimage]
    have hker_le : T.ker ≤ T.range ⊔ (T ^ (k + 1)).ker :=
      le_sup_of_le_right (ker_pow_monotone T (Nat.le_add_left 1 k))
    have hpre : T.ker.mkQ ⁻¹' (Submodule.map T.ker.mkQ (T.range ⊔ (T ^ (k + 1)).ker) :
        Set (X ⧸ T.ker)) = ((T.range ⊔ (T ^ (k + 1)).ker : Submodule 𝕜 X) : Set X) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_map, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
      · have : y - (y - x) ∈ T.range ⊔ (T ^ (k + 1)).ker :=
          Submodule.sub_mem _ hy (hker_le hyx)
        simpa using this
      · rw [sub_self]; exact Submodule.zero_mem T.ker
    rw [hpre]
    exact hclosed
  have hcofg_q : ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker).CoFG := by
    rw [heq_map]
    let M : Submodule 𝕜 X := T.range ⊔ (T ^ (k + 1)).ker
    obtain ⟨W, hMW⟩ := M.exists_isCompl
    have : FiniteDimensional 𝕜 (X ⧸ M) := hcofg
    have : FiniteDimensional 𝕜 W := (Submodule.quotientEquivOfIsCompl M W hMW).finiteDimensional
    let Wq : Submodule 𝕜 (X ⧸ T.ker) := Submodule.map T.ker.mkQ W
    have : FiniteDimensional 𝕜 Wq := Module.Finite.map W T.ker.mkQ
    have hsup_top : Submodule.map T.ker.mkQ M ⊔ Wq = ⊤ := by
      rw [← Submodule.map_sup, hMW.sup_eq_top, Submodule.map_top]
      exact Submodule.range_mkQ T.ker
    exact coFG_of_sup_finiteDimensional hsup_top
  have hcompl_q :
      ((kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range :
        Submodule 𝕜 (X ⧸ T.ker)).ClosedComplemented := by
    let U : Submodule 𝕜 (X ⧸ T.ker) := (kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range
    let K : Submodule 𝕜 X := T.ker ⊓ (T ^ (k + 1)).range
    let L : (X ⧸ T.ker) →L[𝕜] X := kerQuotientLift T
    have hL_inj : Function.Injective L := LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot T.ker (T : X →ₗ[𝕜] X) (le_refl _) (le_refl _))
    have hU_eq : U = Submodule.comap (L : (X ⧸ T.ker) →ₗ[𝕜] X) K := by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        show L (Submodule.Quotient.mk x) = T x from kerQuotientLift_mk T x]
      rw [kerQuotientOp_ker_inf_range_pow_iff]
      refine ⟨fun ⟨hT2x, u, hu⟩ ↦ ⟨?_, ⟨u, ?_⟩⟩, fun ⟨hT2x, u, hu⟩ ↦ ⟨hT2x, u, ?_⟩⟩
      · change (T ^ 2) x = 0 at hT2x
        rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hT2x
        exact hT2x
      · change (T ^ (k + 1)) u = T x
        have hTu : T (x - (T ^ k) u) = 0 := hu
        rw [map_sub, sub_eq_zero] at hTu
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hTu.symm
      · change T (x - (T ^ k) u) = 0
        rw [map_sub, sub_eq_zero]
        have hTu : T ((T ^ k) u) = (T ^ (k + 1)) u := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
        exact (hTu.trans hu).symm
    have hK_img : ∀ y ∈ K, ∃ u ∈ U, L u = y := by
      rintro y ⟨hy_ker, u, rfl⟩
      refine ⟨Submodule.Quotient.mk ((T ^ k) u), ?_, ?_⟩
      · rw [hU_eq, Submodule.mem_comap, ContinuousLinearMap.coe_coe, kerQuotientLift_mk]
        have hpow : T ((T ^ k) u) = (T ^ (k + 1)) u := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
        rw [hpow]
        exact ⟨hy_ker, ⟨u, rfl⟩⟩
      · rw [kerQuotientLift_mk, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← pow_succ']; rfl
    obtain ⟨Z, hKZ⟩ := hcompl.exists_isTopCompl
    have hZ_closed : IsClosed (Z : Set X) := hKZ.symm.closedComplemented.isClosed
    let Wq : Submodule 𝕜 (X ⧸ T.ker) := Submodule.comap (L : (X ⧸ T.ker) →ₗ[𝕜] X) Z
    have hU_closed : IsClosed (U : Set (X ⧸ T.ker)) := by
      rw [hU_eq]
      exact hcompl.isClosed.preimage L.continuous
    have hWq_closed : IsClosed (Wq : Set (X ⧸ T.ker)) := hZ_closed.preimage L.continuous
    have hcompl_U : IsCompl U Wq := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · ext q
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        refine ⟨fun ⟨hqU, hqW⟩ ↦ ?_, fun h ↦ by simp [h]⟩
        rw [hU_eq] at hqU
        have hLq : L q ∈ K ⊓ Z := ⟨hqU, hqW⟩
        rw [hKZ.isCompl.inf_eq_bot, Submodule.mem_bot] at hLq
        exact hL_inj (hLq.trans (map_zero L).symm)
      · rw [eq_top_iff]
        intro q _
        have hLq : L q ∈ K ⊔ Z := by rw [hKZ.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hLq with ⟨k0, hk0, z0, hz0, hkz⟩
        obtain ⟨u, huU, hLu⟩ := hK_img k0 hk0
        have hqu_Wq : q - u ∈ Wq := by
          rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, map_sub, hLu, ← hkz,
            add_sub_cancel_left]
          exact hz0
        have hq_eq : q = u + (q - u) := by abel
        rw [hq_eq]
        exact Submodule.add_mem_sup huU hqu_Wq
    exact (hcompl_U.isTopCompl_of_isClosed hU_closed hWq_closed).closedComplemented
  exact ⟨hk_set, hclosed_q, hcofg_q, hcompl_q⟩

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] in
/-- For any right B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d)$ is
closed in $X$. -/
lemma isClosed_range_pow_of_rightBFredholm :
    ∀ (d : ℕ) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (T : X →L[𝕜] X),
      d ∈ T.stableIterationSet →
      IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) →
      (T.range ⊔ (T ^ d).ker).CoFG →
      (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented →
      IsClosed ((T ^ d).range : Set X)
  | 0, X, _, _, _, T, _, _, _, _ => by
    have : ((T ^ 0).range : Set X) = Set.univ := by ext x; simp [pow_zero]
    rw [this]; exact isClosed_univ
  | k + 1, X, _, _, _, T, hk1, hclosed, hcofg, hcompl => by
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    obtain ⟨hk_set, hclosed_q, hcofg_q, hcompl_q⟩ :=
      kerQuotientOp_isRightBFredholm_step hk1 hclosed hcofg hcompl
    let S : (X ⧸ T.ker) →L[𝕜] (X ⧸ T.ker) := kerQuotientOp T
    have hclosed_qk : IsClosed ((S ^ k).range : Set (X ⧸ T.ker)) :=
      isClosed_range_pow_of_rightBFredholm k S hk_set hclosed_q hcofg_q hcompl_q
    let Rk : Submodule 𝕜 (X ⧸ T.ker) := (S ^ k).range
    have hRk_banach : CompleteSpace Rk := hclosed_qk.completeSpace_coe
    let Φk : (X ⧸ T.ker) →L[𝕜] Rk := (S ^ k).codRestrict Rk (fun y ↦ ⟨y, rfl⟩)
    have hΦk_surj : Function.Surjective Φk := by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩
    have hq_k : IsQuotientMap Φk := Φk.isQuotientMap hΦk_surj
    let Wk1 : Set Rk := {z : Rk | z.val ∈ (S ^ (k + 1)).range}
    have hpre_Wk1 : Φk ⁻¹' Wk1 = ((S.range ⊔ (S ^ k).ker : Submodule 𝕜 (X ⧸ T.ker)) :
        Set (X ⧸ T.ker)) := by
      ext y
      simp only [Set.mem_preimage, Wk1, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, Submodule.mem_sup, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        refine ⟨S u, ⟨u, rfl⟩, y - S u, ?_, add_sub_cancel _ _⟩
        change (S ^ k) (y - S u) = 0
        rw [map_sub, sub_eq_zero]
        have hSu_eq : (S ^ k) (S u) = (S ^ k) y := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
          exact hu
        exact hSu_eq.symm
      · rintro ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩
        refine ⟨u, ?_⟩
        change (S ^ (k + 1)) u = (S ^ k) (S u + z)
        rw [map_add, show (S ^ k) z = 0 from hz, add_zero, pow_succ,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hWk1_closed : IsClosed Wk1 := by
      rw [← hq_k.isClosed_preimage, hpre_Wk1]
      exact hclosed_q
    have hclosed_qs : IsClosed ((S ^ (k + 1)).range : Set (X ⧸ T.ker)) := by
      have himg_q : ((S ^ (k + 1)).range : Set (X ⧸ T.ker)) = Subtype.val '' Wk1 := by
        ext z
        simp only [SetLike.mem_coe, Set.mem_image, Wk1, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun hz ↦ ⟨z, range_pow_antitone S (Nat.le_succ k) hz, hz, rfl⟩,
          fun ⟨w, _, hw, hwz⟩ ↦ hwz ▸ hw⟩
      rw [himg_q]
      exact hclosed_qk.isClosedEmbedding_subtypeVal.isClosedMap _ hWk1_closed
    let N₁ : Submodule 𝕜 X := (T ^ (k + 1)).range ⊔ T.ker
    have hN₁_pre : (N₁ : Set X) =
        T.ker.mkQ ⁻¹' (((kerQuotientOp T) ^ (k + 1)).range : Set (X ⧸ T.ker)) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_preimage, N₁, Submodule.mem_sup,
        LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mkQ_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩
        refine ⟨Submodule.Quotient.mk u, ?_⟩
        change (kerQuotientOp T ^ (k + 1)) (Submodule.Quotient.mk u) =
          Submodule.Quotient.mk ((T ^ (k + 1)) u + z)
        rw [kerQuotientOp_pow_mk, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero T.ker).mpr hz, add_zero]
      · rintro ⟨q, hq⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
        change (kerQuotientOp T ^ (k + 1)) (Submodule.Quotient.mk u) =
          Submodule.Quotient.mk x at hq
        rw [kerQuotientOp_pow_mk, Submodule.Quotient.eq] at hq
        refine ⟨(T ^ (k + 1)) u, ⟨u, rfl⟩, x - (T ^ (k + 1)) u,
          neg_mem_iff.mp (by simpa using hq), add_sub_cancel _ _⟩
    have hN₁_closed : IsClosed (N₁ : Set X) := by
      rw [hN₁_pre]; exact hclosed_qs.preimage (Submodule.continuous_mkQ T.ker)
    have hN₁_banach : CompleteSpace N₁ := hN₁_closed.completeSpace_coe
    let Φ₁ : X × T.ker →L[𝕜] N₁ :=
      { toFun := fun p ↦ ⟨(T ^ (k + 1)) p.1 +
          p.2.val, Submodule.add_mem_sup ⟨p.1, rfl⟩ p.2.property⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul])
        cont := (((T ^ (k + 1)).continuous.comp continuous_fst).add
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _ }
    have hΦ₁_surj : Function.Surjective Φ₁ := by
      rintro ⟨y, hy⟩
      rcases Submodule.mem_sup.mp hy with ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩
      exact ⟨⟨x, ⟨z, hz⟩⟩, rfl⟩
    have hq₁ : IsQuotientMap Φ₁ := Φ₁.isQuotientMap hΦ₁_surj
    let K_sub : Submodule 𝕜 T.ker :=
      Submodule.comap T.ker.subtype (T.ker ⊓ (T ^ (k + 1)).range)
    have hK_sub_closed : IsClosed (K_sub : Set T.ker) :=
      hcompl.isClosed.preimage continuous_subtypeVal
    let S_sub : Set N₁ := {y : N₁ | y.val ∈ (T ^ (k + 1)).range}
    have hpre_S : Φ₁ ⁻¹' S_sub = Set.univ ×ˢ (K_sub : Set T.ker) := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, S_sub, Set.mem_ofPred_eq, Φ₁, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, Set.mem_prod, Set.mem_univ, true_and,
        SetLike.mem_coe, K_sub, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      refine ⟨fun h ↦ ⟨z.property, ?_⟩, fun ⟨_, hzR⟩ ↦ Submodule.add_mem _ ⟨x, rfl⟩ hzR⟩
      have : ((T ^ (k + 1)) x + z.val) - (T ^ (k + 1)) x ∈ (T ^ (k + 1)).range :=
        Submodule.sub_mem _ h ⟨x, rfl⟩
      simpa using this
    have hS_closed : IsClosed S_sub := by
      rw [← hq₁.isClosed_preimage, hpre_S]
      exact isClosed_univ.prod hK_sub_closed
    have himg : ((T ^ (k + 1)).range : Set X) = Subtype.val '' S_sub := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_image, S_sub, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun hx ↦ ⟨x, Submodule.mem_sup_left hx, hx, rfl⟩,
        fun ⟨y, _, hyR, hyx⟩ ↦ hyx ▸ hyR⟩
    rw [himg]
    exact hN₁_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed

end RightQuotientInduction

section RightPowerDecomposition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma range_pow_sup_ker_pow_compl_and_coFG :
    ∀ (d : ℕ) {X : Type*} [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X] (T : X →L[𝕜] X),
      d ∈ T.stableIterationSet →
      IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) →
      (T.range ⊔ (T ^ d).ker).CoFG →
      (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented →
      ((T ^ d).range ⊔ (T ^ d).ker).ClosedComplemented ∧
        ((T ^ d).range ⊔ (T ^ d).ker).CoFG
  | 0, X, _, _, _, _, T, _, _, _, _ => by
    have heq : (T ^ 0).range ⊔ (T ^ 0).ker = ⊤ := by
      ext x
      simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker, Submodule.mem_top, iff_true]
      exact ⟨x, ⟨x, rfl⟩, 0, rfl, add_zero x⟩
    rw [heq]
    exact ⟨isTopCompl_top_bot.closedComplemented, ⟨∅, Subsingleton.elim _ _⟩⟩
  | k + 1, X, _, _, _, _, T, hk1, hclosed, hcofg, hcompl_inf => by
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    have hMtop_compl : (T.range ⊔ (T ^ (k + 1)).ker).ClosedComplemented := by
      obtain ⟨W, hMW⟩ := (T.range ⊔ (T ^ (k + 1)).ker).exists_isCompl
      have : FiniteDimensional 𝕜 (X ⧸ (T.range ⊔ (T ^ (k + 1)).ker)) := hcofg
      have : FiniteDimensional 𝕜 W := (Submodule.quotientEquivOfIsCompl _ W hMW).finiteDimensional
      exact (hMW.isTopCompl_of_isClosed hclosed W.isClosed_of_finiteDimensional).closedComplemented
    obtain ⟨hk_set, hclosed_q, hcofg_q, hcompl_q⟩ :=
      kerQuotientOp_isRightBFredholm_step hk1 hclosed hcofg hcompl_inf
    obtain ⟨ih_compl, ih_coFG⟩ :=
      range_pow_sup_ker_pow_compl_and_coFG k (kerQuotientOp T) hk_set hclosed_q hcofg_q hcompl_q
    let Mq : Submodule 𝕜 (X ⧸ T.ker) :=
      ((kerQuotientOp T) ^ k).range ⊔ (kerQuotientOp T ^ (k + 1)).ker
    have hMq_eq : Mq = ((kerQuotientOp T) ^ k).range ⊔ (kerQuotientOp T ^ k).ker := by
      ext q
      simp only [Mq, Submodule.mem_sup, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨q', rfl⟩, v, hv, hqv⟩
        have hv_mem : (kerQuotientOp T ^ k) v ∈
            (kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range := by
          refine ⟨?_, ⟨v, rfl⟩⟩
          change (kerQuotientOp T) ((kerQuotientOp T ^ k) v) = 0
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
          exact hv
        rw [hk_set (2 * k) (by omega)] at hv_mem
        rcases hv_mem.2 with ⟨z, hz⟩
        change (kerQuotientOp T ^ (2 * k)) z = (kerQuotientOp T ^ k) v at hz
        refine ⟨(kerQuotientOp T ^ k) (q' + z), ⟨q' + z, rfl⟩,
          v - (kerQuotientOp T ^ k) z, ?_, ?_⟩
        · change (kerQuotientOp T ^ k) (v - (kerQuotientOp T ^ k) z) = 0
          rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            ← pow_add, ← two_mul, hz, sub_self]
        · rw [map_add, ← hqv]; abel
      · rintro ⟨_, ⟨q', rfl⟩, v, hv, hqv⟩
        refine ⟨_, ⟨q', rfl⟩, v, ?_, hqv⟩
        change (kerQuotientOp T ^ (k + 1)) v = 0
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hMq_compl : Mq.ClosedComplemented := hMq_eq ▸ ih_compl
    have hMq_coFG : Mq.CoFG := hMq_eq ▸ ih_coFG
    obtain ⟨Vq, hVq⟩ := hMq_compl.exists_isTopCompl
    have : FiniteDimensional 𝕜 ((X ⧸ T.ker) ⧸ Mq) := hMq_coFG
    have : FiniteDimensional 𝕜 Vq :=
      (Submodule.quotientEquivOfIsCompl Mq Vq hVq.isCompl).finiteDimensional
    have hVq_closed : IsClosed (Vq : Set (X ⧸ T.ker)) := hVq.symm.closedComplemented.isClosed
    have hVq_banach : CompleteSpace Vq := hVq_closed.completeSpace_coe
    let Md : Submodule 𝕜 X := (T ^ (k + 1)).range ⊔ (T ^ (k + 1)).ker
    have hMd_closed : IsClosed (Md : Set X) := by
      have hle_2 : k + 1 ≤ 2 * (k + 1) := by omega
      have hk2 : 2 * (k + 1) ∈ T.stableIterationSet := stableIterationSet_upward hk1 hle_2
      have hsup2 : T.range ⊔ (T ^ (2 * (k + 1))).ker = T.range ⊔ (T ^ (k + 1)).ker :=
        range_sup_ker_pow_eq_of_mem_stableIterationSet hk1 hle_2
      have hinf2 : T.ker ⊓ (T ^ (2 * (k + 1))).range = T.ker ⊓ (T ^ (k + 1)).range :=
        (hk1 (2 * (k + 1)) hle_2).symm
      have hR2_closed : IsClosed ((T ^ (2 * (k + 1))).range : Set X) :=
        isClosed_range_pow_of_rightBFredholm (2 * (k + 1)) T hk2
          (hsup2 ▸ hclosed) (hsup2 ▸ hcofg) (hinf2 ▸ hcompl_inf)
      have hpre : (Md : Set X) = (T ^ (k + 1)) ⁻¹' ((T ^ (2 * (k + 1))).range : Set X) := by
        ext x
        simp only [SetLike.mem_coe, Set.mem_preimage, Md, Submodule.mem_sup,
          LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩
          refine ⟨u, ?_⟩
          rw [map_add, show (T ^ (k + 1)) z = 0 from hz, add_zero,
            ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add, ← two_mul]
        · rintro ⟨u, hu⟩
          refine ⟨(T ^ (k + 1)) u, ⟨u, rfl⟩, x - (T ^ (k + 1)) u, ?_, add_sub_cancel _ _⟩
          rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            ← pow_add, ← two_mul, hu, sub_self]
      rw [hpre]
      exact hR2_closed.preimage (T ^ (k + 1)).continuous
    let Mtop : Submodule 𝕜 X := T.range ⊔ (T ^ (k + 1)).ker
    let Wv : Submodule 𝕜 X := Submodule.map (kerQuotientLift T : (X ⧸ T.ker) →ₗ[𝕜] X) Vq
    have : FiniteDimensional 𝕜 Wv :=
      Module.Finite.map Vq (kerQuotientLift T : (X ⧸ T.ker) →ₗ[𝕜] X)
    have hdisj_Md_Wv : Disjoint Md Wv := by
      rw [disjoint_iff]
      ext w
      simp only [Submodule.mem_inf, Submodule.mem_bot, Wv, Submodule.mem_map]
      refine ⟨fun ⟨hwMd, v, hvVq, hvw⟩ ↦ ?_,
        fun h ↦ ⟨h ▸ Md.zero_mem, ⟨0, Vq.zero_mem, (map_zero _).trans h.symm⟩⟩⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker v
      have hTx_Md : T x ∈ Md := hvw ▸ hwMd
      rcases Submodule.mem_sup.mp hTx_Md with ⟨_, ⟨u, rfl⟩, z, hz, hTx_eq⟩
      have hv_Mq : (Submodule.Quotient.mk x : X ⧸ T.ker) ∈ Mq := by
        have hdiff : (Submodule.Quotient.mk (x - (T ^ k) u) : X ⧸ T.ker) ∈
            (kerQuotientOp T ^ (k + 1)).ker := by
          change (kerQuotientOp T ^ (k + 1)) (Submodule.Quotient.mk (x - (T ^ k) u)) = 0
          rw [kerQuotientOp_pow_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
          change T ((T ^ (k + 1)) (x - (T ^ k) u)) = 0
          have h1 : T ((T ^ (k + 1)) x) = (T ^ (k + 1)) (T x) := by
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
              pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          have h2 : T ((T ^ (k + 1)) ((T ^ k) u)) = (T ^ (k + 1)) ((T ^ (k + 1)) u) := by
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
              ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
              ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add]
            congr 2; omega
          rw [map_sub, map_sub, h1, h2, ← hTx_eq, map_add,
            show (T ^ (k + 1)) z = 0 from hz, add_zero]
          simp only [ContinuousLinearMap.coe_coe, sub_self]
        have hsplit : (Submodule.Quotient.mk x : X ⧸ T.ker) =
            (kerQuotientOp T ^ k) (Submodule.Quotient.mk u) +
              Submodule.Quotient.mk (x - (T ^ k) u) := by
          rw [kerQuotientOp_pow_mk, ← Submodule.Quotient.mk_add, add_sub_cancel]
        rw [hsplit]
        exact Submodule.add_mem_sup ⟨Submodule.Quotient.mk u, rfl⟩ hdiff
      have hv0 : (Submodule.Quotient.mk x : X ⧸ T.ker) = 0 := by
        have hinf : (Submodule.Quotient.mk x : X ⧸ T.ker) ∈ Mq ⊓ Vq := ⟨hv_Mq, hvVq⟩
        rw [hVq.isCompl.inf_eq_bot, Submodule.mem_bot] at hinf
        exact hinf
      rw [← hvw, hv0, map_zero]
    have hsup_Md_Wv : Md ⊔ Wv = Mtop := by
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ ?_
        · refine sup_le_sup_right (fun y ⟨u, hu⟩ ↦ ⟨(T ^ k) u, ?_⟩) _
          change T ((T ^ k) u) = y
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
          exact hu
        · rintro _ ⟨v, _, rfl⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker v
          exact Submodule.mem_sup_left ⟨x, rfl⟩
      · intro y hy
        rcases Submodule.mem_sup.mp hy with ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩
        have hq : (Submodule.Quotient.mk x : X ⧸ T.ker) ∈ Mq ⊔ Vq := by
          rw [hVq.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hq with ⟨m, hm, v, hv, hmv⟩
        rcases Submodule.mem_sup.mp hm with ⟨_, ⟨q, rfl⟩, n, hn, rfl⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
        obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker n
        have hTw_ker : T w ∈ (T ^ (k + 1)).ker := by
          have hn' : (kerQuotientOp T ^ (k + 1)) (Submodule.Quotient.mk w) = 0 := hw.symm ▸ hn
          rw [kerQuotientOp_pow_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hn'
          change T ((T ^ (k + 1)) w) = 0 at hn'
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
            pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hn'
          exact hn'
        have hTx_eq : T x = (T ^ (k + 1)) u + T w + kerQuotientLift T v := by
          have hlift := congrArg (kerQuotientLift T) hmv
          have hq_eq : kerQuotientLift T ((kerQuotientOp T ^ k) (Submodule.Quotient.mk u)) =
              (T ^ (k + 1)) u := by
            rw [kerQuotientOp_pow_mk, kerQuotientLift_mk, pow_succ',
              ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          rw [kerQuotientLift_mk, map_add, map_add] at hlift
          change kerQuotientLift T ((kerQuotientOp T ^ k) (Submodule.Quotient.mk u)) +
            kerQuotientLift T n + kerQuotientLift T v = T x at hlift
          rw [hq_eq, ← hw, kerQuotientLift_mk] at hlift
          exact hlift.symm
        change T x + z ∈ Md ⊔ Wv
        have hsum : T x + z = ((T ^ (k + 1)) u + (T w + z)) + kerQuotientLift T v := by
          rw [hTx_eq]; abel
        rw [hsum]
        exact Submodule.add_mem_sup
          (Submodule.add_mem_sup ⟨u, rfl⟩ (Submodule.add_mem _ hTw_ker hz)) ⟨v, hv, rfl⟩
    obtain ⟨Ztop, hZtop⟩ := hMtop_compl.exists_isTopCompl
    have : FiniteDimensional 𝕜 (X ⧸ Mtop) := hcofg
    have : FiniteDimensional 𝕜 Ztop :=
      (Submodule.quotientEquivOfIsCompl Mtop Ztop hZtop.isCompl).finiteDimensional
    let WZ : Submodule 𝕜 X := Wv ⊔ Ztop
    have : FiniteDimensional 𝕜 WZ := Submodule.finiteDimensional_sup Wv Ztop
    have hWZ_closed : IsClosed (WZ : Set X) := WZ.isClosed_of_finiteDimensional
    have hMdWZ_top : Md ⊔ WZ = ⊤ := by rw [← sup_assoc, hsup_Md_Wv, hZtop.isCompl.sup_eq_top]
    have hMdWZ_disj : Disjoint Md WZ := by
      rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, WZ, Submodule.mem_sup]
      refine ⟨?_, fun h ↦
        ⟨h ▸ Md.zero_mem, 0, Wv.zero_mem, 0, Ztop.zero_mem, (add_zero (0 : X)).trans h.symm⟩⟩
      rintro ⟨hxMd, w, hw, z, hz, rfl⟩
      have hz_Mtop : z ∈ Mtop ⊓ Ztop := by
        refine ⟨?_, hz⟩
        rw [← hsup_Md_Wv]
        have : (w + z) - w ∈ Md ⊔ Wv :=
          Submodule.sub_mem _ (Submodule.mem_sup_left hxMd) (Submodule.mem_sup_right hw)
        simpa using this
      rw [hZtop.isCompl.inf_eq_bot, Submodule.mem_bot] at hz_Mtop
      subst hz_Mtop
      rw [add_zero] at hxMd ⊢
      have hw0 : w ∈ Md ⊓ Wv := ⟨hxMd, hw⟩
      rwa [hdisj_Md_Wv.eq_bot, Submodule.mem_bot] at hw0
    have hCompl_all : IsCompl Md WZ := ⟨hMdWZ_disj, codisjoint_iff.mpr hMdWZ_top⟩
    exact ⟨(hCompl_all.isTopCompl_of_isClosed hMd_closed hWZ_closed).closedComplemented,
      coFG_of_sup_finiteDimensional hMdWZ_top⟩

/-- For any right B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d) +
\ker(T^d)$ is closed and topologically complemented in $X$. -/
lemma closedComplemented_range_pow_sup_ker_pow_of_rightBFredholm [CompleteSpace 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {d : ℕ} (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ d).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented) :
    ((T ^ d).range ⊔ (T ^ d).ker).ClosedComplemented :=
  (range_pow_sup_ker_pow_compl_and_coFG d T hd hclosed hcofg hcompl).1

/-- For any right B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d) +
\ker(T^d)$ has finite codimension in $X$. -/
lemma coFG_range_pow_sup_ker_pow_of_rightBFredholm [CompleteSpace 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {d : ℕ} (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ d).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented) :
    ((T ^ d).range ⊔ (T ^ d).ker).CoFG :=
  (range_pow_sup_ker_pow_compl_and_coFG d T hd hclosed hcofg hcompl).2

/-- For any right B-Fredholm operator $T$ of stable iteration degree $d$ and any $j \in \mathbb{N}$,
$\ker(T^j) \cap \mathrm{ran}(T^d)$ is closed and topologically complemented in $X$. -/
lemma closedComplemented_ker_pow_inf_range_pow_of_rightBFredholm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {d : ℕ} (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ d).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented) :
    ∀ j : ℕ, ((T ^ j).ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented := by
  let Rd : Submodule 𝕜 X := (T ^ d).range
  let Rd1 : Submodule 𝕜 X := (T ^ (d + 1)).range
  let I₁ : Submodule 𝕜 X := T.ker ⊓ Rd
  have hRd_closed : IsClosed (Rd : Set X) :=
    isClosed_range_pow_of_rightBFredholm d T hd hclosed hcofg hcompl
  have hRd1_closed : IsClosed (Rd1 : Set X) := by
    have hd1 : d + 1 ∈ T.stableIterationSet := stableIterationSet_upward hd (Nat.le_succ d)
    have hsup1 : T.range ⊔ (T ^ (d + 1)).ker = T.range ⊔ (T ^ d).ker :=
      range_sup_ker_pow_eq_of_mem_stableIterationSet hd (Nat.le_succ d)
    have hinf1 : T.ker ⊓ (T ^ (d + 1)).range = T.ker ⊓ (T ^ d).range :=
      (hd (d + 1) (Nat.le_succ d)).symm
    exact isClosed_range_pow_of_rightBFredholm (d + 1) T hd1
      (hsup1 ▸ hclosed) (hsup1 ▸ hcofg) (hinf1 ▸ hcompl)
  have hRd_banach : CompleteSpace Rd := hRd_closed.completeSpace_coe
  have hRd1_banach : CompleteSpace Rd1 := hRd1_closed.completeSpace_coe
  obtain ⟨Z₁, hI₁Z₁⟩ := hcompl.exists_isTopCompl
  have hZ₁_closed : IsClosed (Z₁ : Set X) := hI₁Z₁.symm.closedComplemented.isClosed
  let W_R : Submodule 𝕜 X := Z₁ ⊓ Rd
  have hW_R_closed : IsClosed (W_R : Set X) := hZ₁_closed.inter hRd_closed
  have hW_R_banach : CompleteSpace W_R := hW_R_closed.completeSpace_coe
  have hI₁_le_Rd : I₁ ≤ Rd := inf_le_right
  have hRd_split : ∀ r ∈ Rd, ∃ i ∈ I₁, ∃ w ∈ W_R, i + w = r := by
    intro r hrRd
    have hr_top : r ∈ I₁ ⊔ Z₁ := by rw [hI₁Z₁.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hr_top with ⟨i, hi, z, hz, rfl⟩
    have hzRd : z ∈ Rd := by
      have : (i + z) - i ∈ Rd := Submodule.sub_mem Rd hrRd (hI₁_le_Rd hi)
      simpa using this
    exact ⟨i, hi, z, ⟨hz, hzRd⟩, rfl⟩
  have hφ_mem : ∀ w : W_R, T w.val ∈ Rd1 := by
    intro w
    rcases w.property.2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← hx]
    change (T ^ (d + 1)) x = T ((T ^ d) x)
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
  let φ : W_R →L[𝕜] Rd1 :=
    { toFun := fun w ↦ ⟨T w.val, hφ_mem w⟩
      map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.val)
      cont := (T.continuous.comp continuous_subtypeVal).subtype_mk hφ_mem }
  have hφ_ker : LinearMap.ker (φ : W_R →ₗ[𝕜] Rd1) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hTw0 : T w.val = 0 := congrArg Subtype.val hw
    have hw_inf : w.val ∈ I₁ ⊓ Z₁ := ⟨⟨hTw0, w.property.2⟩, w.property.1⟩
    rw [hI₁Z₁.isCompl.inf_eq_bot, Submodule.mem_bot] at hw_inf
    exact Subtype.ext hw_inf
  have hφ_range : LinearMap.range (φ : W_R →ₗ[𝕜] Rd1) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, ⟨x, rfl⟩⟩ _
    have hTdx : (T ^ d) x ∈ Rd := ⟨x, rfl⟩
    obtain ⟨i, hi, w, hw, hiw⟩ := hRd_split _ hTdx
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change T w = (T ^ (d + 1)) x
    have hTi : T i = 0 := hi.1
    have hTw : T w = T ((T ^ d) x) := by
      rw [← hiw, map_add, hTi, zero_add]
    rw [hTw, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
  let e : W_R ≃L[𝕜] Rd1 := ContinuousLinearEquiv.ofBijective φ hφ_ker hφ_range
  obtain ⟨Z₁', hI₁Z₁'⟩ := hcompl.exists_isTopCompl
  let P₁ : X →L[𝕜] I₁ := I₁.projectionOntoL Z₁' hI₁Z₁'
  intro j
  induction j with
  | zero =>
    have hker0 : (T ^ 0).ker = ⊥ := by ext x; simp [pow_zero]
    have hbot : ((T ^ 0).ker ⊓ (T ^ d).range : Submodule 𝕜 X) = ⊥ := by
      rw [hker0, bot_inf_eq]
    rw [hbot]
    exact Submodule.closedComplemented_bot
  | succ j ih =>
    let Ij : Submodule 𝕜 X := (T ^ j).ker ⊓ Rd
    have hIj_le_Rd1 : Ij ≤ Rd1 := by
      have heq := ker_pow_inf_range_pow_eq_of_mem_stableIterationSet hd j (d + 1) (Nat.le_succ d)
      intro y hy
      change y ∈ (T ^ j).ker ⊓ (T ^ d).range at hy
      rw [heq] at hy
      exact hy.2
    obtain ⟨Zj, hIjZj⟩ := ih.exists_isTopCompl
    let Pj : X →L[𝕜] Ij := Ij.projectionOntoL Zj hIjZj
    let incl : Ij →L[𝕜] Rd1 :=
      { toFun := fun y ↦ ⟨y.val, hIj_le_Rd1 y.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        cont := continuous_subtypeVal.subtype_mk _ }
    let sL : Ij →L[𝕜] X :=
      W_R.subtypeL.comp (e.symm.toContinuousLinearMap.comp incl)
    have hsL_T : ∀ y : Ij, T (sL y) = y.val := fun y ↦ by
      have he_eq := congrArg Subtype.val (e.apply_symm_apply ⟨y.val, hIj_le_Rd1 y.property⟩)
      exact he_eq
    have hsL_mem : ∀ y : Ij, sL y ∈ Rd := fun y ↦ (e.symm ⟨y.val, hIj_le_Rd1 y.property⟩).property.2
    let uL : X →L[𝕜] X := sL.comp (Pj.comp T)
    let proj : X →L[𝕜] X := uL + I₁.subtypeL.comp (P₁.comp (1 - uL))
    have hproj_apply : ∀ x : X, proj x = uL x + (P₁ (x - uL x) : X) := fun x ↦ rfl
    have hP₁_self : ∀ y ∈ I₁, (P₁ y : X) = y := fun y hy ↦
      Submodule.projectionL_eq_self_iff hI₁Z₁' y |>.mpr hy
    have hPj_self : ∀ y ∈ Ij, (Pj y : X) = y := fun y hy ↦
      Submodule.projectionL_eq_self_iff hIjZj y |>.mpr hy
    have hproj_mem : ∀ x : X, proj x ∈ (T ^ (j + 1)).ker ⊓ Rd := by
      intro x
      refine ⟨?_, ?_⟩
      · change (T ^ (j + 1)) (proj x) = 0
        have hTP₁ : T (P₁ (x - uL x) : X) = 0 := (P₁ (x - uL x)).property.1
        have hTproj : T (proj x) = (Pj (T x) : X) := by
          rw [hproj_apply, map_add, hTP₁, add_zero]
          exact hsL_T (Pj (T x))
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTproj]
        exact (Pj (T x)).property.1
      · rw [hproj_apply]
        exact Rd.add_mem (hsL_mem (Pj (T x))) (P₁ (x - uL x)).property.2
    have hproj_fix : ∀ y ∈ (T ^ (j + 1)).ker ⊓ Rd, proj y = y := by
      rintro y ⟨hy_ker, hy_Rd⟩
      have hTy_Ij : T y ∈ Ij := by
        refine ⟨?_, T.mapsTo_range_pow d hy_Rd⟩
        change (T ^ j) (T y) = 0
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
        exact hy_ker
      have huL_y : T (uL y) = T y := by
        calc T (uL y) = (Pj (T y) : X) := hsL_T (Pj (T y))
          _ = T y := hPj_self (T y) hTy_Ij
      have hdiff_I₁ : y - uL y ∈ I₁ := by
        refine ⟨?_, Rd.sub_mem hy_Rd (hsL_mem (Pj (T y)))⟩
        change T (y - uL y) = 0
        rw [map_sub, huL_y, sub_self]
      rw [hproj_apply, hP₁_self (y - uL y) hdiff_I₁, add_sub_cancel]
    have hproj_idem : ∀ x : X, proj (proj x) = proj x :=
      fun x ↦ hproj_fix (proj x) (hproj_mem x)
    have hrange_eq : ((T ^ (j + 1)).ker ⊓ Rd : Submodule 𝕜 X) = (1 - proj).ker := by
      ext x
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
      refine ⟨fun hx ↦ (hproj_fix x hx).symm, fun hx ↦ ?_⟩
      change x = proj x at hx
      rw [hx]
      exact hproj_mem x
    have hcompl_proj : IsCompl (1 - proj).ker proj.ker := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · ext x
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          sub_apply, one_apply_eq_self, sub_eq_zero, Submodule.mem_bot]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
        rw [h1, h2]
      · rw [eq_top_iff]
        intro x _
        have h1 : proj x ∈ (1 - proj).ker := by
          change proj x - proj (proj x) = 0
          rw [hproj_idem x, sub_self]
        have h2 : x - proj x ∈ proj.ker := by
          change proj (x - proj x) = 0
          rw [map_sub, hproj_idem x, sub_self]
        have hsplit : x = proj x + (x - proj x) := by abel
        rw [hsplit]
        exact Submodule.add_mem_sup h1 h2
    rw [hrange_eq]
    exact (hcompl_proj.isTopCompl_of_isClosed (ContinuousLinearMap.isClosed_ker _)
      (ContinuousLinearMap.isClosed_ker _)).closedComplemented

/-- For any right B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d)$ is
closed and topologically complemented in $X$. -/
lemma closedComplemented_range_pow_of_rightBFredholm [CompleteSpace 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {d : ℕ} (T : X →L[𝕜] X)
    (hd : d ∈ T.stableIterationSet)
    (hclosed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X))
    (hcofg : (T.range ⊔ (T ^ d).ker).CoFG)
    (hcompl : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented) :
    ((T ^ d).range).ClosedComplemented := by
  let Rd : Submodule 𝕜 X := (T ^ d).range
  let Kd : Submodule 𝕜 X := (T ^ d).ker
  have hRd_closed : IsClosed (Rd : Set X) :=
    isClosed_range_pow_of_rightBFredholm d T hd hclosed hcofg hcompl
  have hSup_compl : (Rd ⊔ Kd).ClosedComplemented :=
    closedComplemented_range_pow_sup_ker_pow_of_rightBFredholm T hd hclosed hcofg hcompl
  have hSup_coFG : (Rd ⊔ Kd).CoFG :=
    coFG_range_pow_sup_ker_pow_of_rightBFredholm T hd hclosed hcofg hcompl
  have hId_compl : (Kd ⊓ Rd : Submodule 𝕜 X).ClosedComplemented :=
    closedComplemented_ker_pow_inf_range_pow_of_rightBFredholm T hd hclosed hcofg hcompl d
  obtain ⟨Zd, hIdZd⟩ := hId_compl.exists_isTopCompl
  have hZd_closed : IsClosed (Zd : Set X) := hIdZd.symm.closedComplemented.isClosed
  let W_K : Submodule 𝕜 X := Zd ⊓ Kd
  have hW_K_closed : IsClosed (W_K : Set X) :=
    hZd_closed.inter (ContinuousLinearMap.isClosed_ker (T ^ d))
  obtain ⟨Z_M, hM_ZM⟩ := hSup_compl.exists_isTopCompl
  have : FiniteDimensional 𝕜 (X ⧸ (Rd ⊔ Kd)) := hSup_coFG
  have : FiniteDimensional 𝕜 Z_M :=
    (Submodule.quotientEquivOfIsCompl (Rd ⊔ Kd) Z_M hM_ZM.isCompl).finiteDimensional
  let W : Submodule 𝕜 X := W_K ⊔ Z_M
  have hW_closed : IsClosed (W : Set X) :=
    Submodule.isClosed_sup_finiteDimensional W_K Z_M hW_K_closed
  have hcompl_Rd : IsCompl Rd W := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, W, Submodule.mem_sup]
      refine ⟨fun ⟨hxRd, wk, hwk, zm, hzm, hsum⟩ ↦ ?_,
        fun h ↦ ⟨h ▸ Rd.zero_mem, 0, W_K.zero_mem, 0, Z_M.zero_mem,
          (add_zero (0 : X)).trans h.symm⟩⟩
      have hzm_in : zm ∈ (Rd ⊔ Kd) ⊓ Z_M := by
        refine ⟨?_, hzm⟩
        have heq : zm = x - wk := by rw [← hsum]; abel
        rw [heq]
        exact Submodule.sub_mem (Rd ⊔ Kd) (Submodule.mem_sup_left hxRd)
          (Submodule.mem_sup_right hwk.2)
      rw [hM_ZM.isCompl.inf_eq_bot, Submodule.mem_bot] at hzm_in
      subst hzm_in
      rw [add_zero] at hsum
      subst hsum
      have hwk_in : wk ∈ (Kd ⊓ Rd) ⊓ Zd := ⟨⟨hwk.2, hxRd⟩, hwk.1⟩
      rw [hIdZd.isCompl.inf_eq_bot, Submodule.mem_bot] at hwk_in
      exact hwk_in
    · rw [eq_top_iff]
      intro x _
      have hx_top : x ∈ (Rd ⊔ Kd) ⊔ Z_M := by rw [hM_ZM.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx_top with ⟨m, hm, zm, hzm, rfl⟩
      rcases Submodule.mem_sup.mp hm with ⟨r, hrRd, k, hkKd, rfl⟩
      have hk_split : k ∈ (Kd ⊓ Rd) ⊔ Zd := by rw [hIdZd.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hk_split with ⟨i, hi, zd, hzd, rfl⟩
      have hzd_Kd : zd ∈ Kd := by
        have : (i + zd) - i ∈ Kd := Submodule.sub_mem Kd hkKd hi.1
        simpa using this
      have hsplit : (r + (i + zd)) + zm = (r + i) + (zd + zm) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup (Rd.add_mem hrRd hi.2)
        (Submodule.add_mem_sup ⟨hzd, hzd_Kd⟩ hzm)
  exact (hcompl_Rd.isTopCompl_of_isClosed hRd_closed hW_closed).closedComplemented

end RightPowerDecomposition

end ContinuousLinearMap

end
