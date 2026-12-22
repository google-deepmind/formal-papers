/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.BFredholm

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quotient Induction and Complemented Power Decompositions for Left B-Fredholm Operators

Structural Banach-space decompositions for left B-Fredholm operators of finite stable iteration
degree $d$ (Berkani 1999; Hamdan--Berkani 2024):

* `ContinuousLinearMap.kerQuotientOp_isLeftBFredholm_step`: descent of the left B-Fredholm
  hypotheses from $T \in \mathcal{B}(X)$ of degree $k+1$ to the induced operator
  $\overline{T} \in \mathcal{B}(X/\ker(T))$ of degree $k$.
* `ContinuousLinearMap.isClosed_range_pow_of_leftBFredholm`: closedness of $\mathrm{ran}(T^d)$.
* `ContinuousLinearMap.finiteDimensional_ker_pow_inf_range_pow_of_leftBFredholm`: finite
  dimensionality of $\ker(T^d) \cap \mathrm{ran}(T^d)$.
* `ContinuousLinearMap.closedComplemented_range_pow_sup_ker_pow_of_leftBFredholm`: closedness and
  topological complementability of $\mathrm{ran}(T^d) + \ker(T^d)$.
* `ContinuousLinearMap.closedComplemented_ker_pow_of_leftBFredholm`: closedness and topological
  complementability of $\ker(T^d)$.

## Main declarations

* `ContinuousLinearMap.kerQuotientLift`, `ContinuousLinearMap.kerQuotientOp`,
  `ContinuousLinearMap.kerQuotientOp_isLeftBFredholm_step`,
  `ContinuousLinearMap.isClosed_range_pow_of_leftBFredholm`,
  `ContinuousLinearMap.finiteDimensional_ker_pow_inf_range_pow_of_leftBFredholm`,
  `ContinuousLinearMap.closedComplemented_range_pow_sup_ker_pow_of_leftBFredholm`,
  `ContinuousLinearMap.closedComplemented_ker_pow_of_leftBFredholm`,
  `ContinuousLinearMap.coFG_of_sup_finiteDimensional`,
  `ContinuousLinearMap.closedComplemented_of_range_coFG`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Module Submodule Topology

namespace ContinuousLinearMap

section QuotientInductionHelpers

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Continuous linear map induced on $X / \ker(T)$ lifting $T : X \to X$. -/
@[expose] noncomputable def kerQuotientLift (T : X →L[𝕜] X) : (X ⧸ T.ker) →L[𝕜] X :=
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  T.ker.liftQL T (le_refl _)

/-- Evaluation of `ContinuousLinearMap.kerQuotientLift` on cosets. -/
@[simp] lemma kerQuotientLift_mk (T : X →L[𝕜] X) (x : X) :
    kerQuotientLift T (Submodule.Quotient.mk x) = T x := rfl

/-- Bounded linear operator induced by $T$ on the quotient Banach space $X / \ker(T)$. -/
@[expose] noncomputable def kerQuotientOp (T : X →L[𝕜] X) : (X ⧸ T.ker) →L[𝕜] (X ⧸ T.ker) :=
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  T.ker.mkQL.comp (kerQuotientLift T)

/-- Evaluation of `ContinuousLinearMap.kerQuotientOp` on cosets. -/
@[simp] lemma kerQuotientOp_mk (T : X →L[𝕜] X) (x : X) :
    kerQuotientOp T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := rfl

/-- Powers of `kerQuotientOp T` act on cosets via powers of `T`. -/
lemma kerQuotientOp_pow_mk (T : X →L[𝕜] X) (k : ℕ) (x : X) :
    (kerQuotientOp T ^ k) (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((T ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      kerQuotientOp_mk, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Image of a closed complemented submodule containing $K$ is closed complemented in $X / K$. -/
lemma closedComplemented_map_mkQ_of_le
    [CompleteSpace X] {K M : Submodule 𝕜 X}
    (hK_closed : IsClosed (K : Set X)) (hKM : K ≤ M) (hM : M.ClosedComplemented) :
    have : IsClosed (K : Set X) := hK_closed
    (Submodule.map K.mkQ M).ClosedComplemented := by
  have : IsClosed (K : Set X) := hK_closed
  obtain ⟨Z, hMZ⟩ := hM.exists_isTopCompl
  let M' : Submodule 𝕜 (X ⧸ K) := Submodule.map K.mkQ M
  let Z' : Submodule 𝕜 (X ⧸ K) := Submodule.map K.mkQ Z
  have hcompl : IsCompl M' Z' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext q
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hqM, hqZ⟩ ↦ ?_, fun h ↦ by simp [h]⟩
      rcases Submodule.mem_map.mp hqM with ⟨m, hmM, rfl⟩
      rcases Submodule.mem_map.mp hqZ with ⟨z, hzZ, hzm⟩
      have hsub_K : m - z ∈ K := (Submodule.Quotient.eq K).mp hzm.symm
      have hzM : z ∈ M := by
        have : m - (m - z) ∈ M := Submodule.sub_mem M hmM (hKM hsub_K)
        simpa using this
      have hz_inf : z ∈ M ⊓ Z := ⟨hzM, hzZ⟩
      rw [hMZ.isCompl.inf_eq_bot, Submodule.mem_bot] at hz_inf
      subst hz_inf
      exact (Submodule.Quotient.mk_eq_zero K).mpr (by simpa using hsub_K)
    · rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have hxMZ : x ∈ M ⊔ Z := by rw [hMZ.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hxMZ with ⟨m, hmM, z, hzZ, rfl⟩
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hmM) (Submodule.mem_map_of_mem hzZ)
  have hqmap : IsQuotientMap (K.mkQ : X → X ⧸ K) := Submodule.isQuotientMap_mkQ K
  have hM'_closed : IsClosed (M' : Set (X ⧸ K)) := by
    rw [← hqmap.isClosed_preimage]
    have hpre : (K.mkQ ⁻¹' (M' : Set (X ⧸ K))) = (M : Set X) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, M', Submodule.mem_map, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      refine ⟨fun ⟨m, hmM, hmx⟩ ↦ ?_, fun hxM ↦ ⟨x, hxM, ?_⟩⟩
      · have : m - (m - x) ∈ M := Submodule.sub_mem M hmM (hKM hmx)
        simpa using this
      · rw [sub_self]; exact Submodule.zero_mem K
    rw [hpre]
    exact hM.isClosed
  have hZ'_closed : IsClosed (Z' : Set (X ⧸ K)) := by
    rw [← hqmap.isClosed_preimage]
    let PZ : X →L[𝕜] X := Z.projectionL M hMZ.symm
    have hpre : (K.mkQ ⁻¹' (Z' : Set (X ⧸ K))) =
        ((1 - PZ : X →L[𝕜] X) ⁻¹' (K : Set X)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Z', Submodule.mem_map, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      refine ⟨fun ⟨z, hzZ, hzx⟩ ↦ ?_, fun hxK ↦ ?_⟩
      · have hPZ_z : PZ z = z := (Submodule.projectionL_eq_self_iff hMZ.symm z).mpr hzZ
        have hsubM : z - x ∈ M := hKM hzx
        have hPZ_sub : PZ (z - x) = 0 :=
          (Submodule.projectionL_apply_eq_zero_iff hMZ.symm).mpr hsubM
        rw [map_sub, hPZ_z, sub_eq_zero] at hPZ_sub
        have h1PZ_x : (1 - PZ) x = x - z := by
          change x - PZ x = x - z; rw [← hPZ_sub]
        rw [h1PZ_x]
        exact neg_mem_iff.mp (by simpa using hzx)
      · refine ⟨PZ x, (Z.projectionOntoL M hMZ.symm x).property, ?_⟩
        have h1PZ_x : (1 - PZ) x = x - PZ x := rfl
        rw [h1PZ_x] at hxK
        exact neg_mem_iff.mp (by simpa using hxK)
    rw [hpre]
    exact hK_closed.preimage (1 - PZ).continuous
  exact (hcompl.isTopCompl_of_isClosed hM'_closed hZ'_closed).closedComplemented

/-- Characterization of $\ker(\overline{T}) \cap \mathrm{ran}(\overline{T}^m)$ on $X / \ker(T)$. -/
lemma kerQuotientOp_ker_inf_range_pow_iff (T : X →L[𝕜] X) (m : ℕ) (x : X) :
    (Submodule.Quotient.mk x : X ⧸ T.ker) ∈
        (kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ m).range ↔
      (T ^ 2) x = 0 ∧ ∃ u : X, x - (T ^ m) u ∈ T.ker := by
  refine ⟨fun ⟨hTx, q, hq⟩ ↦ ⟨?_, ?_⟩, fun ⟨hT2x, u, hu⟩ ↦ ⟨?_, Submodule.Quotient.mk u, ?_⟩⟩
  · rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hTx' : Submodule.Quotient.mk (T x) = (0 : X ⧸ T.ker) := hTx
    exact (Submodule.Quotient.mk_eq_zero T.ker).mp hTx'
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
    change (kerQuotientOp T ^ m) (Submodule.Quotient.mk u) = Submodule.Quotient.mk x at hq
    have hq' :
        Submodule.Quotient.mk (R := 𝕜) (p := T.ker) ((T ^ m) u) = Submodule.Quotient.mk x := by
      rw [← kerQuotientOp_pow_mk T m u]; exact hq
    exact ⟨u, (Submodule.Quotient.eq T.ker).mp hq'.symm⟩
  · change Submodule.Quotient.mk (T x) = (0 : X ⧸ T.ker)
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change (T ^ 2) x = 0 at hT2x
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hT2x
    exact hT2x
  · change (kerQuotientOp T ^ m) (Submodule.Quotient.mk u) = Submodule.Quotient.mk x
    rw [kerQuotientOp_pow_mk, Submodule.Quotient.eq]
    exact neg_mem_iff.mp (by simpa using hu)

/-- Characterization of $\mathrm{ran}(\overline{T}) + \ker(\overline{T}^k)$ on $X / \ker(T)$. -/
lemma kerQuotientOp_range_sup_ker_pow_iff (T : X →L[𝕜] X) (k : ℕ) (x : X) :
    (Submodule.Quotient.mk x : X ⧸ T.ker) ∈
        (kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker ↔
      x ∈ T.range ⊔ (T ^ (k + 1)).ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Submodule.mem_sup.mp h with ⟨_, ⟨q, hq⟩, v, hv, hv_eq⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
    change kerQuotientOp T (Submodule.Quotient.mk u) = _ at hq
    rw [kerQuotientOp_mk] at hq
    have hv_sub : (Submodule.Quotient.mk (x - T u) : X ⧸ T.ker) ∈ (kerQuotientOp T ^ k).ker := by
      have hmk : (Submodule.Quotient.mk (x - T u) : X ⧸ T.ker) = v := by
        rw [Submodule.Quotient.mk_sub, hq, ← hv_eq, add_sub_cancel_left]
      rw [hmk]
      exact hv
    have hv_ker : Submodule.Quotient.mk ((T ^ k) (x - T u)) = (0 : X ⧸ T.ker) := by
      rw [← kerQuotientOp_pow_mk]; exact hv_sub
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hv_ker
    have hker_succ : x - T u ∈ (T ^ (k + 1)).ker := by
      change (T ^ (k + 1)) (x - T u) = 0
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hv_ker
    have hxeq : x = T u + (x - T u) := by abel
    rw [hxeq]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ hker_succ
  · rcases Submodule.mem_sup.mp h with ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩
    rw [Submodule.Quotient.mk_add]
    refine Submodule.add_mem_sup ⟨Submodule.Quotient.mk u, rfl⟩ ?_
    change (kerQuotientOp T ^ k) (Submodule.Quotient.mk w) = 0
    rw [kerQuotientOp_pow_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change T ((T ^ k) w) = 0
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
    exact hw

/-- A submodule $M$ whose supremum with a finite-dimensional submodule $W$ is $\top$ has finite
codimension (`CoFG`). -/
lemma coFG_of_sup_finiteDimensional {M W : Submodule 𝕜 X}
    [FiniteDimensional 𝕜 W] (hMW : M ⊔ W = ⊤) : M.CoFG := by
  change Module.Finite 𝕜 (X ⧸ M)
  have hsurj : Function.Surjective (M.mkQ.domRestrict W) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) M q
    have hx : x ∈ M ⊔ W := by rw [hMW]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨m, hm, w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    change M.mkQ w = M.mkQ (m + w)
    rw [map_add, Submodule.mkQ_apply M m, (Submodule.Quotient.mk_eq_zero M).mpr hm, zero_add]
  exact Module.Finite.of_surjective (M.mkQ.domRestrict W) hsurj

/-- The range of a bounded linear operator between Banach spaces that has finite codimension is
automatically closed and topologically complemented. -/
lemma closedComplemented_of_range_coFG [CompleteSpace 𝕜] [CompleteSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (Ψ : Y →L[𝕜] X) (hcofg : Ψ.range.CoFG) :
    IsClosed (Ψ.range : Set X) ∧ Ψ.range.ClosedComplemented := by
  have : IsClosed (Ψ.ker : Set Y) := ContinuousLinearMap.isClosed_ker Ψ
  let Ψbar : (Y ⧸ Ψ.ker) →L[𝕜] X := Ψ.ker.liftQL Ψ (le_refl _)
  have hΨbar_inj : Function.Injective Ψbar :=
    LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot Ψ.ker (Ψ : Y →ₗ[𝕜] X) (le_refl _) (le_refl _))
  have hΨbar_range : Ψbar.range = Ψ.range := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Ψbar]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) Ψ.ker q
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl Ψ.range
  have : FiniteDimensional 𝕜 (X ⧸ Ψ.range) := hcofg
  have hW_inj : Function.Injective (Ψ.range.mkQ.domRestrict W) := by
    intro w₁ w₂ hw
    have hsub : (w₁ : X) - (w₂ : X) ∈ Ψ.range ⊓ W := by
      refine ⟨(Submodule.Quotient.eq Ψ.range).mp ?_, Submodule.sub_mem W w₁.property w₂.property⟩
      exact hw
    rw [hW_compl.inf_eq_bot, Submodule.mem_bot] at hsub
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have : FiniteDimensional 𝕜 W :=
    FiniteDimensional.of_injective (Ψ.range.mkQ.domRestrict W) hW_inj
  have hW_closed : IsClosed (W : Set X) := W.isClosed_of_finiteDimensional
  have hW_banach : CompleteSpace W := hW_closed.completeSpace_coe
  let Φ : (Y ⧸ Ψ.ker) × W →L[𝕜] X :=
    Ψbar.coprod W.subtypeL
  have hΦ_ker : LinearMap.ker (Φ : (Y ⧸ Ψ.ker) × W →ₗ[𝕜] X) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨q, w⟩ hqw
    have heq0 : Ψbar q + (w : X) = 0 := hqw
    have hmem_inf : (w : X) ∈ Ψ.range ⊓ W := by
      refine ⟨?_, w.property⟩
      rw [← hΨbar_range]
      refine ⟨-q, ?_⟩
      change Ψbar (-q) = (w : X)
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact heq0
    rw [hW_compl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hw0 : w = 0 := Subtype.ext hmem_inf
    subst hw0
    simp only [Submodule.coe_zero, add_zero] at heq0
    have hq0 : q = 0 := hΨbar_inj (heq0.trans (map_zero Ψbar).symm)
    subst hq0
    rfl
  have hΦ_range : LinearMap.range (Φ : (Y ⧸ Ψ.ker) × W →ₗ[𝕜] X) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sup : x ∈ Ψ.range ⊔ W := by rw [hW_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_sup with ⟨r, hr, w, hw, rfl⟩
    rw [← hΨbar_range] at hr
    rcases hr with ⟨q, rfl⟩
    exact ⟨⟨q, ⟨w, hw⟩⟩, rfl⟩
  let eΦ : ((Y ⧸ Ψ.ker) × W) ≃L[𝕜] X :=
    ContinuousLinearEquiv.ofBijective Φ hΦ_ker hΦ_range
  let L : Submodule 𝕜 ((Y ⧸ Ψ.ker) × W) :=
    LinearMap.ker (ContinuousLinearMap.snd 𝕜 (Y ⧸ Ψ.ker) W : (Y ⧸ Ψ.ker) × W →ₗ[𝕜] W)
  have hL_closed : IsClosed (L : Set ((Y ⧸ Ψ.ker) × W)) :=
    ContinuousLinearMap.isClosed_ker _
  have hL_compl : L.ClosedComplemented := by
    let R : Submodule 𝕜 ((Y ⧸ Ψ.ker) × W) :=
      LinearMap.ker (ContinuousLinearMap.fst 𝕜 (Y ⧸ Ψ.ker) W : (Y ⧸ Ψ.ker) × W →ₗ[𝕜] (Y ⧸ Ψ.ker))
    have hR_closed : IsClosed (R : Set ((Y ⧸ Ψ.ker) × W)) :=
      ContinuousLinearMap.isClosed_ker _
    have hLR : IsCompl L R := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨?_, ?_⟩
      · ext ⟨q, w⟩
        simp only [L, R, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          Submodule.mem_inf, Submodule.mem_bot, Prod.mk_eq_zero]
        exact ⟨fun ⟨hw, hq⟩ ↦ ⟨hq, hw⟩, fun ⟨hq, hw⟩ ↦ ⟨hw, hq⟩⟩
      · rw [eq_top_iff]
        rintro ⟨q, w⟩ _
        have hsplit : (q, w) = (q, 0) + (0, w) := by ext <;> simp
        rw [hsplit]
        exact Submodule.add_mem_sup (by simp [L]) (by simp [R])
    exact (hLR.isTopCompl_of_isClosed hL_closed hR_closed).closedComplemented
  have himg_eq : (Ψ.range : Set X) = eΦ '' (L : Set ((Y ⧸ Ψ.ker) × W)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_image, L, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Prod.exists]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [← hΨbar_range] at hx
      rcases hx with ⟨q, rfl⟩
      exact ⟨q, 0, rfl, by simp [eΦ, Φ]⟩
    · rintro ⟨q, w, rfl, rfl⟩
      rw [← hΨbar_range]
      exact ⟨q, by simp [eΦ, Φ]⟩
  have hclosed : IsClosed (Ψ.range : Set X) := by
    rw [himg_eq]
    exact eΦ.toHomeomorph.isClosed_image.mpr hL_closed
  obtain ⟨Z_L, hLZ⟩ := hL_compl.exists_isTopCompl
  have hZL_closed : IsClosed (Z_L : Set ((Y ⧸ Ψ.ker) × W)) :=
    hLZ.symm.closedComplemented.isClosed
  let Z_X : Submodule 𝕜 X := Submodule.map (eΦ : ((Y ⧸ Ψ.ker) × W) →ₗ[𝕜] X) Z_L
  have hZX_closed : IsClosed (Z_X : Set X) := by
    have heq_set : (Z_X : Set X) = eΦ '' (Z_L : Set ((Y ⧸ Ψ.ker) × W)) := rfl
    rw [heq_set]
    exact eΦ.toHomeomorph.isClosed_image.mpr hZL_closed
  have hmapL : Submodule.map (eΦ : ((Y ⧸ Ψ.ker) × W) →ₗ[𝕜] X) L = Ψ.range := by
    ext x
    rw [Submodule.mem_map]
    have := Set.ext_iff.mp himg_eq x
    simpa [SetLike.mem_coe] using this.symm
  have hcompl_X : IsCompl Ψ.range Z_X := by
    rw [← hmapL, isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_bot]
      refine ⟨?_, fun h ↦ ⟨⟨0, Submodule.zero_mem _, by rw [map_zero]; exact h.symm⟩,
        ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact h.symm⟩⟩⟩
      rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
      have huv_eq : u = v := eΦ.injective huv.symm
      subst huv_eq
      have hu_bot : u ∈ L ⊓ Z_L := ⟨hu, hv⟩
      rw [hLZ.isCompl.inf_eq_bot, Submodule.mem_bot] at hu_bot
      subst hu_bot
      exact map_zero _
    · rw [eq_top_iff]
      intro x _
      have hy : eΦ.symm x ∈ L ⊔ Z_L := by rw [hLZ.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, huv⟩
      have hx_eq : x = eΦ u + eΦ v := by
        have := congrArg eΦ huv
        simpa [map_add] using this.symm
      rw [hx_eq]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  exact ⟨hclosed, (hcompl_X.isTopCompl_of_isClosed hclosed hZX_closed).closedComplemented⟩

end QuotientInductionHelpers

section PowerDecomposition

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] in
/-- Inductive step descending left B-Fredholm hypotheses from $T$ to `kerQuotientOp T`. -/
lemma kerQuotientOp_isLeftBFredholm_step {T : X →L[𝕜] X} {k : ℕ}
    (hk1 : k + 1 ∈ T.stableIterationSet)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X))
    (hcompl : (T.range ⊔ (T ^ (k + 1)).ker).ClosedComplemented) :
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    k ∈ (kerQuotientOp T).stableIterationSet ∧
      FiniteDimensional 𝕜 ((kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range :
        Submodule 𝕜 (X ⧸ T.ker)) ∧
      ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker).ClosedComplemented := by
  have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
  have hk_set : k ∈ (kerQuotientOp T).stableIterationSet := by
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
  have hfin_q : FiniteDimensional 𝕜
      ((kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range : Submodule 𝕜 (X ⧸ T.ker)) := by
    let U := ((kerQuotientOp T).ker ⊓ ((kerQuotientOp T) ^ k).range : Submodule 𝕜 (X ⧸ T.ker))
    let K := (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X)
    let ψ : U →ₗ[𝕜] K :=
      { toFun := fun u ↦ ⟨kerQuotientLift T u.val, by
          rcases u with ⟨q, hxu⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q
          rw [kerQuotientOp_ker_inf_range_pow_iff] at hxu
          rcases hxu with ⟨hT2x, w, hw⟩
          refine ⟨?_, ⟨w, ?_⟩⟩
          · change (T ^ 2) x = 0 at hT2x
            rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hT2x
            exact hT2x
          · change (T ^ (k + 1)) w = T x
            have hTw : T (x - (T ^ k) w) = 0 := hw
            rw [map_sub, sub_eq_zero] at hTw
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            exact hTw.symm⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (kerQuotientLift T) a.val b.val)
        map_smul' := fun c a ↦ Subtype.ext (map_smul (kerQuotientLift T) c a.val) }
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨q₁, _⟩ ⟨q₂, _⟩ hxy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q₁
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker q₂
      have hTxy : T x = T y := congrArg Subtype.val hxy
      apply Subtype.ext
      rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub]
      change T x - T y = 0
      rw [hTxy, sub_self]
    have : FiniteDimensional 𝕜 K := hfin
    exact FiniteDimensional.of_injective ψ hψ_inj
  have hcompl_q : ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker).ClosedComplemented := by
    have heq_map : ((kerQuotientOp T).range ⊔ ((kerQuotientOp T) ^ k).ker) =
        Submodule.map T.ker.mkQ (T.range ⊔ (T ^ (k + 1)).ker) := by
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
    rw [heq_map]
    have hker_le : T.ker ≤ T.range ⊔ (T ^ (k + 1)).ker :=
      le_sup_of_le_right (ker_pow_monotone T (Nat.le_add_left 1 k))
    exact closedComplemented_map_mkQ_of_le (ContinuousLinearMap.isClosed_ker T) hker_le hcompl
  exact ⟨hk_set, hfin_q, hcompl_q⟩

omit [IsRCLikeNormedField 𝕜] in
/-- For any left B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d)$ is
closed in $X$. -/
lemma isClosed_range_pow_of_leftBFredholm :
    ∀ (d : ℕ) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (T : X →L[𝕜] X),
      d ∈ T.stableIterationSet →
      FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) →
      (T.range ⊔ (T ^ d).ker).ClosedComplemented →
      IsClosed ((T ^ d).range : Set X)
  | 0, X, _, _, _, T, _, _, _ => by
    have : ((T ^ 0).range : Set X) = Set.univ := by ext x; simp [pow_zero]
    rw [this]; exact isClosed_univ
  | k + 1, X, _, _, _, T, hk1, hfin, hcompl => by
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    obtain ⟨hk_set, hfin_q, hcompl_q⟩ := kerQuotientOp_isLeftBFredholm_step hk1 hfin hcompl
    let S : (X ⧸ T.ker) →L[𝕜] (X ⧸ T.ker) := kerQuotientOp T
    have hclosed_qk : IsClosed ((S ^ k).range : Set (X ⧸ T.ker)) :=
      isClosed_range_pow_of_leftBFredholm k S hk_set hfin_q hcompl_q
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
      simp only [Set.mem_preimage, Wk1, Set.mem_ofPred_eq,
        SetLike.mem_coe, LinearMap.mem_range,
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
      exact hcompl_q.isClosed
    have hclosed_q : IsClosed ((S ^ (k + 1)).range : Set (X ⧸ T.ker)) := by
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
      rw [hN₁_pre]; exact hclosed_q.preimage (Submodule.continuous_mkQ T.ker)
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
    let K_fin : Submodule 𝕜 T.ker :=
      Submodule.comap T.ker.subtype (T.ker ⊓ (T ^ (k + 1)).range)
    have hK_fin_fd : FiniteDimensional 𝕜 K_fin := by
      let ι : K_fin →ₗ[𝕜] (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X) :=
        { toFun := fun z ↦ ⟨z.val.val, z.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hι_inj : Function.Injective ι := fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h))
      exact FiniteDimensional.of_injective ι hι_inj
    let S_sub : Set N₁ := {y : N₁ | y.val ∈ (T ^ (k + 1)).range}
    have hpre_S : Φ₁ ⁻¹' S_sub = Set.univ ×ˢ (K_fin : Set T.ker) := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, S_sub, Set.mem_ofPred_eq, Φ₁, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, Set.mem_prod, Set.mem_univ, true_and,
        SetLike.mem_coe, K_fin, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      refine ⟨fun h ↦ ⟨z.property, ?_⟩, fun ⟨_, hzR⟩ ↦ Submodule.add_mem _ ⟨x, rfl⟩ hzR⟩
      have : ((T ^ (k + 1)) x + z.val) - (T ^ (k + 1)) x ∈ (T ^ (k + 1)).range :=
        Submodule.sub_mem _ h ⟨x, rfl⟩
      simpa using this
    have hS_closed : IsClosed S_sub := by
      rw [← hq₁.isClosed_preimage, hpre_S]
      exact isClosed_univ.prod K_fin.isClosed_of_finiteDimensional
    have himg : ((T ^ (k + 1)).range : Set X) = Subtype.val '' S_sub := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_image, S_sub, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun hx ↦ ⟨x, Submodule.mem_sup_left hx, hx, rfl⟩,
        fun ⟨y, _, hyR, hyx⟩ ↦ hyx ▸ hyR⟩
    rw [himg]
    exact hN₁_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] in
/-- For any left B-Fredholm operator $T$ of stable iteration degree $d$, $\ker(T^d) \cap
\mathrm{ran}(T^d)$ is finite-dimensional. -/
lemma finiteDimensional_ker_pow_inf_range_pow_of_leftBFredholm :
    ∀ (d : ℕ) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (T : X →L[𝕜] X),
      d ∈ T.stableIterationSet →
      FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) →
      (T.range ⊔ (T ^ d).ker).ClosedComplemented →
      FiniteDimensional 𝕜 ((T ^ d).ker ⊓ (T ^ d).range : Submodule 𝕜 X)
  | 0, X, _, _, _, T, _, _, _ => by
    have heq : (T ^ 0).ker ⊓ (T ^ 0).range = ⊥ := by ext x; simp [pow_zero]
    rw [heq]; exact inferInstance
  | k + 1, X, _, _, _, T, hk1, hfin, hcompl => by
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    obtain ⟨hk_set, hfin_q, hcompl_q⟩ := kerQuotientOp_isLeftBFredholm_step hk1 hfin hcompl
    have ih := finiteDimensional_ker_pow_inf_range_pow_of_leftBFredholm k
      (kerQuotientOp T) hk_set hfin_q hcompl_q
    let A : Submodule 𝕜 X := (T ^ (k + 1)).ker ⊓ (T ^ (k + 1)).range
    let B : Submodule 𝕜 (X ⧸ T.ker) :=
      (kerQuotientOp T ^ k).ker ⊓ ((kerQuotientOp T) ^ k).range
    let f : A →ₗ[𝕜] B :=
      { toFun := fun a ↦ ⟨Submodule.Quotient.mk a.val, by
          refine ⟨?_, ?_⟩
          · change (kerQuotientOp T ^ k) (Submodule.Quotient.mk a.val) = 0
            rw [kerQuotientOp_pow_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
            change T ((T ^ k) a.val) = 0
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
            exact a.property.1
          · rcases a.property.2 with ⟨u, hu⟩
            refine ⟨(kerQuotientOp T) (Submodule.Quotient.mk u), ?_⟩
            change (kerQuotientOp T ^ k) (kerQuotientOp T (Submodule.Quotient.mk u)) =
              Submodule.Quotient.mk a.val
            rw [kerQuotientOp_mk, kerQuotientOp_pow_mk]
            have hpow_u : (T ^ k) (T u) = a.val := by
              rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
              exact hu
            rw [hpow_u]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_f : LinearMap.ker f ≤
        Submodule.map
          (Submodule.inclusion (inf_le_inf_right _ (ker_pow_monotone T (Nat.le_add_left 1 k))) :
            ((T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X)) →ₗ[𝕜] A) ⊤ := by
      intro a ha
      have ha_ker : a.val ∈ T.ker :=
        (Submodule.Quotient.mk_eq_zero T.ker).mp (congrArg Subtype.val ha)
      exact ⟨⟨a.val, ha_ker, a.property.2⟩, trivial, rfl⟩
    have : FiniteDimensional 𝕜 (LinearMap.ker f) := by
      have : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (k + 1)).range : Submodule 𝕜 X) := hfin
      exact Submodule.finiteDimensional_of_le hker_f
    have : FiniteDimensional 𝕜 (LinearMap.range f) := Submodule.finiteDimensional_of_le le_top
    have : FiniteDimensional 𝕜 (A ⧸ LinearMap.ker f) :=
      LinearEquiv.finiteDimensional f.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

end PowerDecomposition

section ComplementedDecomposition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- For any left B-Fredholm operator $T$ of stable iteration degree $d$, $\mathrm{ran}(T^d) +
\ker(T^d)$ is closed and topologically complemented in $X$. -/
lemma closedComplemented_range_pow_sup_ker_pow_of_leftBFredholm
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] :
    ∀ (d : ℕ) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (T : X →L[𝕜] X),
      d ∈ T.stableIterationSet →
      FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) →
      (T.range ⊔ (T ^ d).ker).ClosedComplemented →
      ((T ^ d).range ⊔ (T ^ d).ker).ClosedComplemented
  | 0, X, _, _, _, T, _, _, _ => by
    have heq : (T ^ 0).range ⊔ (T ^ 0).ker = ⊤ := by
      ext x
      simp only [pow_zero, Submodule.mem_sup, LinearMap.mem_ker, Submodule.mem_top, iff_true]
      exact ⟨x, ⟨x, rfl⟩, 0, rfl, add_zero x⟩
    rw [heq]; exact isTopCompl_top_bot.closedComplemented
  | k + 1, X, _, _, _, T, hk1, hfin, hcompl => by
    have : IsClosed (T.ker : Set X) := ContinuousLinearMap.isClosed_ker T
    obtain ⟨hk_set, hfin_q, hcompl_q⟩ := kerQuotientOp_isLeftBFredholm_step hk1 hfin hcompl
    have ih := closedComplemented_range_pow_sup_ker_pow_of_leftBFredholm k
      (kerQuotientOp T) hk_set hfin_q hcompl_q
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
        · rw [map_add, ← hqv]
          abel
      · rintro ⟨_, ⟨q', rfl⟩, v, hv, hqv⟩
        refine ⟨_, ⟨q', rfl⟩, v, ?_, hqv⟩
        change (kerQuotientOp T ^ (k + 1)) v = 0
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hMq_compl : Mq.ClosedComplemented := hMq_eq ▸ ih
    obtain ⟨Vq, hVq⟩ := hMq_compl.exists_isTopCompl
    have hVq_closed : IsClosed (Vq : Set (X ⧸ T.ker)) := hVq.symm.closedComplemented.isClosed
    have hVq_banach : CompleteSpace Vq := hVq_closed.completeSpace_coe
    let Md : Submodule 𝕜 X := (T ^ (k + 1)).range ⊔ (T ^ (k + 1)).ker
    have hMd_closed : IsClosed (Md : Set X) := by
      have hle_2 : k + 1 ≤ 2 * (k + 1) := by omega
      have hR2_closed : IsClosed ((T ^ (2 * (k + 1))).range : Set X) := by
        have hk2 : 2 * (k + 1) ∈ T.stableIterationSet :=
          stableIterationSet_upward hk1 hle_2
        have hfin2 : FiniteDimensional 𝕜
            (T.ker ⊓ (T ^ (2 * (k + 1))).range : Submodule 𝕜 X) :=
          Submodule.finiteDimensional_of_le
            (inf_le_inf_left _ (range_pow_antitone T hle_2))
        have hcompl2 : (T.range ⊔ (T ^ (2 * (k + 1))).ker).ClosedComplemented := by
          rw [range_sup_ker_pow_eq_of_mem_stableIterationSet hk1 hle_2]
          exact hcompl
        exact isClosed_range_pow_of_leftBFredholm (2 * (k + 1)) T hk2 hfin2 hcompl2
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
    have hMd_banach : CompleteSpace Md := hMd_closed.completeSpace_coe
    let Mtop : Submodule 𝕜 X := T.range ⊔ (T ^ (k + 1)).ker
    have hMtop_banach : CompleteSpace Mtop := hcompl.isClosed.completeSpace_coe
    let Wv : Submodule 𝕜 X := Submodule.map (kerQuotientLift T : (X ⧸ T.ker) →ₗ[𝕜] X) Vq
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
            congr 2
            omega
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
          (Submodule.add_mem_sup ⟨u, rfl⟩ (Submodule.add_mem _ hTw_ker hz))
          ⟨v, hv, rfl⟩
    let Φ_top : Md × Vq →L[𝕜] Mtop :=
      { toFun := fun p ↦ ⟨p.1.val + kerQuotientLift T p.2.val, by
          rw [← hsup_Md_Wv]
          exact Submodule.add_mem_sup p.1.property ⟨p.2.val, p.2.property, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul])
        cont := ((continuous_subtypeVal.comp continuous_fst).add
          ((kerQuotientLift T).continuous.comp
            (continuous_subtypeVal.comp continuous_snd))).subtype_mk
              (fun p ↦ by
                rw [← hsup_Md_Wv]
                exact Submodule.add_mem_sup p.1.property ⟨p.2.val, p.2.property, rfl⟩) }
    have hΦ_ker : LinearMap.ker (Φ_top : Md × Vq →ₗ[𝕜] Mtop) = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨m, v⟩ hmv
      have heq0 : m.val + kerQuotientLift T v.val = 0 := congrArg Subtype.val hmv
      have hmem : kerQuotientLift T v.val ∈ Md ⊓ Wv :=
        ⟨by rw [eq_neg_of_add_eq_zero_right heq0]; exact Md.neg_mem m.property, ⟨v.val,
            v.property, rfl⟩⟩
      rw [hdisj_Md_Wv.eq_bot, Submodule.mem_bot] at hmem
      have hv0 : v = 0 := by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) T.ker v.val
        rw [← hx, kerQuotientLift_mk] at hmem
        exact Subtype.ext (hx ▸ (Submodule.Quotient.mk_eq_zero T.ker).mpr hmem)
      subst hv0
      simp only [Submodule.coe_zero, map_zero, add_zero] at heq0
      exact Prod.ext (Subtype.ext heq0) rfl
    have hΦ_range : LinearMap.range (Φ_top : Md × Vq →ₗ[𝕜] Mtop) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ _
      rw [← hsup_Md_Wv] at hy
      rcases Submodule.mem_sup.mp hy with ⟨m, hm, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨⟨m, hm⟩, ⟨v, hv⟩⟩, rfl⟩
    let eΦ : (Md × Vq) ≃L[𝕜] Mtop := ContinuousLinearEquiv.ofBijective Φ_top hΦ_ker hΦ_range
    have hWv_closed : IsClosed (Wv : Set X) := by
      have himg : (Wv : Set X) = Subtype.val '' (eΦ '' ({0} ×ˢ (Set.univ : Set Vq))) := by
        ext x
        simp only [SetLike.mem_coe, Wv, Submodule.mem_map, Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨v, hv, rfl⟩
          refine ⟨⟨kerQuotientLift T v, ?_⟩, ⟨((0 : Md), ⟨v, hv⟩), ⟨rfl, trivial⟩, ?_⟩, rfl⟩
          · rw [← hsup_Md_Wv]; exact Submodule.mem_sup_right ⟨v, hv, rfl⟩
          · ext; simp [eΦ, Φ_top]
        · rintro ⟨y, ⟨⟨m, v⟩, ⟨hm0, _⟩, heq⟩, rfl⟩
          have hm0' : m = 0 := hm0
          subst hm0'
          have hy_eq : kerQuotientLift T v.val = y.val := by
            have h1 : (Φ_top ((0 : Md), v)).val = y.val := Subtype.ext_iff.mp heq
            simpa [Φ_top] using h1
          exact ⟨v.val, v.property, hy_eq⟩
      rw [himg]
      exact hcompl.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        (eΦ.toHomeomorph.isClosed_image.mpr (isClosed_singleton.prod isClosed_univ))
    obtain ⟨Ztop, hZtop⟩ := hcompl.exists_isTopCompl
    have hZtop_closed : IsClosed (Ztop : Set X) := hZtop.symm.closedComplemented.isClosed
    have hZtop_banach : CompleteSpace Ztop := hZtop_closed.completeSpace_coe
    have hWv_banach : CompleteSpace Wv := hWv_closed.completeSpace_coe
    let WZ : Submodule 𝕜 X := Wv ⊔ Ztop
    have hdisj_Wv_Ztop : Disjoint Wv Ztop :=
      hZtop.isCompl.disjoint.mono_left (le_trans le_sup_right (by
        have h1 : Md ⊔ Wv ≤ T.range ⊔ (T ^ (k + 1)).ker := hsup_Md_Wv.le
        exact h1))
    let Ψ_wz : Wv × Ztop →L[𝕜] X := Wv.subtypeL.coprod Ztop.subtypeL
    have hΨ_wz_inj : Function.Injective Ψ_wz := by
      intro p₁ p₂ hp
      have hsub : (p₁.1.val - p₂.1.val) + (p₁.2.val - p₂.2.val) = 0 := by
        have hp' : (p₁.1.val + p₁.2.val) - (p₂.1.val + p₂.2.val) = 0 :=
          sub_eq_zero.mpr hp
        calc (p₁.1.val - p₂.1.val) + (p₁.2.val - p₂.2.val)
            = (p₁.1.val + p₁.2.val) - (p₂.1.val + p₂.2.val) := by abel
          _ = 0 := hp'
      have hmem : p₁.1.val - p₂.1.val ∈ Wv ⊓ Ztop :=
        ⟨Wv.sub_mem p₁.1.property p₂.1.property,
          by rw [eq_neg_of_add_eq_zero_left hsub]; exact Ztop.neg_mem
              (Ztop.sub_mem p₁.2.property p₂.2.property)⟩
      rw [hdisj_Wv_Ztop.eq_bot, Submodule.mem_bot] at hmem
      have h1 : p₁.1 = p₂.1 := Subtype.ext (sub_eq_zero.mp hmem)
      have h2 : p₁.2 = p₂.2 :=
        Subtype.ext (sub_eq_zero.mp (by rw [hmem, zero_add] at hsub; exact hsub))
      exact Prod.ext h1 h2
    have hMdWZ_top : Md ⊔ WZ = ⊤ := by
      rw [← sup_assoc, hsup_Md_Wv, hZtop.isCompl.sup_eq_top]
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
    let Φ_all : Md × (Wv × Ztop) →L[𝕜] X :=
      { toFun := fun p ↦ p.1.val + (p.2.1.val + p.2.2.val)
        map_add' := fun a b ↦ by simp; abel
        map_smul' := fun c a ↦ by simp [smul_add]
        cont := (continuous_subtypeVal.comp continuous_fst).add
          ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).add
            (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))) }
    have hΦ_all_ker : LinearMap.ker (Φ_all : Md × (Wv × Ztop) →ₗ[𝕜] X) = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨m, w, z⟩ hmwz
      have heq0 : m.val + (w.val + z.val) = 0 := hmwz
      have hm_inf : m.val ∈ Md ⊓ WZ :=
        ⟨m.property, by
          rw [eq_neg_of_add_eq_zero_left heq0]
          exact WZ.neg_mem (Submodule.add_mem_sup w.property z.property)⟩
      rw [hMdWZ_disj.eq_bot, Submodule.mem_bot] at hm_inf
      have hm0 : m = 0 := Subtype.ext hm_inf
      subst hm0
      simp only [Submodule.coe_zero, zero_add] at heq0
      have hwz0 : (w, z) = (0, 0) := hΨ_wz_inj (heq0.trans (map_zero Ψ_wz).symm)
      exact Prod.ext rfl hwz0
    have hΦ_all_range : LinearMap.range (Φ_all : Md × (Wv × Ztop) →ₗ[𝕜] X) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Md ⊔ WZ := by rw [hMdWZ_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨m, hm, wz, hwz, rfl⟩
      rcases Submodule.mem_sup.mp hwz with ⟨w, hw, z, hz, rfl⟩
      exact ⟨⟨⟨m, hm⟩, ⟨w, hw⟩, ⟨z, hz⟩⟩, rfl⟩
    let eAll : (Md × (Wv × Ztop)) ≃L[𝕜] X :=
      ContinuousLinearEquiv.ofBijective Φ_all hΦ_all_ker hΦ_all_range
    have hWZ_closed : IsClosed (WZ : Set X) := by
      have himg : (WZ : Set X) = eAll '' ({0} ×ˢ (Set.univ : Set (Wv × Ztop))) := by
        ext x
        simp only [SetLike.mem_coe, WZ, Submodule.mem_sup, Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, z, hz, rfl⟩
          exact ⟨((0 : Md), (⟨w, hw⟩, ⟨z, hz⟩)), ⟨rfl, trivial⟩, by simp [eAll, Φ_all]⟩
        · rintro ⟨⟨m, ⟨w, z⟩⟩, ⟨hm0, _⟩, rfl⟩
          have hm0' : m = 0 := hm0
          exact ⟨w.val, w.property, z.val, z.property, by simp [eAll, Φ_all, hm0']⟩
      rw [himg]
      exact eAll.toHomeomorph.isClosed_image.mpr (isClosed_singleton.prod isClosed_univ)
    have hCompl_all : IsCompl Md WZ := ⟨hMdWZ_disj, codisjoint_iff.mpr hMdWZ_top⟩
    exact (hCompl_all.isTopCompl_of_isClosed hMd_closed hWZ_closed).closedComplemented

/-- For any left B-Fredholm operator $T$ of stable iteration degree $d$, $\ker(T^d)$ is closed
and topologically complemented in $X$. -/
lemma closedComplemented_ker_pow_of_leftBFredholm
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {d : ℕ} (T : X →L[𝕜] X)
    (hd_set : d ∈ T.stableIterationSet)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X))
    (hcompl : (T.range ⊔ (T ^ d).ker).ClosedComplemented) :
    ((T ^ d).ker).ClosedComplemented := by
  let Rd : Submodule 𝕜 X := (T ^ d).range
  let Kd : Submodule 𝕜 X := (T ^ d).ker
  have hRd_closed : IsClosed (Rd : Set X) :=
    isClosed_range_pow_of_leftBFredholm d T hd_set hfin hcompl
  have hKd_closed : IsClosed (Kd : Set X) := ContinuousLinearMap.isClosed_ker (T ^ d)
  have hInf_fd : FiniteDimensional 𝕜 (Kd ⊓ Rd : Submodule 𝕜 X) :=
    finiteDimensional_ker_pow_inf_range_pow_of_leftBFredholm d T hd_set hfin hcompl
  have hSup_compl : (Rd ⊔ Kd).ClosedComplemented :=
    closedComplemented_range_pow_sup_ker_pow_of_leftBFredholm d T hd_set hfin hcompl
  let I : Submodule 𝕜 Kd := Submodule.comap Kd.subtype (Kd ⊓ Rd)
  have hI_fd : FiniteDimensional 𝕜 I := by
    let ι : I →ₗ[𝕜] (Kd ⊓ Rd : Submodule 𝕜 X) :=
      { toFun := fun z ↦ ⟨z.val.val, z.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective ι
      (fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h)))
  have hKd_banach : CompleteSpace Kd := hKd_closed.completeSpace_coe
  obtain ⟨K₀_sub, hIK₀⟩ := (Submodule.ClosedComplemented.of_finiteDimensional I).exists_isTopCompl
  let K₀ : Submodule 𝕜 X := Submodule.map Kd.subtype K₀_sub
  have hK₀_closed : IsClosed (K₀ : Set X) := by
    have himg : (K₀ : Set X) = Subtype.val '' (K₀_sub : Set Kd) := rfl
    rw [himg]
    exact hKd_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      hIK₀.symm.closedComplemented.isClosed
  have hdisj_Rd_K₀ : Disjoint Rd K₀ := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, K₀, Submodule.mem_map, Submodule.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hxRd, hxKd, hxK₀⟩ ↦ ?_,
      fun h ↦ ⟨h ▸ Rd.zero_mem, h ▸ Kd.zero_mem, by subst h; exact K₀_sub.zero_mem⟩⟩
    have hmem : (⟨x, hxKd⟩ : Kd) ∈ I ⊓ K₀_sub := ⟨⟨hxKd, hxRd⟩, hxK₀⟩
    rw [hIK₀.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hsup_Rd_K₀ : Rd ⊔ K₀ = Rd ⊔ Kd := by
    refine le_antisymm (sup_le_sup_left (by rintro _ ⟨z, _, rfl⟩; exact z.property) _) ?_
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨r, hrRd, k, hkKd, rfl⟩
    have hmem : (⟨k, hkKd⟩ : Kd) ∈ I ⊔ K₀_sub := by rw [hIK₀.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, haI, b, hbK₀, hab⟩
    have heq : k = (a.val : X) + b.val := (congrArg Subtype.val hab).symm
    rw [heq, ← add_assoc]
    exact Submodule.add_mem_sup (Rd.add_mem hrRd haI.2) ⟨b, hbK₀, rfl⟩
  let M_sum : Submodule 𝕜 X := Rd ⊔ Kd
  have hM_banach : CompleteSpace M_sum := hSup_compl.isClosed.completeSpace_coe
  have hRd_banach : CompleteSpace Rd := hRd_closed.completeSpace_coe
  have hK₀_banach : CompleteSpace K₀ := hK₀_closed.completeSpace_coe
  let Φ : Rd × K₀ →L[𝕜] M_sum :=
    { toFun := fun p ↦ ⟨p.1.val + p.2.val, by
        have hmem : p.1.val + p.2.val ∈ Rd ⊔ K₀ := Submodule.add_mem_sup p.1.property p.2.property
        rwa [hsup_Rd_K₀] at hmem⟩
      map_add' := fun a b ↦ Subtype.ext (by simp; abel)
      map_smul' := fun c a ↦ Subtype.ext (by simp [smul_add])
      cont := ((continuous_subtypeVal.comp continuous_fst).add
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk
          (fun p ↦ by
            have hmem : p.1.val + p.2.val ∈ Rd ⊔ K₀ :=
                Submodule.add_mem_sup p.1.property p.2.property
            rwa [hsup_Rd_K₀] at hmem) }
  have hΦ_ker : LinearMap.ker (Φ : Rd × K₀ →ₗ[𝕜] M_sum) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨r, k⟩ hrk
    have heq0 : r.val + k.val = 0 := congrArg Subtype.val hrk
    have hmem : r.val ∈ Rd ⊓ K₀ :=
      ⟨r.property, by rw [eq_neg_of_add_eq_zero_left heq0]; exact K₀.neg_mem k.property⟩
    rw [hdisj_Rd_K₀.eq_bot, Submodule.mem_bot] at hmem
    have hr0 : r = 0 := Subtype.ext hmem
    subst hr0
    simp only [Submodule.coe_zero, zero_add] at heq0
    exact Prod.ext rfl (Subtype.ext heq0)
  have hΦ_range : LinearMap.range (Φ : Rd × K₀ →ₗ[𝕜] M_sum) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Rd ⊔ K₀ := hsup_Rd_K₀.symm ▸ hy
    rcases Submodule.mem_sup.mp hy' with ⟨r, hr, k, hk, rfl⟩
    exact ⟨⟨⟨r, hr⟩, ⟨k, hk⟩⟩, rfl⟩
  let eΦ : (Rd × K₀) ≃L[𝕜] M_sum := ContinuousLinearEquiv.ofBijective Φ hΦ_ker hΦ_range
  obtain ⟨Z_sum, hMZ⟩ := hSup_compl.exists_isTopCompl
  have hZ_closed : IsClosed (Z_sum : Set X) := hMZ.symm.closedComplemented.isClosed
  have hZ_banach : CompleteSpace Z_sum := hZ_closed.completeSpace_coe
  let I_fin : Submodule 𝕜 X := Kd ⊓ Rd
  let I_rd : Submodule 𝕜 Rd := Submodule.comap Rd.subtype I_fin
  have hI_rd_fd : FiniteDimensional 𝕜 I_rd := by
    let ι : I_rd →ₗ[𝕜] I_fin :=
      { toFun := fun z ↦ ⟨z.val.val, z.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective ι
      (fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h)))
  obtain ⟨R₀_sub, hIR₀⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional I_rd).exists_isTopCompl
  let R₀ : Submodule 𝕜 X := Submodule.map Rd.subtype R₀_sub
  have hR₀_closed : IsClosed (R₀ : Set X) := by
    have himg : (R₀ : Set X) = Subtype.val '' (R₀_sub : Set Rd) := rfl
    rw [himg]
    exact hRd_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      hIR₀.symm.closedComplemented.isClosed
  have hR₀_banach : CompleteSpace R₀ := hR₀_closed.completeSpace_coe
  let U : Submodule 𝕜 X := R₀ ⊔ Z_sum
  have hKdU_top : Kd ⊔ U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ M_sum ⊔ Z_sum := by rw [hMZ.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨m, hm, z, hz, rfl⟩
    rcases Submodule.mem_sup.mp hm with ⟨r, hr, k, hk, rfl⟩
    have hr_split : (⟨r, hr⟩ : Rd) ∈ I_rd ⊔ R₀_sub := by rw [hIR₀.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hr_split with ⟨a, haI, b, hbR, hab⟩
    have hr_eq : r = (a.val : X) + b.val := (congrArg Subtype.val hab).symm
    have hxeq : (r + k) + z = ((a.val : X) + k) + (b.val + z) := by rw [hr_eq]; abel
    rw [hxeq]
    exact Submodule.add_mem_sup (Submodule.add_mem Kd haI.1 hk)
      (Submodule.add_mem_sup ⟨b, hbR, rfl⟩ hz)
  have hKdU_disj : Disjoint Kd U := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, U, Submodule.mem_sup]
    refine ⟨?_, fun h ↦
      ⟨h ▸ Kd.zero_mem, 0, R₀.zero_mem, 0, Z_sum.zero_mem, (add_zero (0 : X)).trans h.symm⟩⟩
    rintro ⟨hxKd, r, hrR₀, z, hzZ, rfl⟩
    rcases hrR₀ with ⟨b, hbR, rfl⟩
    have hz_M : z ∈ M_sum ⊓ Z_sum := by
      refine ⟨?_, hzZ⟩
      have : (b.val + z) - b.val ∈ M_sum :=
        Submodule.sub_mem M_sum (Submodule.mem_sup_right hxKd) (Submodule.mem_sup_left b.property)
      simpa using this
    rw [hMZ.isCompl.inf_eq_bot, Submodule.mem_bot] at hz_M
    subst hz_M
    rw [add_zero] at hxKd ⊢
    have hb_inf : b ∈ I_rd ⊓ R₀_sub := ⟨⟨hxKd, b.property⟩, hbR⟩
    rw [hIR₀.isCompl.inf_eq_bot, Submodule.mem_bot] at hb_inf
    exact congrArg Subtype.val hb_inf
  let Ψ_all : Kd × (R₀ × Z_sum) →L[𝕜] X :=
    { toFun := fun p ↦ p.1.val + (p.2.1.val + p.2.2.val)
      map_add' := fun a b ↦ by simp; abel
      map_smul' := fun c a ↦ by simp [smul_add]
      cont := (continuous_subtypeVal.comp continuous_fst).add
        ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).add
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))) }
  have hΨ_all_ker : LinearMap.ker (Ψ_all : Kd × (R₀ × Z_sum) →ₗ[𝕜] X) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨k, r, z⟩ hkrz
    have heq0 : k.val + (r.val + z.val) = 0 := hkrz
    have hk_inf : k.val ∈ Kd ⊓ U :=
      ⟨k.property, by
        rw [eq_neg_of_add_eq_zero_left heq0]
        exact U.neg_mem (Submodule.add_mem_sup r.property z.property)⟩
    rw [hKdU_disj.eq_bot, Submodule.mem_bot] at hk_inf
    have hk0 : k = 0 := Subtype.ext hk_inf
    subst hk0
    simp only [Submodule.coe_zero, zero_add] at heq0
    have hdisj_R₀Z : Disjoint R₀ Z_sum :=
      hMZ.isCompl.disjoint.mono_left
        (le_sup_of_le_left (by rintro _ ⟨b, _, rfl⟩; exact b.property))
    have hr_inf : r.val ∈ R₀ ⊓ Z_sum :=
      ⟨r.property, by rw [eq_neg_of_add_eq_zero_left heq0]; exact Z_sum.neg_mem z.property⟩
    rw [hdisj_R₀Z.eq_bot, Submodule.mem_bot] at hr_inf
    have hr0 : r = 0 := Subtype.ext hr_inf
    subst hr0
    simp only [Submodule.coe_zero, zero_add] at heq0
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext heq0))
  have hΨ_all_range : LinearMap.range (Ψ_all : Kd × (R₀ × Z_sum) →ₗ[𝕜] X) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Kd ⊔ U := by rw [hKdU_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨k, hk, u, hu, rfl⟩
    rcases Submodule.mem_sup.mp hu with ⟨r, hr, z, hz, rfl⟩
    exact ⟨⟨⟨k, hk⟩, ⟨r, hr⟩, ⟨z, hz⟩⟩, rfl⟩
  let eAll : (Kd × (R₀ × Z_sum)) ≃L[𝕜] X :=
    ContinuousLinearEquiv.ofBijective Ψ_all hΨ_all_ker hΨ_all_range
  have hU_closed : IsClosed (U : Set X) := by
    have himg : (U : Set X) = eAll '' ({0} ×ˢ (Set.univ : Set (R₀ × Z_sum))) := by
      ext x
      simp only [SetLike.mem_coe, U, Submodule.mem_sup, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hr, z, hz, rfl⟩
        exact ⟨((0 : Kd), (⟨r, hr⟩, ⟨z, hz⟩)), ⟨rfl, trivial⟩, by simp [eAll, Ψ_all]⟩
      · rintro ⟨⟨k, ⟨r, z⟩⟩, ⟨hk0, _⟩, rfl⟩
        have hk0' : k = 0 := hk0
        exact ⟨r.val, r.property, z.val, z.property, by simp [eAll, Ψ_all, hk0']⟩
    rw [himg]
    exact eAll.toHomeomorph.isClosed_image.mpr (isClosed_singleton.prod isClosed_univ)
  have hCompl_KdU : IsCompl Kd U := ⟨hKdU_disj, codisjoint_iff.mpr hKdU_top⟩
  exact (hCompl_KdU.isTopCompl_of_isClosed hKd_closed hU_closed).closedComplemented

end ComplementedDecomposition

end ContinuousLinearMap

end
