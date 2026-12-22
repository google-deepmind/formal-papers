module

public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
import Mathlib.Tactic.FinCases

/-!
# Weak Maps of Matroids

Develops bijective weak maps (`Matroid.IsWeakMap`) and rank-preserving weak maps
(`Matroid.IsRankPreservingWeakMap`, `Matroid.HasRankPreservingWeakMap`) between matroids,
including rank monotonicity, basis-image characterization, loop and coloop preservation,
duality, single-element deletion and contraction, and the Kung–Nguyen inequality for
Whitney numbers of the second kind (`Matroid.HasRankPreservingWeakMap.whitneySecond_ge`).

## Main declarations
- `Matroid.IsWeakMap`, `Matroid.IsRankPreservingWeakMap`, `Matroid.HasRankPreservingWeakMap`:
  bijective weak maps and rank-preserving weak maps between matroids.
- `Matroid.IsWeakMap.rk_le`, `Matroid.isRankPreservingWeakMap_iff_forall_isBase`:
  rank monotonicity and basis-image characterization of rank-preserving weak maps.
- `Matroid.IsRankPreservingWeakMap.isLoop`, `Matroid.IsRankPreservingWeakMap.isColoop`,
  `Matroid.IsWeakMap.isoOfSymm`: loop/coloop preservation and mutual weak maps.
- `Matroid.IsRankPreservingWeakMap.dual`: invariance of rank-preserving weak maps under duality.
- `Matroid.IsRankPreservingWeakMap.deleteElem`, `Matroid.IsRankPreservingWeakMap.contractElem`:
  compatibility with single-element deletion and contraction.
- `Matroid.whitneySecond_eq_ncard_isFlat`, `Matroid.HasRankPreservingWeakMap.whitneySecond_ge`:
  set-level reformulation of Whitney numbers of the second kind and the Kung–Nguyen flat-count
  inequality.

## References

* Christine Cho, James Oxley, *Weak maps and the Tutte Polynomial*, arXiv:2501.15606 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace Matroid

section WeakMap

variable {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}

private lemma coe_image_setOf_mem_eq {E : Set α} {S : Set α} (hSE : S ⊆ E) :
    ((↑) '' {x : E | (x : α) ∈ S} : Set α) = S := by
  ext x
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hxS⟩ ↦ hxS, fun hxS ↦ ⟨hSE hxS, hxS⟩⟩

private def sdiffSingletonEquiv {E₁ : Set α} {E₂ : Set β} (φ : E₁ ≃ E₂) {e : α} (he : e ∈ E₁) :
    (E₁ \ {e} : Set α) ≃ (E₂ \ {(φ ⟨e, he⟩ : β)} : Set β) where
  toFun x := ⟨(φ ⟨x.val, x.property.1⟩ : β), (φ ⟨x.val, x.property.1⟩).property, fun hxf ↦ by
    have h1 : (⟨x.val, x.property.1⟩ : E₁) = ⟨e, he⟩ := φ.injective (Subtype.ext hxf)
    exact x.property.2 (congrArg Subtype.val h1)⟩
  invFun y := ⟨(φ.symm ⟨y.val, y.property.1⟩ : α),
      (φ.symm ⟨y.val, y.property.1⟩).property, fun hye ↦ by
    have h1 : (⟨y.val, y.property.1⟩ : E₂) = φ ⟨e, he⟩ := by
      apply φ.symm.injective
      apply Subtype.ext
      exact hye.trans (congrArg Subtype.val (φ.symm_apply_apply ⟨e, he⟩)).symm
    exact y.property.2 (congrArg Subtype.val h1)⟩
  left_inv x := Subtype.ext <| by
    change (φ.symm (φ ⟨x.val, x.property.1⟩) : α) = x.val
    rw [φ.symm_apply_apply]
  right_inv y := Subtype.ext <| by
    change (φ (φ.symm ⟨y.val, y.property.1⟩) : β) = y.val
    rw [φ.apply_symm_apply]

/-- A bijection `φ : M.E ≃ N.E` is a *weak map* from `M` to `N` if the preimage of every
independent set of `N` is independent in `M`. -/
@[expose] def IsWeakMap (M : Matroid α) (N : Matroid β) (φ : M.E ≃ N.E) : Prop :=
  ∀ I : Set N.E, N.Indep ((↑) '' I) → M.Indep ((↑) '' (φ.symm '' I))

/-- Unfolding lemma for `Matroid.IsWeakMap`. -/
lemma isWeakMap_def (M : Matroid α) (N : Matroid β) (φ : M.E ≃ N.E) :
    M.IsWeakMap N φ ↔ ∀ I : Set N.E, N.Indep ((↑) '' I) → M.Indep ((↑) '' (φ.symm '' I)) :=
  Iff.rfl

/-- Equivalent set-level characterization of `Matroid.IsWeakMap` for subsets `I ⊆ N.E`. -/
lemma isWeakMap_iff_forall_subset (M : Matroid α) (N : Matroid β) (φ : M.E ≃ N.E) :
    M.IsWeakMap N φ ↔
      ∀ ⦃I : Set β⦄, I ⊆ N.E → N.Indep I →
        M.Indep ((↑) '' (φ.symm '' {x : N.E | (x : β) ∈ I})) := by
  refine ⟨fun h I hIE hI ↦ h {x : N.E | (x : β) ∈ I} ?_, fun h I hI ↦ ?_⟩
  · rwa [coe_image_setOf_mem_eq hIE]
  · have hsub : ((↑) '' I : Set β) ⊆ N.E := Subtype.coe_image_subset N.E I
    have h1 := h hsub hI
    have heq : {x : N.E | (x : β) ∈ ((↑) '' I : Set β)} = I := by
      ext x
      simp
    rwa [heq] at h1

/-- Every matroid isomorphism induces a weak map. -/
lemma Iso.isWeakMap (e : M.Iso N) : M.IsWeakMap N e.toEquiv := by
  intro I hI
  have himg : e.image ((↑) '' (e.toEquiv.symm '' I)) = (↑) '' I := by
    rw [Iso.image_def]
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨a, ha, ⟨b, hb, ⟨d, hd, ⟨c, hcE, hcI, hcd⟩, rfl⟩, hab⟩, rfl⟩
      have ha' : (⟨a, ha⟩ : N.E) = ⟨c, hcE⟩ := by
        rw [← hab, ← hcd, e.toEquiv.apply_symm_apply]
      exact ⟨c, hcE, hcI, congrArg Subtype.val ha'.symm⟩
    · rintro ⟨c, hcE, hcI, rfl⟩
      let u : M.E := e.toEquiv.symm ⟨c, hcE⟩
      exact ⟨c, hcE, ⟨u.val, u.property, ⟨u.val, u.property, ⟨c, hcE, hcI, rfl⟩, rfl⟩,
        e.toEquiv.apply_symm_apply ⟨c, hcE⟩⟩, rfl⟩
  rw [← himg] at hI
  exact (e.indep_image_iff (Subtype.coe_image_subset M.E _)).mp hI

/-- The identity equivalence on `M.E` is a weak map. -/
@[simp] lemma isWeakMap_refl (M : Matroid α) : M.IsWeakMap M (Equiv.refl M.E) :=
  (Iso.refl M).isWeakMap

/-- Composition of weak maps is a weak map. -/
lemma IsWeakMap.trans {φ : M.E ≃ N.E} {ψ : N.E ≃ P.E}
    (h₁ : M.IsWeakMap N φ) (h₂ : N.IsWeakMap P ψ) : M.IsWeakMap P (φ.trans ψ) := by
  intro I hI
  have h1 := h₂ I hI
  have h2 := h₁ (ψ.symm '' I) h1
  convert h2 using 2
  ext x
  simp only [Equiv.symm_trans_apply, mem_image]
  constructor
  · rintro ⟨c, hcI, rfl⟩
    exact ⟨ψ.symm c, ⟨c, hcI, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨c, hcI, rfl⟩, rfl⟩
    exact ⟨c, hcI, rfl⟩

/-- Under a weak map `φ : M.E ≃ N.E`, the `N`-rank of the image of any `X : Set M.E` is at most
the `M`-rank of `X`. -/
theorem IsWeakMap.rk_le [RankFinite M] {φ : M.E ≃ N.E}
    (hφ : M.IsWeakMap N φ) (X : Set M.E) :
    N.rk ((↑) '' (φ '' X)) ≤ M.rk ((↑) '' X) := by
  obtain ⟨I, hI⟩ := N.exists_isBasis ((↑) '' (φ '' X))
    (Subtype.coe_image_subset N.E (φ '' X))
  have hIsub : I ⊆ N.E := hI.subset.trans (Subtype.coe_image_subset N.E (φ '' X))
  let I₀ : Set N.E := {x : N.E | (x : β) ∈ I}
  have hI' : N.Indep ((↑) '' I₀) := by
    rw [coe_image_setOf_mem_eq hIsub]
    exact hI.indep
  have hM : M.Indep ((↑) '' (φ.symm '' I₀)) := hφ I₀ hI'
  have hMsub : ((↑) '' (φ.symm '' I₀) : Set α) ⊆ (↑) '' X := by
    rintro _ ⟨a, ⟨b, hbI, rfl⟩, rfl⟩
    rcases hI.subset hbI with ⟨_, ⟨c, hcX, rfl⟩, hcb⟩
    have hc : b = φ c := Subtype.ext hcb.symm
    subst hc
    simp only [Equiv.symm_apply_apply]
    exact ⟨c, hcX, rfl⟩
  calc
    N.rk ((↑) '' (φ '' X)) = I.ncard := hI.rk_eq_ncard
    _ = ((↑) '' I₀ : Set β).ncard := by rw [coe_image_setOf_mem_eq hIsub]
    _ = I₀.ncard := ncard_image_of_injective _ Subtype.val_injective
    _ = (φ.symm '' I₀).ncard := (ncard_image_of_injective _ φ.symm.injective).symm
    _ = ((↑) '' (φ.symm '' I₀) : Set α).ncard :=
      (ncard_image_of_injective _ Subtype.val_injective).symm
    _ = M.rk ((↑) '' (φ.symm '' I₀)) := hM.rk_eq_ncard.symm
    _ ≤ M.rk ((↑) '' X) := M.rk_mono hMsub

/-- A weak map between finite-rank matroids satisfies `N.rank ≤ M.rank`. -/
lemma IsWeakMap.rank_le [RankFinite M] {φ : M.E ≃ N.E}
    (hφ : M.IsWeakMap N φ) : N.rank ≤ M.rank := by
  have h1 := hφ.rk_le univ
  have huniv : ((↑) '' (φ '' (univ : Set M.E)) : Set β) = N.E := by
    rw [image_univ, Equiv.range_eq_univ, image_univ, Subtype.range_coe]
  have hunivM : ((↑) '' (univ : Set M.E) : Set α) = M.E := by
    rw [image_univ, Subtype.range_coe]
  rwa [huniv, hunivM, rk_ground, rk_ground] at h1

/-- A bijection `φ : M.E ≃ N.E` is a *rank-preserving weak map* from `M` to `N` if it is a weak
map and `M.eRank = N.eRank`. -/
@[expose] def IsRankPreservingWeakMap (M : Matroid α) (N : Matroid β) (φ : M.E ≃ N.E) : Prop :=
  M.IsWeakMap N φ ∧ M.eRank = N.eRank

/-- Unfolding lemma for `Matroid.IsRankPreservingWeakMap`. -/
lemma isRankPreservingWeakMap_def (M : Matroid α) (N : Matroid β) (φ : M.E ≃ N.E) :
    M.IsRankPreservingWeakMap N φ ↔ M.IsWeakMap N φ ∧ M.eRank = N.eRank :=
  Iff.rfl

/-- For finite-rank matroids, `M.IsRankPreservingWeakMap N φ` is equivalent to `M.IsWeakMap N φ`
together with `M.rank = N.rank`. -/
lemma isRankPreservingWeakMap_iff_rank_eq [RankFinite M] [RankFinite N] (φ : M.E ≃ N.E) :
    M.IsRankPreservingWeakMap N φ ↔ M.IsWeakMap N φ ∧ M.rank = N.rank := by
  rw [isRankPreservingWeakMap_def, ← M.cast_rank_eq, ← N.cast_rank_eq, Nat.cast_inj]

/-- Every matroid isomorphism induces a rank-preserving weak map. -/
lemma Iso.isRankPreservingWeakMap (e : M.Iso N) : M.IsRankPreservingWeakMap N e.toEquiv :=
  ⟨e.isWeakMap, e.eRank_eq⟩

/-- The identity equivalence on `M.E` is a rank-preserving weak map. -/
@[simp] lemma isRankPreservingWeakMap_refl (M : Matroid α) :
    M.IsRankPreservingWeakMap M (Equiv.refl M.E) :=
  (Iso.refl M).isRankPreservingWeakMap

/-- Composition of rank-preserving weak maps is a rank-preserving weak map. -/
lemma IsRankPreservingWeakMap.trans {φ : M.E ≃ N.E} {ψ : N.E ≃ P.E}
    (h₁ : M.IsRankPreservingWeakMap N φ) (h₂ : N.IsRankPreservingWeakMap P ψ) :
    M.IsRankPreservingWeakMap P (φ.trans ψ) :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- **Basis-Image Characterization**: between finite-rank matroids, `φ : M.E ≃ N.E` is a
rank-preserving weak map if and only if `M.rank = N.rank` and every basis of `N` is the image
under `φ` of a basis of `M`. -/
theorem isRankPreservingWeakMap_iff_forall_isBase [RankFinite M] [RankFinite N] (φ : M.E ≃ N.E) :
    M.IsRankPreservingWeakMap N φ ↔
      M.rank = N.rank ∧ ∀ B : Set N.E, N.IsBase ((↑) '' B) → M.IsBase ((↑) '' (φ.symm '' B)) := by
  rw [isRankPreservingWeakMap_iff_rank_eq]
  refine ⟨fun ⟨hweak, hrk⟩ ↦ ⟨hrk, fun B hB ↦ ?_⟩, fun ⟨hrk, hbase⟩ ↦ ⟨fun I hI ↦ ?_, hrk⟩⟩
  · have hind : M.Indep ((↑) '' (φ.symm '' B)) := hweak B hB.indep
    have hcard : ((↑) '' (φ.symm '' B) : Set α).ncard = M.rank := by
      calc
        ((↑) '' (φ.symm '' B) : Set α).ncard = (φ.symm '' B).ncard :=
          ncard_image_of_injective _ Subtype.val_injective
        _ = B.ncard := ncard_image_of_injective _ φ.symm.injective
        _ = ((↑) '' B : Set β).ncard :=
          (ncard_image_of_injective _ Subtype.val_injective).symm
        _ = N.rank := hB.ncard_eq_rank
        _ = M.rank := hrk.symm
    have hfin : ((↑) '' (φ.symm '' B) : Set α).Finite := hind.finite
    refine hind.isBase_of_eRk_ge hfin ?_
    rw [hind.eRk_eq_encard, ← hfin.cast_ncard_eq, hcard, M.cast_rank_eq]
  · obtain ⟨B, hB, hIB⟩ := Indep.exists_isBase_superset hI
    have hBsub : B ⊆ N.E := hB.subset_ground
    let B₀ : Set N.E := {x : N.E | (x : β) ∈ B}
    have hB' : N.IsBase ((↑) '' B₀) := by
      rwa [coe_image_setOf_mem_eq hBsub]
    have hMB : M.Indep ((↑) '' (φ.symm '' B₀)) := (hbase B₀ hB').indep
    refine hMB.subset ?_
    rintro _ ⟨a, ⟨b, hbI, rfl⟩, rfl⟩
    exact ⟨φ.symm b, ⟨b, hIB ⟨b, hbI, rfl⟩, rfl⟩, rfl⟩

/-- Existence of a rank-preserving weak map from `M` to `N`. -/
@[expose] def HasRankPreservingWeakMap (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ φ : M.E ≃ N.E, M.IsRankPreservingWeakMap N φ

/-- Unfolding lemma for `Matroid.HasRankPreservingWeakMap`. -/
lemma hasRankPreservingWeakMap_def (M : Matroid α) (N : Matroid β) :
    M.HasRankPreservingWeakMap N ↔ ∃ φ : M.E ≃ N.E, M.IsRankPreservingWeakMap N φ :=
  Iff.rfl

/-- Every matroid has a rank-preserving weak map to itself. -/
@[simp] lemma hasRankPreservingWeakMap_refl (M : Matroid α) : M.HasRankPreservingWeakMap M :=
  ⟨Equiv.refl M.E, isRankPreservingWeakMap_refl M⟩

/-- Transitivity of `Matroid.HasRankPreservingWeakMap`. -/
lemma HasRankPreservingWeakMap.trans (h₁ : M.HasRankPreservingWeakMap N)
    (h₂ : N.HasRankPreservingWeakMap P) : M.HasRankPreservingWeakMap P := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨φ.trans ψ, hφ.trans hψ⟩

/-- Isomorphic matroids admit rank-preserving weak maps in both directions. -/
lemma IsIso.hasRankPreservingWeakMap (h : M.IsIso N) : M.HasRankPreservingWeakMap N := by
  obtain ⟨e⟩ := h
  exact ⟨e.toEquiv, e.isRankPreservingWeakMap⟩

/-- If `φ` is a weak map from `M` to `N` and `φ.symm` is a weak map from `N` to `M`, then `φ` is
a matroid isomorphism from `M` to `N`. -/
def IsWeakMap.isoOfSymm {φ : M.E ≃ N.E} (h₁ : M.IsWeakMap N φ)
    (h₂ : N.IsWeakMap M φ.symm) : M.Iso N := by
  refine Iso.ofForallIndep (M := M) (N := N) φ fun I ↦
    ⟨fun (hI : M.Indep ((↑) '' I)) ↦ ?_, fun (hI : N.Indep ((↑) '' (φ '' I))) ↦ ?_⟩
  · have h := h₂ I hI
    simpa [Equiv.symm_symm] using h
  · have h := h₁ (φ '' I) hI
    simpa [Equiv.symm_image_image] using h

/-- The underlying ground-set bijection of `h₁.isoOfSymm h₂` is `φ`. -/
@[simp] lemma IsWeakMap.isoOfSymm_toEquiv {φ : M.E ≃ N.E} (h₁ : M.IsWeakMap N φ)
    (h₂ : N.IsWeakMap M φ.symm) : (h₁.isoOfSymm h₂).toEquiv = φ := by
  unfold IsWeakMap.isoOfSymm
  rfl

/-- A rank-preserving weak map maps every loop of `M` to a loop of `N`. -/
theorem IsRankPreservingWeakMap.isLoop {φ : M.E ≃ N.E}
    (hφ : M.IsRankPreservingWeakMap N φ) {e : α} (he : e ∈ M.E) (hl : M.IsLoop e) :
    N.IsLoop (φ ⟨e, he⟩ : β) := by
  by_contra hnl
  have hnl' : N.IsNonloop (φ ⟨e, he⟩ : β) := (N.not_isLoop_iff).mp hnl
  have hind : N.Indep ((↑) '' ({φ ⟨e, he⟩} : Set N.E)) := by
    simpa using hnl'.indep
  have hMind := hφ.1 {φ ⟨e, he⟩} hind
  have himg : ((↑) '' (φ.symm '' ({φ ⟨e, he⟩} : Set N.E)) : Set α) = {e} := by
    ext x
    simp
  rw [himg] at hMind
  exact hl.not_indep_of_mem (mem_singleton e) hMind

/-- A rank-preserving weak map between finite-rank matroids maps every coloop of `M` to a coloop
of `N`. -/
theorem IsRankPreservingWeakMap.isColoop [RankFinite M] [RankFinite N] {φ : M.E ≃ N.E}
    (hφ : M.IsRankPreservingWeakMap N φ) {e : α} (he : e ∈ M.E) (hc : M.IsColoop e) :
    N.IsColoop (φ ⟨e, he⟩ : β) := by
  by_contra hnc
  have hrkN : (N ＼ {(φ ⟨e, he⟩ : β)}).rank = N.rank :=
    deleteElem_rank_eq_of_not_isColoop hnc
  have hrkM : (M ＼ {e}).rank + 1 = M.rank :=
    Matroid.IsColoop.deleteElem_rank_add_one_eq hc
  have h1 := hφ.1.rk_le ({x : M.E | x ≠ ⟨e, he⟩})
  have himgM : ((↑) '' ({x : M.E | x ≠ ⟨e, he⟩}) : Set α) = M.E \ {e} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, ne_eq, Subtype.exists, Subtype.mk.injEq,
      exists_and_right, exists_eq_right, mem_sdiff, mem_singleton_iff]
    tauto
  have himgN : ((↑) '' (φ '' {x : M.E | x ≠ ⟨e, he⟩}) : Set β) = N.E \ {(φ ⟨e, he⟩ : β)} := by
    ext y
    simp only [mem_image, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨b, hne, rfl⟩, rfl⟩
      refine ⟨(φ b).property, fun heq ↦ hne (φ.injective (Subtype.ext heq))⟩
    · rintro ⟨hy, hne⟩
      refine ⟨⟨y, hy⟩, ⟨φ.symm ⟨y, hy⟩, fun heq ↦ hne ?_, φ.apply_symm_apply ⟨y, hy⟩⟩, rfl⟩
      have hval := congrArg (fun z : M.E ↦ (φ z : β)) heq
      simpa using hval
  rw [himgM, himgN, ← delete_rk_eq M {e} M.E, ← delete_rk_eq N {(φ ⟨e, he⟩ : β)} N.E] at h1
  have hrkM' : (M ＼ {e}).rk M.E = (M ＼ {e}).rank := by
    rw [← rk_inter_ground, delete_ground, inter_eq_right.mpr sdiff_subset, ← delete_ground,
      rk_ground]
  have hrkN' : (N ＼ {(φ ⟨e, he⟩ : β)}).rk N.E = (N ＼ {(φ ⟨e, he⟩ : β)}).rank := by
    rw [← rk_inter_ground, delete_ground, inter_eq_right.mpr sdiff_subset, ← delete_ground,
      rk_ground]
  rw [hrkM', hrkN', hrkN] at h1
  have hrkEq : M.rank = N.rank := ((isRankPreservingWeakMap_iff_rank_eq φ).mp hφ).2
  omega

/-- **Duality of Rank-Preserving Weak Maps**: if `φ` is a rank-preserving weak map between finite
matroids `M` and `N`, then `φ` is also a rank-preserving weak map from `M✶` to `N✶`. -/
theorem IsRankPreservingWeakMap.dual [M.Finite] [N.Finite] {φ : M.E ≃ N.E}
    (hφ : M.IsRankPreservingWeakMap N φ) :
    M✶.IsRankPreservingWeakMap N✶ (φ : M✶.E ≃ N✶.E) := by
  have hrkEq : M.rank = N.rank := ((isRankPreservingWeakMap_iff_rank_eq φ).mp hφ).2
  have hcardE : M.E.ncard = N.E.ncard := by
    rw [← Nat.card_coe_set_eq M.E, ← Nat.card_coe_set_eq N.E]
    exact Nat.card_congr φ
  have hdualRk : M✶.rank = N✶.rank := by
    have hM := M.rank_add_dual_rank
    have hN := N.rank_add_dual_rank
    omega
  let φ' : M✶.E ≃ N✶.E :=
    { toFun := fun x ↦ ⟨(φ ⟨x.val, x.property⟩).val, (φ ⟨x.val, x.property⟩).property⟩
      invFun := fun y ↦ ⟨(φ.symm ⟨y.val, y.property⟩).val, (φ.symm ⟨y.val, y.property⟩).property⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
          (φ.symm_apply_apply ⟨x.val, x.property⟩))
      right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val
          (φ.apply_symm_apply ⟨y.val, y.property⟩)) }
  change M✶.IsRankPreservingWeakMap N✶ φ'
  rw [isRankPreservingWeakMap_iff_forall_isBase]
  refine ⟨hdualRk, fun B hB ↦ ?_⟩
  have hBsub : ((↑) '' B : Set β) ⊆ N.E := Subtype.coe_image_subset N.E B
  have hBcomp : N.IsBase (N.E \ ((↑) '' B)) := (dual_isBase_iff hBsub).mp hB
  have hBcomp' : N.IsBase ((↑) '' (univ \ B)) := by
    convert hBcomp using 1
    ext y
    simp only [mem_image, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨z, hznot, rfl⟩
      refine ⟨z.property, fun ⟨w, hwB, hwz⟩ ↦ hznot ?_⟩
      have hzw : z = w := Subtype.ext hwz.symm
      rwa [hzw]
    · rintro ⟨hy, hnot⟩
      refine ⟨⟨y, hy⟩, fun hmem ↦ hnot ⟨⟨y, hy⟩, hmem, rfl⟩, rfl⟩
  have hMcomp : M.IsBase ((↑) '' (φ.symm '' (univ \ B))) :=
    ((isRankPreservingWeakMap_iff_forall_isBase φ).mp hφ).2 (univ \ B) hBcomp'
  have hMsub : ((↑) '' (φ'.symm '' B) : Set α) ⊆ M.E := Subtype.coe_image_subset M✶.E _
  rw [dual_isBase_iff hMsub]
  convert hMcomp using 1
  ext x
  simp only [mem_sdiff, mem_image, φ']
  constructor
  · rintro ⟨hx, hnot⟩
    let z : N.E := φ ⟨x, hx⟩
    refine ⟨φ.symm z, ⟨z, ⟨mem_univ _, fun hmem ↦ hnot ?_⟩, rfl⟩, ?_⟩
    · refine ⟨(⟨(φ.symm z).val, (φ.symm z).property⟩ : M✶.E),
        ⟨(⟨z.val, z.property⟩ : N✶.E), hmem, rfl⟩, ?_⟩
      exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)
    · exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)
  · rintro ⟨a, ⟨z, hznot, rfl⟩, rfl⟩
    refine ⟨(φ.symm z).property, fun ⟨y, ⟨w, hwB, hwy⟩, hyx⟩ ↦ hznot.2 ?_⟩
    have hwy' : (φ.symm ⟨w.val, w.property⟩).val = y.val := congrArg Subtype.val hwy
    have hzw : z = ⟨w.val, w.property⟩ := φ.symm.injective (Subtype.ext (hyx.symm.trans hwy'.symm))
    rwa [hzw]

/-- Single-element deletion preserves rank-preserving weak maps when the deleted image element is
not a coloop of `N`. -/
theorem IsRankPreservingWeakMap.deleteElem [RankFinite M] [RankFinite N] {φ : M.E ≃ N.E}
    (hφ : M.IsRankPreservingWeakMap N φ) {e : α} (he : e ∈ M.E)
    (hnc : ¬ N.IsColoop (φ ⟨e, he⟩ : β)) :
    ∃ ψ : (M ＼ {e}).E ≃ (N ＼ {(φ ⟨e, he⟩ : β)}).E,
      (∀ x : (M ＼ {e}).E, (ψ x : β) = (φ ⟨x.val, x.property.1⟩ : β)) ∧
        (M ＼ {e}).IsRankPreservingWeakMap (N ＼ {(φ ⟨e, he⟩ : β)}) ψ := by
  have henc : ¬ M.IsColoop e := fun hc ↦ hnc (hφ.isColoop he hc)
  let f : β := (φ ⟨e, he⟩ : β)
  let ψ : (M ＼ {e}).E ≃ (N ＼ {f}).E := sdiffSingletonEquiv φ he
  refine ⟨ψ, fun _ ↦ rfl, ?_⟩
  rw [isRankPreservingWeakMap_iff_rank_eq]
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · rw [delete_indep_iff] at hI ⊢
    let I' : Set N.E := (fun y : (N ＼ {f}).E ↦ (⟨y.val, y.property.1⟩ : N.E)) '' I
    have hI' : N.Indep ((↑) '' I') := by
      convert hI.1 using 1
      ext y
      simp only [I', mem_image]
      constructor
      · rintro ⟨a, ⟨w, hwI, rfl⟩, rfl⟩
        exact ⟨w, hwI, rfl⟩
      · rintro ⟨w, hwI, rfl⟩
        exact ⟨⟨w.val, w.property.1⟩, ⟨w, hwI, rfl⟩, rfl⟩
    have hM := hφ.1 I' hI'
    have himg : ((↑) '' (ψ.symm '' I) : Set α) = (↑) '' (φ.symm '' I') := by
      ext x
      simp only [mem_image, I', ψ, sdiffSingletonEquiv]
      constructor
      · rintro ⟨a, ⟨w, hwI, rfl⟩, rfl⟩
        exact ⟨φ.symm ⟨w.val, w.property.1⟩, ⟨⟨w.val, w.property.1⟩, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨u, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩
        have hne : (φ.symm ⟨w.val, w.property.1⟩).val ≠ e := fun hxe ↦ by
          have h1 : (⟨w.val, w.property.1⟩ : N.E) = φ ⟨e, he⟩ :=
            φ.symm.injective (Subtype.ext (hxe.trans
              (congrArg Subtype.val (φ.symm_apply_apply ⟨e, he⟩)).symm))
          exact w.property.2 (congrArg Subtype.val h1)
        exact ⟨⟨(φ.symm ⟨w.val, w.property.1⟩).val,
            (φ.symm ⟨w.val, w.property.1⟩).property, hne⟩, ⟨w, hwI, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [himg]
    · rw [disjoint_singleton_right]
      rintro ⟨_, ⟨w, _, rfl⟩, hye⟩
      exact (ψ.symm w).property.2 hye
  · rw [deleteElem_rank_eq_of_not_isColoop henc, deleteElem_rank_eq_of_not_isColoop hnc]
    exact ((isRankPreservingWeakMap_iff_rank_eq φ).mp hφ).2

/-- Single-element contraction preserves rank-preserving weak maps when the contracted image
element is not a loop of `N`. -/
theorem IsRankPreservingWeakMap.contractElem [RankFinite M] [RankFinite N] {φ : M.E ≃ N.E}
    (hφ : M.IsRankPreservingWeakMap N φ) {e : α} (he : e ∈ M.E)
    (hnl : ¬ N.IsLoop (φ ⟨e, he⟩ : β)) :
    ∃ ψ : (M ／ {e}).E ≃ (N ／ {(φ ⟨e, he⟩ : β)}).E,
      (∀ x : (M ／ {e}).E, (ψ x : β) = (φ ⟨x.val, x.property.1⟩ : β)) ∧
        (M ／ {e}).IsRankPreservingWeakMap (N ／ {(φ ⟨e, he⟩ : β)}) ψ := by
  have henl : ¬ M.IsLoop e := fun hl ↦ hnl (hφ.isLoop he hl)
  let f : β := (φ ⟨e, he⟩ : β)
  let ψ : (M ／ {e}).E ≃ (N ／ {f}).E := sdiffSingletonEquiv φ he
  refine ⟨ψ, fun _ ↦ rfl, ?_⟩
  rw [isRankPreservingWeakMap_iff_rank_eq]
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · have hfnl : N.IsNonloop f := (N.not_isLoop_iff).mp hnl
    have henl' : M.IsNonloop e := (M.not_isLoop_iff).mp henl
    rw [hfnl.contractElem_indep_iff] at hI
    rw [henl'.contractElem_indep_iff]
    let I' : Set N.E :=
        insert (φ ⟨e, he⟩) ((fun y : (N ／ {f}).E ↦ (⟨y.val, y.property.1⟩ : N.E)) '' I)
    have hI' : N.Indep ((↑) '' I') := by
      convert hI.2 using 1
      ext y
      simp only [I', mem_image, mem_insert_iff]
      constructor
      · rintro ⟨a, rfl | ⟨w, hwI, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w, hwI, rfl⟩
      · rintro (rfl | ⟨w, hwI, rfl⟩)
        · exact ⟨φ ⟨e, he⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨w.val, w.property.1⟩, Or.inr ⟨w, hwI, rfl⟩, rfl⟩
    have hM := hφ.1 I' hI'
    have himg : insert e ((↑) '' (ψ.symm '' I) : Set α) = (↑) '' (φ.symm '' I') := by
      ext x
      simp only [mem_insert_iff, mem_image, I', ψ, sdiffSingletonEquiv]
      constructor
      · rintro (hxe | ⟨a, ⟨w, hwI, rfl⟩, rfl⟩)
        · exact ⟨φ.symm (φ ⟨e, he⟩), ⟨φ ⟨e, he⟩, Or.inl rfl, rfl⟩,
            (congrArg Subtype.val (φ.symm_apply_apply ⟨e, he⟩)).trans hxe.symm⟩
        · exact ⟨φ.symm ⟨w.val, w.property.1⟩, ⟨⟨w.val, w.property.1⟩, Or.inr ⟨w, hwI, rfl⟩, rfl⟩,
            rfl⟩
      · rintro ⟨a, ⟨u, hcase, rfl⟩, rfl⟩
        rcases hcase with hyeq | ⟨w, hwI, rfl⟩
        · exact Or.inl (by rw [hyeq]; exact congrArg Subtype.val (φ.symm_apply_apply ⟨e, he⟩))
        · have hne : (φ.symm ⟨w.val, w.property.1⟩).val ≠ e := fun hxe ↦ by
            have h1 : (⟨w.val, w.property.1⟩ : N.E) = φ ⟨e, he⟩ :=
              φ.symm.injective (Subtype.ext (hxe.trans
                (congrArg Subtype.val (φ.symm_apply_apply ⟨e, he⟩)).symm))
            exact w.property.2 (congrArg Subtype.val h1)
          exact Or.inr ⟨⟨(φ.symm ⟨w.val, w.property.1⟩).val,
              (φ.symm ⟨w.val, w.property.1⟩).property, hne⟩,
            ⟨w, hwI, rfl⟩, rfl⟩
    refine ⟨fun hemem ↦ ?_, ?_⟩
    · rcases hemem with ⟨_, ⟨w, _, rfl⟩, hye⟩
      exact (ψ.symm w).property.2 hye
    · rwa [himg]
  · have hfnl : N.IsNonloop f := (N.not_isLoop_iff).mp hnl
    have henl' : M.IsNonloop e := (M.not_isLoop_iff).mp henl
    have h1 := henl'.contractElem_rank_add_one_eq
    have h2 := hfnl.contractElem_rank_add_one_eq
    change (N ／ {(φ ⟨e, he⟩ : β)}).rank + 1 = N.rank at h2
    have hrkEq : M.rank = N.rank := ((isRankPreservingWeakMap_iff_rank_eq φ).mp hφ).2
    omega

/-- Set-level reformulation of `Matroid.whitneySecond`: `M.whitneySecond k` equals the number of
flats `F : Set α` of `M` having rank `k`. -/
theorem whitneySecond_eq_ncard_isFlat (M : Matroid α) (k : ℕ) :
    M.whitneySecond k = {F : Set α | M.IsFlat F ∧ M.rk F = k}.ncard := by
  rw [whitneySecond_def]
  have hbij : BijOn (fun F : M.Flat ↦ (F : Set α))
      {F : M.Flat | M.rk (F : Set α) = k} {F : Set α | M.IsFlat F ∧ M.rk F = k} :=
    ⟨fun F hF ↦ ⟨F.isFlat, hF⟩, SetLike.coe_injective.injOn,
      fun F ⟨hF, hrk⟩ ↦ ⟨⟨F, hF⟩, hrk, rfl⟩⟩
  exact hbij.ncard_eq

/-- **Kung–Nguyen Inequality (Proposition 9.3.3)**: if there is a rank-preserving weak map from
`M` to `N` between finite matroids, then `W_k(M) ≥ W_k(N)` for every `k : ℕ`. -/
theorem HasRankPreservingWeakMap.whitneySecond_ge [M.Finite] [N.Finite]
    (h : M.HasRankPreservingWeakMap N) (k : ℕ) :
    N.whitneySecond k ≤ M.whitneySecond k := by
  rw [whitneySecond_eq_ncard_isFlat, whitneySecond_eq_ncard_isFlat]
  obtain ⟨φ, hφ⟩ := h
  classical
  let SN : Set (Set β) := {F : Set β | N.IsFlat F ∧ N.rk F = k}
  let SM : Set (Set α) := {F : Set α | M.IsFlat F ∧ M.rk F = k}
  have hSMfin : SM.Finite := (M.ground_finite.powerset).subset fun F hF ↦ hF.1.subset_ground
  have hex : ∀ F : Set β, F ∈ SN →
      ∃ B : Set N.E, ((↑) '' B : Set β) ⊆ F ∧ N.IsBasis ((↑) '' B) F := by
    intro F hF
    obtain ⟨I, hI⟩ := N.exists_isBasis F hF.1.subset_ground
    have hIsub : I ⊆ N.E := hI.subset.trans hF.1.subset_ground
    refine ⟨{x : N.E | (x : β) ∈ I}, ?_, ?_⟩
    · rw [coe_image_setOf_mem_eq hIsub]
      exact hI.subset
    · rwa [coe_image_setOf_mem_eq hIsub]
  choose B hBsub hBbasis using hex
  let emb : ∀ F : Set β, F ∈ SN → Set α :=
    fun F hF ↦ M.closure ((↑) '' (φ.symm '' B F hF))
  have hmaps : MapsTo (fun F : Set β ↦ if hF : F ∈ SN then emb F hF else ∅) SN SM := by
    intro F hF
    simp only [hF, ↓reduceDIte]
    refine ⟨M.isFlat_closure _, ?_⟩
    rw [rk_closure_eq]
    have hMind : M.Indep ((↑) '' (φ.symm '' B F hF)) := hφ.1 _ (hBbasis F hF).indep
    calc
      M.rk ((↑) '' (φ.symm '' B F hF)) = ((↑) '' (φ.symm '' B F hF) : Set α).ncard :=
        hMind.rk_eq_ncard
      _ = (φ.symm '' B F hF).ncard := ncard_image_of_injective _ Subtype.val_injective
      _ = (B F hF).ncard := ncard_image_of_injective _ φ.symm.injective
      _ = ((↑) '' B F hF : Set β).ncard :=
        (ncard_image_of_injective _ Subtype.val_injective).symm
      _ = N.rk F := (hBbasis F hF).rk_eq_ncard.symm
      _ = k := hF.2
  have hinj : InjOn (fun F : Set β ↦ if hF : F ∈ SN then emb F hF else ∅) SN := by
    intro F₁ hF₁ F₂ hF₂ heq
    simp only [hF₁, hF₂, ↓reduceDIte] at heq
    let S₁ : Set M.E := φ.symm '' B F₁ hF₁
    let S₂ : Set M.E := φ.symm '' B F₂ hF₂
    have hS₁ind : M.Indep ((↑) '' S₁) := hφ.1 _ (hBbasis F₁ hF₁).indep
    have hS₂ind : M.Indep ((↑) '' S₂) := hφ.1 _ (hBbasis F₂ hF₂).indep
    have hS₁rk : M.rk ((↑) '' S₁) = k := by
      calc
        M.rk ((↑) '' S₁) = ((↑) '' S₁ : Set α).ncard := hS₁ind.rk_eq_ncard
        _ = S₁.ncard := ncard_image_of_injective _ Subtype.val_injective
        _ = (B F₁ hF₁).ncard := ncard_image_of_injective _ φ.symm.injective
        _ = ((↑) '' B F₁ hF₁ : Set β).ncard :=
          (ncard_image_of_injective _ Subtype.val_injective).symm
        _ = N.rk F₁ := (hBbasis F₁ hF₁).rk_eq_ncard.symm
        _ = k := hF₁.2
    have hS₂sub_cl : ((↑) '' S₂ : Set α) ⊆ M.closure ((↑) '' S₁) := by
      calc
        ((↑) '' S₂ : Set α) ⊆ M.closure ((↑) '' S₂) :=
          M.subset_closure _ (Subtype.coe_image_subset M.E S₂)
        _ = M.closure ((↑) '' S₁) := heq.symm
    have hMrkUnion : M.rk ((↑) '' (S₁ ∪ S₂)) = k := by
      apply le_antisymm
      · calc
          M.rk ((↑) '' (S₁ ∪ S₂)) ≤ M.rk (M.closure ((↑) '' S₁)) := by
            refine M.rk_mono ?_
            rw [image_union]
            exact union_subset (M.subset_closure _ (Subtype.coe_image_subset M.E S₁)) hS₂sub_cl
          _ = M.rk ((↑) '' S₁) := M.rk_closure_eq _
          _ = k := hS₁rk
      · rw [← hS₁rk]
        exact M.rk_mono (image_mono subset_union_left)
    have hNrkUnion : N.rk ((↑) '' (B F₁ hF₁ ∪ B F₂ hF₂)) ≤ k := by
      have h1 := hφ.1.rk_le (S₁ ∪ S₂)
      have himg : φ '' (S₁ ∪ S₂) = B F₁ hF₁ ∪ B F₂ hF₂ := by
        simp [S₁, S₂, image_union, Equiv.image_symm_image]
      rw [himg, hMrkUnion] at h1
      exact h1
    have hB₁_eq_F₁ : N.closure ((↑) '' B F₁ hF₁) = F₁ :=
      (hBbasis F₁ hF₁).closure_eq_closure.trans hF₁.1.closure
    have hB₂_eq_F₂ : N.closure ((↑) '' B F₂ hF₂) = F₂ :=
      (hBbasis F₂ hF₂).closure_eq_closure.trans hF₂.1.closure
    have hB₂subF₁ : ((↑) '' B F₂ hF₂ : Set β) ⊆ F₁ := by
      rw [← hB₁_eq_F₁]
      intro y hy
      rw [mem_closure_iff_rk_insert_eq (RankFinite.isRkFinite _)
        (Subtype.coe_image_subset N.E _ hy)]
      apply le_antisymm
      · have hle1 : N.rk (insert y ((↑) '' B F₁ hF₁)) ≤
            N.rk ((↑) '' (B F₁ hF₁ ∪ B F₂ hF₂)) := by
          refine N.rk_mono ?_
          rw [image_union]
          exact insert_subset (Or.inr hy) subset_union_left
        have hB₁rk : N.rk ((↑) '' B F₁ hF₁) = k := by
          rw [(hBbasis F₁ hF₁).indep.rk_eq_ncard, ← (hBbasis F₁ hF₁).rk_eq_ncard, hF₁.2]
        omega
      · exact N.rk_mono (subset_insert _ _)
    have hF₂leF₁ : F₂ ⊆ F₁ := by
      rw [← hB₂_eq_F₂]
      exact (N.closure_subset_closure hB₂subF₁).trans_eq hF₁.1.closure
    have hB₁subF₂ : ((↑) '' B F₁ hF₁ : Set β) ⊆ F₂ := by
      rw [← hB₂_eq_F₂]
      intro y hy
      rw [mem_closure_iff_rk_insert_eq (RankFinite.isRkFinite _)
        (Subtype.coe_image_subset N.E _ hy)]
      apply le_antisymm
      · have hle1 : N.rk (insert y ((↑) '' B F₂ hF₂)) ≤
            N.rk ((↑) '' (B F₁ hF₁ ∪ B F₂ hF₂)) := by
          refine N.rk_mono ?_
          rw [image_union]
          exact insert_subset (Or.inl hy) subset_union_right
        have hB₂rk : N.rk ((↑) '' B F₂ hF₂) = k := by
          rw [(hBbasis F₂ hF₂).indep.rk_eq_ncard, ← (hBbasis F₂ hF₂).rk_eq_ncard, hF₂.2]
        omega
      · exact N.rk_mono (subset_insert _ _)
    have hF₁leF₂ : F₁ ⊆ F₂ := by
      rw [← hB₁_eq_F₁]
      exact (N.closure_subset_closure hB₁subF₂).trans_eq hF₂.1.closure
    exact Subset.antisymm hF₁leF₂ hF₂leF₁
  exact ncard_le_ncard_of_injOn (fun F ↦ if hF : F ∈ SN then emb F hF else ∅) hmaps hinj hSMfin

/-- Non-vacuity witness: `unif 1 2` admits a rank-preserving weak map onto
`(freeOn {0}).disjointSum (loopyOn {1})`, whereas the two matroids are not isomorphic. -/
theorem exists_hasRankPreservingWeakMap_not_isIso :
    ∃ (M N : Matroid (Fin 2)),
      M.Finite ∧ N.Finite ∧ M.HasRankPreservingWeakMap N ∧ ¬ M.IsIso N := by
  let M : Matroid (Fin 2) := unif 1 2
  have hdisj : Disjoint ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) := by simp
  let N : Matroid (Fin 2) := (freeOn ({0} : Set (Fin 2))).disjointSum
    (loopyOn ({1} : Set (Fin 2))) hdisj
  have hME : M.E = univ := unif_ground 1 2
  have hNE : N.E = univ := by
    have h1 := Matroid.disjointSum_ground_eq (M := freeOn ({0} : Set (Fin 2)))
      (N := loopyOn ({1} : Set (Fin 2))) (h := hdisj)
    rw [freeOn_ground, loopyOn_ground] at h1
    change _ = univ
    rw [h1]
    ext x
    fin_cases x <;> simp
  let φ : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨x.val, hNE ▸ mem_univ x.val⟩
      invFun := fun y ↦ ⟨y.val, hME ▸ mem_univ y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hMrk : M.rank = 1 := by rw [unif_rank_eq]; decide
  have hNrk : N.rank = 1 := by
    have h1 := Matroid.disjointSum_rank (freeOn ({0} : Set (Fin 2)))
      (loopyOn ({1} : Set (Fin 2))) hdisj
    have hr1 : (freeOn ({0} : Set (Fin 2))).rank = 1 := by
      rw [rank_def, eRank_freeOn, encard_singleton]; decide
    have hr2 : (loopyOn ({1} : Set (Fin 2))).rank = 0 := by
      rw [rank_def, eRank_loopyOn]; simp
    change _ = 1
    rw [h1, hr1, hr2]
  refine ⟨M, N, inferInstance, inferInstance, ⟨φ, ?_⟩, ?_⟩
  · rw [isRankPreservingWeakMap_iff_rank_eq]
    refine ⟨fun I hI ↦ ?_, hMrk.trans hNrk.symm⟩
    have hI' : N.Indep ((↑) '' I) := hI
    have hIcard : ((↑) '' (φ.symm '' I) : Set (Fin 2)).encard ≤ 1 := by
      have h1 : ((↑) '' I : Set (Fin 2)).ncard ≤ N.rank := by
        rw [← hI'.rk_eq_ncard]
        exact N.rk_le_rank _
      rw [hNrk] at h1
      have hfin : ((↑) '' I : Set (Fin 2)).Finite := Set.toFinite _
      have henc : ((↑) '' I : Set (Fin 2)).encard ≤ 1 := by
        rw [← hfin.cast_ncard_eq]
        exact Nat.cast_le.mpr h1
      convert henc using 2
      ext x
      simp only [mem_image]
      exact ⟨fun ⟨a, ⟨b, hbI, hba⟩, hax⟩ ↦ ⟨b, hbI, (congrArg Subtype.val hba).trans hax⟩,
        fun ⟨b, hbI, hbx⟩ ↦ ⟨φ.symm b, ⟨b, hbI, rfl⟩, hbx⟩⟩
    exact unif_indep_iff.mpr hIcard
  · rintro ⟨e⟩
    have hNnotInd : ¬ N.Indep {1} := by
      intro hind
      have h1 := Matroid.disjointSum_indep_iff.mp hind
      have h2 := h1.2.1
      rw [loopyOn_indep_iff, loopyOn_ground] at h2
      have h1mem : (1 : Fin 2) ∈ ({1} : Set (Fin 2)) ∩ {1} := by simp
      rw [h2] at h1mem
      exact h1mem
    have hMind : M.Indep {((e.toEquiv.symm ⟨1, hNE ▸ mem_univ 1⟩) : Fin 2)} := by
      rw [unif_indep_iff, encard_singleton]
      decide
    have hNind : N.Indep {1} := by
      have himg : e.image {((e.toEquiv.symm ⟨1, hNE ▸ mem_univ 1⟩) : Fin 2)} = {1} := by
        ext x
        simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨a, ⟨b, hb, hba⟩, rfl⟩
          have hb' : b = e.toEquiv.symm ⟨1, hNE ▸ mem_univ 1⟩ := Subtype.ext hb
          rw [← hba, hb', e.toEquiv.apply_symm_apply]
        · rintro rfl
          exact ⟨⟨1, hNE ▸ mem_univ 1⟩, ⟨e.toEquiv.symm ⟨1, hNE ▸ mem_univ 1⟩, rfl,
            e.toEquiv.apply_symm_apply _⟩, rfl⟩
      rw [← himg]
      exact (e.indep_image_iff (singleton_subset_iff.mpr
        (e.toEquiv.symm ⟨1, hNE ▸ mem_univ 1⟩).property)).mpr hMind
    exact hNnotInd hNind

end WeakMap

end Matroid
