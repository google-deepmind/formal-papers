module

public import PaperLib.Algebra.GraphAlgebra.GraphMonoid
public import PaperLib.GroupTheory.GeometricGroupTheory.QuiverQuotient
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Spider Products, Unfolding Forests, and Graph-Monoid Almost Isomorphisms

This module develops prefix-closed quiver subsets, almost isomorphism of quivers and unfolding
trees, multi-component and single-component spider products, unfolding forests, and the
graph-monoid sufficiency theorem for almost-isomorphic spider unfolding trees:

1. **Prefix-closed subsets and almost isomorphism (`Quiver.IsPrefixClosed`,
   `Quiver.AlmostIsomorphic`, `Quiver.AlmostIsomorphicUnfoldingTrees`)**: equivalence relation
   of quiver isomorphism after deleting finite prefix-closed vertex subsets (`refl`, `symm`,
   `trans`, `ofEquiv`, `ofRootedEquiv`, `ofNecQuotient`).
2. **Disjoint unions, spider products, and unfolding forests (`Quiver.DisjointUnionQuiver`,
   `Quiver.MultiSpiderGraph`, `Quiver.SpiderGraph`, `Quiver.UnfoldingForest`)**: disjoint-union
   quivers, multi-component and single-component spider graphs, and root-deletion decompositions.
3. **Graph-monoid almost-isomorphism sufficiency
   (`Quiver.almostIsomorphic_unfoldingForest_of_graphMonoid_eq`,
   `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_of_graphMonoid_eq`)**: equal sums in
   `Quiver.GraphMonoid V` induce almost-isomorphic unfolding forests and spider unfolding trees.

## Main declarations
* `Quiver.IsPrefixClosed`, `Quiver.AlmostIsomorphic`, `Quiver.AlmostIsomorphicUnfoldingTrees`.
* `Quiver.DisjointUnionQuiver`, `Quiver.MultiSpiderGraph`, `Quiver.SpiderGraph`,
  `Quiver.MultiSpiderGraph.oneEquivSpiderGraph`, `Quiver.UnfoldingForest`.
* `Quiver.unfoldingComplRootEquiv`, `Quiver.unfoldingComplRootSpiderGraphEquiv`,
  `Quiver.unfoldingComplRootMultiSpiderGraphEquiv`,
  `Quiver.almostIsomorphic_unfoldingForest_of_graphMonoid_eq`,
  `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_of_graphMonoid_eq`.

## Source notes
None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

public section

universe u u₁ u₂ u₃ v v₁ v₂ v₃ w w₁ w₂

namespace Quiver

/-! ### 1. Prefix-Closed Subsets and Almost Isomorphism of Quivers -/

section AlmostIsomorphism

/-- A finite vertex subset `K : Finset V` is *prefix-closed* if every source of an arrow ending
in `K` also belongs to `K`. -/
@[expose] def IsPrefixClosed {V : Type u} [Quiver.{v} V] (K : Finset V) : Prop :=
  ∀ ⦃u w : V⦄, Nonempty (u ⟶ w) → w ∈ K → u ∈ K

/-- Definitional unfolding of `Quiver.IsPrefixClosed`. -/
lemma isPrefixClosed_def {V : Type u} [Quiver.{v} V] (K : Finset V) :
    IsPrefixClosed K = ∀ ⦃u w : V⦄, Nonempty (u ⟶ w) → w ∈ K → u ∈ K := rfl

/-- Characterization of `Quiver.IsPrefixClosed`. -/
@[simp, grind =] lemma isPrefixClosed_iff {V : Type u} [Quiver.{v} V] (K : Finset V) :
    IsPrefixClosed K ↔ ∀ ⦃u w : V⦄, Nonempty (u ⟶ w) → w ∈ K → u ∈ K := Iff.rfl

/-- The empty finset is prefix-closed. -/
theorem isPrefixClosed_empty {V : Type u} [Quiver.{v} V] :
    IsPrefixClosed (∅ : Finset V) := fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim

/-- The union of two prefix-closed finsets is prefix-closed. -/
theorem isPrefixClosed_union {V : Type u} [Quiver.{v} V] [DecidableEq V]
    {K₁ K₂ : Finset V} (h₁ : IsPrefixClosed K₁) (h₂ : IsPrefixClosed K₂) :
    IsPrefixClosed (K₁ ∪ K₂) := fun _ _ e hw ↦ by
  rcases Finset.mem_union.mp hw with hw₁ | hw₂
  · exact Finset.mem_union_left _ (h₁ e hw₁)
  · exact Finset.mem_union_right _ (h₂ e hw₂)

/-- Two quivers `T₁` and `T₂` are *almost isomorphic* if there exist finite prefix-closed vertex
subsets `K₁ : Finset T₁` and `K₂ : Finset T₂` whose complement subquivers are quiver-isomorphic. -/
@[expose] def AlmostIsomorphic (T₁ : Type u₁) (T₂ : Type u₂)
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] : Prop :=
  ∃ (K₁ : Finset T₁) (K₂ : Finset T₂),
    IsPrefixClosed K₁ ∧ IsPrefixClosed K₂ ∧
      Nonempty (Quiver.Equiv (ComplSubquiver (K₁ : Set T₁)) (ComplSubquiver (K₂ : Set T₂)))

/-- Definitional unfolding of `Quiver.AlmostIsomorphic`. -/
lemma almostIsomorphic_def (T₁ : Type u₁) (T₂ : Type u₂)
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] :
    AlmostIsomorphic T₁ T₂ =
      ∃ (K₁ : Finset T₁) (K₂ : Finset T₂),
        IsPrefixClosed K₁ ∧ IsPrefixClosed K₂ ∧
          Nonempty (Quiver.Equiv (ComplSubquiver (K₁ : Set T₁)) (ComplSubquiver (K₂ : Set T₂))) :=
  rfl

/-- Characterization of `Quiver.AlmostIsomorphic`. -/
@[simp] lemma almostIsomorphic_iff (T₁ : Type u₁) (T₂ : Type u₂)
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] :
    AlmostIsomorphic T₁ T₂ ↔
      ∃ (K₁ : Finset T₁) (K₂ : Finset T₂),
        IsPrefixClosed K₁ ∧ IsPrefixClosed K₂ ∧
          Nonempty (Quiver.Equiv (ComplSubquiver (K₁ : Set T₁)) (ComplSubquiver (K₂ : Set T₂))) :=
  Iff.rfl

private def complEmptyEquiv (T : Type u) [Quiver.{v} T] :
    Quiver.Equiv (ComplSubquiver ((∅ : Finset T) : Set T)) T where
  objEquiv :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := _root_.Equiv.refl _

/-- Restrict a quiver isomorphism `e : Quiver.Equiv A B` to the complements of `{a}` and
`{e.objEquiv a}`. -/
@[expose] def Equiv.complSingleton {A : Type u₁} {B : Type u₂} [Quiver.{v₁} A] [Quiver.{v₂} B]
    (e : Quiver.Equiv A B) (a : A) :
    Quiver.Equiv (ComplSubquiver ({a} : Set A)) (ComplSubquiver ({e.objEquiv a} : Set B)) where
  objEquiv :=
    { toFun := fun x ↦ ⟨e.objEquiv x.val, fun h ↦ x.property (e.objEquiv.injective h)⟩
      invFun := fun y ↦ ⟨e.objEquiv.symm y.val, fun h ↦ y.property (by
        simp only [Set.mem_singleton_iff] at h ⊢
        exact e.objEquiv.symm_apply_eq.mp h)⟩
      left_inv := fun x ↦ Subtype.ext (e.objEquiv.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.objEquiv.apply_symm_apply y.val) }
  homEquiv := e.homEquiv

/-- Underlying vertex action of `Equiv.complSingleton`. -/
@[simp] theorem Equiv.complSingleton_objEquiv_apply_coe {A : Type u₁} {B : Type u₂}
    [Quiver.{v₁} A] [Quiver.{v₂} B] (e : Quiver.Equiv A B) (a : A)
    (x : ComplSubquiver ({a} : Set A)) :
    ((Equiv.complSingleton e a).objEquiv x).val = e.objEquiv x.val := rfl

/-- Almost isomorphism of quivers is reflexive. -/
theorem AlmostIsomorphic.refl (T : Type u) [Quiver.{v} T] :
    AlmostIsomorphic T T :=
  ⟨∅, ∅, isPrefixClosed_empty, isPrefixClosed_empty, ⟨Quiver.Equiv.refl _⟩⟩

/-- Almost isomorphism of quivers is symmetric. -/
theorem AlmostIsomorphic.symm {T₁ : Type u₁} {T₂ : Type u₂}
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] (h : AlmostIsomorphic T₁ T₂) :
    AlmostIsomorphic T₂ T₁ :=
  let ⟨K₁, K₂, hK₁, hK₂, ⟨e⟩⟩ := h
  ⟨K₂, K₁, hK₂, hK₁, ⟨e.symm⟩⟩

/-- Any quiver isomorphism induces an almost isomorphism. -/
theorem AlmostIsomorphic.ofEquiv {T₁ : Type u₁} {T₂ : Type u₂}
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] (e : Quiver.Equiv T₁ T₂) :
    AlmostIsomorphic T₁ T₂ :=
  ⟨∅, ∅, isPrefixClosed_empty, isPrefixClosed_empty,
    ⟨((complEmptyEquiv T₁).comp e).comp (complEmptyEquiv T₂).symm⟩⟩

/-- Almost isomorphism of quivers is transitive. -/
theorem AlmostIsomorphic.trans {T₁ : Type u₁} {T₂ : Type u₂} {T₃ : Type u₃}
    [Quiver.{v₁} T₁] [Quiver.{v₂} T₂] [Quiver.{v₃} T₃]
    (h₁₂ : AlmostIsomorphic T₁ T₂) (h₂₃ : AlmostIsomorphic T₂ T₃) :
    AlmostIsomorphic T₁ T₃ := by
  classical
  obtain ⟨K₁, K₂, hK₁, hK₂, ⟨e₁⟩⟩ := h₁₂
  obtain ⟨K₂', K₃, hK₂', hK₃, ⟨e₂⟩⟩ := h₂₃
  let S₁ : Finset (ComplSubquiver (K₂ : Set T₂)) :=
    K₂'.subtype fun b ↦ b ∉ (K₂ : Set T₂)
  let A₁ : Finset T₁ := S₁.image fun b ↦ (e₁.objEquiv.symm b).val
  let S₃ : Finset (ComplSubquiver (K₂' : Set T₂)) :=
    K₂.subtype fun b ↦ b ∉ (K₂' : Set T₂)
  let A₃ : Finset T₃ := S₃.image fun b ↦ (e₂.objEquiv b).val
  let K₁' := K₁ ∪ A₁
  let K₃' := K₃ ∪ A₃
  have hmemS₁ (b : ComplSubquiver (K₂ : Set T₂)) : b ∈ S₁ ↔ b.val ∈ K₂' := by simp [S₁]
  have hmemS₃ (b : ComplSubquiver (K₂' : Set T₂)) : b ∈ S₃ ↔ b.val ∈ K₂ := by simp [S₃]
  have hmemA₁ (x : T₁) (hx : x ∉ (K₁ : Set T₁)) :
      x ∈ K₁' ↔ (e₁.objEquiv ⟨x, hx⟩).val ∈ K₂' := by
    simp only [K₁', Finset.mem_union]
    refine ⟨?_, fun hm ↦ Or.inr (Finset.mem_image.mpr ⟨e₁.objEquiv ⟨x, hx⟩,
      (hmemS₁ _).mpr hm, congrArg Subtype.val (e₁.objEquiv.symm_apply_apply _)⟩)⟩
    rintro (hx1 | hxA)
    · exact (hx (Finset.mem_coe.mpr hx1)).elim
    · obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp hxA
      have heq : (⟨x, hx⟩ : ComplSubquiver (K₁ : Set T₁)) = e₁.objEquiv.symm b :=
        Subtype.ext hbeq.symm
      have happ : e₁.objEquiv ⟨x, hx⟩ = b :=
        (congrArg e₁.objEquiv heq).trans (e₁.objEquiv.apply_symm_apply b)
      exact happ ▸ (hmemS₁ b).mp hbS
  have hmemA₃ (z : T₃) (hz : z ∉ (K₃ : Set T₃)) :
      z ∈ K₃' ↔ (e₂.objEquiv.symm ⟨z, hz⟩).val ∈ K₂ := by
    simp only [K₃', Finset.mem_union]
    refine ⟨?_, fun hm ↦ Or.inr (Finset.mem_image.mpr ⟨e₂.objEquiv.symm ⟨z, hz⟩,
      (hmemS₃ _).mpr hm, congrArg Subtype.val (e₂.objEquiv.apply_symm_apply _)⟩)⟩
    rintro (hz3 | hzA)
    · exact (hz (Finset.mem_coe.mpr hz3)).elim
    · obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp hzA
      have heq : (⟨z, hz⟩ : ComplSubquiver (K₃ : Set T₃)) = e₂.objEquiv b :=
        Subtype.ext hbeq.symm
      have happ : e₂.objEquiv.symm ⟨z, hz⟩ = b :=
        (congrArg e₂.objEquiv.symm heq).trans (e₂.objEquiv.symm_apply_apply b)
      exact happ ▸ (hmemS₃ b).mp hbS
  have hpc₁ : IsPrefixClosed K₁' := fun {u w} ⟨f⟩ hw ↦ by
    by_cases hu : u ∈ K₁
    · exact Finset.mem_union_left _ hu
    · have hu_coe : u ∉ (K₁ : Set T₁) := hu
      by_cases hw1 : w ∈ K₁
      · exact (hu (hK₁ ⟨f⟩ hw1)).elim
      · have hw_coe : w ∉ (K₁ : Set T₁) := hw1
        have he_mid : Nonempty ((e₁.objEquiv ⟨u, hu_coe⟩).val ⟶ (e₁.objEquiv ⟨w, hw_coe⟩).val) :=
          ⟨e₁.homEquiv (f : (⟨u, hu_coe⟩ : ComplSubquiver (K₁ : Set T₁)) ⟶ ⟨w, hw_coe⟩)⟩
        exact (hmemA₁ u hu_coe).mpr (hK₂' he_mid ((hmemA₁ w hw_coe).mp hw))
  have hpc₃ : IsPrefixClosed K₃' := fun {u w} ⟨f⟩ hw ↦ by
    by_cases hu : u ∈ K₃
    · exact Finset.mem_union_left _ hu
    · have hu_coe : u ∉ (K₃ : Set T₃) := hu
      by_cases hw3 : w ∈ K₃
      · exact (hu (hK₃ ⟨f⟩ hw3)).elim
      · have hw_coe : w ∉ (K₃ : Set T₃) := hw3
        have hf' : e₂.objEquiv (e₂.objEquiv.symm ⟨u, hu_coe⟩) ⟶
            e₂.objEquiv (e₂.objEquiv.symm ⟨w, hw_coe⟩) :=
          homOfEq f
            (Subtype.ext (congrArg Subtype.val (e₂.objEquiv.apply_symm_apply ⟨u, hu_coe⟩))).symm
            (Subtype.ext (congrArg Subtype.val (e₂.objEquiv.apply_symm_apply ⟨w, hw_coe⟩))).symm
        exact (hmemA₃ u hu_coe).mpr (hK₂ ⟨e₂.homEquiv.symm hf'⟩ ((hmemA₃ w hw_coe).mp hw))
  let f₁ (x : ComplSubquiver (K₁' : Set T₁)) :
      ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂) :=
    have hx₁ : x.val ∉ (K₁ : Set T₁) := fun h ↦ x.property (Finset.mem_union_left _ h)
    let y := e₁.objEquiv ⟨x.val, hx₁⟩
    ⟨y.val, fun hy ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy2 | hy2'
      · exact y.property hy2
      · exact x.property ((hmemA₁ x.val hx₁).mpr hy2')⟩
  let g₁ (y : ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂)) :
      ComplSubquiver (K₁' : Set T₁) :=
    have hy₂ : y.val ∉ (K₂ : Set T₂) := fun h ↦ y.property (Finset.mem_union_left _ h)
    let x := e₁.objEquiv.symm ⟨y.val, hy₂⟩
    ⟨x.val, fun hx ↦ by
      have hx' := (hmemA₁ x.val x.property).mp hx
      have heq : (e₁.objEquiv x).val = y.val :=
        congrArg Subtype.val (e₁.objEquiv.apply_symm_apply ⟨y.val, hy₂⟩)
      rw [heq] at hx'
      exact y.property (Finset.mem_union_right _ hx')⟩
  let eL : Quiver.Equiv (ComplSubquiver (K₁' : Set T₁))
      (ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂)) :=
    { objEquiv :=
        { toFun := f₁
          invFun := g₁
          left_inv := fun x ↦ Subtype.ext <| by
            have h :
                e₁.objEquiv.symm ⟨(f₁ x).val, fun h ↦ (f₁ x).property (Finset.mem_union_left _ h)⟩ =
                e₁.objEquiv.symm
                  (e₁.objEquiv ⟨x.val, fun h ↦ x.property (Finset.mem_union_left _ h)⟩) :=
              congrArg e₁.objEquiv.symm (Subtype.ext rfl)
            exact (congrArg Subtype.val h).trans
              (congrArg Subtype.val (e₁.objEquiv.symm_apply_apply _))
          right_inv := fun y ↦ Subtype.ext <| by
            have h :
                e₁.objEquiv ⟨(g₁ y).val, fun h ↦ (g₁ y).property (Finset.mem_union_left _ h)⟩ =
                e₁.objEquiv
                  (e₁.objEquiv.symm ⟨y.val, fun h ↦ y.property (Finset.mem_union_left _ h)⟩) :=
              congrArg e₁.objEquiv (Subtype.ext rfl)
            exact (congrArg Subtype.val h).trans
              (congrArg Subtype.val (e₁.objEquiv.apply_symm_apply _)) }
      homEquiv := fun {a b} ↦
        e₁.homEquiv (a := ⟨a.val, fun h ↦ a.property (Finset.mem_union_left _ h)⟩)
          (b := ⟨b.val, fun h ↦ b.property (Finset.mem_union_left _ h)⟩) }
  let f₂ (y : ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂)) :
      ComplSubquiver (K₃' : Set T₃) :=
    have hy₂' : y.val ∉ (K₂' : Set T₂) := fun h ↦ y.property (Finset.mem_union_right _ h)
    let z := e₂.objEquiv ⟨y.val, hy₂'⟩
    ⟨z.val, fun hz ↦ by
      have hz' := (hmemA₃ z.val (fun hz3 ↦ z.property hz3)).mp hz
      have heq : (e₂.objEquiv.symm z).val = y.val :=
        congrArg Subtype.val (e₂.objEquiv.symm_apply_apply ⟨y.val, hy₂'⟩)
      rw [heq] at hz'
      exact y.property (Finset.mem_union_left _ hz')⟩
  let g₂ (z : ComplSubquiver (K₃' : Set T₃)) :
      ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂) :=
    have hz₃ : z.val ∉ (K₃ : Set T₃) := fun h ↦ z.property (Finset.mem_union_left _ h)
    let y := e₂.objEquiv.symm ⟨z.val, hz₃⟩
    ⟨y.val, fun hy ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy2 | hy2'
      · exact z.property ((hmemA₃ z.val hz₃).mpr hy2)
      · exact y.property hy2'⟩
  let eR : Quiver.Equiv (ComplSubquiver ((K₂ ∪ K₂' : Finset T₂) : Set T₂))
      (ComplSubquiver (K₃' : Set T₃)) :=
    { objEquiv :=
        { toFun := f₂
          invFun := g₂
          left_inv := fun y ↦ Subtype.ext <| by
            have h :
                e₂.objEquiv.symm ⟨(f₂ y).val, fun h ↦ (f₂ y).property (Finset.mem_union_left _ h)⟩ =
                e₂.objEquiv.symm
                  (e₂.objEquiv ⟨y.val, fun h ↦ y.property (Finset.mem_union_right _ h)⟩) :=
              congrArg e₂.objEquiv.symm (Subtype.ext rfl)
            exact (congrArg Subtype.val h).trans
              (congrArg Subtype.val (e₂.objEquiv.symm_apply_apply _))
          right_inv := fun z ↦ Subtype.ext <| by
            have h :
                e₂.objEquiv ⟨(g₂ z).val, fun h ↦ (g₂ z).property (Finset.mem_union_right _ h)⟩ =
                e₂.objEquiv
                  (e₂.objEquiv.symm ⟨z.val, fun h ↦ z.property (Finset.mem_union_left _ h)⟩) :=
              congrArg e₂.objEquiv (Subtype.ext rfl)
            exact (congrArg Subtype.val h).trans
              (congrArg Subtype.val (e₂.objEquiv.apply_symm_apply _)) }
      homEquiv := fun {a b} ↦
        e₂.homEquiv (a := ⟨a.val, fun h ↦ a.property (Finset.mem_union_right _ h)⟩)
          (b := ⟨b.val, fun h ↦ b.property (Finset.mem_union_right _ h)⟩) }
  exact ⟨K₁', K₃', hpc₁, hpc₃, ⟨eL.comp eR⟩⟩

/-- Two rooted quivers `(V₁, R₁)` and `(V₂, R₂)` have *almost isomorphic unfolding trees* if
`AlmostIsomorphic (UnfoldingVertex R₁) (UnfoldingVertex R₂)` holds. -/
abbrev AlmostIsomorphicUnfoldingTrees {V₁ : Type u₁} {V₂ : Type u₂}
    [Quiver.{v₁} V₁] [Quiver.{v₂} V₂] (R₁ : V₁) (R₂ : V₂) : Prop :=
  AlmostIsomorphic (UnfoldingVertex R₁) (UnfoldingVertex R₂)

/-- Almost isomorphism of unfolding trees is reflexive. -/
theorem AlmostIsomorphicUnfoldingTrees.refl {V : Type u} [Quiver.{v} V] (R : V) :
    AlmostIsomorphicUnfoldingTrees R R :=
  AlmostIsomorphic.refl _

/-- Almost isomorphism of unfolding trees is symmetric. -/
theorem AlmostIsomorphicUnfoldingTrees.symm {V₁ : Type u₁} {V₂ : Type u₂}
    [Quiver.{v₁} V₁] [Quiver.{v₂} V₂] {R₁ : V₁} {R₂ : V₂}
    (h : AlmostIsomorphicUnfoldingTrees R₁ R₂) :
    AlmostIsomorphicUnfoldingTrees R₂ R₁ :=
  AlmostIsomorphic.symm h

/-- Almost isomorphism of unfolding trees is transitive. -/
theorem AlmostIsomorphicUnfoldingTrees.trans {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    [Quiver.{v₁} V₁] [Quiver.{v₂} V₂] [Quiver.{v₃} V₃] {R₁ : V₁} {R₂ : V₂} {R₃ : V₃}
    (h₁₂ : AlmostIsomorphicUnfoldingTrees R₁ R₂) (h₂₃ : AlmostIsomorphicUnfoldingTrees R₂ R₃) :
    AlmostIsomorphicUnfoldingTrees R₁ R₃ :=
  AlmostIsomorphic.trans h₁₂ h₂₃

/-- Rooted quiver isomorphisms induce almost isomorphisms of unfolding trees. -/
theorem AlmostIsomorphicUnfoldingTrees.ofRootedEquiv {V₁ : Type u₁} {V₂ : Type u₂}
    [Quiver.{v₁} V₁] [Quiver.{v₂} V₂] {R₁ : V₁} {R₂ : V₂} (e : RootedEquiv V₁ R₁ V₂ R₂) :
    AlmostIsomorphicUnfoldingTrees R₁ R₂ :=
  AlmostIsomorphic.ofEquiv (unfoldingEquivOfRootedEquiv e).toEquiv

/-- Quotienting by a non-edge-collapsing relation preserves the unfolding tree up to almost
isomorphism. -/
theorem AlmostIsomorphicUnfoldingTrees.ofNecQuotient {V : Type u} [Quiver.{v} V]
    (rel : NonEdgeCollapsingRel V) (R : V) :
    AlmostIsomorphicUnfoldingTrees R (NecQuotient.mk rel R) :=
  AlmostIsomorphic.ofEquiv (unfoldingEquivOfNecQuotient rel R).toEquiv

end AlmostIsomorphism

/-! ### 2. Disjoint Unions, Spider Products, and Unfolding Forests -/

section SpiderAndForests

/-- Disjoint union quiver `⨆ i : ι, G i` of an indexed family of quivers. -/
@[ext]
structure DisjointUnionQuiver {ι : Type w} (G : ι → Type u) : Type (max u w) where
  /-- Component index. -/
  idx : ι
  /-- Vertex inside component `idx`. -/
  val : G idx

namespace DisjointUnionQuiver

/-- `DecidableEq` instance on `DisjointUnionQuiver G`. -/
instance instDecidableEq {ι : Type w} {G : ι → Type u} [DecidableEq ι]
    [∀ i, DecidableEq (G i)] : DecidableEq (DisjointUnionQuiver G) := fun a b ↦ by
  rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    by_cases hxy : x = y
    · subst hxy; exact isTrue rfl
    · exact isFalse fun h ↦ hxy (eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h).2)
  · exact isFalse fun h ↦ hij (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h).1

/-- Quiver structure on `DisjointUnionQuiver G` with arrows only inside each component. -/
@[reducible] instance instQuiver {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)] :
    Quiver.{v} (DisjointUnionQuiver G) where
  Hom a b := Σ' h : a.idx = b.idx, (h ▸ a.val) ⟶ b.val

/-- Equivalence between `DisjointUnionQuiver G` and `Σ i : ι, G i`. -/
@[expose] def equivSigma {ι : Type w} (G : ι → Type u) : DisjointUnionQuiver G ≃ Σ i : ι, G i where
  toFun a := ⟨a.idx, a.val⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Evaluation of `DisjointUnionQuiver.equivSigma`. -/
@[simp] theorem equivSigma_apply {ι : Type w} (G : ι → Type u) (a : DisjointUnionQuiver G) :
    equivSigma G a = ⟨a.idx, a.val⟩ := rfl

/-- Finiteness of `DisjointUnionQuiver G` when `ι` and every `G i` are finite. -/
instance instFinite {ι : Type w} {G : ι → Type u} [Finite ι] [∀ i, Finite (G i)] :
    Finite (DisjointUnionQuiver G) :=
  Finite.of_equiv _ (equivSigma G).symm

/-- Finiteness of hom-types of `DisjointUnionQuiver G`. -/
instance instFiniteHom {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i (x y : G i), Finite (x ⟶ y)] (a b : DisjointUnionQuiver G) : Finite (a ⟶ b) :=
  Finite.instPSigma

/-- Diagonal arrow equivalence `(⟨i, x⟩ ⟶ ⟨i, y⟩) ≃ (x ⟶ y)` in `DisjointUnionQuiver G`. -/
@[expose] def homDiagEquiv {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) (x y : G i) :
    ((⟨i, x⟩ : DisjointUnionQuiver G) ⟶ ⟨i, y⟩) ≃ (x ⟶ y) where
  toFun | ⟨_, e⟩ => e
  invFun e := ⟨rfl, e⟩
  left_inv | ⟨_, _⟩ => rfl
  right_inv _ := rfl

/-- Evaluation of `DisjointUnionQuiver.homDiagEquiv`. -/
@[simp] theorem homDiagEquiv_apply {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) (x y : G i) (e : x ⟶ y) : homDiagEquiv G i x y ⟨rfl, e⟩ = e := rfl

/-- Off-diagonal arrow emptiness in `DisjointUnionQuiver G`. -/
theorem homOffDiagIsEmpty {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    {i j : ι} (hij : i ≠ j) (x : G i) (y : G j) :
    IsEmpty ((⟨i, x⟩ : DisjointUnionQuiver G) ⟶ ⟨j, y⟩) :=
  ⟨fun ⟨h, _⟩ ↦ hij h⟩

/-- Outgoing-star equivalence `Star a ≃ Star a.val` in `DisjointUnionQuiver G`. -/
def starEquiv {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)]
    (a : DisjointUnionQuiver G) : Star a ≃ Star a.val where
  toFun | ⟨⟨j, y⟩, ⟨h, e⟩⟩ => by dsimp at h; subst h; exact ⟨y, e⟩
  invFun t := ⟨⟨a.idx, t.1⟩, ⟨rfl, t.2⟩⟩
  left_inv | ⟨⟨j, y⟩, ⟨h, e⟩⟩ => by dsimp at h; subst h; rfl
  right_inv | ⟨_, _⟩ => rfl

/-- Target component of `DisjointUnionQuiver.starEquiv`. -/
@[simp] theorem starEquiv_apply_fst {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)]
    (a : DisjointUnionQuiver G) (s : Star a) : (starEquiv a s).1 = (s.2.1 ▸ s.1.val) := by
  rcases s with ⟨⟨j, y⟩, ⟨h, e⟩⟩; dsimp at h; subst h; rfl

/-- Finiteness of outgoing stars in `DisjointUnionQuiver G`. -/
instance instFiniteStar {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i (x : G i), Finite (Star x)] (a : DisjointUnionQuiver G) : Finite (Star a) :=
  Finite.of_equiv _ (starEquiv a).symm

/-- Component inclusion prefunctor `G i ⥤q DisjointUnionQuiver G`. -/
@[expose] def inclPrefunctor {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)] (i : ι) :
    G i ⥤q DisjointUnionQuiver G where
  obj x := ⟨i, x⟩
  map e := ⟨rfl, e⟩

/-- Vertex action of `DisjointUnionQuiver.inclPrefunctor`. -/
@[simp] theorem inclPrefunctor_obj {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) (x : G i) : (inclPrefunctor G i).obj x = ⟨i, x⟩ := rfl

/-- Arrow action of `DisjointUnionQuiver.inclPrefunctor`. -/
@[simp] theorem inclPrefunctor_map {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) {x y : G i} (e : x ⟶ y) : (inclPrefunctor G i).map e = ⟨rfl, e⟩ := rfl

/-- `inclPrefunctor G i` is bijective on outgoing stars. -/
theorem inclPrefunctor_star_bijective {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) (x : G i) : Function.Bijective ((inclPrefunctor G i).star x) := by
  change Function.Bijective (starEquiv (⟨i, x⟩ : DisjointUnionQuiver G)).symm
  exact (starEquiv (⟨i, x⟩ : DisjointUnionQuiver G)).symm.bijective

/-- Rooted unfolding equivalence between `UnfoldingVertex x` in `G i` and
`UnfoldingVertex ⟨i, x⟩` in `DisjointUnionQuiver G`. -/
noncomputable def unfoldingEquivIncl {ι : Type w} (G : ι → Type u) [∀ i, Quiver.{v} (G i)]
    (i : ι) (x : G i) :
    RootedEquiv (UnfoldingVertex x) (unfoldingRoot x)
      (UnfoldingVertex (⟨i, x⟩ : DisjointUnionQuiver G))
      (unfoldingRoot (⟨i, x⟩ : DisjointUnionQuiver G)) :=
  unfoldingEquivOfStarBij (inclPrefunctor G i) (inclPrefunctor_star_bijective G i) x

private def castEquiv {α : Type w} (F : α → Type u) {a b : α} (h : a = b) : F a ≃ F b where
  toFun := cast (congrArg F h)
  invFun := cast (congrArg F h.symm)
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl

private lemma castEquiv_apply {α : Type w} (F : α → Type u) {a b : α} (h : a = b) (x : F a) :
    castEquiv F h x = cast (congrArg F h) x := rfl

private def mkReindexObj {ι₁ : Type w₁} {ι₂ : Type w₂} {G₁ : ι₁ → Type u₁} {G₂ : ι₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    (σ : ι₁ ≃ ι₂) (θ : ∀ i : ι₁, Quiver.Equiv (G₁ i) (G₂ (σ i)))
    (b : DisjointUnionQuiver G₂) : DisjointUnionQuiver G₁ :=
  ⟨σ.symm b.idx, (θ (σ.symm b.idx)).objEquiv.symm
    (cast (congrArg G₂ (σ.apply_symm_apply b.idx).symm) b.val)⟩

private lemma mkReindexObj_left {ι₁ : Type w₁} {ι₂ : Type w₂}
    {G₁ : ι₁ → Type u₁} {G₂ : ι₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    (σ : ι₁ ≃ ι₂) (θ : ∀ i : ι₁, Quiver.Equiv (G₁ i) (G₂ (σ i)))
    (a : DisjointUnionQuiver G₁) :
    mkReindexObj σ θ ⟨σ a.idx, (θ a.idx).objEquiv a.val⟩ = a := by
  rcases a with ⟨i, x⟩
  have haux : ∀ {i' : ι₁} (_ : i' = i) (heq : σ i = σ i'),
      (⟨i', (θ i').objEquiv.symm (cast (congrArg G₂ heq) ((θ i).objEquiv x))⟩ :
        DisjointUnionQuiver G₁) = ⟨i, x⟩ := by
    rintro _ rfl heq; simp
  exact haux (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i)).symm

private lemma mkReindexObj_right {ι₁ : Type w₁} {ι₂ : Type w₂}
    {G₁ : ι₁ → Type u₁} {G₂ : ι₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    (σ : ι₁ ≃ ι₂) (θ : ∀ i : ι₁, Quiver.Equiv (G₁ i) (G₂ (σ i)))
    (b : DisjointUnionQuiver G₂) :
    (⟨σ (mkReindexObj σ θ b).idx,
      (θ (mkReindexObj σ θ b).idx).objEquiv (mkReindexObj σ θ b).val⟩ :
        DisjointUnionQuiver G₂) = b := by
  rcases b with ⟨j, y⟩
  have haux : ∀ {j₁ j₂ : ι₂} (h : j₁ = j₂) (z : G₂ j₂),
      (⟨j₁, cast (congrArg G₂ h.symm) z⟩ : DisjointUnionQuiver G₂) = ⟨j₂, z⟩ := by
    rintro j₁ _ rfl z; rfl
  change (⟨σ (σ.symm j),
    (θ (σ.symm j)).objEquiv ((θ (σ.symm j)).objEquiv.symm
      (cast (congrArg G₂ (σ.apply_symm_apply j).symm) y))⟩ : DisjointUnionQuiver G₂) = ⟨j, y⟩
  rw [(θ (σ.symm j)).objEquiv.apply_symm_apply]
  exact haux (σ.apply_symm_apply j) y

/-- Reindexing isomorphism of disjoint-union quivers along an index equivalence and component
quiver isomorphisms. -/
def reindexEquiv {ι₁ : Type w₁} {ι₂ : Type w₂} {G₁ : ι₁ → Type u₁} {G₂ : ι₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    (σ : ι₁ ≃ ι₂) (θ : ∀ i : ι₁, Quiver.Equiv (G₁ i) (G₂ (σ i))) :
    Quiver.Equiv (DisjointUnionQuiver G₁) (DisjointUnionQuiver G₂) where
  objEquiv :=
    { toFun := fun a ↦ ⟨σ a.idx, (θ a.idx).objEquiv a.val⟩
      invFun := mkReindexObj σ θ
      left_inv := mkReindexObj_left σ θ
      right_inv := mkReindexObj_right σ θ }
  homEquiv := fun {a b} ↦
    { toFun := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at h; subst h
        exact ⟨rfl, (θ i).homEquiv e⟩
      invFun := fun ⟨h, f⟩ ↦ by
        rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at h
        obtain rfl : i = j := σ.injective h
        exact ⟨rfl, (θ i).homEquiv.symm f⟩
      left_inv := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at h; subst h
        exact PSigma.ext rfl (heq_of_eq ((θ i).homEquiv.left_inv e))
      right_inv := fun ⟨h, f⟩ ↦ by
        rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at h
        obtain rfl : i = j := σ.injective h
        exact PSigma.ext rfl (heq_of_eq ((θ i).homEquiv.right_inv f)) }

private def finsetEmb {ι : Type w} (G : ι → Type u) (i : ι) : G i ↪ DisjointUnionQuiver G :=
  ⟨fun x ↦ ⟨i, x⟩, fun _ _ hxy ↦ eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp hxy).2⟩

private noncomputable def complUnionEquiv {ι : Type w} {G : ι → Type u}
    [∀ i, Quiver.{v} (G i)] [Fintype ι] [DecidableEq (DisjointUnionQuiver G)]
    (K : ∀ i : ι, Finset (G i)) :
    Quiver.Equiv
      (ComplSubquiver
        ((Finset.univ.biUnion fun i ↦ (K i).map (finsetEmb G i) :
          Finset (DisjointUnionQuiver G)) : Set (DisjointUnionQuiver G)))
      (DisjointUnionQuiver (fun i ↦ ComplSubquiver ((K i : Finset (G i)) : Set (G i)))) :=
  let K_tot : Finset (DisjointUnionQuiver G) :=
    Finset.univ.biUnion fun i ↦ (K i).map (finsetEmb G i)
  have hmem (i : ι) (x : G i) : (⟨i, x⟩ : DisjointUnionQuiver G) ∈ K_tot ↔ x ∈ K i := by
    simp only [K_tot, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, finsetEmb]
    refine ⟨?_, fun hx ↦ ⟨i, x, hx, rfl⟩⟩
    rintro ⟨i', x', hx', h_eq⟩
    obtain rfl : i' = i := (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).1
    obtain rfl : x' = x := eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).2
    exact hx'
  let toF : ComplSubquiver (K_tot : Set (DisjointUnionQuiver G)) →
      DisjointUnionQuiver (fun i ↦ ComplSubquiver ((K i : Finset (G i)) : Set (G i))) :=
    fun a ↦ ⟨a.val.idx, ⟨a.val.val, fun h ↦ a.property ((hmem _ _).mpr h)⟩⟩
  let invF : DisjointUnionQuiver (fun i ↦ ComplSubquiver ((K i : Finset (G i)) : Set (G i))) →
      ComplSubquiver (K_tot : Set (DisjointUnionQuiver G)) :=
    fun b ↦ ⟨⟨b.idx, b.val.val⟩, fun h ↦ b.val.property ((hmem _ _).mp h)⟩
  { objEquiv :=
      { toFun := toF
        invFun := invF
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    homEquiv := fun {a b} ↦
      { toFun := fun ⟨h, e⟩ ↦ by
          rcases a with ⟨⟨i, x⟩, hx⟩; rcases b with ⟨⟨j, y⟩, hy⟩; dsimp [toF] at h ⊢
          subst h; exact ⟨rfl, e⟩
        invFun := fun ⟨h, e⟩ ↦ by
          rcases a with ⟨⟨i, x⟩, hx⟩; rcases b with ⟨⟨j, y⟩, hy⟩; dsimp [toF] at h ⊢
          subst h; exact ⟨rfl, e⟩
        left_inv := fun ⟨h, _⟩ ↦ by
          rcases a with ⟨⟨i, x⟩, hx⟩; rcases b with ⟨⟨j, y⟩, hy⟩; dsimp at h; subst h; rfl
        right_inv := fun ⟨h, _⟩ ↦ by
          rcases a with ⟨⟨i, x⟩, hx⟩; rcases b with ⟨⟨j, y⟩, hy⟩
          dsimp [toF] at h; subst h; rfl } }

private noncomputable def complReindexTransport {ι₁ : Type w₁} {ι₂ : Type w₂}
    {G₂ : ι₂ → Type u₂} [∀ j, Quiver.{v₂} (G₂ j)]
    (σ : ι₁ ≃ ι₂) (K₂ : ∀ i : ι₁, Finset (G₂ (σ i))) :
    Quiver.Equiv
      (DisjointUnionQuiver (fun j : ι₂ ↦
        ComplSubquiver ((K₂ (σ.symm j) : Finset (G₂ (σ (σ.symm j)))) : Set (G₂ (σ (σ.symm j))))))
      (DisjointUnionQuiver (fun j : ι₂ ↦
        ComplSubquiver ((Finset.map (castEquiv G₂ (σ.apply_symm_apply j)).toEmbedding
          (K₂ (σ.symm j)) : Finset (G₂ j)) : Set (G₂ j)))) :=
  DisjointUnionQuiver.reindexEquiv (_root_.Equiv.refl ι₂) fun j ↦
    let eCast := castEquiv G₂ (σ.apply_symm_apply j)
    let toF : ComplSubquiver ((K₂ (σ.symm j) : Finset (G₂ (σ (σ.symm j)))) :
          Set (G₂ (σ (σ.symm j)))) →
        ComplSubquiver ((Finset.map eCast.toEmbedding (K₂ (σ.symm j)) : Finset (G₂ j)) :
          Set (G₂ j)) :=
      fun x ↦ ⟨eCast x.val, fun hx ↦ x.property (by
        rcases Finset.mem_map.mp hx with ⟨y, hy, hyEq⟩
        exact (eCast.injective hyEq) ▸ hy)⟩
    let invF : ComplSubquiver ((Finset.map eCast.toEmbedding (K₂ (σ.symm j)) : Finset (G₂ j)) :
          Set (G₂ j)) →
        ComplSubquiver ((K₂ (σ.symm j) : Finset (G₂ (σ (σ.symm j)))) :
          Set (G₂ (σ (σ.symm j)))) :=
      fun y ↦ ⟨eCast.symm y.val, fun hx ↦ y.property (by
        refine Finset.mem_map.mpr ⟨eCast.symm y.val, hx, eCast.apply_symm_apply y.val⟩)⟩
    have heq : ∀ {a b : ι₂} (hab : a = b) (x y : G₂ a),
        (x ⟶ y) ≃ (cast (congrArg G₂ hab) x ⟶ cast (congrArg G₂ hab) y) := by
      rintro a _ rfl x y; exact _root_.Equiv.refl _
    { objEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun x ↦ Subtype.ext (eCast.left_inv x.val)
          right_inv := fun y ↦ Subtype.ext (eCast.right_inv y.val) }
      homEquiv := fun {x y} ↦ heq (σ.apply_symm_apply j) x.val y.val }

/-- Componentwise almost isomorphism over a finite index equivalence induces almost isomorphism
of disjoint-union quivers. -/
theorem almostIsomorphic_of_pointwise {ι₁ : Type w₁} {ι₂ : Type w₂}
    {G₁ : ι₁ → Type u₁} {G₂ : ι₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)] [Finite ι₁]
    (σ : ι₁ ≃ ι₂) (h : ∀ i : ι₁, AlmostIsomorphic (G₁ i) (G₂ (σ i))) :
    AlmostIsomorphic (DisjointUnionQuiver G₁) (DisjointUnionQuiver G₂) := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofEquiv ι₁ σ
  let _ : DecidableEq (DisjointUnionQuiver G₁) := Classical.typeDecidableEq _
  let _ : DecidableEq (DisjointUnionQuiver G₂) := Classical.typeDecidableEq _
  choose K₁ K₂ hK₁ hK₂ he using h
  let K₂' (j : ι₂) : Finset (G₂ j) :=
    (K₂ (σ.symm j)).map (castEquiv G₂ (σ.apply_symm_apply j)).toEmbedding
  let K₁_tot : Finset (DisjointUnionQuiver G₁) :=
    Finset.univ.biUnion fun i ↦ (K₁ i).map (finsetEmb G₁ i)
  let K₂_tot : Finset (DisjointUnionQuiver G₂) :=
    Finset.univ.biUnion fun j ↦ (K₂' j).map (finsetEmb G₂ j)
  have hmem₁ (i : ι₁) (x : G₁ i) : (⟨i, x⟩ : DisjointUnionQuiver G₁) ∈ K₁_tot ↔ x ∈ K₁ i := by
    simp only [K₁_tot, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, finsetEmb]
    refine ⟨?_, fun hx ↦ ⟨i, x, hx, rfl⟩⟩
    rintro ⟨i', x', hx', h_eq⟩
    obtain rfl : i' = i := (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).1
    obtain rfl : x' = x := eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).2
    exact hx'
  have hmem₂ (j : ι₂) (y : G₂ j) : (⟨j, y⟩ : DisjointUnionQuiver G₂) ∈ K₂_tot ↔ y ∈ K₂' j := by
    simp only [K₂_tot, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, finsetEmb]
    refine ⟨?_, fun hy ↦ ⟨j, y, hy, rfl⟩⟩
    rintro ⟨j', y', hy', h_eq⟩
    obtain rfl : j' = j := (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).1
    obtain rfl : y' = y := eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp h_eq).2
    exact hy'
  have hpc₁ : IsPrefixClosed K₁_tot := fun {a b} ⟨⟨hij, e⟩⟩ hb ↦ by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at hij; subst hij
    exact (hmem₁ i x).mpr (hK₁ i ⟨e⟩ ((hmem₁ i y).mp hb))
  have hpc₂ : IsPrefixClosed K₂_tot := fun {a b} ⟨⟨hjj, e⟩⟩ hb ↦ by
    rcases a with ⟨j₁, x⟩; rcases b with ⟨j₂, y⟩; dsimp at hjj; subst hjj
    obtain ⟨y₀, hy₀, hyEq⟩ := Finset.mem_map.mp ((hmem₂ j₁ y).mp hb)
    have haux : ∀ {j₀ j₁ : ι₂} (hab : j₀ = j₁) (x' y' : G₂ j₁) (y₀' : G₂ j₀)
        (_ : castEquiv G₂ hab y₀' = y') (_ : x' ⟶ y')
        (K : Finset (G₂ j₀)) (_ : IsPrefixClosed K) (_ : y₀' ∈ K),
        (castEquiv G₂ hab).symm x' ∈ K := by
      rintro j₀ _ rfl x' y' y₀' rfl f K hpcK hy₀'
      exact hpcK ⟨f⟩ hy₀'
    have hx0 : (castEquiv G₂ (σ.apply_symm_apply j₁)).symm x ∈ K₂ (σ.symm j₁) :=
      haux (σ.apply_symm_apply j₁) x y y₀ hyEq e (K₂ (σ.symm j₁)) (hK₂ (σ.symm j₁)) hy₀
    exact (hmem₂ j₁ x).mpr (Finset.mem_map.mpr
      ⟨_, hx0, (castEquiv G₂ (σ.apply_symm_apply j₁)).apply_symm_apply x⟩)
  let C₁ : ι₁ → Type u₁ := fun i ↦ ComplSubquiver ((K₁ i : Finset (G₁ i)) : Set (G₁ i))
  let C₂ : ι₂ → Type u₂ := fun j ↦
    ComplSubquiver ((K₂ (σ.symm j) : Finset (G₂ (σ (σ.symm j)))) : Set (G₂ (σ (σ.symm j))))
  let θC (i : ι₁) : Quiver.Equiv (C₁ i) (C₂ (σ i)) :=
    (he i).some.comp
      (by
        have hidx : ∀ {i₁ i₂ : ι₁} (_ : i₁ = i₂),
            Quiver.Equiv
              (ComplSubquiver ((K₂ i₂ : Finset (G₂ (σ i₂))) : Set (G₂ (σ i₂))))
              (ComplSubquiver ((K₂ i₁ : Finset (G₂ (σ i₁))) : Set (G₂ (σ i₁)))) := by
          rintro i₁ _ rfl; exact Quiver.Equiv.refl _
        exact hidx (σ.symm_apply_apply i))
  exact ⟨K₁_tot, K₂_tot, hpc₁, hpc₂,
    ⟨((complUnionEquiv K₁).comp (reindexEquiv σ θC)).comp
      ((complReindexTransport σ K₂).comp (complUnionEquiv K₂').symm)⟩⟩

end DisjointUnionQuiver

/-- Multi-component spider product `\llangle (G_0, \rho_0), \dots, (G_{n-1}, \rho_{n-1}) \rrangle`:
adjoins a distinguished root `.root` with arrows indexed by `j : Fin (m i)` from `.root` to
`.comp i (ρ i j)` into disjoint components `G i`. -/
inductive MultiSpiderGraph {n : ℕ} (G : Fin n → Type u) {m : Fin n → ℕ}
    (_ρ : ∀ i : Fin n, Fin (m i) → G i) : Type u
  /-- Distinguished root vertex of the spider product. -/
  | root : MultiSpiderGraph G _ρ
  /-- Vertex `x : G i` lying in the `i`-th component. -/
  | comp : (i : Fin n) → G i → MultiSpiderGraph G _ρ

namespace MultiSpiderGraph

/-- Equivalence between `MultiSpiderGraph G ρ` and `Option (Σ i, G i)`. -/
def equivOptionSigma {n : ℕ} (G : Fin n → Type u) {m : Fin n → ℕ}
    (ρ : ∀ i : Fin n, Fin (m i) → G i) : MultiSpiderGraph G ρ ≃ Option (Σ i : Fin n, G i) where
  toFun | .root => none | .comp i x => some ⟨i, x⟩
  invFun | none => .root | some ⟨i, x⟩ => .comp i x
  left_inv | .root | .comp _ _ => rfl
  right_inv | none | some ⟨_, _⟩ => rfl

/-- `DecidableEq` instance on `MultiSpiderGraph G ρ` when every component has `DecidableEq`. -/
instance instDecidableEq {n : ℕ} {G : Fin n → Type u} [∀ i, DecidableEq (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    DecidableEq (MultiSpiderGraph G ρ) :=
  (equivOptionSigma G ρ).decidableEq

/-- Quiver structure on `MultiSpiderGraph G ρ`. -/
@[reducible] instance instQuiver {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Quiver.{v} (MultiSpiderGraph G ρ) where
  Hom
    | .root, .comp i w => ULift.{v} { j : Fin (m i) // ρ i j = w }
    | .comp i u, .comp j w => Σ' h : i = j, (h ▸ u) ⟶ w
    | _, .root => PEmpty.{v + 1}

/-- Finiteness of `MultiSpiderGraph G ρ` when every component `G i` is finite. -/
instance instFinite {n : ℕ} {G : Fin n → Type u} [∀ i, Finite (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Finite (MultiSpiderGraph G ρ) :=
  Finite.of_equiv _ (equivOptionSigma G ρ).symm

/-- Finiteness of hom-types of `MultiSpiderGraph G ρ`. -/
instance instFiniteHom {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i (a b : G i), Finite (a ⟶ b)] {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (a b : MultiSpiderGraph G ρ) : Finite (a ⟶ b) := by
  rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, w⟩
  · exact Finite.of_fintype PEmpty.{v + 1}
  · exact _root_.Equiv.ulift.finite_iff.mpr Subtype.finite
  · exact Finite.of_fintype PEmpty.{v + 1}
  · exact Finite.instPSigma

/-- Outgoing-star equivalence `(Σ i : Fin n, Fin (m i)) ≃ Star MultiSpiderGraph.root`. -/
@[expose] def rootStarEquiv {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    (Σ i : Fin n, Fin (m i)) ≃ Star (MultiSpiderGraph.root : MultiSpiderGraph G ρ) where
  toFun p := ⟨.comp p.1 (ρ p.1 p.2), ULift.up ⟨p.2, rfl⟩⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.comp i _, e⟩ => ⟨i, e.down.val⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.comp _ _, ⟨⟨_, rfl⟩⟩⟩ => rfl

/-- Target vertex of `MultiSpiderGraph.rootStarEquiv`. -/
@[simp] theorem rootStarEquiv_apply_fst {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (p : Σ i : Fin n, Fin (m i)) :
    (rootStarEquiv ρ p).1 = .comp p.1 (ρ p.1 p.2) := rfl

/-- Outgoing-star equivalence `Star u ≃ Star (MultiSpiderGraph.comp i u)`. -/
def compStarEquiv {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) (u : G i) :
    Star u ≃ Star (MultiSpiderGraph.comp i u : MultiSpiderGraph G ρ) where
  toFun s := ⟨.comp i s.1, ⟨rfl, s.2⟩⟩
  invFun
    | ⟨.root, emp⟩ => PEmpty.elim emp
    | ⟨.comp j w, ⟨h, e⟩⟩ => by subst h; exact ⟨w, e⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv
    | ⟨.root, emp⟩ => PEmpty.elim emp
    | ⟨.comp j w, ⟨h, e⟩⟩ => by subst h; rfl

/-- Outgoing stars of `MultiSpiderGraph G ρ` are finite whenever outgoing stars of each `G i`
are finite. -/
instance instFiniteStar {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i (u : G i), Finite (Star u)] {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (x : MultiSpiderGraph G ρ) : Finite (Star x) := by
  rcases x with _ | ⟨i, u⟩
  · exact Finite.of_equiv _ (rootStarEquiv ρ)
  · exact Finite.of_equiv _ (compStarEquiv ρ i u)

/-- Canonical quiver isomorphism between `DisjointUnionQuiver G` and the non-root complement
subquiver of `MultiSpiderGraph G ρ`. -/
def complRootEquiv {n : ℕ} (G : Fin n → Type u) [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Quiver.Equiv (DisjointUnionQuiver G)
      (ComplSubquiver ({(MultiSpiderGraph.root : MultiSpiderGraph G ρ)} :
        Set (MultiSpiderGraph G ρ))) where
  objEquiv :=
    { toFun := fun a ↦ ⟨.comp a.idx a.val, fun h ↦ nomatch Set.mem_singleton_iff.mp h⟩
      invFun := fun
        | ⟨.root, h⟩ => (h (Set.mem_singleton _)).elim
        | ⟨.comp i x, _⟩ => ⟨i, x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨.root, h⟩ => (h (Set.mem_singleton _)).elim
        | ⟨.comp _ _, _⟩ => rfl }
  homEquiv := fun {a b} ↦ by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; exact _root_.Equiv.refl _

/-- Component inclusion prefunctor `G i ⥤q MultiSpiderGraph G ρ`. -/
def compPrefunctor {n : ℕ} (G : Fin n → Type u) [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) :
    G i ⥤q MultiSpiderGraph G ρ where
  obj u := .comp i u
  map e := ⟨rfl, e⟩

/-- `compPrefunctor G ρ i` is bijective on outgoing stars. -/
theorem compPrefunctor_star_bijective {n : ℕ} (G : Fin n → Type u) [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) (u : G i) :
    Function.Bijective ((compPrefunctor G ρ i).star u) :=
  (compStarEquiv ρ i u).bijective

/-- Rooted unfolding equivalence between `UnfoldingVertex u` in `G i` and
`UnfoldingVertex (MultiSpiderGraph.comp i u)` in `MultiSpiderGraph G ρ`. -/
noncomputable def unfoldingEquivComp {n : ℕ} (G : Fin n → Type u) [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) (u : G i) :
    RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (MultiSpiderGraph.comp i u : MultiSpiderGraph G ρ))
      (unfoldingRoot (MultiSpiderGraph.comp i u : MultiSpiderGraph G ρ)) :=
  unfoldingEquivOfStarBij (compPrefunctor G ρ i) (compPrefunctor_star_bijective G ρ i) u

end MultiSpiderGraph

/-- Single-component spider-rooted graph obtained from `V` by adjoining a distinguished root
`.root` with outgoing arrows indexed by `j : Fin m` pointing to `.inl (γ j)`. -/
inductive SpiderGraph (V : Type u) {m : ℕ} (_γ : Fin m → V) : Type u
  /-- Distinguished root vertex of the spider graph. -/
  | root : SpiderGraph V _γ
  /-- Vertex `x : V` of the base quiver. -/
  | inl : V → SpiderGraph V _γ
  deriving DecidableEq

namespace SpiderGraph

/-- Canonical bijection between `SpiderGraph V γ` and `Option V`. -/
@[expose] def equivOption (V : Type u) {m : ℕ} (γ : Fin m → V) : SpiderGraph V γ ≃ Option V where
  toFun | .root => none | .inl u => some u
  invFun | none => .root | some u => .inl u
  left_inv | .root | .inl _ => rfl
  right_inv | none | some _ => rfl

/-- Root value under `SpiderGraph.equivOption`. -/
@[simp] theorem equivOption_root (V : Type u) {m : ℕ} (γ : Fin m → V) :
    equivOption V γ .root = none := rfl

/-- Base vertex value under `SpiderGraph.equivOption`. -/
@[simp] theorem equivOption_inl (V : Type u) {m : ℕ} (γ : Fin m → V) (u : V) :
    equivOption V γ (.inl u) = some u := rfl

/-- Quiver structure on `SpiderGraph V γ`. -/
@[reducible] instance instQuiver {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    Quiver.{v} (SpiderGraph V γ) where
  Hom
    | .root, .inl w => ULift.{v} { j : Fin m // γ j = w }
    | .inl u, .inl w => u ⟶ w
    | _, .root => PEmpty.{v + 1}

/-- Finiteness of `SpiderGraph V γ` when `V` is finite. -/
instance instFinite {V : Type u} [Finite V] {m : ℕ} (γ : Fin m → V) : Finite (SpiderGraph V γ) :=
  Finite.of_equiv (Option V) (equivOption V γ).symm

/-- `Fintype` structure on `SpiderGraph V γ`. -/
instance instFintype {V : Type u} [Fintype V] {m : ℕ} (γ : Fin m → V) :
    Fintype (SpiderGraph V γ) := Fintype.ofEquiv (Option V) (equivOption V γ).symm

/-- `Fintype` structure on hom-types of `SpiderGraph V γ`. -/
noncomputable instance instFintypeHom {V : Type u} [Quiver.{v} V] [∀ a b : V, Fintype (a ⟶ b)]
    {m : ℕ} (γ : Fin m → V) (x y : SpiderGraph V γ) : Fintype (x ⟶ y) := by
  classical
  rcases x with _ | u <;> rcases y with _ | w
  · exact Fintype.ofFinite PEmpty.{v + 1}
  · have _ : Finite (ULift.{v} { j : Fin m // γ j = w }) :=
      _root_.Equiv.ulift.finite_iff.mpr Subtype.finite
    exact Fintype.ofFinite _
  · exact Fintype.ofFinite PEmpty.{v + 1}
  · exact ‹∀ a b : V, Fintype (a ⟶ b)› u w

/-- Outgoing-star equivalence `Fin m ≃ Star SpiderGraph.root`. -/
def rootStarEquiv {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    Fin m ≃ Star (SpiderGraph.root : SpiderGraph V γ) where
  toFun j := ⟨.inl (γ j), ULift.up ⟨j, rfl⟩⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, e⟩ => e.down.val
  left_inv _ := rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, ⟨⟨_, rfl⟩⟩⟩ => rfl

/-- Outgoing-star equivalence `Star u ≃ Star (SpiderGraph.inl u)`. -/
def inlStarEquiv {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) (u : V) :
    Star u ≃ Star (SpiderGraph.inl u : SpiderGraph V γ) where
  toFun s := ⟨.inl s.1, s.2⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl b, e⟩ => ⟨b, e⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, _⟩ => rfl

/-- Outgoing stars of `SpiderGraph V γ` are finite whenever outgoing stars of `V` are finite. -/
instance instFiniteStar {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Star u)] {m : ℕ}
    (γ : Fin m → V) (x : SpiderGraph V γ) : Finite (Star x) := by
  rcases x with _ | u
  · exact Finite.of_equiv (Fin m) (rootStarEquiv γ)
  · exact Finite.of_equiv (Star u) (inlStarEquiv γ u)

/-- Canonical quiver isomorphism between `V` and the complement of `SpiderGraph.root`. -/
def complRootEquiv (V : Type u) [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    Quiver.Equiv V (ComplSubquiver ({(SpiderGraph.root : SpiderGraph V γ)} :
      Set (SpiderGraph V γ))) where
  objEquiv :=
    { toFun := fun u ↦ ⟨.inl u, fun h ↦ nomatch Set.mem_singleton_iff.mp h⟩
      invFun := fun | ⟨.root, h⟩ => (h (Set.mem_singleton _)).elim | ⟨.inl u, _⟩ => u
      left_inv := fun _ ↦ rfl
      right_inv := fun | ⟨.root, h⟩ => (h (Set.mem_singleton _)).elim | ⟨.inl _, _⟩ => rfl }
  homEquiv := _root_.Equiv.refl _

/-- Base quiver inclusion prefunctor `V ⥤q SpiderGraph V γ`. -/
def inlPrefunctor (V : Type u) [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    V ⥤q SpiderGraph V γ where
  obj := .inl
  map e := e

/-- `inlPrefunctor V γ` is bijective on outgoing stars. -/
theorem inlPrefunctor_star_bijective (V : Type u) [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) (u : V) :
    Function.Bijective ((inlPrefunctor V γ).star u) :=
  (inlStarEquiv γ u).bijective

/-- Rooted unfolding equivalence between `UnfoldingVertex u` in `V` and
`UnfoldingVertex (SpiderGraph.inl u)` in `SpiderGraph V γ`. -/
noncomputable def unfoldingEquivInl (V : Type u) [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) (u : V) :
    RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex (SpiderGraph.inl u : SpiderGraph V γ))
      (unfoldingRoot (SpiderGraph.inl u : SpiderGraph V γ)) :=
  unfoldingEquivOfStarBij (inlPrefunctor V γ) (inlPrefunctor_star_bijective V γ) u

/-- If `0 < m` and `V` is strongly connected, then `(SpiderGraph V γ, SpiderGraph.root)` is
rooted-connected. -/
theorem rootedConnected_of_isStronglyConnected {V : Type u} [Quiver.{v} V] {m : ℕ}
    (hm : 0 < m) (γ : Fin m → V) (hSC : IsStronglyConnected V) :
    RootedConnected (SpiderGraph.root : SpiderGraph V γ) :=
  ⟨fun
    | .root => ⟨.nil⟩
    | .inl w => by
      let j₀ : Fin m := ⟨0, hm⟩
      obtain ⟨π⟩ := (isStronglyConnected_iff V).mp hSC (γ j₀) w
      let e₀ : SpiderGraph.root ⟶ (SpiderGraph.inl (γ j₀) : SpiderGraph V γ) := ULift.up ⟨j₀, rfl⟩
      exact ⟨e₀.toPath.comp ((inlPrefunctor V γ).mapPath π)⟩⟩

/-- If `0 < m` and `V` is weakly connected, then `SpiderGraph V γ` is weakly connected. -/
theorem subsingleton_weaklyConnectedComponent {V : Type u} [Quiver.{v} V] {m : ℕ}
    (hm : 0 < m) (γ : Fin m → V) (hW : Subsingleton (WeaklyConnectedComponent V)) :
    Subsingleton (WeaklyConnectedComponent (SpiderGraph V γ)) := by
  have hinl {a b : V} (p : @Path (Symmetrify V) _ a b) :
      WeaklyConnectedComponent.mk (SpiderGraph.inl a : SpiderGraph V γ) =
        WeaklyConnectedComponent.mk (SpiderGraph.inl b) := by
    induction p with
    | nil => rfl
    | @cons c d _ e ih =>
      refine ih.trans ?_
      rcases e with f | g
      · exact @TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (SpiderGraph V γ) _
          (.inl c) (.inl d) f
      · exact (@TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (SpiderGraph V γ) _
          (.inl d) (.inl c) g).symm
  let j₀ : Fin m := ⟨0, hm⟩
  have hroot_j₀ : WeaklyConnectedComponent.mk (SpiderGraph.root : SpiderGraph V γ) =
      WeaklyConnectedComponent.mk (.inl (γ j₀)) :=
    @TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (SpiderGraph V γ) _
      .root (.inl (γ j₀)) (ULift.up (⟨j₀, rfl⟩ : { j : Fin m // γ j = γ j₀ }))
  have hmk : ∀ x : SpiderGraph V γ, WeaklyConnectedComponent.mk x =
      WeaklyConnectedComponent.mk .root
    | .root => rfl
    | .inl u => by
      obtain ⟨p⟩ := (WeaklyConnectedComponent.eq u (γ j₀)).mp (hW.elim _ _)
      exact (hinl p).trans hroot_j₀.symm
  refine ⟨fun x y ↦ ?_⟩
  rcases Quotient.exists_rep x with ⟨vx, rfl⟩; rcases Quotient.exists_rep y with ⟨vy, rfl⟩
  exact (hmk vx).trans (hmk vy).symm

end SpiderGraph

/-- Canonical rooted quiver isomorphism between the 1-component multi-spider product
`MultiSpiderGraph (fun _ : Fin 1 ↦ V) (fun _ ↦ γ)` and `SpiderGraph V γ`. -/
def MultiSpiderGraph.oneEquivSpiderGraph {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    RootedEquiv
      (MultiSpiderGraph (fun _ : Fin 1 ↦ V) (fun _ ↦ γ)) .root
      (SpiderGraph V γ) .root where
  objEquiv :=
    { toFun := fun | .root => .root | .comp _ x => .inl x
      invFun := fun | .root => .root | .inl x => .comp 0 x
      left_inv := fun | .root => rfl | .comp i x => by rw [Fin.eq_zero i]
      right_inv := fun | .root | .inl _ => rfl }
  homEquiv := fun {a b} ↦ match a, b with
    | .root, .root =>
      { toFun := PEmpty.elim, invFun := PEmpty.elim,
        left_inv := fun x ↦ PEmpty.elim x, right_inv := fun x ↦ PEmpty.elim x }
    | .root, .comp _ _ => _root_.Equiv.refl _
    | .comp _ _, .root =>
      { toFun := PEmpty.elim, invFun := PEmpty.elim,
        left_inv := fun x ↦ PEmpty.elim x, right_inv := fun x ↦ PEmpty.elim x }
    | .comp i u, .comp j w => by
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      exact
        { toFun := fun ⟨_, e⟩ ↦ e
          invFun := fun e ↦ ⟨rfl, e⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
  map_root := rfl

/-- Disjoint forest of unfolding trees `⨆ i : ι, UnfoldingVertex (f i)` indexed by a family of
base vertices `f : ι → V`. -/
abbrev UnfoldingForest {V : Type u} [Quiver.{v} V] {ι : Type w} (f : ι → V) :
    Type (max u v w) :=
  DisjointUnionQuiver (fun i : ι ↦ UnfoldingVertex (f i))

private def pathHead {V : Type u} [Quiver.{v} V] {a : V} :
    ∀ {b : V} (p : Path a b), 0 < p.length → Σ c : V, (a ⟶ c) × Path c b
  | _, .nil, h => by simp at h
  | _, .cons .nil e, _ => ⟨_, e, .nil⟩
  | _, .cons (.cons p₀ e₀) e, _ =>
    let ⟨c, f, q⟩ := pathHead (.cons p₀ e₀) (by simp)
    ⟨c, f, q.cons e⟩

private lemma pathHead_spec {V : Type u} [Quiver.{v} V] {a : V} :
    ∀ {b : V} (p : Path a b) (hp : 0 < p.length),
      p = (pathHead p hp).2.1.toPath.comp (pathHead p hp).2.2
  | _, .nil, h => by simp at h
  | _, .cons .nil _, _ => rfl
  | _, .cons (.cons p₀ e₀) e, _ => by
    have ih := pathHead_spec (.cons p₀ e₀) (by simp)
    change (p₀.cons e₀).cons e = ((pathHead (.cons p₀ e₀) _).2.1.toPath.comp _).cons e
    rw [← ih]

private lemma pathHead_toPath_comp {V : Type u} [Quiver.{v} V] {a c : V} (f : a ⟶ c) :
    ∀ {b : V} (q : Path c b) (hp : 0 < (f.toPath.comp q).length),
      pathHead (f.toPath.comp q) hp = ⟨c, f, q⟩
  | _, .nil, _ => rfl
  | _, .cons q₀ e, _ => by
    have ih := pathHead_toPath_comp f q₀ (by simp)
    rcases q₀ with _ | ⟨q₁, e₁⟩
    · rfl
    · change (let ⟨c', f', q'⟩ := pathHead (f.toPath.comp (q₁.cons e₁)) (by simp)
        (⟨c', f', q'.cons e⟩ : Σ c : V, (a ⟶ c) × Path c _)) = ⟨c, f, (q₁.cons e₁).cons e⟩
      rw [ih]

private def pathHeadStar {V : Type u} [Quiver.{v} V] {R : V}
    (p : ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))) :
    Σ' s : Star R, Path s.1 p.val.target :=
  have hlen : 0 < p.val.path.length := by
    rcases p with ⟨⟨t, π⟩, hp⟩
    cases π with
    | nil => exact (hp rfl).elim
    | cons _ _ => simp
  let h := pathHead p.val.path hlen
  ⟨⟨h.1, h.2.1⟩, h.2.2⟩

private lemma pathHeadStar_spec {V : Type u} [Quiver.{v} V] {R : V}
    (p : ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))) :
    p.val.path = (pathHeadStar p).1.2.toPath.comp (pathHeadStar p).2 :=
  pathHead_spec p.val.path _

private def unfoldingComplRootFwdHom {V : Type u} [Quiver.{v} V] {R : V}
    {p₁ p₂ : ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))} (e : p₁ ⟶ p₂) :
    (⟨(pathHeadStar p₁).1, ⟨p₁.val.target, (pathHeadStar p₁).2⟩⟩ :
      UnfoldingForest (fun s : Star R ↦ s.1)) ⟶
    ⟨(pathHeadStar p₂).1, ⟨p₂.val.target, (pathHeadStar p₂).2⟩⟩ := by
  have h1 := pathHeadStar_spec p₁
  have h2 := pathHeadStar_spec p₂
  have hp2 : (pathHeadStar p₁).1.2.toPath.comp ((pathHeadStar p₁).2.cons e.down.arrow) =
      (pathHeadStar p₂).1.2.toPath.comp (pathHeadStar p₂).2 := by
    rw [Path.comp_cons, ← h1, ← e.down.eq_cons, ← h2]
  have hs : (pathHeadStar p₁).1 = (pathHeadStar p₂).1 := by
    rcases hps₁ : pathHeadStar p₁ with ⟨s₁, q₁⟩
    rcases hps₂ : pathHeadStar p₂ with ⟨s₂, q₂⟩
    rw [hps₁, hps₂] at hp2
    dsimp only at hp2 ⊢
    have hph₁ : pathHead (s₁.2.toPath.comp (q₁.cons e.down.arrow))
        (by rw [Path.length_comp, Path.length_toPath]; omega) =
        ⟨s₁.1, s₁.2, q₁.cons e.down.arrow⟩ :=
      pathHead_toPath_comp _ _ _
    have hph₂ : pathHead (s₂.2.toPath.comp q₂)
        (by rw [Path.length_comp, Path.length_toPath]; omega) =
        ⟨s₂.1, s₂.2, q₂⟩ :=
      pathHead_toPath_comp _ _ _
    have hph : (⟨s₁.1, s₁.2, q₁.cons e.down.arrow⟩ : Σ c : V, (R ⟶ c) × Path c p₂.val.target) =
        ⟨s₂.1, s₂.2, q₂⟩ := by
      rw [← hph₁, ← hph₂]; congr 1
    rcases s₁ with ⟨c₁, f₁⟩; rcases s₂ with ⟨c₂, f₂⟩
    have hc : c₁ = c₂ := (Sigma.ext_iff.mp hph).1
    subst hc
    have hprod := eq_of_heq (Sigma.ext_iff.mp hph).2
    exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj hprod).1)
  refine ⟨hs, ?_⟩
  have haux : ∀ {s₁ s₂ : Star R} (hs' : s₁ = s₂)
      (q₁ : Path s₁.1 p₁.val.target) (q₂ : Path s₂.1 p₂.val.target)
      (_ : s₁.2.toPath.comp (q₁.cons e.down.arrow) = s₂.2.toPath.comp q₂),
      (hs' ▸ (⟨p₁.val.target, q₁⟩ : UnfoldingVertex s₁.1)) ⟶ ⟨p₂.val.target, q₂⟩ := by
    rintro s₁ _ rfl q₁ q₂ hcomp
    exact ULift.up ⟨e.down.arrow, (Path.comp_injective_right s₁.2.toPath hcomp).symm⟩
  exact haux hs (pathHeadStar p₁).2 (pathHeadStar p₂).2 hp2

private def unfoldingComplRootBwdHom {V : Type u} [Quiver.{v} V] {R : V}
    {p₁ p₂ : ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))}
    (g : (⟨(pathHeadStar p₁).1, ⟨p₁.val.target, (pathHeadStar p₁).2⟩⟩ :
        UnfoldingForest (fun s : Star R ↦ s.1)) ⟶
      ⟨(pathHeadStar p₂).1, ⟨p₂.val.target, (pathHeadStar p₂).2⟩⟩) : p₁ ⟶ p₂ :=
  let ⟨h, f⟩ := g
  have hs1 := pathHeadStar_spec p₁
  have hs2 := pathHeadStar_spec p₂
  have haux : ∀ {s₁ s₂ : Star R} (h' : s₁ = s₂)
      (q₁ : Path s₁.1 p₁.val.target) (q₂ : Path s₂.1 p₂.val.target)
      (_ : p₁.val.path = s₁.2.toPath.comp q₁) (_ : p₂.val.path = s₂.2.toPath.comp q₂)
      (f' : (h' ▸ (⟨p₁.val.target, q₁⟩ : UnfoldingVertex s₁.1)) ⟶ ⟨p₂.val.target, q₂⟩),
      p₁ ⟶ p₂ := by
    rintro s₁ _ rfl q₁ q₂ hs₁ hs₂ f'
    have hcons : q₂ = q₁.cons f'.down.arrow := f'.down.eq_cons
    have hcc : s₁.2.toPath.comp (q₁.cons f'.down.arrow) =
        (s₁.2.toPath.comp q₁).cons f'.down.arrow :=
      Path.comp_cons s₁.2.toPath q₁ f'.down.arrow
    exact ULift.up ⟨f'.down.arrow, hs₂.trans ((congrArg (s₁.2.toPath.comp ·) hcons).trans
      (hcc.trans (congrArg (·.cons f'.down.arrow) hs₁.symm)))⟩
  haux h (pathHeadStar p₁).2 (pathHeadStar p₂).2 hs1 hs2 f

/-- Deleting `unfoldingRoot R` from `UnfoldingVertex R` produces a quiver isomorphic to the
unfolding forest over `Star R`. -/
def unfoldingComplRootEquiv {V : Type u} [Quiver.{v} V] (R : V) :
    Quiver.Equiv (ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R)))
      (UnfoldingForest (fun s : Star R ↦ s.1)) where
  objEquiv :=
    { toFun := fun p ↦ ⟨(pathHeadStar p).1, ⟨p.val.target, (pathHeadStar p).2⟩⟩
      invFun := fun f ↦
        ⟨⟨f.val.target, f.idx.2.toPath.comp f.val.path⟩, fun h ↦ by
          have hlen := congrArg (fun x : UnfoldingVertex R ↦ x.path.length) h
          simp at hlen⟩
      left_inv := fun p ↦ Subtype.ext <|
        UnfoldingVertex.ext rfl (heq_of_eq (pathHeadStar_spec p).symm)
      right_inv := fun ⟨⟨c, f⟩, ⟨t, q⟩⟩ ↦ by
        dsimp only [pathHeadStar]
        rw [pathHead_toPath_comp f q] }
  homEquiv := fun {p₁ p₂} ↦
    { toFun := unfoldingComplRootFwdHom
      invFun := unfoldingComplRootBwdHom
      left_inv := fun _ ↦ Subsingleton.elim (α := p₁.val ⟶ p₂.val) _ _
      right_inv := fun ⟨_, _⟩ ↦
        PSigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }

/-- Deleting the root of the unfolding tree of `SpiderGraph V γ` produces a quiver isomorphic to
`UnfoldingForest γ`. -/
noncomputable def unfoldingComplRootSpiderGraphEquiv {V : Type u} [Quiver.{v} V]
    {m : ℕ} (γ : Fin m → V) :
    Quiver.Equiv
      (ComplSubquiver ({unfoldingRoot (SpiderGraph.root : SpiderGraph V γ)} :
        Set (UnfoldingVertex (SpiderGraph.root : SpiderGraph V γ))))
      (UnfoldingForest γ) :=
  (unfoldingComplRootEquiv (SpiderGraph.root : SpiderGraph V γ)).comp
    (DisjointUnionQuiver.reindexEquiv (SpiderGraph.rootStarEquiv γ).symm fun s ↦
      ((unfoldingRootCast
          (congrArg Sigma.fst ((SpiderGraph.rootStarEquiv γ).apply_symm_apply s))).symm.trans
        (SpiderGraph.unfoldingEquivInl V γ
          (γ ((SpiderGraph.rootStarEquiv γ).symm s))).symm).toEquiv)

private def unfoldingForestMultiSigmaIso {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Quiver.Equiv
      (UnfoldingForest (fun p : (i : Fin n) × Fin (m i) ↦
        (MultiSpiderGraph.comp p.1 (ρ p.1 p.2) : MultiSpiderGraph G ρ)))
      (DisjointUnionQuiver (fun i : Fin n ↦
        UnfoldingForest (fun j : Fin (m i) ↦
          (MultiSpiderGraph.comp i (ρ i j) : MultiSpiderGraph G ρ)))) where
  objEquiv :=
    { toFun := fun a ↦ ⟨a.idx.1, ⟨a.idx.2, a.val⟩⟩
      invFun := fun b ↦ ⟨⟨b.idx, b.val.idx⟩, b.val.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := fun {a b} ↦
    { toFun := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩; dsimp at h
        injection h with hi hj; subst hi; have hj' : j₁ = j₂ := eq_of_heq hj; subst hj'
        exact ⟨rfl, ⟨rfl, e⟩⟩
      invFun := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩; dsimp at h
        rcases e with ⟨hj, e'⟩; dsimp at hj
        subst h; subst hj; exact ⟨rfl, e'⟩
      left_inv := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩; dsimp at h
        injection h with hi hj; subst hi; have hj' : j₁ = j₂ := eq_of_heq hj; subst hj'; rfl
      right_inv := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩; dsimp at h
        rcases e with ⟨hj, e'⟩; dsimp at hj
        subst h; subst hj; rfl }

/-- Deleting the root of the unfolding tree of `MultiSpiderGraph G ρ` produces a quiver isomorphic
to the disjoint union of unfolding forests `DisjointUnionQuiver (fun i ↦ UnfoldingForest (ρ i))`. -/
noncomputable def unfoldingComplRootMultiSpiderGraphEquiv {n : ℕ} {G : Fin n → Type u}
    [∀ i, Quiver.{v} (G i)] {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Quiver.Equiv
      (ComplSubquiver ({unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ)} :
        Set (UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ))))
      (DisjointUnionQuiver (fun i : Fin n ↦ UnfoldingForest (ρ i))) :=
  let e1 := unfoldingComplRootEquiv (MultiSpiderGraph.root : MultiSpiderGraph G ρ)
  let e2 : Quiver.Equiv
      (UnfoldingForest (fun s : Star (MultiSpiderGraph.root : MultiSpiderGraph G ρ) ↦ s.1))
      (UnfoldingForest (fun p : (i : Fin n) × Fin (m i) ↦
        (MultiSpiderGraph.comp p.1 (ρ p.1 p.2) : MultiSpiderGraph G ρ))) :=
    DisjointUnionQuiver.reindexEquiv (MultiSpiderGraph.rootStarEquiv ρ).symm fun s ↦
      (unfoldingRootCast (congrArg Sigma.fst
        ((MultiSpiderGraph.rootStarEquiv ρ).apply_symm_apply s)).symm :
        RootedEquiv _ _
          (UnfoldingVertex (MultiSpiderGraph.comp ((MultiSpiderGraph.rootStarEquiv ρ).symm s).1
            (ρ ((MultiSpiderGraph.rootStarEquiv ρ).symm s).1
              ((MultiSpiderGraph.rootStarEquiv ρ).symm s).2) : MultiSpiderGraph G ρ))
          _).toEquiv
  let e3 := unfoldingForestMultiSigmaIso ρ
  let e4 : Quiver.Equiv
      (DisjointUnionQuiver (fun i : Fin n ↦
        UnfoldingForest (fun j : Fin (m i) ↦
          (MultiSpiderGraph.comp i (ρ i j) : MultiSpiderGraph G ρ))))
      (DisjointUnionQuiver (fun i : Fin n ↦ UnfoldingForest (ρ i))) :=
    DisjointUnionQuiver.reindexEquiv (_root_.Equiv.refl (Fin n)) fun i ↦
      DisjointUnionQuiver.reindexEquiv (_root_.Equiv.refl (Fin (m i))) fun j ↦
        (MultiSpiderGraph.unfoldingEquivComp G ρ i (ρ i j)).symm.toEquiv
  ((e1.comp e2).comp e3).comp e4

end SpiderAndForests

/-! ### 3. Graph-Monoid Sufficiency for Almost-Isomorphic Unfolding Forests -/

section GraphMonoidSufficiency

private def FinsuppIdx {V : Type u} (x : V →₀ ℕ) : Type u :=
  Σ v : V, Fin (x v)

private def finsuppVert {V : Type u} (x : V →₀ ℕ) : FinsuppIdx x → V :=
  Sigma.fst

private instance instFiniteFinsuppIdx {V : Type u} (x : V →₀ ℕ) : Finite (FinsuppIdx x) :=
  Finite.of_equiv (Σ v : x.support, Fin (x v.val))
    { toFun := fun ⟨⟨v, _⟩, k⟩ ↦ ⟨v, k⟩
      invFun := fun ⟨v, k⟩ ↦
        ⟨⟨v, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))⟩, k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def unfoldingForestUnitEquiv {V : Type u} [Quiver.{v} V] (u : V) :
    Quiver.Equiv (DisjointUnionQuiver (fun _ : Unit ↦ UnfoldingVertex u)) (UnfoldingVertex u) where
  objEquiv :=
    { toFun := fun a ↦ a.val
      invFun := fun p ↦ ⟨(), p⟩
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := fun {_ _} ↦
    { toFun := fun ⟨_, e⟩ ↦ e
      invFun := fun e ↦ ⟨rfl, e⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def unfoldingForestSingleEquiv {V : Type u} [Quiver.{v} V] (u : V) :
    Quiver.Equiv (UnfoldingForest (finsuppVert (Finsupp.single u 1))) (UnfoldingVertex u) :=
  let σ : FinsuppIdx (Finsupp.single u 1) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨u, ⟨0, by simp⟩⟩
      left_inv := fun ⟨v, k⟩ ↦ by
        have hv : v = u := by
          by_contra hne; have hk := k.isLt; simp [Finsupp.single_eq_of_ne hne] at hk
        subst hv
        have hk0 : k = ⟨0, by simp⟩ := Fin.ext (by have hk := k.isLt; simp at hk; omega)
        rw [hk0]
      right_inv := fun () ↦ rfl }
  let θ (a : FinsuppIdx (Finsupp.single u 1)) :
      Quiver.Equiv (UnfoldingVertex (finsuppVert (Finsupp.single u 1) a)) (UnfoldingVertex u) := by
    rcases a with ⟨v, k⟩
    have hv : v = u := by
      by_contra hne; have hk := k.isLt; simp [Finsupp.single_eq_of_ne hne] at hk
    subst hv
    exact (unfoldingRootCast rfl).toEquiv
  (DisjointUnionQuiver.reindexEquiv σ θ).comp (unfoldingForestUnitEquiv u)

private lemma finset_sum_finsupp_single_apply {V : Type u} {ι : Type w} (s : Finset ι)
    (f : ι → V) (v : V) :
    (∑ i ∈ s, Finsupp.single (f i) 1) v = ∑ i ∈ s, Finsupp.single (f i) 1 v := by
  let ev : (V →₀ ℕ) →+ ℕ :=
    ⟨⟨fun g ↦ g v, zero_apply v⟩, fun g₁ g₂ ↦ add_apply g₁ g₂ v⟩
  exact map_sum ev _ s

private lemma finset_sum_single_eq_card {V : Type u} {ι : Type w} [DecidableEq V] [Fintype ι]
    (f : ι → V) (v : V) :
    (∑ i : ι, Finsupp.single (f i) 1 v) = Fintype.card { i : ι // f i = v } := by
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private noncomputable def unfoldingForestFinsumStarEquiv {V : Type u} [Quiver.{v} V] (u : V)
    [Finite (Star u)] :
    Quiver.Equiv (UnfoldingForest (fun s : Star u ↦ s.1))
      (UnfoldingForest (finsuppVert (∑ᶠ s : Star u, Finsupp.single s.1 1))) := by
  classical
  let _ : Fintype (Star u) := Fintype.ofFinite _
  let x := ∑ᶠ s : Star u, Finsupp.single s.1 1
  have hx : ∀ v : V, x v = Fintype.card { s : Star u // s.1 = v } := fun v ↦ by
    change (∑ᶠ s : Star u, Finsupp.single s.1 1) v = _
    rw [finsum_eq_sum_of_fintype, finset_sum_finsupp_single_apply, finset_sum_single_eq_card]
  let σ : Star u ≃ FinsuppIdx x :=
    ((_root_.Equiv.sigmaFiberEquiv (fun s : Star u ↦ s.1)).symm.trans
      (_root_.Equiv.sigmaCongrRight fun v ↦ Fintype.equivFin { s : Star u // s.1 = v })).trans
      (_root_.Equiv.sigmaCongrRight fun v ↦ finCongr (hx v).symm)
  exact DisjointUnionQuiver.reindexEquiv σ fun s ↦ (unfoldingRootCast rfl).toEquiv

private lemma finAddLeft {a b : ℕ} (k : Fin (a + b)) (k₁ : Fin a)
    (h : finSumFinEquiv.symm k = Sum.inl k₁) :
    finSumFinEquiv (Sum.inl k₁) = k := by
  rw [← h, _root_.Equiv.apply_symm_apply]

private lemma finAddRight {a b : ℕ} (k : Fin (a + b)) (k₂ : Fin b)
    (h : finSumFinEquiv.symm k = Sum.inr k₂) :
    finSumFinEquiv (Sum.inr k₂) = k := by
  rw [← h, _root_.Equiv.apply_symm_apply]

private lemma gSum_sigma_eq {V : Type u} (x y : V →₀ ℕ) (a : FinsuppIdx (x + y)) :
    Sum.elim (finsuppVert x) (finsuppVert y)
      (match finSumFinEquiv.symm (a.2.cast (add_apply x y a.1)) with
        | Sum.inl k₁ => Sum.inl ⟨a.1, k₁⟩
        | Sum.inr k₂ => Sum.inr ⟨a.1, k₂⟩) = finsuppVert (x + y) a := by
  rcases a with ⟨v, k⟩
  dsimp [finsuppVert]
  split <;> rfl

private noncomputable def unfoldingForestAddEquiv {V : Type u} [Quiver.{v} V] (x y : V →₀ ℕ) :
    Quiver.Equiv (UnfoldingForest (finsuppVert (x + y)))
      (DisjointUnionQuiver (fun b : Bool ↦
        UnfoldingForest (finsuppVert (cond b x y)))) :=
  let σ : FinsuppIdx (x + y) ≃ FinsuppIdx x ⊕ FinsuppIdx y :=
    { toFun := fun a ↦
        match finSumFinEquiv.symm (a.2.cast (add_apply x y a.1)) with
        | Sum.inl k₁ => Sum.inl ⟨a.1, k₁⟩
        | Sum.inr k₂ => Sum.inr ⟨a.1, k₂⟩
      invFun := fun
        | Sum.inl ⟨v, k₁⟩ => ⟨v, (finSumFinEquiv (Sum.inl k₁)).cast (add_apply x y v).symm⟩
        | Sum.inr ⟨v, k₂⟩ => ⟨v, (finSumFinEquiv (Sum.inr k₂)).cast (add_apply x y v).symm⟩
      left_inv := fun ⟨v, k⟩ ↦ by
        rcases h : finSumFinEquiv.symm (k.cast (add_apply x y v)) with k₁ | k₂
        · dsimp only; rw [h]; dsimp only
          rw [finAddLeft (k.cast (add_apply x y v)) k₁ h]; rfl
        · dsimp only; rw [h]; dsimp only
          rw [finAddRight (k.cast (add_apply x y v)) k₂ h]; rfl
      right_inv := fun
        | Sum.inl ⟨v, k₁⟩ => by simp
        | Sum.inr ⟨v, k₂⟩ => by simp }
  let gSum : FinsuppIdx x ⊕ FinsuppIdx y → V := Sum.elim (finsuppVert x) (finsuppVert y)
  let e1 : Quiver.Equiv (UnfoldingForest (finsuppVert (x + y))) (UnfoldingForest gSum) :=
    DisjointUnionQuiver.reindexEquiv σ fun a ↦
      (unfoldingRootCast (gSum_sigma_eq x y a).symm).toEquiv
  let toE2 : UnfoldingForest gSum →
      DisjointUnionQuiver (fun b : Bool ↦ UnfoldingForest (finsuppVert (cond b x y)))
    | ⟨Sum.inl i, p⟩ => ⟨true, ⟨i, p⟩⟩
    | ⟨Sum.inr j, q⟩ => ⟨false, ⟨j, q⟩⟩
  let invE2 : DisjointUnionQuiver (fun b : Bool ↦ UnfoldingForest (finsuppVert (cond b x y))) →
      UnfoldingForest gSum
    | ⟨true, ⟨i, p⟩⟩ => ⟨Sum.inl i, p⟩
    | ⟨false, ⟨j, q⟩⟩ => ⟨Sum.inr j, q⟩
  let e2 : Quiver.Equiv (UnfoldingForest gSum)
      (DisjointUnionQuiver (fun b : Bool ↦ UnfoldingForest (finsuppVert (cond b x y)))) :=
    { objEquiv :=
        { toFun := toE2
          invFun := invE2
          left_inv := fun | ⟨Sum.inl _, _⟩ | ⟨Sum.inr _, _⟩ => rfl
          right_inv := fun | ⟨true, ⟨_, _⟩⟩ | ⟨false, ⟨_, _⟩⟩ => rfl }
      homEquiv := fun {a b} ↦ by
        rcases a with ⟨i₁ | j₁, x₁⟩ <;> rcases b with ⟨i₂ | j₂, x₂⟩
        · exact
            { toFun := fun ⟨h, e⟩ ↦ by injection h with hi; subst hi; exact ⟨rfl, ⟨rfl, e⟩⟩
              invFun := fun ⟨_, ⟨h, e⟩⟩ ↦ by dsimp [toE2] at h; subst h; exact ⟨rfl, e⟩
              left_inv := fun ⟨h, e⟩ ↦ by injection h with hi; subst hi; rfl
              right_inv := fun ⟨_, ⟨h, e⟩⟩ ↦ by dsimp [toE2] at h; subst h; rfl }
        · exact
            { toFun := fun ⟨h, _⟩ ↦ by cases h
              invFun := fun ⟨h, _⟩ ↦ by cases h
              left_inv := fun ⟨h, _⟩ ↦ by cases h
              right_inv := fun ⟨h, _⟩ ↦ by cases h }
        · exact
            { toFun := fun ⟨h, _⟩ ↦ by cases h
              invFun := fun ⟨h, _⟩ ↦ by cases h
              left_inv := fun ⟨h, _⟩ ↦ by cases h
              right_inv := fun ⟨h, _⟩ ↦ by cases h }
        · exact
            { toFun := fun ⟨h, e⟩ ↦ by injection h with hj; subst hj; exact ⟨rfl, ⟨rfl, e⟩⟩
              invFun := fun ⟨_, ⟨h, e⟩⟩ ↦ by dsimp [toE2] at h; subst h; exact ⟨rfl, e⟩
              left_inv := fun ⟨h, e⟩ ↦ by injection h with hj; subst hj; rfl
              right_inv := fun ⟨_, ⟨h, e⟩⟩ ↦ by dsimp [toE2] at h; subst h; rfl } }
  e1.comp e2

private def unfoldingForestAddCon (V : Type u) [Quiver.{v} V] : AddCon (V →₀ ℕ) where
  r x y := AlmostIsomorphic (UnfoldingForest (finsuppVert x)) (UnfoldingForest (finsuppVert y))
  iseqv :=
    { refl := fun _ ↦ AlmostIsomorphic.refl _
      symm := AlmostIsomorphic.symm
      trans := AlmostIsomorphic.trans }
  add' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    have hpt : ∀ b : Bool, AlmostIsomorphic
        (UnfoldingForest (finsuppVert (cond b x₁ x₂)))
        (UnfoldingForest (finsuppVert (cond b y₁ y₂)))
      | true => h₁
      | false => h₂
    exact ((AlmostIsomorphic.ofEquiv (unfoldingForestAddEquiv x₁ x₂)).trans
      (DisjointUnionQuiver.almostIsomorphic_of_pointwise (_root_.Equiv.refl Bool) hpt)).trans
      (AlmostIsomorphic.ofEquiv (unfoldingForestAddEquiv y₁ y₂).symm)

private theorem almostIsomorphic_unfoldingComplRoot {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] (R : V)
    (e : Quiver.Equiv (ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))) W) :
    AlmostIsomorphic (UnfoldingVertex R) W := by
  classical
  have hpc : IsPrefixClosed ({unfoldingRoot R} : Finset (UnfoldingVertex R)) := by
    intro a b ⟨f⟩ hb
    rw [Finset.mem_singleton] at hb
    have hlen : (unfoldingRoot R).path.length = (a.path.cons f.down.arrow).length := by
      rw [← hb]; exact congrArg Quiver.Path.length f.down.eq_cons
    simp at hlen
  have hmem_s {z : UnfoldingVertex R} :
      z ∉ (({unfoldingRoot R} : Finset (UnfoldingVertex R)) : Set (UnfoldingVertex R)) ↔
        z ∉ ({unfoldingRoot R} : Set (UnfoldingVertex R)) := by simp
  let eCompl : Quiver.Equiv
      (ComplSubquiver (({unfoldingRoot R} : Finset (UnfoldingVertex R)) : Set (UnfoldingVertex R)))
      (ComplSubquiver ((∅ : Finset W) : Set W)) :=
    { objEquiv :=
        { toFun := fun p ↦
            (complEmptyEquiv W).objEquiv.symm (e.objEquiv ⟨p.val, hmem_s.mp p.property⟩)
          invFun := fun q ↦
            let x := e.objEquiv.symm ((complEmptyEquiv W).objEquiv q)
            ⟨x.val, hmem_s.mpr x.property⟩
          left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
            dsimp
            rw [(complEmptyEquiv W).objEquiv.apply_symm_apply, e.objEquiv.symm_apply_apply]
          right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
            dsimp
            rw [e.objEquiv.apply_symm_apply, (complEmptyEquiv W).objEquiv.symm_apply_apply] }
      homEquiv := fun {p₁ p₂} ↦
        e.homEquiv (a := ⟨p₁.val, hmem_s.mp p₁.property⟩) (b := ⟨p₂.val, hmem_s.mp p₂.property⟩) }
  exact ⟨{unfoldingRoot R}, ∅, hpc, isPrefixClosed_empty, ⟨eCompl⟩⟩

private lemma almostIsomorphic_unfoldingForest_of_graphMonoid_mk_eq {V : Type u} [Quiver.{v} V]
    {x y : V →₀ ℕ} (h : GraphMonoid.mk x = GraphMonoid.mk y) :
    AlmostIsomorphic (UnfoldingForest (finsuppVert x)) (UnfoldingForest (finsuppVert y)) := by
  have hrel : graphMonoidAddCon V x y := GraphMonoid.mk_eq_mk_iff.mp h
  rw [graphMonoidAddCon_def] at hrel
  refine (AddCon.addConGen_le (c := unfoldingForestAddCon V)).mpr ?_ hrel
  rintro _ _ ⟨u, hu, rfl, rfl⟩
  have _ : Finite (Star u) := hu.2
  have hstep : AlmostIsomorphic (UnfoldingVertex u) (UnfoldingForest (fun s : Star u ↦ s.1)) :=
    almostIsomorphic_unfoldingComplRoot u (unfoldingComplRootEquiv u)
  exact ((AlmostIsomorphic.ofEquiv (unfoldingForestSingleEquiv u)).trans hstep).trans
    (AlmostIsomorphic.ofEquiv (unfoldingForestFinsumStarEquiv u))

private noncomputable def finsuppOfTuple {V : Type u} {m : ℕ} (γ : Fin m → V) : V →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single (γ j) 1

private lemma graphMonoid_mk_finsuppOfTuple {V : Type u} [Quiver.{v} V] {m : ℕ} (γ : Fin m → V) :
    GraphMonoid.mk (finsuppOfTuple γ) = ∑ j : Fin m, GraphMonoid.of (γ j) := by
  simp only [finsuppOfTuple, map_sum, GraphMonoid.mk_single_one]

private noncomputable def unfoldingForestTupleEquiv {V : Type u} [Quiver.{v} V]
    {m : ℕ} (γ : Fin m → V) :
    Quiver.Equiv (UnfoldingForest γ) (UnfoldingForest (finsuppVert (finsuppOfTuple γ))) := by
  classical
  have hx : ∀ v : V, finsuppOfTuple γ v = Fintype.card { j : Fin m // γ j = v } := fun v ↦ by
    dsimp [finsuppOfTuple]
    rw [finset_sum_finsupp_single_apply, finset_sum_single_eq_card]
  let σ : Fin m ≃ FinsuppIdx (finsuppOfTuple γ) :=
    ((_root_.Equiv.sigmaFiberEquiv γ).symm.trans
      (_root_.Equiv.sigmaCongrRight fun v ↦ Fintype.equivFin { j : Fin m // γ j = v })).trans
      (_root_.Equiv.sigmaCongrRight fun v ↦ finCongr (hx v).symm)
  exact DisjointUnionQuiver.reindexEquiv σ fun j ↦ (unfoldingRootCast rfl).toEquiv

/-- **Graph-monoid sufficiency for unfolding forests**: if two vertex tuples `γ₁ : Fin m₁ → V` and
`γ₂ : Fin m₂ → V` have equal sums in `Quiver.GraphMonoid V`, then their unfolding forests are
almost isomorphic. -/
theorem almostIsomorphic_unfoldingForest_of_graphMonoid_eq
    {V : Type u} [Quiver.{v} V] {m₁ m₂ : ℕ} (γ₁ : Fin m₁ → V) (γ₂ : Fin m₂ → V)
    (hEq : ∑ j : Fin m₁, GraphMonoid.of (γ₁ j) = ∑ j : Fin m₂, GraphMonoid.of (γ₂ j)) :
    AlmostIsomorphic (UnfoldingForest γ₁) (UnfoldingForest γ₂) := by
  have hmk : GraphMonoid.mk (finsuppOfTuple γ₁) = GraphMonoid.mk (finsuppOfTuple γ₂) := by
    rw [graphMonoid_mk_finsuppOfTuple, graphMonoid_mk_finsuppOfTuple, hEq]
  exact ((AlmostIsomorphic.ofEquiv (unfoldingForestTupleEquiv γ₁)).trans
    (almostIsomorphic_unfoldingForest_of_graphMonoid_mk_eq hmk)).trans
    (AlmostIsomorphic.ofEquiv (unfoldingForestTupleEquiv γ₂).symm)

/-- **Graph-monoid sufficiency for spider graphs**: if two vertex tuples `γ₁ : Fin m₁ → V` and
`γ₂ : Fin m₂ → V` have equal sums in `Quiver.GraphMonoid V`, then the unfolding trees of
`SpiderGraph V γ₁` and `SpiderGraph V γ₂` are almost isomorphic. -/
theorem almostIsomorphicUnfoldingTrees_spiderGraph_of_graphMonoid_eq
    {V : Type u} [Quiver.{v} V] {m₁ m₂ : ℕ} (γ₁ : Fin m₁ → V) (γ₂ : Fin m₂ → V)
    (hEq : ∑ j : Fin m₁, GraphMonoid.of (γ₁ j) = ∑ j : Fin m₂, GraphMonoid.of (γ₂ j)) :
    AlmostIsomorphicUnfoldingTrees
      (SpiderGraph.root : SpiderGraph V γ₁) (SpiderGraph.root : SpiderGraph V γ₂) :=
  ((almostIsomorphic_unfoldingComplRoot _ (unfoldingComplRootSpiderGraphEquiv γ₁)).trans
    (almostIsomorphic_unfoldingForest_of_graphMonoid_eq γ₁ γ₂ hEq)).trans
    (almostIsomorphic_unfoldingComplRoot _ (unfoldingComplRootSpiderGraphEquiv γ₂)).symm

end GraphMonoidSufficiency

end Quiver
