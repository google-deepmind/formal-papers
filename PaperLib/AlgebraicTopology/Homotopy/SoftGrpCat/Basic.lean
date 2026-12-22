/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Soft Sets, Soft Groups, Morphisms, and Soft Products

This module develops the foundational theory of Molodtsov soft sets, soft subsets, Aktaş–Çağman
soft groups, bundled soft group objects, soft group homomorphisms and isomorphisms, and binary
and finite soft products, all verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `SoftGroup.SoftSet`: a soft set `(F, A)` over a universe `U` with parameter subset `A ⊆ E` and
  set-valued approximation map `F : A → Set U`.
* `SoftGroup.SoftSet.IsSoftSubset`: the soft subset relation `(F, A) ⊑ (G, B)`.
* `SoftGroup.SoftSet.IsSoftGroup`: predicate that every approximation `F(a)` of a soft set over a
  group `G` is the carrier of a subgroup of `G`.
* `SoftGroup.SoftGrpCat`: bundled soft groups `(F, A)_G`, equipped with conversions to and from
  `SoftSet` (`SoftGrpCat.mkOf`, `SoftGrpCat.approxSet`, `SoftGrpCat.toSoftSet`,
  `SoftGrpCat.restrictSoftSet`, `SoftGrpCat.restrict`, `SoftSet.toSoftGrpCat`).
* `SoftGroup.IsTrivialSoftGroup` and `SoftGroup.IsCompletelySoftGroup`: trivial (`F(x) = {1}`) and
  completely soft (`F(x) = G`) groups.
* `SoftGroup.IsSoftGroupHom` and `SoftGroup.SoftGroupHom`: unbundled power-set diagram predicate
  and bundled morphisms `(f, p) : (F, A)_G → (H, B)_K`, together with `SoftGroupHom.id` and
  `SoftGroupHom.comp`.
* `SoftGroup.SoftGroupHom.IsSoftGroupIso`, `SoftGroup.SoftGroupHom.invOfIso`, and
  `SoftGroup.AreSoftGroupIso`: soft group isomorphisms, explicit two-sided inverses, and the
  isomorphism relation.
* `SoftGroup.softProd` and `SoftGroup.finSoftProd`: binary and finite `n`-fold soft products of
  soft groups.

## Main results

* `SoftGroup.SoftSet.instPartialOrder`: partial order structure on soft sets induced by
  `SoftSet.IsSoftSubset`.
* `SoftGroup.IsSoftGroupHom.comp`, `SoftGroup.SoftGroupHom.comp_assoc`,
  `SoftGroup.SoftGroupHom.id_comp`, `SoftGroup.SoftGroupHom.comp_id`: closure under composition
  and category laws for soft group homomorphisms.
* `SoftGroup.SoftGroupHom.invOfIso_comp`, `SoftGroup.SoftGroupHom.comp_invOfIso`,
  `SoftGroup.SoftGroupHom.isSoftGroupIso_invOfIso`: two-sided invertibility of soft group
  isomorphisms.
* `SoftGroup.AreSoftGroupIso.refl`, `SoftGroup.AreSoftGroupIso.symm`,
  `SoftGroup.AreSoftGroupIso.trans`: soft group isomorphism is an equivalence relation.
* `SoftGroup.AreSoftGroupIso.isTrivialSoftGroup_iff`,
  `SoftGroup.AreSoftGroupIso.isCompletelySoftGroup_iff`: invariance of triviality and
  completeness under soft group isomorphism.
* `SoftGroup.not_isCompletelySoftGroup_of_isTrivialSoftGroup`,
  `SoftGroup.not_isTrivialSoftGroup_of_isCompletelySoftGroup`,
  `SoftGroup.exists_trivial_and_completely_not_iso`: mutual exclusivity and non-isomorphism of
  trivial and completely soft groups over nontrivial groups with nonempty parameter types.

## References

* D. Molodtsov, *Soft set theory—First results*, Computers & Mathematics with Applications
  **37** (1999), no. 4–5, 19–31, `doi:10.1016/s0898-1221(99)00056-5`.
* H. Aktaş and N. Çağman, *Soft sets and soft groups*, Information Sciences **177** (2007),
  no. 13, 2726–2735, `doi:10.1016/j.ins.2006.12.008`, `Zbl 1119.03050`.
* S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, `ISBN 048680903X`,
  `Zbl 1348.18001`.
* Nazmiye Alemdar, Hasan Arslan, *A Note on the Soft Group Category*, arXiv:2307.16493 (2023)
  (source licensed under CC BY 4.0).

## Tags

soft set, soft group, soft group homomorphism, soft group isomorphism, soft product
-/

public section

namespace SoftGroup

universe u v

/-! ### Soft sets and soft subsets -/

/-- A soft set `(F, A)` over a universal type `U` relative to a parameter universe `E`, consisting
of a parameter subset `paramSet : Set E` and an approximation map `approx : paramSet → Set U`. -/
@[ext]
structure SoftSet (U : Type u) (E : Type v) where
  /-- The subset `A ⊆ E` of active parameters. -/
  paramSet : Set E
  /-- The set-valued approximation map `F : A → P(U)`. -/
  approx : paramSet → Set U

namespace SoftSet

/-- Extensionality for soft sets given equality of parameter subsets and pointwise equality of
approximations along that subset equality. -/
theorem ext_of_paramSet_eq {U : Type u} {E : Type v} {S₁ S₂ : SoftSet U E}
    (hP : S₁.paramSet = S₂.paramSet)
    (hA : ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.val, hP ▸ a.property⟩) : S₁ = S₂ := by
  rcases S₁ with ⟨P₁, F₁⟩
  rcases S₂ with ⟨P₂, F₂⟩
  dsimp only at hP hA
  subst hP
  congr
  exact funext hA

/-- A soft set `S₁ = (F, A)` is a soft subset of `S₂ = (G, B)` over the same universe `U` if
`A ⊆ B` and `F(a) = G(a)` for every `a ∈ A`. -/
@[expose]
def IsSoftSubset {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) : Prop :=
  ∃ h : S₁.paramSet ⊆ S₂.paramSet, ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.val, h a.property⟩

/-- Definitional unfolding of `SoftSet.IsSoftSubset`. -/
theorem isSoftSubset_def {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    S₁.IsSoftSubset S₂ =
      (∃ h : S₁.paramSet ⊆ S₂.paramSet,
        ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.val, h a.property⟩) := rfl

/-- Characterization of `SoftSet.IsSoftSubset` in terms of parameter inclusion and pointwise
agreement of approximations. -/
theorem isSoftSubset_iff {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    S₁.IsSoftSubset S₂ ↔
      ∃ h : S₁.paramSet ⊆ S₂.paramSet,
        ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.val, h a.property⟩ := Iff.rfl

/-- Reflexivity of the soft subset relation. -/
theorem IsSoftSubset.refl {U : Type u} {E : Type v} (S : SoftSet U E) : S.IsSoftSubset S :=
  ⟨Set.Subset.rfl, fun _ ↦ rfl⟩

/-- Transitivity of the soft subset relation. -/
theorem IsSoftSubset.trans {U : Type u} {E : Type v} {S₁ S₂ S₃ : SoftSet U E}
    (h₁₂ : S₁.IsSoftSubset S₂) (h₂₃ : S₂.IsSoftSubset S₃) : S₁.IsSoftSubset S₃ := by
  rcases h₁₂ with ⟨hP₁₂, hF₁₂⟩
  rcases h₂₃ with ⟨hP₂₃, hF₂₃⟩
  exact ⟨hP₁₂.trans hP₂₃, fun a ↦ (hF₁₂ a).trans (hF₂₃ ⟨a.val, hP₁₂ a.property⟩)⟩

/-- Antisymmetry of the soft subset relation. -/
theorem IsSoftSubset.antisymm {U : Type u} {E : Type v} {S₁ S₂ : SoftSet U E}
    (h₁₂ : S₁.IsSoftSubset S₂) (h₂₁ : S₂.IsSoftSubset S₁) : S₁ = S₂ := by
  rcases h₁₂ with ⟨hP₁₂, hF₁₂⟩
  rcases h₂₁ with ⟨hP₂₁, _⟩
  exact ext_of_paramSet_eq (Set.Subset.antisymm hP₁₂ hP₂₁) hF₁₂

/-- Partial order on `SoftSet U E` induced by the soft subset relation `IsSoftSubset`. -/
instance instPartialOrder {U : Type u} {E : Type v} : PartialOrder (SoftSet U E) where
  le := IsSoftSubset
  le_refl := IsSoftSubset.refl
  le_trans := fun _ _ _ ↦ IsSoftSubset.trans
  le_antisymm := fun _ _ ↦ IsSoftSubset.antisymm

/-- Order relation on `SoftSet U E` agrees with `SoftSet.IsSoftSubset`. -/
@[simp, grind =]
theorem le_iff_isSoftSubset {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    (S₁ ≤ S₂) ↔ S₁.IsSoftSubset S₂ := Iff.rfl

/-! ### Soft groups over a group `G` and bundled soft group objects -/

/-- A soft set `(F, A)` over a group `G` is a soft group over `G` if `F(a)` is the carrier of a
subgroup of `G` for every parameter `a ∈ A`. -/
@[expose]
def IsSoftGroup {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) : Prop :=
  ∀ a : S.paramSet, ∃ H : Subgroup G, (H : Set G) = S.approx a

/-- Definitional unfolding of `SoftSet.IsSoftGroup`. -/
theorem isSoftGroup_def {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) :
    S.IsSoftGroup = (∀ a : S.paramSet, ∃ H : Subgroup G, (H : Set G) = S.approx a) := rfl

/-- Pointwise subgroup characterization of `SoftSet.IsSoftGroup`. -/
theorem isSoftGroup_iff {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) :
    S.IsSoftGroup ↔ ∀ a : S.paramSet, ∃ H : Subgroup G, (H : Set G) = S.approx a := Iff.rfl

end SoftSet

/-- A bundled soft group `(F, A)_G`, consisting of a group `Grp`, a parameter type `Param`, and a
subgroup-valued approximation map `approx : Param → Subgroup Grp`. -/
structure SoftGrpCat : Type (u + 1) where
  /-- The underlying group `G` of `(F, A)_G`. -/
  Grp : Type u
  /-- The group structure on `Grp`. -/
  [instGroup : Group Grp]
  /-- The active parameter type `A` of `(F, A)_G`. -/
  Param : Type u
  /-- The subgroup-valued approximation map `F : A → Subgroup G`. -/
  approx : Param → Subgroup Grp

attribute [instance] SoftGrpCat.instGroup

namespace SoftGrpCat

/-- Constructor helper building `(F, A)_G` from an explicit group `G`, parameter type `A`, and
subgroup family `F : A → Subgroup G`. -/
@[expose]
def mkOf (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) : SoftGrpCat.{u} where
  Grp := G
  Param := A
  approx := F

/-- Underlying group of `SoftGrpCat.mkOf G A F`. -/
@[simp]
theorem mkOf_grp (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) :
    (mkOf G A F).Grp = G := rfl

/-- Parameter type of `SoftGrpCat.mkOf G A F`. -/
@[simp]
theorem mkOf_param (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) :
    (mkOf G A F).Param = A := rfl

/-- Subgroup approximation of `SoftGrpCat.mkOf G A F` at a parameter `a`. -/
@[simp, grind =]
theorem mkOf_approx (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) (a : A) :
    (mkOf G A F).approx a = F a := rfl

/-- The underlying set-valued approximation map `A → Set G` of a bundled soft group `(F, A)_G`. -/
@[expose]
def approxSet (X : SoftGrpCat.{u}) (a : X.Param) : Set X.Grp :=
  (X.approx a : Set X.Grp)

/-- Definitional unfolding of `SoftGrpCat.approxSet` as a function `X.Param → Set X.Grp`. -/
theorem approxSet_def (X : SoftGrpCat.{u}) :
    X.approxSet = fun a ↦ (X.approx a : Set X.Grp) := rfl

/-- Evaluation of `SoftGrpCat.approxSet` as the carrier set of `X.approx a`. -/
@[simp, grind =]
theorem approxSet_apply (X : SoftGrpCat.{u}) (a : X.Param) :
    X.approxSet a = (X.approx a : Set X.Grp) := rfl

/-- Membership in `X.approxSet a` agrees with membership in the subgroup `X.approx a`. -/
@[grind =]
theorem mem_approxSet_iff {X : SoftGrpCat.{u}} {a : X.Param} {g : X.Grp} :
    g ∈ X.approxSet a ↔ g ∈ X.approx a := Iff.rfl

/-- View a bundled soft group `(F, A)_G` as a `SoftSet` over `X.Grp` with full parameter set
`Set.univ ⊆ X.Param`. -/
@[expose]
def toSoftSet (X : SoftGrpCat.{u}) : SoftSet X.Grp X.Param where
  paramSet := Set.univ
  approx a := X.approxSet a.val

/-- Parameter subset of `X.toSoftSet`. -/
@[simp, grind =]
theorem toSoftSet_paramSet (X : SoftGrpCat.{u}) : X.toSoftSet.paramSet = Set.univ := rfl

/-- Approximation map of `X.toSoftSet`. -/
@[simp, grind =]
theorem toSoftSet_approx (X : SoftGrpCat.{u}) (a : X.toSoftSet.paramSet) :
    X.toSoftSet.approx a = (X.approx a.val : Set X.Grp) := rfl

/-- Every bundled soft group `(F, A)_G` yields a soft group in the unbundled `SoftSet` sense. -/
theorem isSoftGroup_toSoftSet (X : SoftGrpCat.{u}) : X.toSoftSet.IsSoftGroup :=
  fun a ↦ ⟨X.approx a.val, rfl⟩

/-- Restrict a bundled soft group `(F, A)_G` to a parameter subset `A' ⊆ A` as a `SoftSet` over
`X.Grp` with parameter universe `X.Param`. -/
@[expose]
def restrictSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) : SoftSet X.Grp X.Param where
  paramSet := A'
  approx a := X.approxSet a.val

/-- Parameter subset of `X.restrictSoftSet A'`. -/
@[simp, grind =]
theorem restrictSoftSet_paramSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrictSoftSet A').paramSet = A' := rfl

/-- Approximation map of `X.restrictSoftSet A'`. -/
@[simp, grind =]
theorem restrictSoftSet_approx (X : SoftGrpCat.{u}) (A' : Set X.Param)
    (a : (X.restrictSoftSet A').paramSet) :
    (X.restrictSoftSet A').approx a = (X.approx a.val : Set X.Grp) := rfl

/-- Restricting `(F, A)_G` to any parameter subset `A' ⊆ A` yields a soft group over `X.Grp`. -/
theorem isSoftGroup_restrictSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrictSoftSet A').IsSoftGroup :=
  fun a ↦ ⟨X.approx a.val, rfl⟩

/-- Any parameter restriction `(F|_{A'}, A')` of `(F, A)_G` is a soft subset of `(F, A)_G`. -/
theorem restrictSoftSet_le_toSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    X.restrictSoftSet A' ≤ X.toSoftSet :=
  ⟨Set.subset_univ A', fun _ ↦ rfl⟩

/-- Restrict a bundled soft group `(F, A)_G` to a parameter subset `A' ⊆ A` as an object of
`SoftGrpCat`. -/
@[expose]
def restrict (X : SoftGrpCat.{u}) (A' : Set X.Param) : SoftGrpCat.{u} :=
  mkOf X.Grp A' (fun a ↦ X.approx a.val)

/-- Underlying group of `X.restrict A'`. -/
@[simp]
theorem restrict_grp (X : SoftGrpCat.{u}) (A' : Set X.Param) : (X.restrict A').Grp = X.Grp := rfl

/-- Parameter type of `X.restrict A'`. -/
@[simp]
theorem restrict_param (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrict A').Param = ↥A' := rfl

/-- Subgroup approximation of `X.restrict A'` at `a : A'`. -/
@[simp, grind =]
theorem restrict_approx (X : SoftGrpCat.{u}) (A' : Set X.Param) (a : A') :
    (X.restrict A').approx a = X.approx a.val := rfl

end SoftGrpCat

/-- Turn an unbundled soft set `S` over `G` satisfying `S.IsSoftGroup` into a bundled object of
`SoftGrpCat`, recovering each subgroup `F(a) ≤ G` canonically from its carrier set `S.approx a`. -/
@[expose]
def SoftSet.toSoftGrpCat {G E : Type u} [Group G] (S : SoftSet G E) (hS : S.IsSoftGroup) :
    SoftGrpCat.{u} where
  Grp := G
  Param := S.paramSet
  approx a :=
    { carrier := S.approx a
      mul_mem' := by
        obtain ⟨H, hH⟩ := hS a
        intro x y hx hy
        rw [← hH] at hx hy ⊢
        exact H.mul_mem hx hy
      one_mem' := by
        obtain ⟨H, hH⟩ := hS a
        rw [← hH]
        exact H.one_mem
      inv_mem' := by
        obtain ⟨H, hH⟩ := hS a
        intro x hx
        rw [← hH] at hx ⊢
        exact H.inv_mem hx }

/-- Underlying group of `S.toSoftGrpCat hS`. -/
@[simp]
theorem SoftSet.toSoftGrpCat_grp {G E : Type u} [Group G] (S : SoftSet G E) (hS : S.IsSoftGroup) :
    (S.toSoftGrpCat hS).Grp = G := rfl

/-- Parameter type of `S.toSoftGrpCat hS`. -/
@[simp]
theorem SoftSet.toSoftGrpCat_param {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) : (S.toSoftGrpCat hS).Param = ↥S.paramSet := rfl

/-- The carrier set of `(S.toSoftGrpCat hS).approx a` coincides with `S.approx a`. -/
@[simp, grind =]
theorem SoftSet.coe_toSoftGrpCat_approx {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) (a : S.paramSet) :
    SetLike.coe ((S.toSoftGrpCat hS).approx a) = S.approx a := rfl

/-- Uniqueness of the subgroup recovered by `SoftSet.toSoftGrpCat` from its carrier set. -/
theorem SoftSet.toSoftGrpCat_approx_eq {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) (a : S.paramSet) {H : Subgroup G} (hH : (H : Set G) = S.approx a) :
    (S.toSoftGrpCat hS).approx a = H :=
  SetLike.coe_injective ((S.coe_toSoftGrpCat_approx hS a).trans hH.symm)

/-! ### Trivial and completely soft groups -/

/-- A soft group `(F, A)_G` is trivial (or an identity soft group) if `F(x) = ⊥` (`{1}`) for all
`x ∈ A`. -/
@[expose]
def IsTrivialSoftGroup (X : SoftGrpCat.{u}) : Prop :=
  ∀ x : X.Param, X.approx x = ⊥

/-- Definitional unfolding of `IsTrivialSoftGroup`. -/
theorem isTrivialSoftGroup_def (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X = (∀ x : X.Param, X.approx x = ⊥) := rfl

/-- Subgroup-level characterization of `IsTrivialSoftGroup`. -/
theorem isTrivialSoftGroup_iff (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X ↔ ∀ x : X.Param, X.approx x = ⊥ := Iff.rfl

/-- Set-level characterization of `IsTrivialSoftGroup`: every approximation set equals `{1}`. -/
theorem isTrivialSoftGroup_iff_approxSet (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X ↔ ∀ x : X.Param, X.approxSet x = {1} := by
  rw [isTrivialSoftGroup_iff]
  refine forall_congr' fun x ↦ ?_
  rw [SoftGrpCat.approxSet_apply, ← Subgroup.coe_bot, SetLike.coe_set_eq]

/-- A soft group `(F, A)_G` is a completely soft group if `F(x) = ⊤` (`G`) for all `x ∈ A`. -/
@[expose]
def IsCompletelySoftGroup (X : SoftGrpCat.{u}) : Prop :=
  ∀ x : X.Param, X.approx x = ⊤

/-- Definitional unfolding of `IsCompletelySoftGroup`. -/
theorem isCompletelySoftGroup_def (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X = (∀ x : X.Param, X.approx x = ⊤) := rfl

/-- Subgroup-level characterization of `IsCompletelySoftGroup`. -/
theorem isCompletelySoftGroup_iff (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X ↔ ∀ x : X.Param, X.approx x = ⊤ := Iff.rfl

/-- Set-level characterization of `IsCompletelySoftGroup`: every approximation set equals
`Set.univ`. -/
theorem isCompletelySoftGroup_iff_approxSet (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X ↔ ∀ x : X.Param, X.approxSet x = Set.univ := by
  rw [isCompletelySoftGroup_iff]
  refine forall_congr' fun x ↦ ?_
  rw [SoftGrpCat.approxSet_apply, ← Subgroup.coe_top, SetLike.coe_set_eq]

/-! ### Soft group homomorphisms, isomorphisms, and composition -/

/-- A pair `(f, p)` consisting of a group homomorphism `f : X.Grp →* Y.Grp` and a parameter map
`p : X.Param → Y.Param` is a soft group homomorphism from `X = (F, A)_G` to `Y = (H, B)_K` if the
power-set diagram `(Set.image f) ∘ F = H ∘ p` commutes. -/
@[expose]
def IsSoftGroupHom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param) : Prop :=
  (Set.image f) ∘ X.approxSet = Y.approxSet ∘ p

/-- Definitional unfolding of `IsSoftGroupHom`. -/
theorem isSoftGroupHom_def {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param) :
    IsSoftGroupHom f p = ((Set.image f) ∘ X.approxSet = Y.approxSet ∘ p) := rfl

/-- Commutativity of the power-set diagram `(Set.image f) ∘ F = H ∘ p` is equivalent to pointwise
equality `(F a).map f = H (p a)` of subgroups for every parameter `a`. -/
@[simp, grind =]
theorem isSoftGroupHom_iff_map {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp)
    (p : X.Param → Y.Param) :
    IsSoftGroupHom f p ↔ ∀ a : X.Param, (X.approx a).map f = Y.approx (p a) := by
  rw [isSoftGroupHom_def, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, SoftGrpCat.approxSet_apply,
    SoftGrpCat.approxSet_apply, ← Subgroup.coe_map, SetLike.coe_set_eq]

/-- The composition `(g.comp f, q ∘ p)` of two soft group homomorphisms `(f, p)` and `(g, q)` is a
soft group homomorphism. -/
theorem IsSoftGroupHom.comp {X Y Z : SoftGrpCat.{u}}
    {f : X.Grp →* Y.Grp} {p : X.Param → Y.Param}
    {g : Y.Grp →* Z.Grp} {q : Y.Param → Z.Param}
    (hg : IsSoftGroupHom g q) (hf : IsSoftGroupHom f p) :
    IsSoftGroupHom (g.comp f) (q ∘ p) := by
  rw [isSoftGroupHom_iff_map] at hg hf ⊢
  intro a
  rw [← Subgroup.map_map, hf a, hg (p a), Function.comp_apply]

/-- A bundled soft group homomorphism `(f, p) : X → Y` between soft groups `X = (F, A)_G` and
`Y = (H, B)_K`. -/
@[ext]
structure SoftGroupHom (X Y : SoftGrpCat.{u}) where
  /-- The underlying group homomorphism `f : G →* K`. -/
  hom : X.Grp →* Y.Grp
  /-- The underlying parameter map `p : A → B`. -/
  paramMap : X.Param → Y.Param
  /-- Subgroup compatibility `(F a).map f = H (p a)` for all `a ∈ A`. -/
  map_approx : ∀ a : X.Param, (X.approx a).map hom = Y.approx (paramMap a)

namespace SoftGroupHom

/-- Pointwise subgroup compatibility of a bundled `SoftGroupHom`. -/
@[simp, grind =]
theorem map_approx_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (a : X.Param) :
    (X.approx a).map u.hom = Y.approx (u.paramMap a) :=
  u.map_approx a

/-- Every bundled `SoftGroupHom` satisfies the power-set diagram predicate `IsSoftGroupHom`. -/
theorem isSoftGroupHom {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    IsSoftGroupHom u.hom u.paramMap :=
  (isSoftGroupHom_iff_map u.hom u.paramMap).mpr u.map_approx

/-- Power-set commutative diagram `(Set.image u.hom) ∘ X.approxSet = Y.approxSet ∘ u.paramMap` for
a bundled soft group homomorphism `u`. -/
theorem image_approxSet_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    (Set.image u.hom) ∘ X.approxSet = Y.approxSet ∘ u.paramMap :=
  u.isSoftGroupHom

/-- Bundle an unbundled pair `(f, p)` satisfying `IsSoftGroupHom f p` into a `SoftGroupHom`. -/
@[expose]
def ofIsSoftGroupHom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param)
    (h : IsSoftGroupHom f p) : SoftGroupHom X Y where
  hom := f
  paramMap := p
  map_approx := (isSoftGroupHom_iff_map f p).mp h

/-- Underlying group homomorphism of `ofIsSoftGroupHom f p h`. -/
@[simp, grind =]
theorem ofIsSoftGroupHom_hom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param)
    (h : IsSoftGroupHom f p) : (ofIsSoftGroupHom f p h).hom = f := rfl

/-- Underlying parameter map of `ofIsSoftGroupHom f p h`. -/
@[simp, grind =]
theorem ofIsSoftGroupHom_paramMap {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp)
    (p : X.Param → Y.Param) (h : IsSoftGroupHom f p) :
    (ofIsSoftGroupHom f p h).paramMap = p := rfl

/-- Identity soft group homomorphism `(1_G, 1_A)` on a soft group `X = (F, A)_G`. -/
@[expose]
def id (X : SoftGrpCat.{u}) : SoftGroupHom X X where
  hom := MonoidHom.id X.Grp
  paramMap := _root_.id
  map_approx := fun a ↦ Subgroup.map_id (X.approx a)

/-- Underlying group homomorphism of `SoftGroupHom.id X`. -/
@[simp, grind =]
theorem id_hom (X : SoftGrpCat.{u}) : (id X).hom = MonoidHom.id X.Grp := rfl

/-- Underlying parameter map of `SoftGroupHom.id X`. -/
@[simp, grind =]
theorem id_paramMap (X : SoftGrpCat.{u}) : (id X).paramMap = _root_.id := rfl

/-- Composition `v.comp u : X → Z` of two bundled soft group homomorphisms `u : X → Y` and
`v : Y → Z`. -/
@[expose]
def comp {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    SoftGroupHom X Z where
  hom := v.hom.comp u.hom
  paramMap := v.paramMap ∘ u.paramMap
  map_approx := fun a ↦
    ((isSoftGroupHom_iff_map _ _).mp (IsSoftGroupHom.comp v.isSoftGroupHom u.isSoftGroupHom)) a

/-- Underlying group homomorphism of `v.comp u`. -/
@[simp, grind =]
theorem comp_hom {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    (v.comp u).hom = v.hom.comp u.hom := rfl

/-- Underlying parameter map of `v.comp u`. -/
@[simp, grind =]
theorem comp_paramMap {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    (v.comp u).paramMap = v.paramMap ∘ u.paramMap := rfl

/-- Associativity of composition of soft group homomorphisms. -/
@[simp, grind =]
theorem comp_assoc {W X Y Z : SoftGrpCat.{u}} (w : SoftGroupHom Y Z) (v : SoftGroupHom X Y)
    (u : SoftGroupHom W X) : (w.comp v).comp u = w.comp (v.comp u) := by
  ext <;> rfl

/-- Left identity law for `SoftGroupHom.comp`. -/
@[simp, grind =]
theorem id_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : (id Y).comp u = u := by
  ext <;> rfl

/-- Right identity law for `SoftGroupHom.comp`. -/
@[simp, grind =]
theorem comp_id {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : u.comp (id X) = u := by
  ext <;> rfl

/-- A soft group homomorphism `u = (f, p)` is a soft group isomorphism if `f` is a bijective group
homomorphism (hence a group isomorphism) and `p` is a bijection. -/
@[expose]
def IsSoftGroupIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : Prop :=
  Function.Bijective u.hom ∧ Function.Bijective u.paramMap

/-- Definitional unfolding of `SoftGroupHom.IsSoftGroupIso`. -/
theorem isSoftGroupIso_def {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    u.IsSoftGroupIso = (Function.Bijective u.hom ∧ Function.Bijective u.paramMap) := rfl

/-- Characterization of `SoftGroupHom.IsSoftGroupIso` via bijectivity of both components. -/
theorem isSoftGroupIso_iff {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    u.IsSoftGroupIso ↔ Function.Bijective u.hom ∧ Function.Bijective u.paramMap := Iff.rfl

/-- The identity soft group homomorphism is a soft group isomorphism. -/
theorem IsSoftGroupIso.id (X : SoftGrpCat.{u}) : (id X).IsSoftGroupIso :=
  ⟨Function.bijective_id, Function.bijective_id⟩

/-- Soft group isomorphisms are closed under composition. -/
theorem IsSoftGroupIso.comp {X Y Z : SoftGrpCat.{u}} {v : SoftGroupHom Y Z} {u : SoftGroupHom X Y}
    (hv : v.IsSoftGroupIso) (hu : u.IsSoftGroupIso) : (v.comp u).IsSoftGroupIso :=
  ⟨hv.1.comp hu.1, hv.2.comp hu.2⟩

/-- Explicit inverse soft group homomorphism `u⁻¹ : Y → X` of a soft group isomorphism
`u : X → Y`. -/
noncomputable def invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso) :
    SoftGroupHom Y X where
  hom := (MulEquiv.ofBijective u.hom hu.1).symm.toMonoidHom
  paramMap := (Equiv.ofBijective u.paramMap hu.2).symm
  map_approx := by
    intro b
    let eG := MulEquiv.ofBijective u.hom hu.1
    let eP := Equiv.ofBijective u.paramMap hu.2
    have hb : u.paramMap (eP.symm b) = b := eP.apply_symm_apply b
    have hcomp : eG.symm.toMonoidHom.comp u.hom = MonoidHom.id X.Grp := by
      ext g
      exact eG.symm_apply_apply g
    calc
      (Y.approx b).map eG.symm.toMonoidHom
          = (Y.approx (u.paramMap (eP.symm b))).map eG.symm.toMonoidHom := by rw [hb]
      _ = ((X.approx (eP.symm b)).map u.hom).map eG.symm.toMonoidHom := by
            rw [u.map_approx (eP.symm b)]
      _ = (X.approx (eP.symm b)).map (eG.symm.toMonoidHom.comp u.hom) := Subgroup.map_map _ _ _
      _ = X.approx (eP.symm b) := by rw [hcomp, Subgroup.map_id]

/-- Left inverse cancellation `(u.invOfIso hu).hom (u.hom g) = g` on underlying group elements. -/
@[simp, grind =]
theorem invOfIso_hom_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso)
    (g : X.Grp) : (u.invOfIso hu).hom (u.hom g) = g :=
  (MulEquiv.ofBijective u.hom hu.1).symm_apply_apply g

/-- Right inverse cancellation `u.hom ((u.invOfIso hu).hom k) = k` on underlying group elements. -/
@[simp, grind =]
theorem hom_invOfIso_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso)
    (k : Y.Grp) : u.hom ((u.invOfIso hu).hom k) = k :=
  (MulEquiv.ofBijective u.hom hu.1).apply_symm_apply k

/-- Left inverse cancellation `(u.invOfIso hu).paramMap (u.paramMap a) = a` on parameters. -/
@[simp, grind =]
theorem invOfIso_paramMap_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) (a : X.Param) : (u.invOfIso hu).paramMap (u.paramMap a) = a :=
  (Equiv.ofBijective u.paramMap hu.2).symm_apply_apply a

/-- Right inverse cancellation `u.paramMap ((u.invOfIso hu).paramMap b) = b` on parameters. -/
@[simp, grind =]
theorem paramMap_invOfIso_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) (b : Y.Param) : u.paramMap ((u.invOfIso hu).paramMap b) = b :=
  (Equiv.ofBijective u.paramMap hu.2).apply_symm_apply b

/-- Left inverse identity `(u.invOfIso hu).comp u = id X`. -/
@[simp, grind =]
theorem invOfIso_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso) :
    (u.invOfIso hu).comp u = id X := by
  ext g
  · exact u.invOfIso_hom_apply hu g
  · exact u.invOfIso_paramMap_apply hu g

/-- Right inverse identity `u.comp (u.invOfIso hu) = id Y`. -/
@[simp, grind =]
theorem comp_invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso) :
    u.comp (u.invOfIso hu) = id Y := by
  ext k
  · exact u.hom_invOfIso_apply hu k
  · exact u.paramMap_invOfIso_apply hu k

/-- The inverse `u.invOfIso hu` of a soft group isomorphism `u` is itself a soft group
isomorphism. -/
theorem isSoftGroupIso_invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) : (u.invOfIso hu).IsSoftGroupIso :=
  ⟨(MulEquiv.ofBijective u.hom hu.1).symm.bijective,
    (Equiv.ofBijective u.paramMap hu.2).symm.bijective⟩

end SoftGroupHom

/-- Two soft groups `X` and `Y` are isomorphic (`X ≅ Y`) if there exists a soft group isomorphism
between them. -/
@[expose]
def AreSoftGroupIso (X Y : SoftGrpCat.{u}) : Prop :=
  ∃ u : SoftGroupHom X Y, u.IsSoftGroupIso

/-- Definitional unfolding of `AreSoftGroupIso`. -/
theorem areSoftGroupIso_def (X Y : SoftGrpCat.{u}) :
    AreSoftGroupIso X Y = (∃ u : SoftGroupHom X Y, u.IsSoftGroupIso) := rfl

/-- Existential characterization of `AreSoftGroupIso`. -/
theorem areSoftGroupIso_iff (X Y : SoftGrpCat.{u}) :
    AreSoftGroupIso X Y ↔ ∃ u : SoftGroupHom X Y, u.IsSoftGroupIso := Iff.rfl

/-- Reflexivity of soft group isomorphism. -/
theorem AreSoftGroupIso.refl (X : SoftGrpCat.{u}) : AreSoftGroupIso X X :=
  ⟨SoftGroupHom.id X, SoftGroupHom.IsSoftGroupIso.id X⟩

/-- Symmetry of soft group isomorphism. -/
theorem AreSoftGroupIso.symm {X Y : SoftGrpCat.{u}} (h : AreSoftGroupIso X Y) :
    AreSoftGroupIso Y X := by
  rcases h with ⟨u, hu⟩
  exact ⟨u.invOfIso hu, u.isSoftGroupIso_invOfIso hu⟩

/-- Transitivity of soft group isomorphism. -/
theorem AreSoftGroupIso.trans {X Y Z : SoftGrpCat.{u}} (h₁ : AreSoftGroupIso X Y)
    (h₂ : AreSoftGroupIso Y Z) : AreSoftGroupIso X Z := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  exact ⟨v.comp u, hv.comp hu⟩

private theorem AreSoftGroupIso.isTrivialSoftGroup_of_iso {X Y : SoftGrpCat.{u}}
    (h : AreSoftGroupIso X Y) (hX : IsTrivialSoftGroup X) : IsTrivialSoftGroup Y := by
  rcases h with ⟨u, hu⟩
  intro b
  obtain ⟨a, rfl⟩ := hu.2.2 b
  rw [← u.map_approx a, hX a, Subgroup.map_bot]

/-- Soft group isomorphism preserves `IsTrivialSoftGroup`. -/
theorem AreSoftGroupIso.isTrivialSoftGroup_iff {X Y : SoftGrpCat.{u}} (h : AreSoftGroupIso X Y) :
    IsTrivialSoftGroup X ↔ IsTrivialSoftGroup Y :=
  ⟨h.isTrivialSoftGroup_of_iso, h.symm.isTrivialSoftGroup_of_iso⟩

private theorem AreSoftGroupIso.isCompletelySoftGroup_of_iso {X Y : SoftGrpCat.{u}}
    (h : AreSoftGroupIso X Y) (hX : IsCompletelySoftGroup X) : IsCompletelySoftGroup Y := by
  rcases h with ⟨u, hu⟩
  intro b
  obtain ⟨a, rfl⟩ := hu.2.2 b
  rw [← u.map_approx a, hX a, Subgroup.map_top_of_surjective u.hom hu.1.2]

/-- Soft group isomorphism preserves `IsCompletelySoftGroup`. -/
theorem AreSoftGroupIso.isCompletelySoftGroup_iff {X Y : SoftGrpCat.{u}}
    (h : AreSoftGroupIso X Y) : IsCompletelySoftGroup X ↔ IsCompletelySoftGroup Y :=
  ⟨h.isCompletelySoftGroup_of_iso, h.symm.isCompletelySoftGroup_of_iso⟩

/-! ### Binary and finite soft products -/

/-- Binary soft product `(F, A)_G ×̂ (H, B)_K = (U, A × B)_{G × K}` with `U(x, y) = F(x) × H(y)`. -/
@[expose]
def softProd (X Y : SoftGrpCat.{u}) : SoftGrpCat.{u} where
  Grp := X.Grp × Y.Grp
  Param := X.Param × Y.Param
  approx p := (X.approx p.1).prod (Y.approx p.2)

/-- Underlying group of `softProd X Y`. -/
@[simp]
theorem softProd_grp (X Y : SoftGrpCat.{u}) : (softProd X Y).Grp = (X.Grp × Y.Grp) := rfl

/-- Parameter type of `softProd X Y`. -/
@[simp]
theorem softProd_param (X Y : SoftGrpCat.{u}) : (softProd X Y).Param = (X.Param × Y.Param) := rfl

/-- Subgroup approximation of `softProd X Y` at `(x, y)`. -/
@[simp, grind =]
theorem softProd_approx (X Y : SoftGrpCat.{u}) (p : X.Param × Y.Param) :
    (softProd X Y).approx p = (X.approx p.1).prod (Y.approx p.2) := rfl

/-- Set-level approximation of `softProd X Y` at `(x, y)` as the Cartesian product
`F(x) ×ˢ H(y)`. -/
theorem softProd_approxSet (X Y : SoftGrpCat.{u}) (x : X.Param) (y : Y.Param) :
    (softProd X Y).approxSet (x, y) = X.approxSet x ×ˢ Y.approxSet y := rfl

/-- Finite `n`-fold soft product `(F₁, A₁)_{G₁} ×̂ ⋯ ×̂ (Fₙ, Aₙ)_{Gₙ}` with underlying group
`∀ i : Fin n, (X i).Grp`, parameter type `∀ i : Fin n, (X i).Param`, and pointwise product
approximation `U(x) = ∏ᵢ Fᵢ(xᵢ)`. -/
@[expose]
def finSoftProd {n : ℕ} (X : Fin n → SoftGrpCat.{u}) : SoftGrpCat.{u} where
  Grp := ∀ i : Fin n, (X i).Grp
  Param := ∀ i : Fin n, (X i).Param
  approx x := Subgroup.pi Set.univ (fun i ↦ (X i).approx (x i))

/-- Underlying group of `finSoftProd X`. -/
@[simp]
theorem finSoftProd_grp {n : ℕ} (X : Fin n → SoftGrpCat.{u}) :
    (finSoftProd X).Grp = (∀ i : Fin n, (X i).Grp) := rfl

/-- Parameter type of `finSoftProd X`. -/
@[simp]
theorem finSoftProd_param {n : ℕ} (X : Fin n → SoftGrpCat.{u}) :
    (finSoftProd X).Param = (∀ i : Fin n, (X i).Param) := rfl

/-- Subgroup approximation of `finSoftProd X` at `x`. -/
@[simp, grind =]
theorem finSoftProd_approx {n : ℕ} (X : Fin n → SoftGrpCat.{u}) (x : ∀ i : Fin n, (X i).Param) :
    (finSoftProd X).approx x = Subgroup.pi Set.univ (fun i ↦ (X i).approx (x i)) := rfl

/-- Membership in `(finSoftProd X).approx x` is coordinatewise membership in `(X i).approx (x i)`.
-/
@[grind =]
theorem mem_finSoftProd_approx_iff {n : ℕ} {X : Fin n → SoftGrpCat.{u}}
    {x : ∀ i : Fin n, (X i).Param} {g : ∀ i : Fin n, (X i).Grp} :
    g ∈ (finSoftProd X).approx x ↔ ∀ i : Fin n, g i ∈ (X i).approx (x i) :=
  ⟨fun hg i ↦ hg i trivial, fun hg i _ ↦ hg i⟩

/-- Set-level approximation of `finSoftProd X` at `x` as `Set.univ.pi`. -/
theorem finSoftProd_approxSet {n : ℕ} (X : Fin n → SoftGrpCat.{u})
    (x : ∀ i : Fin n, (X i).Param) :
    (finSoftProd X).approxSet x = Set.univ.pi (fun i ↦ (X i).approxSet (x i)) := rfl

/-! ### Separation of trivial and completely soft groups -/

/-- Over a nontrivial group with a nonempty parameter type, a trivial soft group is never a
completely soft group. -/
theorem not_isCompletelySoftGroup_of_isTrivialSoftGroup {X : SoftGrpCat.{u}} [Nontrivial X.Grp]
    [Nonempty X.Param] (h : IsTrivialSoftGroup X) : ¬ IsCompletelySoftGroup X := by
  intro hC
  obtain ⟨x⟩ := ‹Nonempty X.Param›
  exact bot_ne_top ((h x).symm.trans (hC x))

/-- Over a nontrivial group with a nonempty parameter type, a completely soft group is never a
trivial soft group. -/
theorem not_isTrivialSoftGroup_of_isCompletelySoftGroup {X : SoftGrpCat.{u}} [Nontrivial X.Grp]
    [Nonempty X.Param] (h : IsCompletelySoftGroup X) : ¬ IsTrivialSoftGroup X :=
  fun hT ↦ not_isCompletelySoftGroup_of_isTrivialSoftGroup hT h

/-- Non-degeneracy witness: given any nontrivial group `G` and nonempty parameter type `A`, there
exist a trivial soft group and a completely soft group in the same universe that are not isomorphic
(witnessed by the constant trivial and constant completely soft groups over `(G, A)`). -/
theorem exists_trivial_and_completely_not_iso (G : Type u) [Group G] [Nontrivial G]
    (A : Type u) [Nonempty A] :
    ∃ X Y : SoftGrpCat.{u},
      IsTrivialSoftGroup X ∧ IsCompletelySoftGroup Y ∧ ¬ AreSoftGroupIso X Y := by
  let X : SoftGrpCat.{u} := SoftGrpCat.mkOf G A (fun _ ↦ ⊥)
  let Y : SoftGrpCat.{u} := SoftGrpCat.mkOf G A (fun _ ↦ ⊤)
  have : Nontrivial X.Grp := ‹Nontrivial G›
  have : Nonempty X.Param := ‹Nonempty A›
  refine ⟨X, Y, fun _ ↦ rfl, fun _ ↦ rfl, fun hIso ↦ ?_⟩
  exact not_isCompletelySoftGroup_of_isTrivialSoftGroup (X := X)
    (fun _ ↦ rfl) (hIso.isCompletelySoftGroup_iff.mpr fun _ ↦ rfl)

end SoftGroup
