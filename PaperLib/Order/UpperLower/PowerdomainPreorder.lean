/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.UpperLower.Closure

/-!
# Hoare and Smyth Powerdomain Preorders on Subsets of a Preordered Set

This module develops the enhancement (Hoare) and degradation (Smyth) preorders on subsets of a
preordered set `(α : Type*) [Preorder α]`, their lower-closure and upper-closure characterizations,
order-preserving image and intersection maps, complete-lattice supremum and infimum functionals,
mixed-closure absorption identities, and quotient poset isomorphisms via antisymmetrization. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Enhancement (Hoare) and degradation (Smyth) preorders (`Order.EnhGe`, `Order.DegGe`,
   `Order.HoareLE`, `Order.SmythLE`)**: for subsets `S T : Set α`, `Order.EnhGe S T` (equivalently
   `Order.HoareLE T S`) holds when every `t ∈ T` is bounded above by some `s ∈ S` (equivalently,
   `Nonempty (Order.Enhancement S T)`), and `Order.DegGe S T` (equivalently `Order.SmythLE T S`)
   holds when every `s ∈ S` is bounded below by some `t ∈ T` (equivalently,
   `Nonempty (Order.Degradation S T)`). Bundled as type synonyms `Order.EnhSet α` and
   `Order.DegSet α`, these form `Preorder`s whose relations are characterized by
   `lowerClosure T ≤ lowerClosure S` and `upperClosure T ≤ upperClosure S`
   (`Order.enhGe_iff_lowerClosure_le`, `Order.degGe_iff_upperClosure_le`, noting that
   `UpperSet α` is ordered by reverse inclusion), together with `IsPreorder` instances, singleton
   and empty characterizations, lower/upper-set and complement equivalences, antisymmetry on
   antichains, and invariance under `OrderIso` images.
2. **Functoriality, intersections, and complete-lattice optimizations**: order-preserving maps
   `(α, ≤) →o (β, ≤)` induce monotone maps on `EnhSet` and `DegSet`
   (`Order.EnhSet.image_monotone`, `Order.DegSet.image_monotone`), intersection with an upper set
   (resp. lower set) is monotone on `EnhSet` (resp. `DegSet`), and the complete-lattice
   optimization functionals `Order.sSupOn f W S = sSup (f '' (S ∩ W))` and
   `Order.sInfOn f W S = sInf (f '' (S ∩ W))` are monotone on `EnhSet` (when `f` is monotone on an
   upper set `W`) and monotone on `DegSet` (when `f` is monotone on a lower set `W`).
3. **Mixed-closure absorption identities**: for arbitrary subsets `S T : Set α`,
   `lowerClosure ((upperClosure S : Set α) ∩ lowerClosure T)` equals
   `lowerClosure ((upperClosure S : Set α) ∩ T)`, and dually
   `upperClosure ((lowerClosure S : Set α) ∩ upperClosure T)` equals
   `upperClosure ((lowerClosure S : Set α) ∩ T)`.
4. **Preorder first isomorphism theorem and quotient poset isomorphisms**: for any order-preserving
   and order-reflecting map `φ : α →o β` (`∀ ⦃a a'⦄, φ a ≤ φ a' → a ≤ a'`), the kernel
   `φ.kernelRel` coincides with `AntisymmRel (· ≤ ·)`, equipping `φ.KernelQuotient` with the
   domain-induced partial order `[a] ≤ [a'] ↔ a ≤ a'` (`OrderHom.kernelQuotientPartialOrder`) that
   is canonically order-isomorphic to `Antisymmetrization (Set.range φ) (· ≤ ·)`
   (`OrderHom.kernelAntisymmetrizationIsoRange`, `OrderHom.antisymmetrizationIsoRange`, and
   `OrderHom.antisymmetrizationIsoRangeOfPartialOrder`). Specializing to `lowerClosure` and
   `upperClosure` yields canonical order isomorphisms
   `Antisymmetrization (Order.EnhSet α) (· ≤ ·) ≃o LowerSet α` and
   `Antisymmetrization (Order.DegSet α) (· ≤ ·) ≃o UpperSet α`.

## Main definitions

* `Order.Enhancement`, `Order.Degradation`, `Order.EnhGe`, `Order.DegGe`, `Order.HoareLE`,
  `Order.SmythLE`: enhancement and degradation functions and Hoare/Smyth powerdomain relations on
  `Set α`.
* `Order.EnhSet`, `Order.DegSet`, `Order.toEnhSet`, `Order.toDegSet`, `Order.EnhSet.instPreorder`,
  `Order.DegSet.instPreorder`: type synonyms equipping `Set α` with the enhancement (Hoare) and
  degradation (Smyth) preorders.
* `Order.EnhSet.lowerClosureHom`, `Order.DegSet.upperClosureHom`: lower-closure and upper-closure
  order homomorphisms.
* `Order.sSupOn`, `Order.sInfOn`: restricted complete-lattice supremum and infimum functionals.
* `OrderHom.kernelRel`, `OrderHom.kernelSetoid`, `OrderHom.KernelQuotient`,
  `OrderHom.toKernelQuotient`, `OrderHom.kernelQuotientPartialOrder`: kernel quotient and
  domain-induced partial order for order-preserving, order-reflecting maps.

## Main results

* `Order.enhGe_iff_nonempty_enhancement`, `Order.degGe_iff_nonempty_degradation`: equivalence
  between enhancement/degradation domination and existence of witnessing maps.
* `Order.enhGe_iff_lowerClosure_le`, `Order.degGe_iff_upperClosure_le`,
  `Order.hoareLE_iff_lowerClosure_le`, `Order.smythLE_iff_upperClosure_subset`,
  `Order.smythLE_iff_compl_upperClosure_subset`: closure characterizations of the Hoare and Smyth
  preorders.
* `Order.eq_of_isAntichain_of_hoareLE_of_hoareLE`,
  `Order.eq_of_isAntichain_of_smythLE_of_smythLE`: antisymmetry on antichains in a partial order.
* `Order.EnhSet.image_monotone`, `Order.DegSet.image_monotone`,
  `Order.EnhSet.inter_upperSet_monotone`, `Order.DegSet.inter_lowerSet_monotone`,
  `OrderIso.hoareLE_image_iff`, `OrderIso.smythLE_image_iff`: monotonicity and order-isomorphism
  invariance of direct images and upper/lower-set intersections.
* `Order.EnhSet.monotone_sSupOn`, `Order.DegSet.monotone_sInfOn`: monotonicity of restricted
  complete-lattice supremum and infimum functionals.
* `Order.lowerClosure_upperClosure_inter_lowerClosure`,
  `Order.upperClosure_lowerClosure_inter_upperClosure`: mixed-closure absorption identities.
* `OrderHom.kernelAntisymmetrizationIsoRange`, `OrderHom.antisymmetrizationIsoRange`,
  `OrderHom.antisymmetrizationIsoRangeOfPartialOrder`,
  `Order.EnhSet.antisymmetrizationIsoLowerSet`, `Order.DegSet.antisymmetrizationIsoUpperSet`:
  preorder first isomorphism theorem and powerdomain quotient poset isomorphisms.

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  ISBN 3-540-10111-X, `doi:10.1007/978-3-642-67678-9`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, ISBN 0-521-78451-4, `doi:10.1017/cbo9780511809088`.
* S. Abramsky, *Domain theory in logical form*, Annals of Pure and Applied Logic 51 (1991),
  1–77, `doi:10.1016/0168-0072(91)90065-t`.
* Tomáš Gonda, Robert W. Spekkens, *Monotones in General Resource Theories*, arXiv:1912.07085
  (2019) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Order

section EnhancementDegradation

variable {α : Type*}

/-- Type synonym equipping `Set α` with the enhancement (Hoare) preorder, where `T ≤ S` means
`EnhGe S T`. -/
@[expose]
def EnhSet (α : Type*) : Type _ :=
  Set α

/-- Type synonym equipping `Set α` with the degradation (Smyth) preorder, where `T ≤ S` means
`DegGe S T`. -/
@[expose]
def DegSet (α : Type*) : Type _ :=
  Set α

/-- Equivalence between `Set α` and `EnhSet α`. -/
@[expose]
def toEnhSet : Set α ≃ EnhSet α :=
  Equiv.refl _

/-- Equivalence between `Set α` and `DegSet α`. -/
@[expose]
def toDegSet : Set α ≃ DegSet α :=
  Equiv.refl _

@[simp]
lemma toEnhSet_symm_toEnhSet (S : Set α) : toEnhSet.symm (toEnhSet S) = S :=
  rfl

@[simp]
lemma toEnhSet_toEnhSet_symm (S : EnhSet α) : toEnhSet (toEnhSet.symm S) = S :=
  rfl

@[simp]
lemma toDegSet_symm_toDegSet (S : Set α) : toDegSet.symm (toDegSet S) = S :=
  rfl

@[simp]
lemma toDegSet_toDegSet_symm (S : DegSet α) : toDegSet (toDegSet.symm S) = S :=
  rfl

section Relations

variable [LE α]

/-- An enhancement from `T` to `S` is a map sending every `t ∈ T` to an element `s ∈ S` with
`t ≤ s`. -/
@[expose]
def Enhancement (S T : Set α) : Type _ :=
  { f : T → S // ∀ t : T, (t : α) ≤ (f t : α) }

/-- A degradation from `S` to `T` is a map sending every `s ∈ S` to an element `t ∈ T` with
`t ≤ s`. -/
@[expose]
def Degradation (S T : Set α) : Type _ :=
  { f : S → T // ∀ s : S, (f s : α) ≤ (s : α) }

/-- The enhancement (Hoare) domination relation `EnhGe S T`: every `t ∈ T` lies below some
`s ∈ S`. -/
@[expose]
def EnhGe (S T : Set α) : Prop :=
  ∀ ⦃t : α⦄, t ∈ T → ∃ s ∈ S, t ≤ s

/-- The degradation (Smyth) domination relation `DegGe S T`: every `s ∈ S` lies above some
`t ∈ T`. -/
@[expose]
def DegGe (S T : Set α) : Prop :=
  ∀ ⦃s : α⦄, s ∈ S → ∃ t ∈ T, t ≤ s

/-- Definitional unfolding of `EnhGe`. -/
lemma enhGe_def (S T : Set α) : EnhGe S T ↔ ∀ ⦃t : α⦄, t ∈ T → ∃ s ∈ S, t ≤ s :=
  Iff.rfl

/-- Definitional unfolding of `DegGe`. -/
lemma degGe_def (S T : Set α) : DegGe S T ↔ ∀ ⦃s : α⦄, s ∈ S → ∃ t ∈ T, t ≤ s :=
  Iff.rfl

/-- `EnhGe S T` holds if and only if there exists an enhancement map `T → S`. -/
lemma enhGe_iff_nonempty_enhancement (S T : Set α) :
    EnhGe S T ↔ Nonempty (Enhancement S T) where
  mp h := by
    choose g hg using fun t : T ↦ h t.property
    exact ⟨⟨fun t ↦ ⟨g t, (hg t).1⟩, fun t ↦ (hg t).2⟩⟩
  mpr := by
    rintro ⟨⟨f, hf⟩⟩ t ht
    exact ⟨(f ⟨t, ht⟩).val, (f ⟨t, ht⟩).property, hf ⟨t, ht⟩⟩

/-- `DegGe S T` holds if and only if there exists a degradation map `S → T`. -/
lemma degGe_iff_nonempty_degradation (S T : Set α) :
    DegGe S T ↔ Nonempty (Degradation S T) where
  mp h := by
    choose g hg using fun s : S ↦ h s.property
    exact ⟨⟨fun s ↦ ⟨g s, (hg s).1⟩, fun s ↦ (hg s).2⟩⟩
  mpr := by
    rintro ⟨⟨f, hf⟩⟩ s hs
    exact ⟨(f ⟨s, hs⟩).val, (f ⟨s, hs⟩).property, hf ⟨s, hs⟩⟩

@[simp]
lemma enhGe_empty (S : Set α) : EnhGe S ∅ :=
  fun _ ↦ False.elim

@[simp]
lemma empty_degGe (T : Set α) : DegGe ∅ T :=
  fun _ ↦ False.elim

lemma enhGe_of_subset {S T : Set α} [Std.Refl (α := α) (· ≤ ·)] (h : T ⊆ S) : EnhGe S T :=
  fun t ht ↦ ⟨t, h ht, refl t⟩

lemma degGe_of_subset {S T : Set α} [Std.Refl (α := α) (· ≤ ·)] (h : S ⊆ T) : DegGe S T :=
  fun s hs ↦ ⟨s, h hs, refl s⟩

/-- The **Hoare (downward-domination) powerset quasi-order** on `Set α`: `HoareLE X Y` holds if
every `x ∈ X` is bounded above by some `y ∈ Y` (definitionally equivalent to `EnhGe Y X`). -/
@[expose]
def HoareLE (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Definitional characterization of `Order.HoareLE`. -/
lemma hoareLE_def (X Y : Set α) : HoareLE X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

/-- Elementwise characterization of `Order.HoareLE`. -/
lemma hoareLE_iff {X Y : Set α} : HoareLE X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

/-- Equivalence between `Order.HoareLE X Y` and `Order.EnhGe Y X`. -/
lemma hoareLE_iff_enhGe {X Y : Set α} : HoareLE X Y ↔ EnhGe Y X :=
  Iff.rfl

/-- The empty set is Hoare-dominated by every subset. -/
@[simp]
lemma hoareLE_empty_left (Y : Set α) : HoareLE (∅ : Set α) Y :=
  enhGe_empty Y

/-- `Order.HoareLE X ∅` holds if and only if `X = ∅`. -/
@[simp]
lemma hoareLE_empty_right_iff {X : Set α} : HoareLE X (∅ : Set α) ↔ X = ∅ := by
  simp [hoareLE_iff, Set.eq_empty_iff_forall_notMem]

/-- Characterization of `Order.HoareLE {x} Y`. -/
lemma hoareLE_singleton_left_iff {x : α} {Y : Set α} :
    HoareLE ({x} : Set α) Y ↔ ∃ y ∈ Y, x ≤ y := by
  simp [hoareLE_iff]

/-- Characterization of `Order.HoareLE X {y}`. -/
lemma hoareLE_singleton_right_iff {X : Set α} {y : α} :
    HoareLE X ({y} : Set α) ↔ ∀ x ∈ X, x ≤ y := by
  simp [hoareLE_iff]

/-- On singletons, `Order.HoareLE {x} {y}` reduces to `x ≤ y`. -/
@[simp]
lemma hoareLE_singleton_singleton_iff {x y : α} :
    HoareLE ({x} : Set α) ({y} : Set α) ↔ x ≤ y := by
  simp [hoareLE_iff]

/-- The **Smyth (upward-domination) quasi-order** on subsets `Set α`: `SmythLE X Y` holds if every
element `y ∈ Y` lies above some element `x ∈ X` (definitionally equivalent to `DegGe Y X`). -/
@[expose]
def SmythLE (X Y : Set α) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Definitional characterization of `Order.SmythLE`. -/
theorem smythLE_def (X Y : Set α) : SmythLE X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y :=
  Iff.rfl

/-- Characterization of `Order.SmythLE X Y`. -/
@[simp, grind =]
theorem smythLE_iff {X Y : Set α} : SmythLE X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y :=
  Iff.rfl

/-- Equivalence between `Order.SmythLE X Y` and `Order.DegGe Y X`. -/
lemma smythLE_iff_degGe {X Y : Set α} : SmythLE X Y ↔ DegGe Y X :=
  Iff.rfl

/-- Every set is Smyth-related to the empty set on the right. -/
theorem smythLE_empty_right (X : Set α) : SmythLE X ∅ :=
  empty_degGe X

/-- `Order.SmythLE ∅ Y` holds if and only if `Y = ∅`. -/
theorem smythLE_empty_left_iff {Y : Set α} : SmythLE (∅ : Set α) Y ↔ Y = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- Characterization of `Order.SmythLE X {y}`. -/
@[grind =]
theorem smythLE_singleton_iff {X : Set α} {y : α} :
    SmythLE X {y} ↔ ∃ x ∈ X, x ≤ y := by
  simp

/-- Characterization of `Order.SmythLE {x} Y`. -/
theorem smythLE_singleton_left_iff {x : α} {Y : Set α} :
    SmythLE ({x} : Set α) Y ↔ ∀ y ∈ Y, x ≤ y := by
  simp

/-- On singletons, `Order.SmythLE {x} {y}` reduces to `x ≤ y`. -/
theorem smythLE_singleton_singleton_iff {x y : α} :
    SmythLE ({x} : Set α) {y} ↔ x ≤ y := by
  simp

end Relations

end EnhancementDegradation

section PreorderClosures

variable {α β : Type*} [Preorder α] [Preorder β]

instance EnhSet.instPreorder : Preorder (EnhSet α) where
  le T S := EnhGe (toEnhSet.symm S) (toEnhSet.symm T)
  le_refl S := enhGe_of_subset Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ t ht := by
    obtain ⟨u, hu, htu⟩ := h₁₂ ht
    obtain ⟨s, hs, hus⟩ := h₂₃ hu
    exact ⟨s, hs, htu.trans hus⟩

instance DegSet.instPreorder : Preorder (DegSet α) where
  le T S := DegGe (toDegSet.symm S) (toDegSet.symm T)
  le_refl S := degGe_of_subset Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ s hs := by
    obtain ⟨u, hu, hus⟩ := h₂₃ hs
    obtain ⟨t, ht, htu⟩ := h₁₂ hu
    exact ⟨t, ht, htu.trans hus⟩

@[simp]
lemma toEnhSet_le_iff {S T : Set α} : toEnhSet T ≤ toEnhSet S ↔ EnhGe S T :=
  Iff.rfl

@[simp]
lemma toDegSet_le_iff {S T : Set α} : toDegSet T ≤ toDegSet S ↔ DegGe S T :=
  Iff.rfl

/-- Enhancement domination `EnhGe S T` is equivalent to `lowerClosure T ≤ lowerClosure S`. -/
theorem enhGe_iff_lowerClosure_le (S T : Set α) :
    EnhGe S T ↔ lowerClosure T ≤ lowerClosure S where
  mp h x hx := by
    obtain ⟨t, ht, hxt⟩ := mem_lowerClosure.mp hx
    obtain ⟨s, hs, hts⟩ := h ht
    exact mem_lowerClosure.mpr ⟨s, hs, hxt.trans hts⟩
  mpr h t ht :=
    mem_lowerClosure.mp (h (subset_lowerClosure ht))

/-- Degradation domination `DegGe S T` is equivalent to `upperClosure T ≤ upperClosure S` (note
that `UpperSet α` is ordered by reverse inclusion). -/
theorem degGe_iff_upperClosure_le (S T : Set α) :
    DegGe S T ↔ upperClosure T ≤ upperClosure S where
  mp h x hx := by
    obtain ⟨s, hs, hsx⟩ := mem_upperClosure.mp hx
    obtain ⟨t, ht, hts⟩ := h hs
    exact mem_upperClosure.mpr ⟨t, ht, hts.trans hsx⟩
  mpr h s hs :=
    mem_upperClosure.mp (h (subset_upperClosure hs))

/-- `lowerClosure` as an order homomorphism from `EnhSet α` to `LowerSet α`. -/
@[expose]
def EnhSet.lowerClosureHom : EnhSet α →o LowerSet α where
  toFun S := lowerClosure (toEnhSet.symm S)
  monotone' _ _ h := (enhGe_iff_lowerClosure_le _ _).mp h

@[simp]
lemma EnhSet.lowerClosureHom_apply (S : EnhSet α) :
    EnhSet.lowerClosureHom S = lowerClosure (toEnhSet.symm S) :=
  rfl

/-- `upperClosure` as an order homomorphism from `DegSet α` to `UpperSet α`. -/
@[expose]
def DegSet.upperClosureHom : DegSet α →o UpperSet α where
  toFun S := upperClosure (toDegSet.symm S)
  monotone' _ _ h := (degGe_iff_upperClosure_le _ _).mp h

@[simp]
lemma DegSet.upperClosureHom_apply (S : DegSet α) :
    DegSet.upperClosureHom S = upperClosure (toDegSet.symm S) :=
  rfl

/-- Direct image under a monotone map `f : α → β` preserves the enhancement preorder. -/
theorem EnhSet.image_monotone {f : α → β} (hf : Monotone f) :
    Monotone (fun S : EnhSet α ↦ toEnhSet (f '' toEnhSet.symm S)) := by
  intro _ _ hTS _ hy
  rcases hy with ⟨t, ht, rfl⟩
  obtain ⟨s, hs, hts⟩ := hTS ht
  exact ⟨f s, ⟨s, hs, rfl⟩, hf hts⟩

/-- Direct image under a monotone map `f : α → β` preserves the degradation preorder. -/
theorem DegSet.image_monotone {f : α → β} (hf : Monotone f) :
    Monotone (fun S : DegSet α ↦ toDegSet (f '' toDegSet.symm S)) := by
  intro _ _ hTS _ hy
  rcases hy with ⟨s, hs, rfl⟩
  obtain ⟨t, ht, hts⟩ := hTS hs
  exact ⟨f t, ⟨t, ht, rfl⟩, hf hts⟩

/-- Mixed-closure identity: `lowerClosure (upperClosure S ∩ lowerClosure T)` equals
`lowerClosure (upperClosure S ∩ T)`. -/
theorem lowerClosure_upperClosure_inter_lowerClosure (S T : Set α) :
    lowerClosure ((upperClosure S : Set α) ∩ (lowerClosure T : Set α)) =
      lowerClosure ((upperClosure S : Set α) ∩ T) := by
  apply le_antisymm
  · rw [lowerClosure_le]
    intro x hx
    rcases hx with ⟨hxS, hxT⟩
    obtain ⟨t, ht, hxt⟩ := mem_lowerClosure.mp hxT
    exact mem_lowerClosure.mpr ⟨t, ⟨(upperClosure S).upper hxt hxS, ht⟩, hxt⟩
  · exact lowerClosure_mono (inter_subset_inter_right _ subset_lowerClosure)

/-- Dual mixed-closure identity: `upperClosure (lowerClosure S ∩ upperClosure T)` equals
`upperClosure (lowerClosure S ∩ T)`. -/
theorem upperClosure_lowerClosure_inter_upperClosure (S T : Set α) :
    upperClosure ((lowerClosure S : Set α) ∩ (upperClosure T : Set α)) =
      upperClosure ((lowerClosure S : Set α) ∩ T) := by
  apply le_antisymm
  · exact upperClosure_anti (inter_subset_inter_right _ subset_upperClosure)
  · intro x hx
    obtain ⟨y, ⟨hyS, hyT⟩, hyx⟩ := mem_upperClosure.mp hx
    obtain ⟨t, ht, hty⟩ := mem_upperClosure.mp hyT
    exact mem_upperClosure.mpr ⟨t, ⟨(lowerClosure S).lower hty hyS, ht⟩, hty.trans hyx⟩

/-- Intersecting subsets with a fixed upper set `W` is monotone with respect to the enhancement
preorder. -/
theorem EnhSet.inter_upperSet_monotone {W : Set α} (hW : IsUpperSet W) :
    Monotone (fun S : EnhSet α ↦ toEnhSet (toEnhSet.symm S ∩ W)) := by
  intro _ _ hTS _ ht
  obtain ⟨s, hs, hts⟩ := hTS ht.1
  exact ⟨s, ⟨hs, hW hts ht.2⟩, hts⟩

/-- Intersecting subsets with a fixed lower set `W` is monotone with respect to the degradation
preorder. -/
theorem DegSet.inter_lowerSet_monotone {W : Set α} (hW : IsLowerSet W) :
    Monotone (fun S : DegSet α ↦ toDegSet (toDegSet.symm S ∩ W)) := by
  intro _ _ hTS _ hs
  obtain ⟨t, ht, hts⟩ := hTS hs.1
  exact ⟨t, ⟨ht, hW hts hs.2⟩, hts⟩

end PreorderClosures

section HoareSmythPreorder

section Preorder

variable {α : Type*} [Preorder α]

/-- Equivalence between `Order.HoareLE X Y` and `toEnhSet X ≤ toEnhSet Y`. -/
lemma hoareLE_iff_toEnhSet_le {X Y : Set α} : HoareLE X Y ↔ toEnhSet X ≤ toEnhSet Y :=
  Iff.rfl

/-- Equivalence between `Order.SmythLE X Y` and `toDegSet X ≤ toDegSet Y`. -/
lemma smythLE_iff_toDegSet_le {X Y : Set α} : SmythLE X Y ↔ toDegSet X ≤ toDegSet Y :=
  Iff.rfl

/-- Reflexivity of `Order.HoareLE` on preorders. -/
theorem HoareLE.refl (X : Set α) : HoareLE X X :=
  le_refl (toEnhSet X)

/-- Transitivity of `Order.HoareLE` on preorders. -/
theorem HoareLE.trans {X Y Z : Set α} (hXY : HoareLE X Y) (hYZ : HoareLE Y Z) : HoareLE X Z :=
  le_trans (α := EnhSet α) hXY hYZ

/-- Scoped `IsPreorder` instance for `Order.HoareLE` on `Set α`. -/
scoped instance instIsPreorderHoareLE : IsPreorder (Set α) (HoareLE (α := α)) where
  refl := HoareLE.refl
  trans _ _ _ := HoareLE.trans

/-- Subset inclusion implies `Order.HoareLE`. -/
theorem hoareLE_of_subset {X Y : Set α} (hXY : X ⊆ Y) : HoareLE X Y :=
  enhGe_of_subset hXY

/-- `Order.HoareLE X Y` holds if and only if `(lowerClosure X : Set α) ⊆ (lowerClosure Y : Set α)`.
-/
theorem hoareLE_iff_lowerClosure_subset {X Y : Set α} :
    HoareLE X Y ↔ (lowerClosure X : Set α) ⊆ (lowerClosure Y : Set α) :=
  enhGe_iff_lowerClosure_le Y X

/-- `Order.HoareLE X Y` holds if and only if `lowerClosure X ≤ lowerClosure Y` in `LowerSet α`. -/
theorem hoareLE_iff_lowerClosure_le {X Y : Set α} :
    HoareLE X Y ↔ lowerClosure X ≤ lowerClosure Y :=
  enhGe_iff_lowerClosure_le Y X

/-- On lower sets, `Order.HoareLE` coincides with `LowerSet` inclusion. -/
@[simp]
theorem hoareLE_lowerSet_iff {L₁ L₂ : LowerSet α} :
    HoareLE (L₁ : Set α) (L₂ : Set α) ↔ L₁ ≤ L₂ := by
  rw [hoareLE_iff_lowerClosure_le, L₁.lowerClosure, L₂.lowerClosure]

/-- Reflexivity of `Order.SmythLE` on preorders. -/
theorem SmythLE.refl (X : Set α) : SmythLE X X :=
  le_refl (toDegSet X)

/-- Transitivity of `Order.SmythLE` on preorders. -/
theorem SmythLE.trans {X Y Z : Set α} (hXY : SmythLE X Y) (hYZ : SmythLE Y Z) : SmythLE X Z :=
  le_trans (α := DegSet α) hXY hYZ

/-- `Order.SmythLE` forms a preorder relation on `Set α` whenever `α` is a preorder. -/
instance instIsPreorderSmythLE : IsPreorder (Set α) (SmythLE (α := α)) where
  refl := SmythLE.refl
  trans _ _ _ := SmythLE.trans

/-- Inclusion reverses `Order.SmythLE`: `Y ⊆ X` implies `SmythLE X Y`. -/
theorem smythLE_of_subset {X Y : Set α} (hYX : Y ⊆ X) : SmythLE X Y :=
  degGe_of_subset hYX

/-- `Order.SmythLE X Y` holds if and only if `(upperClosure Y : Set α) ⊆ (upperClosure X : Set α)`.
-/
theorem smythLE_iff_upperClosure_subset {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure Y : Set α) ⊆ (upperClosure X : Set α) :=
  degGe_iff_upperClosure_le Y X

/-- `Order.SmythLE X Y` holds if and only if
`(upperClosure X : Set α)ᶜ ⊆ (upperClosure Y : Set α)ᶜ`. -/
theorem smythLE_iff_compl_upperClosure_subset {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure X : Set α)ᶜ ⊆ (upperClosure Y : Set α)ᶜ :=
  smythLE_iff_upperClosure_subset.trans Set.compl_subset_compl.symm

/-- `Order.SmythLE X Y` holds if and only if `(upperClosure X).compl ≤ (upperClosure Y).compl` in
`LowerSet α`. -/
theorem smythLE_iff_upperClosure_compl_le {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure X).compl ≤ (upperClosure Y).compl :=
  smythLE_iff_compl_upperClosure_subset

/-- On complements of lower sets, `Order.SmythLE` coincides with inclusion of lower sets. -/
theorem smythLE_compl_lowerSet_iff {L₁ L₂ : LowerSet α} :
    SmythLE (L₁ : Set α)ᶜ (L₂ : Set α)ᶜ ↔ L₁ ≤ L₂ := by
  rw [smythLE_iff_compl_upperClosure_subset]
  have h1 : (upperClosure (L₁ : Set α)ᶜ : Set α) = (L₁ : Set α)ᶜ := L₁.lower.compl.upperClosure
  have h2 : (upperClosure (L₂ : Set α)ᶜ : Set α) = (L₂ : Set α)ᶜ := L₂.lower.compl.upperClosure
  rw [h1, h2, compl_compl, compl_compl]
  rfl

end Preorder

/-- On antichains in a partial order, mutual `Order.HoareLE`-domination implies equality. -/
theorem eq_of_isAntichain_of_hoareLE_of_hoareLE {α : Type*} [PartialOrder α] {X Y : Set α}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y)
    (hXY : HoareLE X Y) (hYX : HoareLE Y X) : X = Y := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨b, hb, hab⟩ := hXY a ha
    obtain ⟨a', ha', hba'⟩ := hYX b hb
    obtain rfl : a = a' := hX.eq ha ha' (hab.trans hba')
    exact (le_antisymm hab hba') ▸ hb
  · obtain ⟨a, ha, hba⟩ := hYX b hb
    obtain ⟨b', hb', hab'⟩ := hXY a ha
    obtain rfl : b = b' := hY.eq hb hb' (hba.trans hab')
    exact (le_antisymm hba hab') ▸ ha

/-- On antichains in a partial order, mutual `Order.SmythLE`-domination implies equality. -/
theorem eq_of_isAntichain_of_smythLE_of_smythLE {α : Type*} [PartialOrder α] {X Y : Set α}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y)
    (hXY : SmythLE X Y) (hYX : SmythLE Y X) : X = Y := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨b, hb, hba⟩ := hYX a ha
    obtain ⟨a', ha', ha'b⟩ := hXY b hb
    obtain rfl : a' = a := hX.eq ha' ha (ha'b.trans hba)
    exact (le_antisymm ha'b hba) ▸ hb
  · obtain ⟨a, ha, hab⟩ := hXY b hb
    obtain ⟨b', hb', hb'a⟩ := hYX a ha
    obtain rfl : b' = b := hY.eq hb' hb (hb'a.trans hab)
    exact (le_antisymm hb'a hab) ▸ ha

/-- Direct image along an order isomorphism preserves and reflects `Order.HoareLE`. -/
theorem _root_.OrderIso.hoareLE_image_iff {α β : Type*} [LE α] [LE β] (e : α ≃o β)
    {X Y : Set α} : HoareLE (e '' X) (e '' Y) ↔ HoareLE X Y := by
  simp only [hoareLE_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hle⟩
    exact ⟨y, hy, e.map_rel_iff.mp hle⟩
  · rintro ⟨y, hy, hle⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hle⟩

/-- Direct image along an order isomorphism preserves and reflects `Order.SmythLE`. -/
@[grind =]
theorem _root_.OrderIso.smythLE_image_iff {α β : Type*} [LE α] [LE β] (e : α ≃o β)
    {X Y : Set α} : SmythLE (e '' X) (e '' Y) ↔ SmythLE X Y := by
  simp only [smythLE_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun y _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hle⟩
    exact ⟨x, hx, e.map_rel_iff.mp hle⟩
  · rintro ⟨x, hx, hle⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e.map_rel_iff.mpr hle⟩

/-- Positive witness: in `ℕ`, `{1}` Smyth-dominates `{2, 3}`. -/
theorem smythLE_singleton_nat : SmythLE ({1} : Set ℕ) {2, 3} := by
  intro y hy
  rcases hy with rfl | rfl
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨1, rfl, by decide⟩

/-- Negative witness: in `ℕ`, `{2}` does not Smyth-dominate `{1}`. -/
theorem not_smythLE_singleton_nat : ¬ SmythLE ({2} : Set ℕ) {1} := by
  intro h
  obtain ⟨x, hx, hle⟩ := h 1 rfl
  rw [Set.mem_singleton_iff] at hx
  subst hx
  omega

example : HoareLE ({0, 2} : Set ℕ) ({3} : Set ℕ) := by
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨3, rfl, by decide⟩
  · exact ⟨3, rfl, by decide⟩

example : ¬ HoareLE ({3} : Set ℕ) ({0, 2} : Set ℕ) := by
  intro h
  obtain ⟨y, hy, hle⟩ := h 3 rfl
  rcases hy with rfl | rfl <;> omega

end HoareSmythPreorder

/-! ### Restricted Complete-Lattice Optimization Maps -/

section CompleteLatticeOptimization

variable {α β : Type*} [CompleteLattice β]

/-- Supremum of `f : α → β` restricted to `S ∩ W` (`⊥` when `S ∩ W = ∅`). -/
@[expose]
def sSupOn (f : α → β) (W S : Set α) : β :=
  sSup (f '' (S ∩ W))

/-- Infimum of `f : α → β` restricted to `S ∩ W` (`⊤` when `S ∩ W = ∅`). -/
@[expose]
def sInfOn (f : α → β) (W S : Set α) : β :=
  sInf (f '' (S ∩ W))

/-- Definitional unfolding of `sSupOn`. -/
lemma sSupOn_def (f : α → β) (W S : Set α) : sSupOn f W S = sSup (f '' (S ∩ W)) :=
  rfl

/-- Definitional unfolding of `sInfOn`. -/
lemma sInfOn_def (f : α → β) (W S : Set α) : sInfOn f W S = sInf (f '' (S ∩ W)) :=
  rfl

@[simp]
lemma sSupOn_empty (f : α → β) (W : Set α) : sSupOn f W ∅ = ⊥ := by
  simp [sSupOn]

@[simp]
lemma sInfOn_empty (f : α → β) (W : Set α) : sInfOn f W ∅ = ⊤ := by
  simp [sInfOn]

lemma sSupOn_mono_set (f : α → β) (W : Set α) {S T : Set α} (h : T ⊆ S) :
    sSupOn f W T ≤ sSupOn f W S :=
  sSup_le_sSup (image_mono (inter_subset_inter_left W h))

lemma sInfOn_anti_set (f : α → β) (W : Set α) {S T : Set α} (h : T ⊆ S) :
    sInfOn f W S ≤ sInfOn f W T :=
  sInf_le_sInf (image_mono (inter_subset_inter_left W h))

/-- Enhancement domination `EnhGe S T` implies `sSup T ≤ sSup S` in any complete lattice. -/
theorem sSup_le_sSup_of_enhGe {S T : Set β} (h : EnhGe S T) : sSup T ≤ sSup S := by
  refine sSup_le fun t ht ↦ ?_
  obtain ⟨s, hs, hts⟩ := h ht
  exact hts.trans (le_sSup hs)

/-- Degradation domination `DegGe S T` implies `sInf T ≤ sInf S` in any complete lattice. -/
theorem sInf_le_sInf_of_degGe {S T : Set β} (h : DegGe S T) : sInf T ≤ sInf S := by
  refine le_sInf fun s hs ↦ ?_
  obtain ⟨t, ht, hts⟩ := h hs
  exact (sInf_le ht).trans hts

/-- If `f : α → β` is monotone on an upper set `W`, then `sSupOn f W` is monotone with respect
to the enhancement preorder on `EnhSet α`. -/
theorem EnhSet.monotone_sSupOn [Preorder α] {f : α → β} {W : Set α} (hW : IsUpperSet W)
    (hf : MonotoneOn f W) :
    Monotone (fun S : EnhSet α ↦ sSupOn f W (toEnhSet.symm S)) := by
  intro _ _ hTS
  refine sSup_le ?_
  rintro _ ⟨t, ⟨htT, htW⟩, rfl⟩
  obtain ⟨s, hsS, hts⟩ := hTS htT
  have hsW : s ∈ W := hW hts htW
  exact (hf htW hsW hts).trans (le_sSup ⟨s, ⟨hsS, hsW⟩, rfl⟩)

/-- If `f : α → β` is monotone on a lower set `W`, then `sInfOn f W` is monotone with respect
to the degradation preorder on `DegSet α` (i.e., `T ≤ S` in `DegSet α` implies
`sInfOn f W T ≤ sInfOn f W S`). -/
theorem DegSet.monotone_sInfOn [Preorder α] {f : α → β} {W : Set α} (hW : IsLowerSet W)
    (hf : MonotoneOn f W) :
    Monotone (fun S : DegSet α ↦ sInfOn f W (toDegSet.symm S)) := by
  intro _ _ hTS
  refine le_sInf ?_
  rintro _ ⟨s, ⟨hsS, hsW⟩, rfl⟩
  obtain ⟨t, htT, hts⟩ := hTS hsS
  have htW : t ∈ W := hW hts hsW
  exact (sInf_le (mem_image_of_mem f (And.intro htT htW))).trans (hf htW hsW hts)

end CompleteLatticeOptimization

end Order

/-! ### First Isomorphism Theorem for Preordered Sets and Powerdomain Quotients -/

section FirstIsomorphism

variable {α β : Type*} [Preorder α] [Preorder β]

namespace OrderHom

/-- Kernel relation induced by a monotone map `φ : α →o β`: `a` and `a'` are equivalent iff
`φ a ≤ φ a'` and `φ a' ≤ φ a`. -/
@[expose]
def kernelRel (φ : α →o β) (a a' : α) : Prop :=
  AntisymmRel (· ≤ ·) (φ a) (φ a')

@[simp]
lemma kernelRel_iff (φ : α →o β) (a a' : α) :
    φ.kernelRel a a' ↔ φ a ≤ φ a' ∧ φ a' ≤ φ a :=
  Iff.rfl

/-- Kernel `Setoid` of a monotone map `φ : α →o β`. -/
@[expose, instance_reducible]
def kernelSetoid (φ : α →o β) : Setoid α where
  r := φ.kernelRel
  iseqv :=
    { refl := fun _ ↦ ⟨le_refl _, le_refl _⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- Quotient of `α` by the kernel of a monotone map `φ : α →o β`. -/
@[expose]
def KernelQuotient (φ : α →o β) : Type _ :=
  Quotient φ.kernelSetoid

/-- Canonical quotient map `α → φ.KernelQuotient`. -/
@[expose]
def toKernelQuotient (φ : α →o β) : α → φ.KernelQuotient :=
  Quotient.mk φ.kernelSetoid

/-- When `φ : α →o β` is also order-reflecting (`φ a ≤ φ a' → a ≤ a'`), its kernel relation
`φ.kernelRel` coincides with mutual dominance `AntisymmRel (· ≤ ·)` on `α`. -/
theorem kernelRel_iff_antisymmRel (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') (a a' : α) :
    φ.kernelRel a a' ↔ AntisymmRel (· ≤ ·) a a' :=
  ⟨fun h ↦ ⟨hφ h.1, hφ h.2⟩, fun h ↦ ⟨φ.monotone h.1, φ.monotone h.2⟩⟩

/-- Domain-induced partial order (`[a] ≤ [a'] ↔ a ≤ a'`) on `φ.KernelQuotient` for an
order-preserving and order-reflecting map `φ : α →o β`. -/
@[expose, instance_reducible]
def kernelQuotientPartialOrder (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') : PartialOrder φ.KernelQuotient where
  le := Quotient.lift₂ (fun a a' : α ↦ a ≤ a') fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ (hφ h₁.2).trans (h.trans (hφ h₂.1)),
      fun h ↦ (hφ h₁.1).trans (h.trans (hφ h₂.2))⟩
  le_refl q := Quotient.inductionOn q le_refl
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ le_trans
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁₂ h₂₁ ↦
    Quotient.sound ⟨φ.monotone h₁₂, φ.monotone h₂₁⟩

lemma toKernelQuotient_le_iff (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') (a a' : α) :
    (let _ := φ.kernelQuotientPartialOrder hφ;
      φ.toKernelQuotient a ≤ φ.toKernelQuotient a') ↔ a ≤ a' :=
  Iff.rfl

@[simp]
lemma toKernelQuotient_eq_iff (φ : α →o β) (a a' : α) :
    φ.toKernelQuotient a = φ.toKernelQuotient a' ↔ φ.kernelRel a a' :=
  Quotient.eq

/-- **First isomorphism theorem for preordered sets (kernel-quotient form)**: for any
order-preserving and order-reflecting map `φ : α →o β`, the domain-induced quotient poset
`φ.KernelQuotient` is canonically order-isomorphic to `Antisymmetrization (Set.range φ) (· ≤ ·)`. -/
@[expose]
noncomputable def kernelAntisymmetrizationIsoRange (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') :
    let _ := φ.kernelQuotientPartialOrder hφ
    φ.KernelQuotient ≃o Antisymmetrization (Set.range φ) (· ≤ ·) :=
  let _ := φ.kernelQuotientPartialOrder hφ
  { toFun := Quotient.lift
      (fun a ↦ toAntisymmetrization (α := Set.range φ) (· ≤ ·) ⟨φ a, ⟨a, rfl⟩⟩)
      (fun _ _ h ↦ Quotient.sound ⟨h.1, h.2⟩)
    invFun := Quotient.lift
      (fun y ↦ φ.toKernelQuotient y.property.choose)
      (fun y₁ y₂ h ↦ by
        apply Quotient.sound
        have hy₁ : φ y₁.property.choose = y₁.val := y₁.property.choose_spec
        have hy₂ : φ y₂.property.choose = y₂.val := y₂.property.choose_spec
        exact ⟨by simpa [hy₁, hy₂] using h.1, by simpa [hy₁, hy₂] using h.2⟩)
    left_inv q := Quotient.inductionOn q fun a ↦ by
      apply Quotient.sound
      have ha : φ (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose = φ a :=
        (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose_spec
      exact ⟨le_of_eq ha, le_of_eq ha.symm⟩
    right_inv q := Quotient.inductionOn q fun y ↦ by
      apply Quotient.sound
      have hy : (⟨φ y.property.choose, ⟨y.property.choose, rfl⟩⟩ : Set.range φ) = y :=
        Subtype.ext y.property.choose_spec
      exact ⟨le_of_eq hy, le_of_eq hy.symm⟩
    map_rel_iff' := fun {q₁ q₂} ↦
      Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
        ⟨fun h ↦ hφ h, fun h ↦ φ.monotone h⟩ }

@[simp]
lemma kernelAntisymmetrizationIsoRange_apply_mk (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') (a : α) :
    φ.kernelAntisymmetrizationIsoRange hφ (φ.toKernelQuotient a) =
      toAntisymmetrization (α := Set.range φ) (· ≤ ·) ⟨φ a, ⟨a, rfl⟩⟩ :=
  rfl

/-- **First isomorphism theorem for preordered sets (antisymmetrization form)**: for any
order-preserving and order-reflecting map `φ : α →o β`, `Antisymmetrization α (· ≤ ·)` is
canonically order-isomorphic to `Antisymmetrization (Set.range φ) (· ≤ ·)`. -/
@[expose]
noncomputable def antisymmetrizationIsoRange (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') :
    Antisymmetrization α (· ≤ ·) ≃o Antisymmetrization (Set.range φ) (· ≤ ·) where
  toFun := Quotient.lift
    (fun a ↦ toAntisymmetrization (α := Set.range φ) (· ≤ ·) ⟨φ a, ⟨a, rfl⟩⟩)
    (fun _ _ h ↦ Quotient.sound ⟨φ.monotone h.1, φ.monotone h.2⟩)
  invFun := Quotient.lift
    (fun y ↦ toAntisymmetrization (· ≤ ·) y.property.choose)
    (fun y₁ y₂ h ↦ by
      apply Quotient.sound
      have hy₁ : φ y₁.property.choose = y₁.val := y₁.property.choose_spec
      have hy₂ : φ y₂.property.choose = y₂.val := y₂.property.choose_spec
      exact ⟨hφ (by simpa [hy₁, hy₂] using h.1), hφ (by simpa [hy₁, hy₂] using h.2)⟩)
  left_inv q := Quotient.inductionOn q fun a ↦ by
    apply Quotient.sound
    have ha : φ (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose = φ a :=
      (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose_spec
    exact ⟨hφ (le_of_eq ha), hφ (le_of_eq ha.symm)⟩
  right_inv q := Quotient.inductionOn q fun y ↦ by
    apply Quotient.sound
    have hy : (⟨φ y.property.choose, ⟨y.property.choose, rfl⟩⟩ : Set.range φ) = y :=
      Subtype.ext y.property.choose_spec
    exact ⟨le_of_eq hy, le_of_eq hy.symm⟩
  map_rel_iff' := fun {q₁ q₂} ↦
    Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
      ⟨fun h ↦ hφ h, fun h ↦ φ.monotone h⟩

@[simp]
lemma antisymmetrizationIsoRange_apply_mk (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') (a : α) :
    φ.antisymmetrizationIsoRange hφ (toAntisymmetrization (· ≤ ·) a) =
      toAntisymmetrization (α := Set.range φ) (· ≤ ·) ⟨φ a, ⟨a, rfl⟩⟩ :=
  rfl

end OrderHom

namespace Order

/-- Kernel of `EnhSet.lowerClosureHom` coincides with `AntisymmRel (· ≤ ·)` on `EnhSet α`. -/
theorem EnhSet.kernelRel_lowerClosureHom_iff (S T : EnhSet α) :
    EnhSet.lowerClosureHom.kernelRel S T ↔ AntisymmRel (· ≤ ·) S T :=
  EnhSet.lowerClosureHom.kernelRel_iff_antisymmRel
    (fun _ _ h ↦ (enhGe_iff_lowerClosure_le _ _).mpr h) S T

/-- Quotient of `EnhSet α` by enhancement equivalence is order-isomorphic to `LowerSet α`. -/
@[expose]
def EnhSet.antisymmetrizationIsoLowerSet :
    Antisymmetrization (EnhSet α) (· ≤ ·) ≃o LowerSet α where
  toFun := Quotient.lift (fun S ↦ lowerClosure (toEnhSet.symm S))
    (fun _ _ h ↦ le_antisymm
      ((enhGe_iff_lowerClosure_le _ _).mp h.1)
      ((enhGe_iff_lowerClosure_le _ _).mp h.2))
  invFun D := toAntisymmetrization (· ≤ ·) (toEnhSet (D : Set α))
  left_inv q := Quotient.inductionOn q fun S ↦ by
    apply Quotient.sound
    have hEq : lowerClosure (lowerClosure (toEnhSet.symm S) : Set α) =
        lowerClosure (toEnhSet.symm S) := (lowerClosure (toEnhSet.symm S)).lowerClosure
    exact ⟨(enhGe_iff_lowerClosure_le _ _).mpr hEq.le,
      (enhGe_iff_lowerClosure_le _ _).mpr hEq.ge⟩
  right_inv D := D.lowerClosure
  map_rel_iff' := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun S T ↦ ?_
    exact (enhGe_iff_lowerClosure_le (toEnhSet.symm T) (toEnhSet.symm S)).symm

@[simp]
lemma EnhSet.antisymmetrizationIsoLowerSet_apply_mk (S : EnhSet α) :
    EnhSet.antisymmetrizationIsoLowerSet (toAntisymmetrization (· ≤ ·) S) =
      lowerClosure (toEnhSet.symm S) :=
  rfl

@[simp]
lemma EnhSet.antisymmetrizationIsoLowerSet_symm_apply (D : LowerSet α) :
    EnhSet.antisymmetrizationIsoLowerSet.symm D =
      toAntisymmetrization (· ≤ ·) (toEnhSet (D : Set α)) :=
  rfl

/-- Kernel of `DegSet.upperClosureHom` coincides with `AntisymmRel (· ≤ ·)` on `DegSet α`. -/
theorem DegSet.kernelRel_upperClosureHom_iff (S T : DegSet α) :
    DegSet.upperClosureHom.kernelRel S T ↔ AntisymmRel (· ≤ ·) S T :=
  DegSet.upperClosureHom.kernelRel_iff_antisymmRel
    (fun _ _ h ↦ (degGe_iff_upperClosure_le _ _).mpr h) S T

/-- Quotient of `DegSet α` by degradation equivalence is order-isomorphic to `UpperSet α`. -/
@[expose]
def DegSet.antisymmetrizationIsoUpperSet :
    Antisymmetrization (DegSet α) (· ≤ ·) ≃o UpperSet α where
  toFun := Quotient.lift (fun S ↦ upperClosure (toDegSet.symm S))
    (fun _ _ h ↦ le_antisymm
      ((degGe_iff_upperClosure_le _ _).mp h.1)
      ((degGe_iff_upperClosure_le _ _).mp h.2))
  invFun U := toAntisymmetrization (· ≤ ·) (toDegSet (U : Set α))
  left_inv q := Quotient.inductionOn q fun S ↦ by
    apply Quotient.sound
    have hEq : upperClosure (upperClosure (toDegSet.symm S) : Set α) =
        upperClosure (toDegSet.symm S) := (upperClosure (toDegSet.symm S)).upperClosure
    exact ⟨(degGe_iff_upperClosure_le _ _).mpr hEq.le,
      (degGe_iff_upperClosure_le _ _).mpr hEq.ge⟩
  right_inv U := U.upperClosure
  map_rel_iff' := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun S T ↦ ?_
    exact (degGe_iff_upperClosure_le (toDegSet.symm T) (toDegSet.symm S)).symm

@[simp]
lemma DegSet.antisymmetrizationIsoUpperSet_apply_mk (S : DegSet α) :
    DegSet.antisymmetrizationIsoUpperSet (toAntisymmetrization (· ≤ ·) S) =
      upperClosure (toDegSet.symm S) :=
  rfl

@[simp]
lemma DegSet.antisymmetrizationIsoUpperSet_symm_apply (U : UpperSet α) :
    DegSet.antisymmetrizationIsoUpperSet.symm U =
      toAntisymmetrization (· ≤ ·) (toDegSet (U : Set α)) :=
  rfl

end Order

end FirstIsomorphism

namespace OrderHom

/-- Specialization of `antisymmetrizationIsoRange` when the codomain `γ` is a `PartialOrder`: any
order-preserving and order-reflecting map `φ : α →o γ` induces an order isomorphism
`Antisymmetrization α (· ≤ ·) ≃o Set.range φ`. -/
@[expose]
noncomputable def antisymmetrizationIsoRangeOfPartialOrder {α γ : Type*} [Preorder α]
    [PartialOrder γ] (φ : α →o γ) (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') :
    Antisymmetrization α (· ≤ ·) ≃o Set.range φ where
  toFun := Quotient.lift (fun a ↦ (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ))
    (fun _ _ h ↦ Subtype.ext (le_antisymm (φ.monotone h.1) (φ.monotone h.2)))
  invFun y := toAntisymmetrization (· ≤ ·) y.property.choose
  left_inv q := Quotient.inductionOn q fun a ↦ by
    apply Quotient.sound
    have ha : φ (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose = φ a :=
      (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ).property.choose_spec
    exact ⟨hφ (le_of_eq ha), hφ (le_of_eq ha.symm)⟩
  right_inv y := Subtype.ext y.property.choose_spec
  map_rel_iff' := fun {q₁ q₂} ↦
    Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
      ⟨fun h ↦ hφ h, fun h ↦ φ.monotone h⟩

@[simp]
lemma antisymmetrizationIsoRangeOfPartialOrder_apply_mk {α γ : Type*} [Preorder α]
    [PartialOrder γ] (φ : α →o γ) (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') (a : α) :
    φ.antisymmetrizationIsoRangeOfPartialOrder hφ (toAntisymmetrization (· ≤ ·) a) =
      ⟨φ a, ⟨a, rfl⟩⟩ :=
  rfl

end OrderHom
