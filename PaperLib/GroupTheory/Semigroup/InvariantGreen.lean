/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.InvariantTransformation

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Green's Relations on Invariant-Set Transformation Semigroups

This module develops block refinement, fiber partitions, and characterizations of Green's
relations on the invariant-set transformation submonoids `Semigroup.invariantEndOp X Y`
($\overline{T}(X, Y)$) and `Semigroup.bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Block refinement and fiber partitions (`Semigroup.PartitionRefines`,
   `Semigroup.fiberPartitionOn`, `Semigroup.fiberPartition`)**: the refinement preorder on
   families of subsets of `X`, antisymmetry on families of nonempty pairwise-disjoint blocks,
   identification of `fiberPartition f` with `(Setoid.ker f).classes`, and equivalence between
   `PartitionRefines (fiberPartition f) (fiberPartition g)` and `Setoid.ker f ≤ Setoid.ker g`.
2. **Honyam–Sanwong's criteria on $\overline{T}(X, Y)$**: range/image characterizations of
   $\le_{\mathcal{L}}$ and $\mathcal{L}$, fiber-partition refinement characterizations of
   $\le_{\mathcal{R}}$ and $\mathcal{R}$, cardinality invariance of `Set.range _ \ Y` along
   $\mathcal{D}$, and monotonicity of `Cardinal.mk ↥(Set.range _ \ Y)` along $\le_{\mathcal{J}}$.
3. **Sommanee's theorems on $\overline{S}(X, Y)$**: exact characterizations of $\mathcal{D}$ and
   $\mathcal{J}$ via $\lvert \mathrm{range}(\cdot) \setminus Y \rvert$, yielding $\mathcal{D} =
   \mathcal{J}$ on `Semigroup.bijectiveInvariantEndOp X Y`.

## Main definitions

- `Semigroup.PartitionRefines`: refinement relation $\mathcal{A} \preceq \mathcal{B}$ between
  families of subsets of `X`.
- `Semigroup.fiberPartitionOn`: collection $\pi_f(A)$ of nonempty fibers of `f : X → X` over
  points in `Set.range f ∩ A`.
- `Semigroup.fiberPartition`: full fiber partition $\pi(f) = \pi_f(X)$ induced by `Setoid.ker f`.

## Main results

- `Semigroup.PartitionRefines.refl`, `Semigroup.PartitionRefines.trans`,
  `Semigroup.PartitionRefines.antisymm`: preorder properties and antisymmetry on nonempty
  pairwise-disjoint families.
- `Semigroup.fiberPartition_eq_classes`, `Semigroup.fiberPartitionOn_eq_iff_refines`,
  `Semigroup.fiberPartition_eq_iff_refines`, `Semigroup.fiberPartition_refines_iff_ker_le`:
  equivalence-class identification and mutual-refinement criteria for fiber partitions.
- `Semigroup.invariantEndOp_greenLLE_iff`, `Semigroup.invariantEndOp_greenL_iff`,
  `Semigroup.invariantEndOp_greenRLE_iff`, `Semigroup.invariantEndOp_greenR_iff`,
  `Semigroup.invariantEndOp_greenD_card_sdiff`, `Semigroup.invariantEndOp_greenJLE_card_sdiff`:
  Honyam–Sanwong's Green's-relation criteria on `Semigroup.invariantEndOp X Y`.
- `Semigroup.bijectiveInvariantEndOp_greenD_iff`,
  `Semigroup.bijectiveInvariantEndOp_greenJ_iff`,
  `Semigroup.bijectiveInvariantEndOp_greenD_iff_greenJ`: Sommanee's characterizations of
  $\mathcal{D}$ and $\mathcal{J}$ and $\mathcal{D} = \mathcal{J}$ on
  `Semigroup.bijectiveInvariantEndOp X Y`.

## References

- P. Honyam and J. Sanwong, *Semigroups of transformations with invariant set*,
  *Journal of the Korean Mathematical Society* **48**(2) (2011), 289–300.
- W. Sommanee, *Some properties of the semigroup $PG_Y(X)$: Green's relations, ideals,
  isomorphism theorems and ranks*, *Turkish Journal of Mathematics* (2021).
- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series **12**, Oxford University Press, 1995, Chapters 2 and 3, ISBN 0-19-851194-9.
* Mosarof Sarkar, Shubh N. Singh, *On certain semigroups of transformations with an invariant
  set*, arXiv:2107.00726 (2021) (source licensed under CC BY 4.0).

## Tags

transformation semigroup, invariant set, Green's relations, fiber partition, block refinement
-/

public section

namespace Semigroup

/-! ### 1. Block Refinement and Fiber Partitions -/

section FiberPartition

/-- Refinement relation between families of subsets of `X`: `𝒜` refines `ℬ` if every block
`A ∈ 𝒜` is contained in some block `B ∈ ℬ`. -/
@[expose] def PartitionRefines {X : Type*} (𝒜 ℬ : Set (Set X)) : Prop :=
  ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B

/-- Definitional unfolding of `Semigroup.PartitionRefines`. -/
lemma partitionRefines_def {X : Type*} (𝒜 ℬ : Set (Set X)) :
    PartitionRefines 𝒜 ℬ = ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B := rfl

/-- Characterization of `Semigroup.PartitionRefines`. -/
@[grind =] theorem partitionRefines_iff {X : Type*} {𝒜 ℬ : Set (Set X)} :
    PartitionRefines 𝒜 ℬ ↔ ∀ A ∈ 𝒜, ∃ B ∈ ℬ, A ⊆ B := Iff.rfl

/-- `Semigroup.PartitionRefines` is reflexive. -/
@[refl] theorem PartitionRefines.refl {X : Type*} (𝒜 : Set (Set X)) : PartitionRefines 𝒜 𝒜 :=
  fun A hA ↦ ⟨A, hA, Set.Subset.rfl⟩

/-- `Semigroup.PartitionRefines` is transitive. -/
theorem PartitionRefines.trans {X : Type*} {𝒜 ℬ 𝒞 : Set (Set X)} (h₁ : PartitionRefines 𝒜 ℬ)
    (h₂ : PartitionRefines ℬ 𝒞) : PartitionRefines 𝒜 𝒞 := fun A hA ↦ by
  obtain ⟨B, hB, hAB⟩ := h₁ A hA
  obtain ⟨C, hC, hBC⟩ := h₂ B hB
  exact ⟨C, hC, hAB.trans hBC⟩

/-- Mutual refinement equals set equality on families of nonempty, pairwise-disjoint subsets. -/
theorem PartitionRefines.antisymm {X : Type*} {𝒜 ℬ : Set (Set X)}
    (h𝒜_ne : ∀ A ∈ 𝒜, A.Nonempty) (h𝒜_disj : 𝒜.PairwiseDisjoint id)
    (hℬ_ne : ∀ B ∈ ℬ, B.Nonempty) (hℬ_disj : ℬ.PairwiseDisjoint id)
    (h₁ : PartitionRefines 𝒜 ℬ) (h₂ : PartitionRefines ℬ 𝒜) : 𝒜 = ℬ := by
  have hsub : ∀ {P Q : Set (Set X)}, (∀ A ∈ P, A.Nonempty) → P.PairwiseDisjoint id →
      PartitionRefines P Q → PartitionRefines Q P → P ⊆ Q :=
    fun hP_ne hP_disj hPQ hQP A hA ↦ by
      obtain ⟨B, hB, hsubPQ⟩ := hPQ A hA
      obtain ⟨A', hA', hsubQP⟩ := hQP B hB
      obtain ⟨x, hxA⟩ := hP_ne A hA
      have hnd : ¬ Disjoint A A' :=
        Set.not_disjoint_iff.mpr ⟨x, hxA, hsubQP (hsubPQ hxA)⟩
      have hEq : A = A' := by_contra fun hne ↦ hnd (hP_disj hA hA' hne)
      exact (Set.Subset.antisymm hsubPQ (hEq ▸ hsubQP)) ▸ hB
  exact Set.Subset.antisymm (hsub h𝒜_ne h𝒜_disj h₁ h₂) (hsub hℬ_ne hℬ_disj h₂ h₁)

/-- The collection $\pi_f(A) = \{f^{-1}(\{x\}) \mid x \in \mathrm{range}(f) \cap A\}$ of nonempty
fibers of `f : X → X` over points of `A`. -/
@[expose] def fiberPartitionOn {X : Type*} (f : X → X) (A : Set X) : Set (Set X) :=
  {S : Set X | ∃ x ∈ Set.range f ∩ A, S = f ⁻¹' {x}}

/-- Definitional unfolding of `Semigroup.fiberPartitionOn`. -/
lemma fiberPartitionOn_def {X : Type*} (f : X → X) (A : Set X) :
    fiberPartitionOn f A = {S : Set X | ∃ x ∈ Set.range f ∩ A, S = f ⁻¹' {x}} := rfl

/-- Membership characterization for `Semigroup.fiberPartitionOn`. -/
@[simp, grind =] theorem mem_fiberPartitionOn_iff {X : Type*} {f : X → X} {A : Set X}
    {S : Set X} :
    S ∈ fiberPartitionOn f A ↔ ∃ x ∈ Set.range f ∩ A, S = f ⁻¹' {x} := Iff.rfl

/-- The full fiber partition $\pi(f) = \pi_f(X)$ induced by `f : X → X`. -/
@[expose] def fiberPartition {X : Type*} (f : X → X) : Set (Set X) :=
  fiberPartitionOn f Set.univ

/-- Definitional unfolding of `Semigroup.fiberPartition`. -/
lemma fiberPartition_def {X : Type*} (f : X → X) :
    fiberPartition f = fiberPartitionOn f Set.univ := rfl

/-- Membership characterization for `Semigroup.fiberPartition`. -/
@[simp, grind =] theorem mem_fiberPartition_iff {X : Type*} {f : X → X} {S : Set X} :
    S ∈ fiberPartition f ↔ ∃ x ∈ Set.range f, S = f ⁻¹' {x} := by
  simp only [fiberPartition_def, mem_fiberPartitionOn_iff, Set.inter_univ]

/-- Every block in `Semigroup.fiberPartitionOn f A` is nonempty. -/
theorem fiberPartitionOn_nonempty {X : Type*} (f : X → X) (A : Set X) :
    ∀ S ∈ fiberPartitionOn f A, S.Nonempty := by
  rintro S ⟨x, ⟨⟨a, rfl⟩, _⟩, rfl⟩
  exact ⟨a, rfl⟩

/-- Blocks of `Semigroup.fiberPartitionOn f A` are pairwise disjoint. -/
theorem fiberPartitionOn_pairwiseDisjoint {X : Type*} (f : X → X) (A : Set X) :
    (fiberPartitionOn f A).PairwiseDisjoint id := by
  rintro S₁ ⟨x₁, _, rfl⟩ S₂ ⟨x₂, _, rfl⟩ hne
  refine Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦ hne ?_
  have hx : x₁ = x₂ := ha₁.symm.trans ha₂
  rw [hx]

/-- `Semigroup.fiberPartition f` coincides with `(Setoid.ker f).classes`. -/
theorem fiberPartition_eq_classes {X : Type*} (f : X → X) :
    fiberPartition f = (Setoid.ker f).classes := by
  ext S
  simp only [mem_fiberPartition_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, Set.ext fun _ ↦ Iff.rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨f a, ⟨a, rfl⟩, Set.ext fun _ ↦ Iff.rfl⟩

/-- Equality of fiber partitions on subsets coincides with mutual refinement. -/
theorem fiberPartitionOn_eq_iff_refines {X : Type*} {f g : X → X} {A B : Set X} :
    fiberPartitionOn f A = fiberPartitionOn g B ↔
      PartitionRefines (fiberPartitionOn f A) (fiberPartitionOn g B) ∧
        PartitionRefines (fiberPartitionOn g B) (fiberPartitionOn f A) :=
  ⟨fun h ↦ h ▸ ⟨PartitionRefines.refl _, PartitionRefines.refl _⟩,
   fun ⟨h₁, h₂⟩ ↦ PartitionRefines.antisymm (fiberPartitionOn_nonempty f A)
     (fiberPartitionOn_pairwiseDisjoint f A) (fiberPartitionOn_nonempty g B)
     (fiberPartitionOn_pairwiseDisjoint g B) h₁ h₂⟩

/-- Equality of full fiber partitions coincides with mutual refinement. -/
theorem fiberPartition_eq_iff_refines {X : Type*} {f g : X → X} :
    fiberPartition f = fiberPartition g ↔
      PartitionRefines (fiberPartition f) (fiberPartition g) ∧
        PartitionRefines (fiberPartition g) (fiberPartition f) :=
  fiberPartitionOn_eq_iff_refines

/-- `PartitionRefines (fiberPartition f) (fiberPartition g)` holds iff
`Setoid.ker f ≤ Setoid.ker g`. -/
theorem fiberPartition_refines_iff_ker_le {X : Type*} {f g : X → X} :
    PartitionRefines (fiberPartition f) (fiberPartition g) ↔ Setoid.ker f ≤ Setoid.ker g := by
  constructor
  · intro href x y hxy
    have hx : f ⁻¹' {f x} ∈ fiberPartition f := mem_fiberPartition_iff.mpr ⟨f x, ⟨x, rfl⟩, rfl⟩
    obtain ⟨B, hB, hsub⟩ := href (f ⁻¹' {f x}) hx
    obtain ⟨z, _, rfl⟩ := mem_fiberPartition_iff.mp hB
    have hgx : g x = z := hsub rfl
    have hgy : g y = z := hsub hxy.symm
    exact hgx.trans hgy.symm
  · intro hker S hS
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := mem_fiberPartition_iff.mp hS
    exact ⟨g ⁻¹' {g x}, mem_fiberPartition_iff.mpr ⟨g x, ⟨x, rfl⟩, rfl⟩,
      fun _ hy ↦ (hker hy.symm).symm⟩

end FiberPartition

/-! ### 2. Green's Relations on Invariant-Set Transformation Semigroups -/

section InvariantGreenRelations

private lemma bijOn_of_perm_equiv {X : Type*} {Y : Set X} (e : Y ≃ Y)
    {f : X → X} (hf : ∀ y : Y, f y.val = (e y).val) : Set.BijOn f Y Y :=
  ⟨fun y hy ↦ (hf ⟨y, hy⟩).symm ▸ (e ⟨y, hy⟩).property,
   fun x₁ hx₁ x₂ hx₂ hx ↦ by
     rw [hf ⟨x₁, hx₁⟩, hf ⟨x₂, hx₂⟩] at hx
     exact congrArg Subtype.val (e.injective (Subtype.ext hx)),
   fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property,
     (hf (e.symm ⟨y, hy⟩)).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩⟩

private lemma bijOn_of_eqOn_id {X : Type*} {Y : Set X} {f : X → X}
    (hf : ∀ y ∈ Y, f y = y) : Set.BijOn f Y Y :=
  (Set.bijOn_id Y).congr fun _ hy ↦ (hf _ hy).symm

private lemma exists_fiber_eq_of_refines {X : Type*} {αf βf : X → X} {Y : Set X}
    (href : PartitionRefines (fiberPartitionOn βf Y) (fiberPartitionOn αf Y))
    {y : X} (hyR : y ∈ Set.range βf) (hyY : y ∈ Y) :
    ∃ z ∈ Set.range αf ∩ Y, βf ⁻¹' {y} ⊆ αf ⁻¹' {z} := by
  obtain ⟨B, hB, hsub⟩ :=
    href (βf ⁻¹' {y}) (mem_fiberPartitionOn_iff.mpr ⟨y, ⟨hyR, hyY⟩, rfl⟩)
  obtain ⟨z, hz, rfl⟩ := mem_fiberPartitionOn_iff.mp hB
  exact ⟨z, hz, hsub⟩

private lemma greenLLE_bijectiveInvariantEndOp_of_range_subset {X : Type*} {Y : Set X}
    {α β : bijectiveInvariantEndOp X Y} (hrange : Set.range α.val.unop ⊆ Set.range β.val.unop) :
    GreenLLE α β := by
  classical
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  let eβ : Y ≃ Y := bijectiveInvariantEndOp.restrictEquiv β
  let u : X → X := fun x ↦
    if hx : x ∈ Y then (eβ.symm ⟨αf x, α.property.mapsTo hx⟩).val
    else Classical.choose (hrange ⟨x, rfl⟩)
  have hu_bij : Set.BijOn u Y Y :=
    bijOn_of_perm_equiv ((bijectiveInvariantEndOp.restrictEquiv α).trans eβ.symm) fun ⟨y, hy⟩ ↦ by
      simp only [u, dite_eq_left hy, Equiv.trans_apply]; rfl
  refine greenLLE_monoid_iff.mpr
    ⟨mkBijectiveInvariantEndOp u hu_bij, bijectiveInvariantEndOp_ext fun x ↦ ?_⟩
  change βf (u x) = αf x
  by_cases hx : x ∈ Y
  · simp only [u, dite_eq_left hx]
    exact congrArg Subtype.val (eβ.apply_symm_apply ⟨αf x, α.property.mapsTo hx⟩)
  · simp only [u, hx, ↓reduceDIte]
    exact Classical.choose_spec (hrange ⟨x, rfl⟩)

/-- In `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenLLE α β` holds iff
`Set.range α.1.unop ⊆ Set.range β.1.unop` and `α.1.unop '' Y ⊆ β.1.unop '' Y`. -/
theorem invariantEndOp_greenLLE_iff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y} :
    GreenLLE α β ↔
      Set.range α.val.unop ⊆ Set.range β.val.unop ∧ α.val.unop '' Y ⊆ β.val.unop '' Y := by
  classical
  rw [greenLLE_monoid_iff]
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨hrange, himg⟩ ↦ ?_⟩
  · have hcomp : ∀ x : X, βf (γ.val.unop x) = αf x := fun x ↦
      congrArg (fun η : invariantEndOp X Y ↦ η.val.unop x) hγ
    refine ⟨fun _ ⟨x, hx⟩ ↦ ⟨γ.val.unop x, (hcomp x).trans hx⟩, fun _ ⟨y, hy, hyEq⟩ ↦ ?_⟩
    exact ⟨γ.val.unop y, γ.property hy, (hcomp y).trans hyEq⟩
  · let u : X → X := fun x ↦
      if hx : x ∈ Y then Classical.choose (himg ⟨x, hx, rfl⟩)
      else Classical.choose (hrange ⟨x, rfl⟩)
    have hu_map : Set.MapsTo u Y Y := fun y hy ↦ by
      simp only [u, dite_eq_left hy]
      exact (Classical.choose_spec (himg ⟨y, hy, rfl⟩)).1
    refine ⟨mkInvariantEndOp u hu_map, invariantEndOp_ext fun x ↦ ?_⟩
    change βf (u x) = αf x
    by_cases hx : x ∈ Y
    · simp only [u, dite_eq_left hx]
      exact (Classical.choose_spec (himg ⟨x, hx, rfl⟩)).2
    · simp only [u, hx, ↓reduceDIte]
      exact Classical.choose_spec (hrange ⟨x, rfl⟩)

/-- In `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenL α β` holds iff
`Set.range α.1.unop = Set.range β.1.unop` and `α.1.unop '' Y = β.1.unop '' Y`. -/
theorem invariantEndOp_greenL_iff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y} :
    GreenL α β ↔
      Set.range α.val.unop = Set.range β.val.unop ∧ α.val.unop '' Y = β.val.unop '' Y := by
  rw [greenL_iff, invariantEndOp_greenLLE_iff, invariantEndOp_greenLLE_iff,
    Set.Subset.antisymm_iff, Set.Subset.antisymm_iff]
  tauto

/-- In `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenRLE α β` holds iff
$\pi(\beta) \preceq \pi(\alpha)$ and $\pi_\beta(Y) \preceq \pi_\alpha(Y)$. -/
theorem invariantEndOp_greenRLE_iff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y} :
    GreenRLE α β ↔
      PartitionRefines (fiberPartition β.val.unop) (fiberPartition α.val.unop) ∧
        PartitionRefines (fiberPartitionOn β.val.unop Y) (fiberPartitionOn α.val.unop Y) := by
  classical
  rw [greenRLE_monoid_iff]
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨href_all, href_Y⟩ ↦ ?_⟩
  -- Step 1: Derive refinement of full and `Y`-restricted fiber partitions from `β * γ = α`.
  · have hcomp : ∀ x : X, γ.val.unop (βf x) = αf x := fun x ↦
      congrArg (fun η : invariantEndOp X Y ↦ η.val.unop x) hγ
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := mem_fiberPartition_iff.mp hS
      refine ⟨αf ⁻¹' {αf x}, mem_fiberPartition_iff.mpr ⟨αf x, ⟨x, rfl⟩, rfl⟩, fun z hz ↦ ?_⟩
      change αf z = αf x
      have hbz : βf z = βf x := hz
      rw [← hcomp z, ← hcomp x, hbz]
    · obtain ⟨y, ⟨⟨x, rfl⟩, hy⟩, rfl⟩ := mem_fiberPartitionOn_iff.mp hS
      refine ⟨αf ⁻¹' {γ.val.unop (βf x)},
        mem_fiberPartitionOn_iff.mpr ⟨γ.val.unop (βf x), ⟨⟨x, (hcomp x).symm⟩, γ.property hy⟩, rfl⟩,
        fun z hz ↦ ?_⟩
      change αf z = γ.val.unop (βf x)
      have hbz : βf z = βf x := hz
      rw [← hcomp z, hbz]
  -- Step 2: Construct `u ∈ invariantEndOp X Y` piecewise on `range βf ∩ Y`, `range βf \ Y`,
  -- and outside `range βf`.
  · have h_ex : ∀ {y : X}, y ∈ Set.range βf → y ∈ Y →
        ∃ z ∈ Set.range αf ∩ Y, βf ⁻¹' {y} ⊆ αf ⁻¹' {z} :=
      fun hyR hyY ↦ exists_fiber_eq_of_refines href_Y hyR hyY
    let u : X → X := fun y ↦
      if hyR : y ∈ Set.range βf then
        if hyY : y ∈ Y then Classical.choose (h_ex hyR hyY) else αf (Classical.choose hyR)
      else y
    have hu_map : Set.MapsTo u Y Y := fun y hy ↦ by
      by_cases hyR : y ∈ Set.range βf
      · simp only [u, dite_eq_left hyR, dite_eq_left hy]
        exact (Classical.choose_spec (h_ex hyR hy)).1.2
      · simp only [u, hyR, ↓reduceDIte]
        exact hy
    refine ⟨mkInvariantEndOp u hu_map, invariantEndOp_ext fun x ↦ ?_⟩
    change u (βf x) = αf x
    have hxR : βf x ∈ Set.range βf := ⟨x, rfl⟩
    by_cases hxY : βf x ∈ Y
    · simp only [u, dite_eq_left hxR, dite_eq_left hxY]
      exact ((Classical.choose_spec (h_ex hxR hxY)).2 rfl).symm
    · simp only [u, dite_eq_left hxR, hxY, ↓reduceDIte]
      exact fiberPartition_refines_iff_ker_le.mp href_all (Classical.choose_spec hxR)

/-- In `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenR α β` holds iff
$\pi(\alpha) = \pi(\beta)$ and $\pi_\alpha(Y) = \pi_\beta(Y)$. -/
theorem invariantEndOp_greenR_iff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y} :
    GreenR α β ↔
      fiberPartition α.val.unop = fiberPartition β.val.unop ∧
        fiberPartitionOn α.val.unop Y = fiberPartitionOn β.val.unop Y := by
  rw [greenR_iff, invariantEndOp_greenRLE_iff, invariantEndOp_greenRLE_iff,
    fiberPartition_eq_iff_refines (f := α.val.unop) (g := β.val.unop),
    fiberPartitionOn_eq_iff_refines (f := α.val.unop) (g := β.val.unop)]
  tauto

/-- **Honyam–Sanwong**: in `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenD`-related
elements have equipotent `Set.range _ \ Y`. -/
theorem invariantEndOp_greenD_card_sdiff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y}
    (hD : GreenD α β) :
    Cardinal.mk ↥(Set.range α.val.unop \ Y) = Cardinal.mk ↥(Set.range β.val.unop \ Y) := by
  classical
  obtain ⟨γ, hL, hR⟩ := greenD_iff.mp hD
  rw [(invariantEndOp_greenL_iff.mp hL).1]
  obtain ⟨u, hu⟩ := greenRLE_monoid_iff.mp hR.1
  obtain ⟨v, hv⟩ := greenRLE_monoid_iff.mp hR.2
  let γf : X → X := γ.val.unop
  let βf : X → X := β.val.unop
  let uf : X → X := u.val.unop
  let vf : X → X := v.val.unop
  have huv : ∀ x : X, uf (βf x) = γf x := fun x ↦
    congrArg (fun η : invariantEndOp X Y ↦ η.val.unop x) hu
  have hvu : ∀ x : X, vf (γf x) = βf x := fun x ↦
    congrArg (fun η : invariantEndOp X Y ↦ η.val.unop x) hv
  let eqv : ↥(Set.range γf \ Y) ≃ ↥(Set.range βf \ Y) :=
    { toFun := fun ⟨y, hy⟩ ↦
        let x := Classical.choose hy.1
        have hx : γf x = y := Classical.choose_spec hy.1
        ⟨vf y, ⟨x, (hvu x).symm.trans (congrArg vf hx)⟩, fun hmem ↦ hy.2 (by
          have hu_mem : uf (vf y) ∈ Y := u.property hmem
          have heq : uf (vf y) = y := by rw [← hx, hvu x, huv x]
          rwa [heq] at hu_mem)⟩
      invFun := fun ⟨z, hz⟩ ↦
        let x := Classical.choose hz.1
        have hx : βf x = z := Classical.choose_spec hz.1
        ⟨uf z, ⟨x, (huv x).symm.trans (congrArg uf hx)⟩, fun hmem ↦ hz.2 (by
          have hv_mem : vf (uf z) ∈ Y := v.property hmem
          have heq : vf (uf z) = z := by rw [← hx, huv x, hvu x]
          rwa [heq] at hv_mem)⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
        have hx : γf (Classical.choose hy.1) = y := Classical.choose_spec hy.1
        change uf (vf y) = y
        rw [← hx, hvu (Classical.choose hy.1), huv (Classical.choose hy.1)])
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
        have hx : βf (Classical.choose hz.1) = z := Classical.choose_spec hz.1
        change vf (uf z) = z
        rw [← hx, huv (Classical.choose hz.1), hvu (Classical.choose hz.1)]) }
  exact Cardinal.mk_congr eqv

/-- **Honyam–Sanwong**: in `invariantEndOp X Y` ($\overline{T}(X, Y)$), `GreenJLE α β` implies
`Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.1.unop \ Y)`. -/
theorem invariantEndOp_greenJLE_card_sdiff {X : Type*} {Y : Set X} {α β : invariantEndOp X Y}
    (hJ : GreenJLE α β) :
    Cardinal.mk ↥(Set.range α.val.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.val.unop \ Y) := by
  classical
  obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp hJ
  have hcomp : ∀ x : X, v.val.unop (β.val.unop (u.val.unop x)) = α.val.unop x := fun x ↦
    congrArg (fun η : invariantEndOp X Y ↦ η.val.unop x) huv
  by_cases hne : (Set.range α.val.unop \ Y).Nonempty
  · have : Nonempty ↥(Set.range α.val.unop \ Y) := hne.to_subtype
    let y₀ : ↥(Set.range α.val.unop \ Y) := Classical.arbitrary _
    let φ : ↥(Set.range β.val.unop \ Y) → ↥(Set.range α.val.unop \ Y) := fun ⟨z, _⟩ ↦
      if hz : v.val.unop z ∈ Set.range α.val.unop \ Y then ⟨v.val.unop z, hz⟩ else y₀
    refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨y, ⟨x, hxy⟩, hyY⟩ ↦ ?_
    have hbu : β.val.unop (u.val.unop x) ∉ Y := fun hmem ↦ hyY (by
      have hv_mem : v.val.unop (β.val.unop (u.val.unop x)) ∈ Y := v.property hmem
      rwa [hcomp x, hxy] at hv_mem)
    have hv_mem : v.val.unop (β.val.unop (u.val.unop x)) ∈ Set.range α.val.unop \ Y := by
      rw [hcomp x]
      exact ⟨⟨x, rfl⟩, hxy ▸ hyY⟩
    refine ⟨⟨β.val.unop (u.val.unop x), ⟨u.val.unop x, rfl⟩, hbu⟩, Subtype.ext ?_⟩
    simp only [φ, dite_eq_left hv_mem, hcomp x, hxy]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Cardinal.mk_eq_zero]
    exact zero_le

/-- **Sommanee**: in `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$), `GreenD α β` holds iff
the complements $\mathrm{range}(\alpha) \setminus Y$ and $\mathrm{range}(\beta) \setminus Y$ are
equipotent. -/
theorem bijectiveInvariantEndOp_greenD_iff {X : Type*} {Y : Set X}
    {α β : bijectiveInvariantEndOp X Y} :
    GreenD α β ↔
      Cardinal.mk ↥(Set.range α.val.unop \ Y) = Cardinal.mk ↥(Set.range β.val.unop \ Y) := by
  classical
  let ι : bijectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (bijectiveInvariantEndOp_le_invariantEndOp X Y)
  refine ⟨fun hD ↦ invariantEndOp_greenD_card_sdiff (hD.map ι.toMulHom), fun hcard ↦ ?_⟩
  -- Step 1: Extend a bijection `θ : range β \ Y ≃ range α \ Y` to `τ, τ' ∈ S-bar(X, Y)`.
  obtain ⟨θ⟩ := Cardinal.eq.mp hcard.symm
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  let τ : X → X := fun z ↦ if hzR : z ∈ Set.range βf \ Y then (θ ⟨z, hzR⟩).val else z
  have hτ_bij : Set.BijOn τ Y Y := bijOn_of_eqOn_id fun y hy ↦ by
    have hnot : y ∉ Set.range βf \ Y := fun h ↦ h.2 hy
    simp only [τ, hnot, ↓reduceDIte]
  let τ' : X → X := fun w ↦ if hwR : w ∈ Set.range αf \ Y then (θ.symm ⟨w, hwR⟩).val else w
  have hτ'_bij : Set.BijOn τ' Y Y := bijOn_of_eqOn_id fun y hy ↦ by
    have hnot : y ∉ Set.range αf \ Y := fun h ↦ h.2 hy
    simp only [τ', hnot, ↓reduceDIte]
  let τOp : bijectiveInvariantEndOp X Y := mkBijectiveInvariantEndOp τ hτ_bij
  let τ'Op : bijectiveInvariantEndOp X Y := mkBijectiveInvariantEndOp τ' hτ'_bij
  -- Step 2: Set `h = β * τOp` and prove `range α = range h`, giving `GreenL α h`.
  let h : bijectiveInvariantEndOp X Y := β * τOp
  let hFun : X → X := h.val.unop
  have hrange : Set.range αf = Set.range hFun := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      by_cases hzY : αf x ∈ Y
      · obtain ⟨y, _, hyEq⟩ := h.property.surjOn hzY
        exact ⟨y, hyEq⟩
      · let z₀ := θ.symm ⟨αf x, ⟨x, rfl⟩, hzY⟩
        obtain ⟨w, hwEq⟩ := z₀.property.1
        have hwNY : z₀.val ∉ Y := z₀.property.2
        refine ⟨w, ?_⟩
        change τ (βf w) = αf x
        have hβR : βf w ∈ Set.range βf \ Y := ⟨⟨w, rfl⟩, fun hmem ↦ hwNY (hwEq ▸ hmem)⟩
        simp only [τ, dite_eq_left hβR]
        have hsub : (⟨βf w, hβR⟩ : ↥(Set.range βf \ Y)) = z₀ := Subtype.ext hwEq
        rw [hsub, show θ z₀ = ⟨αf x, ⟨x, rfl⟩, hzY⟩ from θ.apply_symm_apply _]
    · rintro ⟨x, rfl⟩
      change τ (βf x) ∈ Set.range αf
      by_cases hβR : βf x ∈ Set.range βf \ Y
      · simp only [τ, dite_eq_left hβR]
        exact (θ ⟨βf x, hβR⟩).property.1
      · have hβx : βf x ∈ Y := by_contra fun hn ↦ hβR ⟨⟨x, rfl⟩, hn⟩
        simp only [τ, hβR, ↓reduceDIte]
        obtain ⟨y, _, hyEq⟩ := α.property.surjOn hβx
        exact ⟨y, hyEq⟩
  have hL : GreenL α h :=
    ⟨greenLLE_bijectiveInvariantEndOp_of_range_subset hrange.le,
      greenLLE_bijectiveInvariantEndOp_of_range_subset hrange.ge⟩
  -- Step 3: Verify `GreenR h β` via `h = β * τOp` and `h * τ'Op = β`, concluding `GreenD α β`.
  have hR : GreenR h β := ⟨greenRLE_mul_right β τOp, greenRLE_monoid_iff.mpr
    ⟨τ'Op, bijectiveInvariantEndOp_ext fun x ↦ by
      change τ' (τ (βf x)) = βf x
      by_cases hx : βf x ∈ Set.range βf \ Y
      · have hθ : (θ ⟨βf x, hx⟩).val ∈ Set.range αf \ Y := (θ ⟨βf x, hx⟩).property
        simp only [τ, dite_eq_left hx]
        simp only [τ', dite_eq_left hθ, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hβY : βf x ∈ Y := by_contra fun hn ↦ hx ⟨⟨x, rfl⟩, hn⟩
        have hnot : βf x ∉ Set.range αf \ Y := fun h ↦ h.2 hβY
        simp only [τ, hx, ↓reduceDIte, τ', hnot]⟩⟩
  exact ⟨h, hL, hR⟩

/-- **Sommanee ($\mathcal{J}$ on $\overline{S}(X, Y)$)**: in `bijectiveInvariantEndOp X Y`,
`GreenJ α β` holds iff the complements $\mathrm{range}(\alpha) \setminus Y$ and
$\mathrm{range}(\beta) \setminus Y$ are equipotent. -/
theorem bijectiveInvariantEndOp_greenJ_iff {X : Type*} {Y : Set X}
    {α β : bijectiveInvariantEndOp X Y} :
    GreenJ α β ↔
      Cardinal.mk ↥(Set.range α.val.unop \ Y) = Cardinal.mk ↥(Set.range β.val.unop \ Y) :=
  let ι : bijectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (bijectiveInvariantEndOp_le_invariantEndOp X Y)
  ⟨fun hJ ↦ le_antisymm
      (invariantEndOp_greenJLE_card_sdiff ((greenJ_iff.mp hJ).1.map ι.toMulHom))
      (invariantEndOp_greenJLE_card_sdiff ((greenJ_iff.mp hJ).2.map ι.toMulHom)),
   fun hcard ↦ (bijectiveInvariantEndOp_greenD_iff.mpr hcard).greenJ⟩

/-- **Sommanee's $\mathcal{D} = \mathcal{J}$ theorem**: Green's relations $\mathcal{D}$ and
$\mathcal{J}$ coincide on `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) for every `X` and
`Y`. -/
theorem bijectiveInvariantEndOp_greenD_iff_greenJ {X : Type*} {Y : Set X}
    (α β : bijectiveInvariantEndOp X Y) : GreenD α β ↔ GreenJ α β :=
  bijectiveInvariantEndOp_greenD_iff.trans bijectiveInvariantEndOp_greenJ_iff.symm

end InvariantGreenRelations

section Examples

example :
    fiberPartition (fun n : ℕ ↦ n / 2) = (Setoid.ker (fun n : ℕ ↦ n / 2)).classes :=
  fiberPartition_eq_classes _

example :
    PartitionRefines (fiberPartition (fun n : ℕ ↦ n / 4))
      (fiberPartition (fun n : ℕ ↦ n / 2)) →
      False := by
  intro href
  have hker := fiberPartition_refines_iff_ker_le.mp href
  have h1 : (fun n : ℕ ↦ n / 4) 0 = (fun n : ℕ ↦ n / 4) 2 := by decide
  have h2 : (0 : ℕ) / 2 = 2 / 2 := hker h1
  exact absurd h2 (by decide)

end Examples

end Semigroup
