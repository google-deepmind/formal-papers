module

public import PaperLib.Topology.Coarse.HigsonCorona
public import PaperLib.Topology.Proximity.Efremovic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Nearness Structures, Proximity Clusters, and Topological Coarse Structures

This module develops graduate-level foundations connecting small-scale nearness and Efremovič
proximity structures with large-scale topological coarse structures and the universal property of
the Higson compactification, under standard Lean axioms.

## Main declarations

### Subset-family operations and nearness structures (`TopologicalSpace`)
- `TopologicalSpace.familyJoin`, `TopologicalSpace.Corefines`: pairwise-union join
  $\mathcal{A} \vee \mathcal{B}$ and corefinement $\mathcal{B} \ll \mathcal{A}$ on families of
  subsets of $X$.
- `TopologicalSpace.IsNearness`, `TopologicalSpace.Nearness`,
  `TopologicalSpace.Nearness.topological`: nearness structures on a type $X$, their `SetLike`
  bundled form, and the canonical topological nearness of a topological space.
- `TopologicalSpace.nearnessClosure`, `TopologicalSpace.isCechClosureOp_nearnessClosure`,
  `TopologicalSpace.nearnessTopology`: the Čech preclosure operator induced by a nearness and the
  resulting topology of fixed closed sets.
- `TopologicalSpace.IsHerrlichNearness`,
  `TopologicalSpace.closure_nearnessTopology_eq_of_isHerrlichNearness`,
  `TopologicalSpace.r0Space_nearnessTopology_of_isHerrlichNearness`,
  `TopologicalSpace.exists_isNearness_not_r0Space_nearnessTopology`: Herrlich's closure
  compatibility axiom (H. Herrlich, 1974), showing that topological closure coincides with
  `nearnessClosure` and yields an $R_0$ space under Herrlich's axiom, together with an explicit
  non-$R_0$ nearness counterexample on $\mathbb{N} \oplus \mathrm{Bool}$ without it.

### Proximity clusters and separated proximities (`EfremovicProximity`)
- `EfremovicProximity.IsProximityCluster`, `EfremovicProximity.IsProximityCluster.eq_of_subset`:
  clusters in Efremovič proximity spaces (S. A. Naimpally & B. D. Warrack, 1970) and pairwise
  incomparability under inclusion.
- `EfremovicProximity.IsSeparatedProximity`, `EfremovicProximity.pointCluster`,
  `EfremovicProximity.ultrafilterProximityCluster`: separated proximities, point clusters
  $\sigma_x$, and ultrafilter-generated proximity clusters.

### Topological coarse structures and Higson universal property (`CoarseSpace`)
- `CoarseSpace.IsCompatibleCoarse`, `CoarseSpace.locallyCompactSpace_of_isProperCoarseSpace`,
  `CoarseSpace.isProperCoarseSpace_iff_compatible_and_relCompact`: topological compatibility of
  coarse structures, local compactness of Hausdorff proper coarse spaces, and characterization of
  properness via compatibility and relative compactness of bounded sets.
- `CoarseSpace.IsTopologicallyControlled`,
  `CoarseSpace.isTopologicallyControlled_iff_closure_subset`,
  `CoarseSpace.topologicalCoarseSpace`: the topological coarse structure induced by a Hausdorff
  compactification $\iota : X \to Y$ of a locally compact space $X$ and its boundary-closure
  characterization.
- `CoarseSpace.le_topologicalCoarseSpace_higsonUnit`,
  `CoarseSpace.existsUnique_continuous_higsonCompactification_lift`: universal property of the
  Higson compactification (J. Roe, 2003, Proposition 2.39) among Hausdorff compactifications whose
  topological coarse structure dominates the ambient coarse structure.

## References

- H. Herrlich, *A concept of nearness*, General Topology and its Applications **4** (1974),
  191–212.
- S. A. Naimpally and B. D. Warrack, *Proximity Spaces*, Cambridge Tracts in Mathematics and
  Mathematical Physics **59**, Cambridge University Press, 1970.
- J. Roe, *Lectures on Coarse Geometry*, University Lecture Series **31**, American Mathematical
  Society, 2003, Proposition 2.39.
* Shahab Kalantari, *A concept for resemblance in large scale geometry*, arXiv:2301.09092 (2023)
  (source licensed under CC0 1.0).
-/

public section

universe u

/-! ### 1. Subset-family join, corefinement, and nearness structures -/

namespace TopologicalSpace

open Set Filter Function Topology

section FamilyOperations

variable {X : Type*}

/-- Pairwise-union join $\mathcal{A} \vee \mathcal{B} = \{A \cup B \mid A \in \mathcal{A},\,
B \in \mathcal{B}\}$ of two families of subsets of $X$. -/
@[expose]
def familyJoin (𝒜 ℬ : Set (Set X)) : Set (Set X) :=
  {C : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, C = A ∪ B}

theorem familyJoin_def (𝒜 ℬ : Set (Set X)) :
    familyJoin 𝒜 ℬ = {C : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, C = A ∪ B} := rfl

@[simp, grind =]
theorem mem_familyJoin_iff {𝒜 ℬ : Set (Set X)} {C : Set X} :
    C ∈ familyJoin 𝒜 ℬ ↔ ∃ A ∈ 𝒜, ∃ B ∈ ℬ, C = A ∪ B := Iff.rfl

/-- If $A \in \mathcal{A}$ and $B \in \mathcal{B}$, then
$A \cup B \in \mathcal{A} \vee \mathcal{B}$. -/
theorem union_mem_familyJoin {𝒜 ℬ : Set (Set X)} {A B : Set X} (hA : A ∈ 𝒜) (hB : B ∈ ℬ) :
    A ∪ B ∈ familyJoin 𝒜 ℬ :=
  ⟨A, hA, B, hB, rfl⟩

/-- Commutativity of `familyJoin`: $\mathcal{A} \vee \mathcal{B} = \mathcal{B} \vee \mathcal{A}$. -/
theorem familyJoin_comm (𝒜 ℬ : Set (Set X)) : familyJoin 𝒜 ℬ = familyJoin ℬ 𝒜 := by
  ext C
  constructor <;> rintro ⟨A, hA, B, hB, rfl⟩ <;> exact ⟨B, hB, A, hA, union_comm A B⟩

/-- Associativity of `familyJoin`:
$(\mathcal{A} \vee \mathcal{B}) \vee \mathcal{C} =
\mathcal{A} \vee (\mathcal{B} \vee \mathcal{C})$. -/
theorem familyJoin_assoc (𝒜 ℬ 𝒞 : Set (Set X)) :
    familyJoin (familyJoin 𝒜 ℬ) 𝒞 = familyJoin 𝒜 (familyJoin ℬ 𝒞) := by
  ext D
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
    exact ⟨A, hA, B ∪ C, ⟨B, hB, C, hC, rfl⟩, union_assoc A B C⟩
  · rintro ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    exact ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, C, hC, (union_assoc A B C).symm⟩

/-- Monotonicity of `familyJoin` in both arguments. -/
theorem familyJoin_mono {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (Set X)} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hℬ : ℬ₁ ⊆ ℬ₂) :
    familyJoin 𝒜₁ ℬ₁ ⊆ familyJoin 𝒜₂ ℬ₂ := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact ⟨A, h𝒜 hA, B, hℬ hB, rfl⟩

@[simp]
theorem familyJoin_empty_left (ℬ : Set (Set X)) : familyJoin ∅ ℬ = ∅ := by
  ext C; simp

@[simp]
theorem familyJoin_empty_right (𝒜 : Set (Set X)) : familyJoin 𝒜 ∅ = ∅ := by
  ext C; simp

@[simp]
theorem familyJoin_singleton_singleton (A B : Set X) : familyJoin {A} {B} = {A ∪ B} := by
  ext C; simp

/-- Corefinement relation $\mathcal{B} \ll \mathcal{A}$ on subset families: for every
$A \in \mathcal{A}$ there exists $B \in \mathcal{B}$ with $B \subseteq A$. -/
@[expose]
def Corefines (ℬ 𝒜 : Set (Set X)) : Prop := ∀ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ A

theorem corefines_def (ℬ 𝒜 : Set (Set X)) : Corefines ℬ 𝒜 = (∀ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ A) := rfl

@[simp, grind =]
theorem corefines_iff {ℬ 𝒜 : Set (Set X)} :
    Corefines ℬ 𝒜 ↔ ∀ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ A := Iff.rfl

/-- Reflexivity of `Corefines`: $\mathcal{A} \ll \mathcal{A}$. -/
@[refl]
theorem Corefines.refl (𝒜 : Set (Set X)) : Corefines 𝒜 𝒜 :=
  fun A hA ↦ ⟨A, hA, Subset.rfl⟩

/-- Transitivity of `Corefines`: $\mathcal{A} \ll \mathcal{B}$ and $\mathcal{B} \ll \mathcal{C}$
imply $\mathcal{A} \ll \mathcal{C}$. -/
theorem Corefines.trans {𝒜 ℬ 𝒞 : Set (Set X)} (h₁ : Corefines 𝒜 ℬ) (h₂ : Corefines ℬ 𝒞) :
    Corefines 𝒜 𝒞 := fun C hC ↦
  let ⟨B, hB, hBC⟩ := h₂ C hC
  let ⟨A, hA, hAB⟩ := h₁ B hB
  ⟨A, hA, hAB.trans hBC⟩

/-- Any superset corefines a subfamily:
$\mathcal{B} \subseteq \mathcal{A} \implies \mathcal{A} \ll \mathcal{B}$. -/
theorem Corefines.of_superset {𝒜 ℬ : Set (Set X)} (h : ℬ ⊆ 𝒜) : Corefines 𝒜 ℬ :=
  fun B hB ↦ ⟨B, h hB, Subset.rfl⟩

/-- If $\mathcal{B} \ll \mathcal{A}$, then $\bigcap \mathcal{B} \subseteq \bigcap \mathcal{A}$. -/
theorem Corefines.sInter_subset {𝒜 ℬ : Set (Set X)} (h : Corefines ℬ 𝒜) : ⋂₀ ℬ ⊆ ⋂₀ 𝒜 :=
  fun _ hx A hA ↦ let ⟨B, hB, hBA⟩ := h A hA; hBA (hx B hB)

end FamilyOperations

section NearnessStructures

/-- Predicate asserting that $\mathfrak{N} \subseteq \mathcal{P}(\mathcal{P}(X))$ is a **nearness**
(or **near structure**) on $X$: families with nonempty intersection belong to $\mathfrak{N}$,
$\mathfrak{N}$ is upward closed under `Corefines`, no member of $\mathfrak{N}$ contains $\emptyset$,
and non-members are closed under `familyJoin`. -/
structure IsNearness {X : Type*} (𝔑 : Set (Set (Set X))) : Prop where
  /-- Every subset family with nonempty intersection belongs to $\mathfrak{N}$. -/
  mem_of_sInter_nonempty : ∀ ⦃𝒜 : Set (Set X)⦄, (⋂₀ 𝒜).Nonempty → 𝒜 ∈ 𝔑
  /-- Upward closure under corefinement: $\mathcal{A} \in \mathfrak{N}$ and
  $\mathcal{A} \ll \mathcal{B}$ imply $\mathcal{B} \in \mathfrak{N}$. -/
  mem_of_corefines : ∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ 𝔑 → Corefines 𝒜 ℬ → ℬ ∈ 𝔑
  /-- No member of $\mathfrak{N}$ contains the empty subset $\emptyset$. -/
  empty_notMem : ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ 𝔑 → (∅ : Set X) ∉ 𝒜
  /-- Non-membership in $\mathfrak{N}$ is preserved under `familyJoin`. -/
  not_mem_familyJoin : ∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∉ 𝔑 → ℬ ∉ 𝔑 → familyJoin 𝒜 ℬ ∉ 𝔑

@[grind =]
theorem isNearness_iff {X : Type*} {𝔑 : Set (Set (Set X))} :
    IsNearness 𝔑 ↔
      (∀ ⦃𝒜 : Set (Set X)⦄, (⋂₀ 𝒜).Nonempty → 𝒜 ∈ 𝔑) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ 𝔑 → Corefines 𝒜 ℬ → ℬ ∈ 𝔑) ∧
        (∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ 𝔑 → (∅ : Set X) ∉ 𝒜) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∉ 𝔑 → ℬ ∉ 𝔑 → familyJoin 𝒜 ℬ ∉ 𝔑) :=
  ⟨fun h ↦ ⟨h.mem_of_sInter_nonempty, h.mem_of_corefines, h.empty_notMem, h.not_mem_familyJoin⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every nearness is downward closed under subfamily inclusion. -/
theorem IsNearness.mem_of_subset {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    {𝒜 ℬ : Set (Set X)} (h𝒜 : 𝒜 ∈ 𝔑) (hsub : ℬ ⊆ 𝒜) : ℬ ∈ 𝔑 :=
  h𝔑.mem_of_corefines h𝒜 (Corefines.of_superset hsub)

/-- Prime-join property of a nearness: $\mathcal{A} \vee \mathcal{B} \in \mathfrak{N}$ implies
$\mathcal{A} \in \mathfrak{N}$ or $\mathcal{B} \in \mathfrak{N}$. -/
theorem IsNearness.mem_or_mem_of_familyJoin {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {𝒜 ℬ : Set (Set X)} (h : familyJoin 𝒜 ℬ ∈ 𝔑) : 𝒜 ∈ 𝔑 ∨ ℬ ∈ 𝔑 := by
  by_contra hnot
  push Not at hnot
  exact h𝔑.not_mem_familyJoin hnot.1 hnot.2 h

/-- A singleton family $\{A\}$ belongs to a nearness $\mathfrak{N}$ iff $A$ is nonempty. -/
theorem IsNearness.singleton_mem_iff {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    {A : Set X} : {A} ∈ 𝔑 ↔ A.Nonempty := by
  refine ⟨fun h ↦ ne_empty_iff_nonempty.mp ?_, fun h ↦ h𝔑.mem_of_sInter_nonempty (by simpa)⟩
  rintro rfl
  exact h𝔑.empty_notMem h (mem_singleton ∅)

/-- Bundled **nearness structure** on a type $X$, consisting of a family
`carrier : Set (Set (Set X))` satisfying `IsNearness`. -/
@[ext]
structure Nearness (X : Type u) where
  /-- Underlying collection of near subset families on $X$. -/
  carrier : Set (Set (Set X))
  /-- Proof that `carrier` satisfies `IsNearness`. -/
  isNearness : IsNearness carrier

/-- `SetLike` instance viewing `N : Nearness X` as a collection of subset families on $X$. -/
instance Nearness.instSetLike {X : Type*} : SetLike (Nearness X) (Set (Set X)) where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr

/-- Construct a bundled `Nearness X` from a collection satisfying `IsNearness`. -/
@[expose]
def Nearness.ofIsNearness {X : Type*} (𝔑 : Set (Set (Set X))) (h𝔑 : IsNearness 𝔑) : Nearness X :=
  ⟨𝔑, h𝔑⟩

@[simp, grind =]
theorem Nearness.mem_ofIsNearness_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    {h𝔑 : IsNearness 𝔑} {𝒜 : Set (Set X)} :
    𝒜 ∈ Nearness.ofIsNearness 𝔑 h𝔑 ↔ 𝒜 ∈ 𝔑 := Iff.rfl

@[simp]
theorem Nearness.coe_ofIsNearness {X : Type*} (𝔑 : Set (Set (Set X))) (h𝔑 : IsNearness 𝔑) :
    ((Nearness.ofIsNearness 𝔑 h𝔑 : Nearness X) : Set (Set (Set X))) = 𝔑 := rfl

/-- Canonical topological nearness
$\{\mathcal{A} \mid \bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset\}$ on any topological
space $X$. -/
def Nearness.topological (X : Type*) [TopologicalSpace X] : Nearness X where
  carrier := {𝒜 : Set (Set X) | (⋂ A ∈ 𝒜, closure A).Nonempty}
  isNearness :=
    { mem_of_sInter_nonempty := fun _ ⟨x, hx⟩ ↦
        ⟨x, mem_iInter₂.mpr fun A hA ↦ subset_closure (hx A hA)⟩
      mem_of_corefines := fun _ _ ⟨x, hx⟩ hcoref ↦
        ⟨x, mem_iInter₂.mpr fun B hB ↦ by
          obtain ⟨A, hA, hAB⟩ := hcoref B hB
          exact closure_mono hAB (mem_iInter₂.mp hx A hA)⟩
      empty_notMem := fun _ ⟨x, hx⟩ hempty ↦ by simpa using mem_iInter₂.mp hx ∅ hempty
      not_mem_familyJoin := fun 𝒜 ℬ h𝒜 hℬ ⟨x, hx⟩ ↦ by
        have hx𝒜 : ∃ A ∈ 𝒜, x ∉ closure A := by
          by_contra! hall; exact h𝒜 ⟨x, mem_iInter₂.mpr hall⟩
        have hxℬ : ∃ B ∈ ℬ, x ∉ closure B := by
          by_contra! hall; exact hℬ ⟨x, mem_iInter₂.mpr hall⟩
        obtain ⟨A, hA, hxA⟩ := hx𝒜
        obtain ⟨B, hB, hxB⟩ := hxℬ
        have hxAB := mem_iInter₂.mp hx (A ∪ B) (union_mem_familyJoin hA hB)
        rw [closure_union] at hxAB
        exact hxAB.elim hxA hxB }

@[simp, grind =]
theorem Nearness.mem_topological_iff {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ Nearness.topological X ↔ (⋂ A ∈ 𝒜, closure A).Nonempty := Iff.rfl

/-- Preclosure operator $\overline{A}_{\mathfrak{N}} = \{x \in X \mid \{\{x\}, A\} \in
\mathfrak{N}\}$ associated with a subset-family collection $\mathfrak{N}$. -/
@[expose]
def nearnessClosure {X : Type*} (𝔑 : Set (Set (Set X))) (A : Set X) : Set X :=
  {x : X | {{x}, A} ∈ 𝔑}

theorem nearnessClosure_def {X : Type*} (𝔑 : Set (Set (Set X))) (A : Set X) :
    nearnessClosure 𝔑 A = {x : X | {{x}, A} ∈ 𝔑} := rfl

@[simp, grind =]
theorem mem_nearnessClosure_iff {X : Type*} {𝔑 : Set (Set (Set X))} {A : Set X} {x : X} :
    x ∈ nearnessClosure 𝔑 A ↔ {{x}, A} ∈ 𝔑 := Iff.rfl

/-- For every nearness $\mathfrak{N}$ on $X$, `nearnessClosure 𝔑` is a Čech closure operator. -/
theorem isCechClosureOp_nearnessClosure {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) : IsCechClosureOp (nearnessClosure 𝔑) := by
  rw [isCechClosureOp_iff]
  refine ⟨?_, fun A x hx ↦ ?_, fun A B ↦ ?_⟩
  · ext x
    simp only [mem_nearnessClosure_iff, mem_empty_iff_false, iff_false]
    exact fun h ↦ h𝔑.empty_notMem h (Or.inr rfl)
  · refine h𝔑.mem_of_sInter_nonempty ⟨x, fun S hS ↦ ?_⟩
    exact (mem_insert_iff.mp hS).elim (fun h ↦ h ▸ mem_singleton x)
      (fun hSA ↦ mem_singleton_iff.mp hSA ▸ hx)
  · ext x
    simp only [mem_nearnessClosure_iff, mem_union]
    constructor
    · intro h
      have hcoref : Corefines {{x}, A ∪ B} (familyJoin {{x}, A} {{x}, B}) := by
        rintro _ ⟨S, hS, T, hT, rfl⟩
        rcases mem_insert_iff.mp hS with rfl | hSA
        · exact ⟨{x}, Or.inl rfl, subset_union_left⟩
        · rcases mem_insert_iff.mp hT with rfl | hTB
          · exact ⟨{x}, Or.inl rfl, subset_union_right⟩
          · rw [mem_singleton_iff.mp hSA, mem_singleton_iff.mp hTB]
            exact ⟨A ∪ B, Or.inr rfl, Subset.rfl⟩
      exact h𝔑.mem_or_mem_of_familyJoin (h𝔑.mem_of_corefines h hcoref)
    · rintro (hA | hB)
      · refine h𝔑.mem_of_corefines hA fun S hS ↦ ?_
        rcases mem_insert_iff.mp hS with rfl | hSAB
        · exact ⟨{x}, Or.inl rfl, Subset.rfl⟩
        · rw [mem_singleton_iff.mp hSAB]; exact ⟨A, Or.inr rfl, subset_union_left⟩
      · refine h𝔑.mem_of_corefines hB fun S hS ↦ ?_
        rcases mem_insert_iff.mp hS with rfl | hSAB
        · exact ⟨{x}, Or.inl rfl, Subset.rfl⟩
        · rw [mem_singleton_iff.mp hSAB]; exact ⟨B, Or.inr rfl, subset_union_right⟩

/-- Topology on $X$ induced by a nearness $\mathfrak{N}$, whose closed sets are the fixed points
$\{A \subseteq X \mid \mathrm{nearnessClosure}(\mathfrak{N}, A) = A\}$. -/
@[expose, instance_reducible]
def nearnessTopology {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑) :
    TopologicalSpace X :=
  cechClosureTopology (nearnessClosure 𝔑) (isCechClosureOp_nearnessClosure h𝔑)

theorem nearnessTopology_def {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑) :
    nearnessTopology h𝔑 =
      cechClosureTopology (nearnessClosure 𝔑) (isCechClosureOp_nearnessClosure h𝔑) := rfl

theorem isClosed_nearnessTopology_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {A : Set X} :
    @IsClosed X (nearnessTopology h𝔑) A ↔ nearnessClosure 𝔑 A = A :=
  isClosed_cechClosureTopology_iff (isCechClosureOp_nearnessClosure h𝔑) A

theorem isOpen_nearnessTopology_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {U : Set X} :
    @IsOpen X (nearnessTopology h𝔑) U ↔ nearnessClosure 𝔑 Uᶜ = Uᶜ :=
  isOpen_cechClosureTopology_iff (isCechClosureOp_nearnessClosure h𝔑) U

/-- Predicate asserting that $\mathfrak{N}$ is a **Herrlich nearness** (*H-nearness*) on a
topological space $X$: $\mathfrak{N}$ is a nearness and $\overline{\mathcal{A}} \in \mathfrak{N}$
implies $\mathcal{A} \in \mathfrak{N}$. -/
@[expose]
def IsHerrlichNearness {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X))) : Prop :=
  IsNearness 𝔑 ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (closure '' 𝒜) ∈ 𝔑 → 𝒜 ∈ 𝔑

theorem isHerrlichNearness_def {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X))) :
    IsHerrlichNearness 𝔑 = (IsNearness 𝔑 ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (closure '' 𝒜) ∈ 𝔑 → 𝒜 ∈ 𝔑) := rfl

@[simp, grind =]
theorem isHerrlichNearness_iff {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))} :
    IsHerrlichNearness 𝔑 ↔ IsNearness 𝔑 ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (closure '' 𝒜) ∈ 𝔑 → 𝒜 ∈ 𝔑 :=
  Iff.rfl

/-- If $\mathfrak{N}$ satisfies `IsHerrlichNearness` with respect to `nearnessTopology h𝔑`, then
topological closure in `nearnessTopology h𝔑` coincides with `nearnessClosure 𝔑`. -/
theorem closure_nearnessTopology_eq_of_isHerrlichNearness {X : Type*}
    {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    (hH : @IsHerrlichNearness X (nearnessTopology h𝔑) 𝔑) (A : Set X) :
    @closure X (nearnessTopology h𝔑) A = nearnessClosure 𝔑 A := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_closure_cechClosureTopology (isCechClosureOp_nearnessClosure h𝔑) A)
  let _ : TopologicalSpace X := nearnessTopology h𝔑
  refine hH.2 (h𝔑.mem_of_sInter_nonempty ⟨x, ?_⟩)
  rintro _ ⟨S, hS, rfl⟩
  exact (mem_insert_iff.mp hS).elim (fun h ↦ h ▸ subset_closure (mem_singleton x))
    (fun hSA ↦ mem_singleton_iff.mp hSA ▸ hx)

/-- If $\mathfrak{N}$ satisfies `IsHerrlichNearness` with respect to `nearnessTopology h𝔑`, then
`nearnessTopology h𝔑` is an $R_0$ topological space. -/
theorem r0Space_nearnessTopology_of_isHerrlichNearness {X : Type*}
    {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    (hH : @IsHerrlichNearness X (nearnessTopology h𝔑) 𝔑) :
    @R0Space X (nearnessTopology h𝔑) := by
  have hcl := closure_nearnessTopology_eq_of_isHerrlichNearness h𝔑 hH
  let _ : TopologicalSpace X := nearnessTopology h𝔑
  refine ⟨⟨fun x y hxy ↦ ?_⟩⟩
  rw [specializes_iff_mem_closure, hcl, mem_nearnessClosure_iff] at hxy ⊢
  rwa [pair_comm]

private def biUltrafilterFam {α : Type*} (ℱ 𝒢 : Ultrafilter α) : Set (Set (Set α)) :=
  {𝒜 : Set (Set α) | ∀ A ∈ 𝒜, A ∈ ℱ ∨ A ∈ 𝒢}

private lemma biUltrafilterFam_corefines {α : Type*} {ℱ 𝒢 : Ultrafilter α}
    {𝒜 ℬ : Set (Set α)} (h𝒜 : 𝒜 ∈ biUltrafilterFam ℱ 𝒢) (hcoref : Corefines 𝒜 ℬ) :
    ℬ ∈ biUltrafilterFam ℱ 𝒢 := fun B hB ↦
  let ⟨A, hA, hAB⟩ := hcoref B hB
  (h𝒜 A hA).elim (fun hF ↦ Or.inl (Filter.mem_of_superset hF hAB))
    (fun hG ↦ Or.inr (Filter.mem_of_superset hG hAB))

private lemma biUltrafilterFam_empty_notMem {α : Type*} {ℱ 𝒢 : Ultrafilter α}
    {𝒜 : Set (Set α)} (h𝒜 : 𝒜 ∈ biUltrafilterFam ℱ 𝒢) : (∅ : Set α) ∉ 𝒜 :=
  fun hempty ↦ (h𝒜 ∅ hempty).elim ℱ.empty_notMem 𝒢.empty_notMem

private lemma biUltrafilterFam_not_mem_familyJoin {α : Type*} {ℱ 𝒢 : Ultrafilter α}
    {𝒜 ℬ : Set (Set α)} (h𝒜 : 𝒜 ∉ biUltrafilterFam ℱ 𝒢) (hℬ : ℬ ∉ biUltrafilterFam ℱ 𝒢) :
    familyJoin 𝒜 ℬ ∉ biUltrafilterFam ℱ 𝒢 := by
  intro hjoin
  have hA : ∃ A ∈ 𝒜, A ∉ ℱ ∧ A ∉ 𝒢 := by
    by_contra! hall
    exact h𝒜 fun A hA ↦ by_cases Or.inl fun hAF ↦ Or.inr (hall A hA hAF)
  have hB : ∃ B ∈ ℬ, B ∉ ℱ ∧ B ∉ 𝒢 := by
    by_contra! hall
    exact hℬ fun B hB ↦ by_cases Or.inl fun hBF ↦ Or.inr (hall B hB hBF)
  obtain ⟨A, hA𝒜, hAF, hAG⟩ := hA
  obtain ⟨B, hBℬ, hBF, hBG⟩ := hB
  exact (hjoin (A ∪ B) (union_mem_familyJoin hA𝒜 hBℬ)).elim
    (fun hF ↦ (ℱ.union_mem_iff.mp hF).elim hAF hBF)
    (fun hG ↦ (𝒢.union_mem_iff.mp hG).elim hAG hBG)

/-- **Counterexample to $R_0$ separation without Herrlich's axiom**: there exists a nearness
$\mathfrak{N}$ on $\mathbb{N} \oplus \mathrm{Bool}$ whose induced topology `nearnessTopology h𝔑` is
not an $R_0$ space. -/
theorem exists_isNearness_not_r0Space_nearnessTopology :
    ∃ 𝔑 : Set (Set (Set (ℕ ⊕ Bool))), ∃ h𝔑 : IsNearness 𝔑,
      ¬ @R0Space (ℕ ⊕ Bool) (nearnessTopology h𝔑) := by
  let y : ℕ ⊕ Bool := .inr false
  let x : ℕ ⊕ Bool := .inr true
  let 𝒱 : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let 𝒰 : Ultrafilter (ℕ ⊕ Bool) := Ultrafilter.map Sum.inl 𝒱
  let 𝔑 : Set (Set (Set (ℕ ⊕ Bool))) :=
    {𝒜 | (⋂₀ 𝒜).Nonempty} ∪ (⋃ n : ℕ, biUltrafilterFam (pure (.inl n)) (pure y)) ∪
      biUltrafilterFam 𝒰 (pure x)
  have h𝔑 : IsNearness 𝔑 :=
    { mem_of_sInter_nonempty := fun _ h ↦ Or.inl (Or.inl h)
      mem_of_corefines := fun 𝒜 ℬ h𝒜 hcoref ↦ by
        rcases h𝒜 with (hinter | hi) | h𝒰
        · exact Or.inl (Or.inl (hinter.mono (Corefines.sInter_subset hcoref)))
        · rcases mem_iUnion.mp hi with ⟨n, hn⟩
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, biUltrafilterFam_corefines hn hcoref⟩))
        · exact Or.inr (biUltrafilterFam_corefines h𝒰 hcoref)
      empty_notMem := fun 𝒜 h𝒜 hempty ↦ by
        rcases h𝒜 with (⟨z, hz⟩ | hi) | h𝒰
        · exact hz ∅ hempty
        · rcases mem_iUnion.mp hi with ⟨n, hn⟩
          exact biUltrafilterFam_empty_notMem hn hempty
        · exact biUltrafilterFam_empty_notMem h𝒰 hempty
      not_mem_familyJoin := fun 𝒜 ℬ h𝒜 hℬ hjoin ↦ by
        rcases hjoin with (⟨z, hz⟩ | hi) | h𝒰
        · have hzA : ∃ A ∈ 𝒜, z ∉ A := by
            by_contra! hall; exact h𝒜 (Or.inl (Or.inl ⟨z, hall⟩))
          have hzB : ∃ B ∈ ℬ, z ∉ B := by
            by_contra! hall; exact hℬ (Or.inl (Or.inl ⟨z, hall⟩))
          obtain ⟨A, hA, hzA⟩ := hzA
          obtain ⟨B, hB, hzB⟩ := hzB
          exact (hz (A ∪ B) (union_mem_familyJoin hA hB)).elim hzA hzB
        · rcases mem_iUnion.mp hi with ⟨n, hn⟩
          exact biUltrafilterFam_not_mem_familyJoin
            (fun h ↦ h𝒜 (Or.inl (Or.inr (mem_iUnion.mpr ⟨n, h⟩))))
            (fun h ↦ hℬ (Or.inl (Or.inr (mem_iUnion.mpr ⟨n, h⟩)))) hn
        · exact biUltrafilterFam_not_mem_familyJoin
            (fun h ↦ h𝒜 (Or.inr h)) (fun h ↦ hℬ (Or.inr h)) h𝒰 }
  refine ⟨𝔑, h𝔑, fun hr0 ↦ ?_⟩
  have hsing_not_𝒱 : ∀ n : ℕ, ({n} : Set ℕ) ∉ 𝒱 := fun n hn ↦ by
    have hIci : Set.Ici (n + 1) ∈ (𝒱 : Filter ℕ) :=
      Ultrafilter.of_le Filter.atTop (Filter.mem_atTop (n + 1))
    have hempty : ({n} ∩ Set.Ici (n + 1) : Set ℕ) = ∅ := by
      ext k
      simp only [mem_inter_iff, mem_singleton_iff, mem_Ici, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      omega
    exact 𝒱.empty_notMem (hempty ▸ Filter.inter_mem hn hIci)
  have hx_closed : nearnessClosure 𝔑 {x} = {x} := by
    refine Subset.antisymm (fun z hz ↦ ?_) ((isCechClosureOp_nearnessClosure h𝔑).subset {x})
    rcases mem_nearnessClosure_iff.mp hz with (⟨w, hw⟩ | hi) | h𝒰
    · exact mem_singleton_iff.mpr ((hw {z} (Or.inl rfl)).symm.trans (hw {x} (Or.inr rfl)))
    · rcases mem_iUnion.mp hi with ⟨_, hn⟩
      rcases hn {x} (Or.inr rfl) with hnx | hyx
      · simp [x] at hnx
      · simp [x, y] at hyx
    · rcases h𝒰 {z} (Or.inl rfl) with hz𝒰 | hzx
      · cases z with
        | inl n =>
          have hpre : Sum.inl ⁻¹' ({Sum.inl n} : Set (ℕ ⊕ Bool)) = {n} := by ext; simp
          exact False.elim (hsing_not_𝒱 n (hpre ▸ Ultrafilter.mem_map.mp hz𝒰))
        | inr b =>
          have hpre : Sum.inl ⁻¹' ({Sum.inr b} : Set (ℕ ⊕ Bool)) = (∅ : Set ℕ) := by ext; simp
          exact False.elim (𝒱.empty_notMem (hpre ▸ Ultrafilter.mem_map.mp hz𝒰))
      · exact mem_singleton_iff.mpr (mem_singleton_iff.mp (Ultrafilter.mem_pure.mp hzx)).symm
  let _ : TopologicalSpace (ℕ ⊕ Bool) := nearnessTopology h𝔑
  have hcl_x : closure ({x} : Set (ℕ ⊕ Bool)) = {x} :=
    ((isClosed_nearnessTopology_iff h𝔑).mpr hx_closed).closure_eq
  let F : Set (ℕ ⊕ Bool) := closure {y}
  have hF_closed : nearnessClosure 𝔑 F = F :=
    (isClosed_nearnessTopology_iff h𝔑).mp isClosed_closure
  have hyF : y ∈ F := subset_closure (mem_singleton y)
  have hinl_F : ∀ n : ℕ, Sum.inl n ∈ F := fun n ↦ by
    rw [← hF_closed, mem_nearnessClosure_iff]
    refine Or.inl (Or.inr (mem_iUnion.mpr ⟨n, fun A hA ↦ ?_⟩))
    exact (mem_insert_iff.mp hA).elim (fun h ↦ Or.inl (h ▸ mem_singleton _))
      (fun hAF ↦ Or.inr (mem_singleton_iff.mp hAF ▸ hyF))
  have hF_𝒰 : F ∈ 𝒰 := Ultrafilter.mem_map.mpr (Filter.univ_mem' hinl_F)
  have hxF : x ∈ F := by
    rw [← hF_closed, mem_nearnessClosure_iff]
    refine Or.inr fun A hA ↦ ?_
    exact (mem_insert_iff.mp hA).elim (fun h ↦ Or.inr (h ▸ mem_singleton x))
      (fun hAF ↦ Or.inl (mem_singleton_iff.mp hAF ▸ hF_𝒰))
  have hspec_xy : x ⤳ y :=
    @Specializes.symm (ℕ ⊕ Bool) _ hr0 y x (specializes_iff_mem_closure.mpr hxF)
  have hyx : y ∈ ({x} : Set (ℕ ⊕ Bool)) := by
    rw [← hcl_x]
    exact specializes_iff_mem_closure.mp hspec_xy
  simp [x, y] at hyx

end NearnessStructures

end TopologicalSpace

/-! ### 2. Proximity clusters and separated proximities -/

namespace EfremovicProximity

open Set Filter Function

section ProximityClusters

variable {X : Type*}

/-- Predicate asserting that $\mathcal{C} \subseteq \mathcal{P}(X)$ is a **cluster** in an
Efremovič proximity space $(X, \delta)$: any two members of $\mathcal{C}$ are proximal, membership
in $\mathcal{C}$ distributes over binary unions, and any subset proximal to all members of
$\mathcal{C}$ belongs to $\mathcal{C}$. -/
@[expose]
def IsProximityCluster (δ : EfremovicProximity X) (𝒞 : Set (Set X)) : Prop :=
  (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, δ.Rel A B) ∧
    (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
    (∀ A : Set X, (∀ B ∈ 𝒞, δ.Rel A B) → A ∈ 𝒞)

theorem isProximityCluster_def (δ : EfremovicProximity X) (𝒞 : Set (Set X)) :
    IsProximityCluster δ 𝒞 =
      ((∀ A ∈ 𝒞, ∀ B ∈ 𝒞, δ.Rel A B) ∧
        (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        (∀ A : Set X, (∀ B ∈ 𝒞, δ.Rel A B) → A ∈ 𝒞)) := rfl

@[grind =]
theorem isProximityCluster_iff {δ : EfremovicProximity X} {𝒞 : Set (Set X)} :
    IsProximityCluster δ 𝒞 ↔
      (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, δ.Rel A B) ∧
        (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        (∀ A : Set X, (∀ B ∈ 𝒞, δ.Rel A B) → A ∈ 𝒞) := Iff.rfl

/-- Any two members of a proximity cluster are proximal. -/
theorem IsProximityCluster.rel {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A B : Set X} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) : δ.Rel A B :=
  h𝒞.1 A hA B hB

/-- Binary union distributivity for membership in a proximity cluster. -/
theorem IsProximityCluster.union_iff {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) (A B : Set X) : A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞 :=
  h𝒞.2.1 A B

/-- Maximality clause of a proximity cluster: if $A \delta B$ for all $B \in \mathcal{C}$, then
$A \in \mathcal{C}$. -/
theorem IsProximityCluster.mem_of_forall_rel {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A : Set X} (h : ∀ B ∈ 𝒞, δ.Rel A B) : A ∈ 𝒞 :=
  h𝒞.2.2 A h

/-- The empty subset never belongs to a proximity cluster. -/
theorem IsProximityCluster.empty_notMem {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) : (∅ : Set X) ∉ 𝒞 :=
  fun hempty ↦ δ.empty_left (h𝒞.rel hempty hempty)

/-- The whole carrier `Set.univ` belongs to every proximity cluster. -/
theorem IsProximityCluster.univ_mem {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) : Set.univ ∈ 𝒞 := by
  refine h𝒞.mem_of_forall_rel fun B hB ↦ ?_
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp fun hBe ↦ h𝒞.empty_notMem (hBe ▸ hB)
  exact δ.rel_of_inter_nonempty ⟨x, mem_univ x, hx⟩

/-- Proximity clusters are upward closed under subset inclusion. -/
theorem IsProximityCluster.mono {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A B : Set X} (hA : A ∈ 𝒞) (hAB : A ⊆ B) : B ∈ 𝒞 := by
  rw [← union_eq_self_of_subset_left hAB, h𝒞.union_iff]
  exact Or.inl hA

/-- Proximity clusters are pairwise incomparable under inclusion:
$\mathcal{C}_1 \subseteq \mathcal{C}_2$ implies $\mathcal{C}_1 = \mathcal{C}_2$. -/
theorem IsProximityCluster.eq_of_subset {δ : EfremovicProximity X} {𝒞₁ 𝒞₂ : Set (Set X)}
    (h𝒞₁ : IsProximityCluster δ 𝒞₁) (h𝒞₂ : IsProximityCluster δ 𝒞₂) (hsub : 𝒞₁ ⊆ 𝒞₂) :
    𝒞₁ = 𝒞₂ :=
  Subset.antisymm hsub fun _ hA ↦ h𝒞₁.mem_of_forall_rel fun _ hB ↦ h𝒞₂.rel hA (hsub hB)

/-- An Efremovič proximity $\delta$ is **separated** if $\{x\} \delta \{y\}$ implies $x = y$ for all
$x, y \in X$. -/
@[expose]
def IsSeparatedProximity (δ : EfremovicProximity X) : Prop :=
  ∀ ⦃x y : X⦄, δ.Rel {x} {y} → x = y

theorem isSeparatedProximity_def (δ : EfremovicProximity X) :
    IsSeparatedProximity δ = (∀ ⦃x y : X⦄, δ.Rel {x} {y} → x = y) := rfl

@[simp, grind =]
theorem isSeparatedProximity_iff {δ : EfremovicProximity X} :
    IsSeparatedProximity δ ↔ ∀ ⦃x y : X⦄, δ.Rel {x} {y} → x = y := Iff.rfl

/-- The **point cluster** $\sigma_x = \{A \subseteq X \mid \{x\} \delta A\}$ at $x \in X$ in an
Efremovič proximity space $(X, \delta)$. -/
@[expose]
def pointCluster (δ : EfremovicProximity X) (x : X) : Set (Set X) :=
  {A : Set X | δ.Rel {x} A}

theorem pointCluster_def (δ : EfremovicProximity X) (x : X) :
    pointCluster δ x = {A : Set X | δ.Rel {x} A} := rfl

@[simp, grind =]
theorem mem_pointCluster_iff {δ : EfremovicProximity X} {x : X} {A : Set X} :
    A ∈ pointCluster δ x ↔ δ.Rel {x} A := Iff.rfl

/-- Every `pointCluster δ x` is a proximity cluster in $(X, \delta)$. -/
theorem isProximityCluster_pointCluster (δ : EfremovicProximity X) (x : X) :
    IsProximityCluster δ (pointCluster δ x) :=
  ⟨fun _ hA _ hB ↦ δ.rel_of_rel_singleton_of_singleton_rel (δ.symm hA) hB, fun _ _ ↦ δ.union_iff,
    fun _ hA ↦ δ.symm (hA {x} (δ.rel_of_inter_nonempty ⟨x, mem_singleton x, mem_singleton x⟩))⟩

/-- The **ultrafilter proximity cluster** $\{A \subseteq X \mid \forall B \in \mathcal{U},\,
A \delta B\}$ generated by an ultrafilter $\mathcal{U}$ on $X$. -/
@[expose]
def ultrafilterProximityCluster (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) : Set (Set X) :=
  {A : Set X | ∀ B ∈ 𝒰, δ.Rel A B}

theorem ultrafilterProximityCluster_def (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) :
    ultrafilterProximityCluster δ 𝒰 = {A : Set X | ∀ B ∈ 𝒰, δ.Rel A B} := rfl

@[simp, grind =]
theorem mem_ultrafilterProximityCluster_iff {δ : EfremovicProximity X} {𝒰 : Ultrafilter X}
    {A : Set X} : A ∈ ultrafilterProximityCluster δ 𝒰 ↔ ∀ B ∈ 𝒰, δ.Rel A B := Iff.rfl

/-- Every member of an ultrafilter $\mathcal{U}$ belongs to `ultrafilterProximityCluster δ 𝒰`. -/
theorem subset_ultrafilterProximityCluster (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) :
    (𝒰 : Filter X).sets ⊆ ultrafilterProximityCluster δ 𝒰 :=
  fun _ hA _ hB ↦ δ.rel_of_inter_nonempty (Filter.nonempty_of_mem (Filter.inter_mem hA hB))

/-- For every Efremovič proximity $\delta$ and ultrafilter $\mathcal{U}$ on $X$,
`ultrafilterProximityCluster δ 𝒰` is a proximity cluster. -/
theorem isProximityCluster_ultrafilterProximityCluster (δ : EfremovicProximity X)
    (𝒰 : Ultrafilter X) : IsProximityCluster δ (ultrafilterProximityCluster δ 𝒰) := by
  refine ⟨fun A₁ hA₁ A₂ hA₂ ↦ ?_, fun A₁ A₂ ↦ ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩,
    fun A hA B hB ↦ hA B (subset_ultrafilterProximityCluster δ 𝒰 hB)⟩
  · by_contra hnot
    obtain ⟨E, hA₁E, hEA₂⟩ := δ.exists_split hnot
    exact (𝒰.mem_or_compl_mem E).elim (fun hE ↦ hA₁E (hA₁ E hE))
      (fun hEc ↦ hEA₂ (δ.symm (hA₂ Eᶜ hEc)))
  · by_contra! hnot
    obtain ⟨h₁, h₂⟩ := hnot
    rw [mem_ultrafilterProximityCluster_iff] at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨B₁, hB₁, hnot₁⟩ := h₁
    obtain ⟨B₂, hB₂, hnot₂⟩ := h₂
    rcases δ.union_left_iff.mp (h (B₁ ∩ B₂) (Filter.inter_mem hB₁ hB₂)) with hrel₁ | hrel₂
    · exact hnot₁ (Rel.mono hrel₁ Subset.rfl inter_subset_left)
    · exact hnot₂ (Rel.mono hrel₂ Subset.rfl inter_subset_right)
  · rw [δ.union_left_iff]
    exact h.elim (fun h₁ ↦ Or.inl (h₁ B hB)) (fun h₂ ↦ Or.inr (h₂ B hB))

end ProximityClusters

end EfremovicProximity

/-! ### 3. Compatible/proper coarse structures, topological coarse structure, and Higson lift -/

namespace CoarseSpace

open Set Filter Function Topology BoundedContinuousFunction
open scoped SetRel Topology BoundedContinuousFunction

section TopologicalCoarse

/-- A coarse structure on a topological space $X$ is **compatible** with the topology if there
exists an open controlled entourage $U_0 \subseteq X \times X$ containing `SetRel.id`. -/
@[expose]
def IsCompatibleCoarse (X : Type*) [TopologicalSpace X] [CoarseSpace X] : Prop :=
  ∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ IsControlled U₀

theorem isCompatibleCoarse_def (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    IsCompatibleCoarse X =
      (∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ IsControlled U₀) := rfl

@[simp, grind =]
theorem isCompatibleCoarse_iff {X : Type*} [TopologicalSpace X] [CoarseSpace X] :
    IsCompatibleCoarse X ↔
      ∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ IsControlled U₀ := Iff.rfl

/-- Every proper topological coarse space is topologically compatible. -/
theorem IsCompatibleCoarse.of_isProperCoarseSpace (X : Type*) [TopologicalSpace X] [CoarseSpace X]
    [IsProperCoarseSpace X] : IsCompatibleCoarse X :=
  IsProperCoarseSpace.exists_isOpen_id_subset

/-- Every Hausdorff topological space equipped with a proper coarse structure is locally
compact. -/
theorem locallyCompactSpace_of_isProperCoarseSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [CoarseSpace X] [IsProperCoarseSpace X] : LocallyCompactSpace X := by
  obtain ⟨U₀, hU₀_open, hU₀_id, hU₀_ctrl⟩ :=
    IsProperCoarseSpace.exists_isOpen_id_subset (X := X)
  have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ by
    let V : Set X := Prod.mk x ⁻¹' U₀
    have hV_open : IsOpen V := hU₀_open.preimage (continuous_const.prodMk continuous_id)
    have hV_bdd : IsBounded V :=
      ((isBounded_singleton x).image_isControlled hU₀_ctrl).mono
        fun y hy ↦ ⟨x, mem_singleton x, hy⟩
    obtain ⟨K, hK_compact, hVK⟩ :=
      IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hV_bdd
    exact ⟨K, hK_compact, Filter.mem_of_superset (hV_open.mem_nhds (hU₀_id rfl)) hVK⟩⟩
  infer_instance

/-- On a Hausdorff topological coarse space $X$, `CoarseSpace.IsProperCoarseSpace X` holds iff the
coarse structure is compatible with the topology and every coarsely bounded subset has compact
closure. -/
theorem isProperCoarseSpace_iff_compatible_and_relCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [CoarseSpace X] :
    IsProperCoarseSpace X ↔
      IsCompatibleCoarse X ∧ ∀ B : Set X, IsBounded B → IsCompact (closure B) := by
  refine ⟨fun _ ↦ ⟨IsCompatibleCoarse.of_isProperCoarseSpace X, fun B hB ↦ ?_⟩, ?_⟩
  · obtain ⟨K, hK, hBK⟩ := IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hB
    exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hBK)
  · rintro ⟨⟨U₀, hU₀_open, hU₀_id, hU₀_ctrl⟩, hrel⟩
    refine ⟨⟨U₀, hU₀_open, hU₀_id, hU₀_ctrl⟩, Bornology.ext_iff.mpr ?_⟩
    ext s
    change @Bornology.IsCobounded X (toBornology X) s ↔
      @Bornology.IsCobounded X (Bornology.inCompact X) s
    rw [← @Bornology.isBounded_compl_iff X (toBornology X),
      ← @Bornology.isBounded_compl_iff X (Bornology.inCompact X),
      isBounded_toBornology_iff, Bornology.inCompact.isBounded_iff]
    refine ⟨fun hs ↦ ⟨closure sᶜ, hrel sᶜ hs, subset_closure⟩, fun ⟨K, hK, hsK⟩ ↦ ?_⟩
    let V : X → Set X := fun x ↦ Prod.mk x ⁻¹' U₀
    obtain ⟨t, hKt⟩ := hK.elim_finite_subcover V
      (fun x ↦ hU₀_open.preimage (continuous_const.prodMk continuous_id))
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hU₀_id rfl⟩)
    have hV_bdd : ∀ x : X, IsBounded (V x) := fun x ↦
      ((isBounded_singleton x).image_isControlled hU₀_ctrl).mono
        fun y hy ↦ ⟨x, mem_singleton x, hy⟩
    have ht_bdd : IsBounded (⋃ x ∈ t, V x) := by
      classical
      refine Finset.induction_on t (by simp) fun a _ _ ih ↦ ?_
      rw [Finset.set_biUnion_insert, isBounded_union]
      exact ⟨hV_bdd a, ih⟩
    exact (ht_bdd.mono hKt).mono hsK

/-- Predicate asserting that an entourage $E \subseteq X \times X$ belongs to the **topological
coarse structure** associated with $\iota : X \to Y$: $E$ preserves relative compactness in $X$,
and whenever a proper filter on $E$ has first projection converging to a corona point
$w \in Y \setminus \iota(X)$, its second projection also converges to $w$. -/
@[expose]
def IsTopologicallyControlled {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (E : SetRel X X) : Prop :=
  (∀ K : Set X, IsCompact (closure K) → IsCompact (closure (E.image K))) ∧
    ∀ ⦃ℱ : Filter (X × X)⦄ [ℱ.NeBot], E ∈ ℱ.sets →
      ∀ ⦃w : Y⦄, w ∈ TopologicalSpace.compactificationRemainder ι →
        Filter.Tendsto (ι ∘ Prod.fst) ℱ (𝓝 w) → Filter.Tendsto (ι ∘ Prod.snd) ℱ (𝓝 w)

theorem isTopologicallyControlled_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (E : SetRel X X) :
    IsTopologicallyControlled ι E =
      ((∀ K : Set X, IsCompact (closure K) → IsCompact (closure (E.image K))) ∧
        ∀ ⦃ℱ : Filter (X × X)⦄ [ℱ.NeBot], E ∈ ℱ.sets →
          ∀ ⦃w : Y⦄, w ∈ TopologicalSpace.compactificationRemainder ι →
            Filter.Tendsto (ι ∘ Prod.fst) ℱ (𝓝 w) → Filter.Tendsto (ι ∘ Prod.snd) ℱ (𝓝 w)) := rfl

/-- **Boundary closure characterization of `IsTopologicallyControlled`**: for a Hausdorff
compactification $\iota : X \to Y$ of a locally compact space $X$, an entourage $E \subseteq
X \times X$ satisfies `IsTopologicallyControlled ι E` iff every point of
$\overline{(\iota \times \iota)(E)} \setminus (\iota(X) \times \iota(X))$ lies in `SetRel.id`. -/
theorem isTopologicallyControlled_iff_closure_subset {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) {E : SetRel X X} :
    IsTopologicallyControlled ι E ↔
      closure (Prod.map ι ι '' E) \ (Set.range ι ×ˢ Set.range ι) ⊆ SetRel.id := by
  have := hι.compactSpace
  have := hι.t2Space
  have : T2Space X := hι.isEmbedding.t2Space
  constructor
  · rintro ⟨hrel, hlim⟩ ⟨w₁, w₂⟩ ⟨hcl, hnotprod⟩
    by_cases hw₁ : w₁ ∈ TopologicalSpace.compactificationRemainder ι
    · let ℱ : Filter (X × X) := Filter.comap (Prod.map ι ι) (𝓝 (w₁, w₂)) ⊓ 𝓟 E
      have hℱ : ℱ.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
        rcases Filter.mem_inf_iff.mp (Filter.empty_mem_iff_bot.mpr hbot) with
          ⟨S₁, hS₁, S₂, hS₂, hdisj⟩
        rcases Filter.mem_comap.mp hS₁ with ⟨W, hW, hWS₁⟩
        rcases mem_closure_iff_nhds.mp hcl W hW with ⟨_, ⟨hxW, p, hpE, rfl⟩⟩
        have hp : p ∈ S₁ ∩ S₂ := ⟨hWS₁ hxW, mem_principal.mp hS₂ hpE⟩
        rw [← hdisj] at hp
        exact hp
      have hfst_snd : Filter.Tendsto (Prod.map ι ι) ℱ (𝓝 (w₁, w₂)) :=
        Filter.tendsto_comap.mono_left inf_le_left
      exact SetRel.mem_id.mpr (tendsto_nhds_unique
        (hlim (Filter.mem_inf_of_right (mem_principal_self E)) hw₁
          (continuous_fst.tendsto _ |>.comp hfst_snd))
        (continuous_snd.tendsto _ |>.comp hfst_snd))
    · have hw₁_range : w₁ ∈ Set.range ι := by
        simpa [TopologicalSpace.mem_compactificationRemainder_iff] using hw₁
      have hw₂ : w₂ ∈ TopologicalSpace.compactificationRemainder ι :=
        TopologicalSpace.mem_compactificationRemainder_iff.mpr
          fun hw₂_range ↦ hnotprod ⟨hw₁_range, hw₂_range⟩
      rcases hw₁_range with ⟨x₀, rfl⟩
      obtain ⟨K, hK_compact, hK_nhds⟩ := exists_compact_mem_nhds x₀
      have hrange_open : IsOpen (Set.range ι) :=
        hι.isOpen_range_iff_locallyCompactSpace.mpr inferInstance
      rw [hι.isEmbedding.isInducing.nhds_eq_comap] at hK_nhds
      rcases Filter.mem_comap.mp hK_nhds with ⟨U, hU_nhds, hUK⟩
      have hU'_nhds : U ∩ Set.range ι ∈ 𝓝 (ι x₀) :=
        Filter.inter_mem hU_nhds (hrange_open.mem_nhds (mem_range_self x₀))
      have hιL_closed : IsClosed (ι '' closure (E.image K)) :=
        ((hrel K (by rwa [hK_compact.isClosed.closure_eq])).image hι.continuous).isClosed
      have hw₂_not : w₂ ∉ ι '' closure (E.image K) := fun hmem ↦
        (TopologicalSpace.mem_compactificationRemainder_iff.mp hw₂) (image_subset_range _ _ hmem)
      have hprod_nhds : (U ∩ Set.range ι) ×ˢ (ι '' closure (E.image K))ᶜ ∈ 𝓝 (ι x₀, w₂) :=
        prod_mem_nhds hU'_nhds (hιL_closed.isOpen_compl.mem_nhds hw₂_not)
      rcases mem_closure_iff_nhds.mp hcl _ hprod_nhds with ⟨_, ⟨⟨hxU', hyL⟩, ⟨x, y⟩, hxyE, rfl⟩⟩
      exact False.elim (hyL ⟨y, subset_closure ⟨x, hUK hxU'.1, hxyE⟩, rfl⟩)
  · intro hsub
    refine ⟨fun K hK ↦ ?_, fun ℱ _ hE w hw hfst ↦ ?_⟩
    · let S : Set (Y × Y) := closure (Prod.map ι ι '' E) ∩ ((ι '' closure K) ×ˢ Set.univ)
      have hS_compact : IsCompact S :=
        (isClosed_closure.inter ((hK.image hι.continuous).isClosed.prod isClosed_univ)).isCompact
      have hπS_sub : Prod.snd '' S ⊆ Set.range ι := by
        rintro _ ⟨⟨_, w₂⟩, ⟨hcl, ⟨x, _, rfl⟩, -⟩, rfl⟩
        by_contra hw₂_not
        exact hw₂_not
          (SetRel.mem_id.mp (hsub ⟨hcl, fun hprod ↦ hw₂_not hprod.2⟩) ▸ mem_range_self x)
      let M : Set X := ι ⁻¹' (Prod.snd '' S)
      have hM_compact : IsCompact M := by
        rw [hι.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset hπS_sub]
        exact hS_compact.image continuous_snd
      have hEK_sub : E.image K ⊆ M := fun y ⟨x, hxK, hxyE⟩ ↦
        ⟨(ι x, ι y),
          ⟨subset_closure ⟨(x, y), hxyE, rfl⟩, ⟨⟨x, subset_closure hxK, rfl⟩, mem_univ _⟩⟩, rfl⟩
      exact hM_compact.of_isClosed_subset isClosed_closure
        (hM_compact.isClosed.closure_subset_iff.mpr hEK_sub)
    · by_contra hnot_tendsto
      have hex_open : ∃ U : Set Y, IsOpen U ∧ w ∈ U ∧ (ι ∘ Prod.snd) ⁻¹' U ∉ ℱ := by
        by_contra! hall
        refine hnot_tendsto fun V hV ↦ ?_
        rcases mem_nhds_iff.mp hV with ⟨U, hUV, hU_open, hwU⟩
        exact Filter.mem_of_superset (hall U hU_open hwU) (preimage_mono hUV)
      obtain ⟨U, hU_open, hwU, hU_not⟩ := hex_open
      let S₀ : Set (X × X) := (ι ∘ Prod.snd) ⁻¹' Uᶜ
      have hne : (ℱ ⊓ 𝓟 S₀).NeBot := Filter.inf_principal_neBot_iff.mpr fun T hT ↦ by
        by_contra hTS₀
        exact hU_not (Filter.mem_of_superset hT fun p hpT ↦ by_contra fun hpU ↦ hTS₀ ⟨p, hpT, hpU⟩)
      let 𝒰 : Ultrafilter (X × X) := Ultrafilter.of (ℱ ⊓ 𝓟 S₀)
      have h𝒰_le_ℱ : (𝒰 : Filter (X × X)) ≤ ℱ :=
        (Ultrafilter.of_le (ℱ ⊓ 𝓟 S₀)).trans inf_le_left
      have hS₀_𝒰 : S₀ ∈ (𝒰 : Filter (X × X)) :=
        Ultrafilter.of_le (ℱ ⊓ 𝓟 S₀) (Filter.mem_inf_of_right (mem_principal_self S₀))
      obtain ⟨w₂, _, hw₂_lim⟩ :=
        isCompact_univ.ultrafilter_le_nhds' (Ultrafilter.map (ι ∘ Prod.snd) 𝒰) Filter.univ_mem
      have hsnd_w₂ : Filter.Tendsto (ι ∘ Prod.snd) (𝒰 : Filter (X × X)) (𝓝 w₂) := hw₂_lim
      have hprod_lim : Filter.Tendsto (Prod.map ι ι) (𝒰 : Filter (X × X)) (𝓝 (w, w₂)) :=
        (hfst.mono_left h𝒰_le_ℱ).prodMk_nhds hsnd_w₂
      have hcl : (w, w₂) ∈ closure (Prod.map ι ι '' E) := mem_closure_iff_nhds.mpr fun W hW ↦ by
        have hWE : Prod.map ι ι ⁻¹' W ∩ E ∈ (𝒰 : Filter (X × X)) :=
          Filter.inter_mem (hprod_lim hW) (h𝒰_le_ℱ hE)
        obtain ⟨p, hpW, hpE⟩ := Filter.nonempty_of_mem hWE
        exact ⟨Prod.map ι ι p, hpW, p, hpE, rfl⟩
      have hww₂ : w = w₂ := SetRel.mem_id.mp (hsub ⟨hcl, fun hprod ↦
        (TopologicalSpace.mem_compactificationRemainder_iff.mp hw) hprod.1⟩)
      have hU_𝒰 : (ι ∘ Prod.snd) ⁻¹' U ∈ (𝒰 : Filter (X × X)) :=
        (hww₂ ▸ hsnd_w₂) (hU_open.mem_nhds hwU)
      have hempty : ((ι ∘ Prod.snd) ⁻¹' U) ∩ S₀ = ∅ := by ext; simp [S₀]
      exact 𝒰.empty_notMem (hempty ▸ Filter.inter_mem hU_𝒰 hS₀_𝒰)

/-- The **topological coarse structure** on a locally compact space $X$ associated with a Hausdorff
compactification $\iota : X \to Y$. -/
@[instance_reducible]
def topologicalCoarseSpace {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : TopologicalSpace.IsHausdorffCompactification ι) :
    CoarseSpace X :=
  ofIsControlled {E : SetRel X X | IsTopologicallyControlled ι E}
    (by
      have := hι.t2Space
      rw [mem_ofPred_eq, isTopologicallyControlled_iff_closure_subset hι]
      have hid_sub : Prod.map ι ι '' (SetRel.id : SetRel X X) ⊆ SetRel.id := by
        rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
        exact SetRel.mem_id.mpr (congrArg ι (SetRel.mem_id.mp hxy))
      exact sdiff_subset.trans (isClosed_diagonal.closure_subset_iff.mpr hid_sub))
    (fun E F hE hFE ↦ by
      rw [mem_ofPred_eq, isTopologicallyControlled_iff_closure_subset hι] at hE ⊢
      exact (sdiff_subset_sdiff_left (closure_mono (image_mono hFE))).trans hE)
    (fun E F hE hF ↦ by
      rw [mem_ofPred_eq, isTopologicallyControlled_iff_closure_subset hι] at hE hF ⊢
      rw [image_union, closure_union, union_sdiff_distrib]
      exact union_subset hE hF)
    (fun E hE ↦ by
      rw [mem_ofPred_eq, isTopologicallyControlled_iff_closure_subset hι] at hE ⊢
      rintro ⟨w₁, w₂⟩ ⟨hcl, hnot⟩
      have hswap_eq : Prod.map ι ι '' E.inv = (Homeomorph.prodComm Y Y) '' (Prod.map ι ι '' E) := by
        ext p
        exact ⟨fun ⟨⟨x, y⟩, hxy, heq⟩ ↦ heq ▸ ⟨(ι y, ι x), ⟨(y, x), hxy, rfl⟩, rfl⟩,
          fun ⟨_, ⟨⟨y, x⟩, hyx, rfl⟩, heq⟩ ↦ heq ▸ ⟨(x, y), hyx, rfl⟩⟩
      rw [hswap_eq, ← Homeomorph.image_closure] at hcl
      rcases hcl with ⟨⟨u₁, u₂⟩, hu_cl, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact SetRel.mem_id.mpr
        (SetRel.mem_id.mp (hE ⟨hu_cl, fun ⟨h₁, h₂⟩ ↦ hnot ⟨h₂, h₁⟩⟩)).symm)
    (fun E F hE hF ↦ by
      have := hι.compactSpace
      have := hι.t2Space
      rw [mem_ofPred_eq, isTopologicallyControlled_iff_closure_subset hι] at hE hF ⊢
      rintro ⟨w₁, w₃⟩ ⟨hcl, hnot⟩
      let T : Set (X × X × X) := {t | (t.1, t.2.1) ∈ E ∧ (t.2.1, t.2.2) ∈ F}
      let f : X × X × X → Y × Y × Y := fun t ↦ (ι t.1, ι t.2.1, ι t.2.2)
      let π₁₃ : Y × Y × Y → Y × Y := fun t ↦ (t.1, t.2.2)
      let π₁₂ : Y × Y × Y → Y × Y := fun t ↦ (t.1, t.2.1)
      have hπ₁₃_cont : Continuous π₁₃ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hπ₁₂_cont : Continuous π₁₂ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have himg : Prod.map ι ι '' (E ○ F) = π₁₃ '' (f '' T) := by
        ext p
        constructor
        · rintro ⟨⟨x, z⟩, ⟨y, hxy, hyz⟩, rfl⟩
          exact ⟨(ι x, ι y, ι z), ⟨(x, y, z), ⟨hxy, hyz⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨x, y, z⟩, ⟨hxy, hyz⟩, rfl⟩, rfl⟩
          exact ⟨(x, z), ⟨y, hxy, hyz⟩, rfl⟩
      rw [himg, hπ₁₃_cont.isClosedMap.closure_image_eq_of_continuous hπ₁₃_cont] at hcl
      rcases hcl with ⟨⟨u₁, w₂, u₃⟩, hcl₃, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hcl₁₂ : (u₁, w₂) ∈ closure (Prod.map ι ι '' E) := by
        have hsub₁₂ : π₁₂ '' (f '' T) ⊆ Prod.map ι ι '' E := by
          rintro _ ⟨_, ⟨⟨x, y, _⟩, ⟨hxy, _⟩, rfl⟩, rfl⟩; exact ⟨(x, y), hxy, rfl⟩
        exact closure_mono hsub₁₂ (image_closure_subset_closure_image hπ₁₂_cont ⟨_, hcl₃, rfl⟩)
      have hcl₂₃ : (w₂, u₃) ∈ closure (Prod.map ι ι '' F) := by
        have hsub₂₃ : Prod.snd '' (f '' T) ⊆ Prod.map ι ι '' F := by
          rintro _ ⟨_, ⟨⟨_, y, z⟩, ⟨_, hyz⟩, rfl⟩, rfl⟩; exact ⟨(y, z), hyz, rfl⟩
        exact closure_mono hsub₂₃ (image_closure_subset_closure_image continuous_snd ⟨_, hcl₃, rfl⟩)
      by_cases hw₂ : w₂ ∈ Set.range ι
      · by_cases hu₁ : u₁ ∈ Set.range ι
        · have hu₃ : u₃ ∉ Set.range ι := fun hu₃ ↦ hnot ⟨hu₁, hu₃⟩
          exact False.elim (hu₃ (SetRel.mem_id.mp (hF ⟨hcl₂₃, fun h ↦ hu₃ h.2⟩) ▸ hw₂))
        · exact False.elim (hu₁ ((SetRel.mem_id.mp (hE ⟨hcl₁₂, fun h ↦ hu₁ h.1⟩)).symm ▸ hw₂))
      · exact SetRel.mem_id.mpr
          ((SetRel.mem_id.mp (hE ⟨hcl₁₂, fun h ↦ hw₂ h.2⟩)).trans
            (SetRel.mem_id.mp (hF ⟨hcl₂₃, fun h ↦ hw₂ h.1⟩))))

@[simp, grind =]
theorem isControlled_topologicalCoarseSpace_iff {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) {E : SetRel X X} :
    @IsControlled X (topologicalCoarseSpace hι) E ↔ IsTopologicallyControlled ι E :=
  Iff.rfl

section HigsonUniversalProperty

variable (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [CoarseSpace X]
  [IsProperCoarseSpace X]

/-- On any locally compact Hausdorff proper coarse space $X$, the ambient coarse structure is
contained in the topological coarse structure associated with the Higson compactification. -/
theorem le_topologicalCoarseSpace_higsonUnit :
    (inferInstance : CoarseSpace X) ≤
      topologicalCoarseSpace (isHausdorffCompactification_higsonUnit (X := X)) := by
  rw [le_def]
  intro E hE
  rw [isControlled_topologicalCoarseSpace_iff,
    isTopologicallyControlled_iff_closure_subset (isHausdorffCompactification_higsonUnit (X := X))]
  rintro ⟨χ₁, χ₂⟩ ⟨hcl, hnot⟩
  by_contra hne
  have hex_f : ∃ f : higsonStarSubalgebra X, χ₁ f ≠ χ₂ f := by
    by_contra! hall
    exact hne (Subtype.ext (ContinuousLinearMap.ext hall))
  obtain ⟨f, hf_ne⟩ := hex_f
  let g : C(HigsonCompactification X, ℂ) := higsonExtension f
  have hg_ne : g χ₁ ≠ g χ₂ := by simpa [g] using hf_ne
  let ε : ℝ := dist (g χ₁) (g χ₂) / 2
  have hf_var : HasVanishingVariation ((f : X →ᵇ ℂ) : X → ℂ) :=
    isHigsonFunction_iff.mp (mem_higsonStarSubalgebra_iff.mp f.property)
  obtain ⟨B, hB, hfB⟩ := (hasVanishingVariation_def _).mp hf_var hE ε
    (half_pos (dist_pos.mpr hg_ne))
  obtain ⟨K, hK, hBK⟩ := IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hB
  let ι : X → HigsonCompactification X := higsonUnit
  have hιK_closed : IsClosed ((ι '' K) ×ˢ (ι '' K)) :=
    ((hK.image continuous_higsonUnit).prod (hK.image continuous_higsonUnit)).isClosed
  have hF_closed : IsClosed
      {p : HigsonCompactification X × HigsonCompactification X | dist (g p.1) (g p.2) ≤ ε} :=
    isClosed_le (g.continuous.fst'.dist g.continuous.snd') continuous_const
  have hE_sub :
      Prod.map ι ι '' E ⊆ ((ι '' K) ×ˢ (ι '' K)) ∪ {p | dist (g p.1) (g p.2) ≤ ε} := by
    rintro _ ⟨⟨x, y⟩, hxyE, rfl⟩
    by_cases hxyK : (x, y) ∈ K ×ˢ K
    · exact Or.inl ⟨⟨x, hxyK.1, rfl⟩, ⟨y, hxyK.2, rfl⟩⟩
    · have hlt : dist ((f : X →ᵇ ℂ) x) ((f : X →ᵇ ℂ) y) < ε :=
        hfB hxyE fun h ↦ hxyK ⟨hBK h.1, hBK h.2⟩
      exact Or.inr (by simpa [g, ι] using hlt.le)
  rcases (hιK_closed.union hF_closed).closure_subset_iff.mpr hE_sub hcl with hmemK | hle_ε
  · exact hnot ⟨image_subset_range _ _ hmemK.1, image_subset_range _ _ hmemK.2⟩
  · have hdist : dist (g χ₁) (g χ₂) ≤ dist (g χ₁) (g χ₂) / 2 := hle_ε
    linarith [dist_pos.mpr hg_ne]

/-- **Universal property of the Higson compactification**: if $\iota : X \to Y$ is a Hausdorff
compactification of a locally compact Hausdorff proper coarse space $X$ whose associated
topological coarse structure contains the coarse structure of $X$, then there exists a unique
continuous map $q : \mathrm{HigsonCompactification}(X) \to Y$ satisfying
$q \circ \mathrm{higsonUnit} = \iota$. -/
theorem existsUnique_continuous_higsonCompactification_lift {Y : Type*} [TopologicalSpace Y]
    {ι : X → Y} (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (hle : (inferInstance : CoarseSpace X) ≤ topologicalCoarseSpace hι) :
    ∃! q : HigsonCompactification X → Y, Continuous q ∧ q ∘ higsonUnit = ι := by
  have := hι.compactSpace
  have := hι.t2Space
  have hφ_higson : ∀ φ : C(Y, ℂ),
      IsHigsonFunction
        ((BoundedContinuousFunction.mkOfCompact φ).compContinuous ⟨ι, hι.continuous⟩) := by
    intro φ
    rw [isHigsonFunction_iff, hasVanishingVariation_def]
    intro E hE ε hε
    have hcl_sub : closure (Prod.map ι ι '' E) \ (Set.range ι ×ˢ Set.range ι) ⊆ SetRel.id :=
      (isTopologicallyControlled_iff_closure_subset hι).mp
        ((isControlled_topologicalCoarseSpace_iff hι).mp (le_def.mp hle hE))
    let D : Set (Y × Y) := closure (Prod.map ι ι '' E) ∩ {p : Y × Y | ε ≤ dist (φ p.1) (φ p.2)}
    have hD_compact : IsCompact D :=
      (isClosed_closure.inter
        (isClosed_le continuous_const (φ.continuous.fst'.dist φ.continuous.snd'))).isCompact
    have hD_range : D ⊆ Set.range ι ×ˢ Set.range ι := fun p hp ↦ by
      by_contra hnot
      have hid : p.1 = p.2 := SetRel.mem_id.mp (hcl_sub ⟨hp.1, hnot⟩)
      have hdist : ε ≤ dist (φ p.1) (φ p.2) := hp.2
      rw [hid, dist_self] at hdist
      linarith
    have hD₁_sub : Prod.fst '' D ⊆ Set.range ι := by
      rintro _ ⟨p, hp, rfl⟩; exact (hD_range hp).1
    have hD₂_sub : Prod.snd '' D ⊆ Set.range ι := by
      rintro _ ⟨p, hp, rfl⟩; exact (hD_range hp).2
    let K₁ : Set X := ι ⁻¹' (Prod.fst '' D)
    let K₂ : Set X := ι ⁻¹' (Prod.snd '' D)
    have hK₁ : IsCompact K₁ := by
      rw [hι.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset hD₁_sub]
      exact hD_compact.image continuous_fst
    have hK₂ : IsCompact K₂ := by
      rw [hι.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset hD₂_sub]
      exact hD_compact.image continuous_snd
    refine ⟨K₁ ∪ K₂, (hK₁.union hK₂).isCoarseBounded, fun x y hxyE hnotK ↦ ?_⟩
    by_contra! hge
    have hmemD : (ι x, ι y) ∈ D := ⟨subset_closure ⟨(x, y), hxyE, rfl⟩, by simpa using hge⟩
    exact hnotK ⟨Or.inl ⟨(ι x, ι y), hmemD, rfl⟩, Or.inr ⟨(ι x, ι y), hmemD, rfl⟩⟩
  let Φ : C(Y, ℂ) →⋆ₐ[ℂ] higsonStarSubalgebra X :=
    { toFun := fun φ ↦ ⟨(BoundedContinuousFunction.mkOfCompact φ).compContinuous ⟨ι, hι.continuous⟩,
        mem_higsonStarSubalgebra_iff.mpr (hφ_higson φ)⟩
      map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl
      map_zero' := by ext x; rfl
      map_add' := fun _ _ ↦ by ext x; rfl
      commutes' := fun _ ↦ by ext x; rfl
      map_star' := fun _ ↦ by ext x; rfl }
  let q₀ := WeakDual.CharacterSpace.compContinuousMap Φ
  let q : HigsonCompactification X → Y :=
    (WeakDual.CharacterSpace.homeoEval Y ℂ).symm ∘ q₀
  have hq_cont : Continuous q :=
    (WeakDual.CharacterSpace.homeoEval Y ℂ).continuous_symm.comp q₀.continuous
  have hq_comp : q ∘ higsonUnit = ι := by
    ext x
    change (WeakDual.CharacterSpace.homeoEval Y ℂ).symm (q₀ (higsonUnit x)) = ι x
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ⟨q, ⟨hq_cont, hq_comp⟩, fun q' ⟨hq'_cont, hq'_comp⟩ ↦
    (isHausdorffCompactification_higsonUnit (X := X)).eq_of_continuous_comp_eq hι
      hq'_cont hq_cont hq'_comp hq_comp⟩

end HigsonUniversalProperty

end TopologicalCoarse

end CoarseSpace
