/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.AlexandroffConvexity
public import PaperLib.Topology.Sets.LocallyClosedPartition
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent

/-!
# Combinatorial Multivector Fields, Multivalued Dynamics, and M-Graphs

This module develops combinatorial multivector fields on general topological spaces (following
Lipiński, Kubica, Mrożek, and Wanner). All definitions and results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Combinatorial multivector fields, point blocks, and compatibility**:
   `TopologicalSpace.CombinatorialMultivectorField` as an abbreviation for
   `TopologicalSpace.LocallyClosedPartition`, unique point blocks `[x]_𝒱`
   (`CombinatorialMultivectorField.block`), and `𝒱`-compatible subsets
   (`CombinatorialMultivectorField.IsCompatible`) characterized as unions of strata.
2. **Coarsening partial order**: `CombinatorialMultivectorField.Coarsens` (`V₁.Coarsens V₂`
   meaning `V₁` coarsens `V₂`, i.e. `V₂` refines `V₁`), its block-inclusion characterization
   (`coarsens_iff_block_subset`), and partial order properties.
3. **Multivalued dynamics, solutions, and essential solutions**: the transition step map
   `Π_𝒱(x) = [x]_𝒱 ∪ closure {x}` (`CombinatorialMultivectorField.step`), solutions on
   order-convex sets, paths, full solutions, and left/right/two-sided essential solutions.
4. **Invariant sets, isolating sets, and isolated invariant sets**: `invariantPart`,
   `IsInvariant`, `Isolates`, and `IsIsolatedInvariant`.
5. **`𝒱`-hull, combinatorial limit sets, and Morse decompositions**: the `𝒱`-hull closure
   operator (`CombinatorialMultivectorField.hull`), local closedness on `AlexandrovDiscrete`
   spaces (`isLocallyClosed_hull`), combinatorial `α`- and `ω`-limit sets (`alphaLimit`,
   `omegaLimit`), and finite-poset Morse decompositions (`IsMorseDecomposition`).
6. **M-graph quiver and coarsening SCC nesting**: the mouth-transition quiver
   `CombinatorialMultivectorField.mGraphQuiver` on multivectors, spatial unions of strongly
   connected components (`sccUnion`), coarsening edge functoriality (`coarsenMap_hom`), and
   monotonicity of strongly connected component unions under coarsening
   (`exists_sccUnion_subset_of_coarsens`).

## Main definitions

- `TopologicalSpace.CombinatorialMultivectorField`,
  `TopologicalSpace.CombinatorialMultivectorField.block`,
  `TopologicalSpace.CombinatorialMultivectorField.IsCompatible`: combinatorial multivector
  fields, point blocks, and compatible subsets.
- `TopologicalSpace.CombinatorialMultivectorField.Coarsens`: the coarsening partial order on
  combinatorial multivector fields.
- `TopologicalSpace.CombinatorialMultivectorField.step`,
  `TopologicalSpace.CombinatorialMultivectorField.IsSolutionOn`,
  `TopologicalSpace.CombinatorialMultivectorField.IsPath`,
  `TopologicalSpace.CombinatorialMultivectorField.IsFullSolution`,
  `TopologicalSpace.CombinatorialMultivectorField.IsLeftEssential`,
  `TopologicalSpace.CombinatorialMultivectorField.IsRightEssential`,
  `TopologicalSpace.CombinatorialMultivectorField.IsEssential`: multivalued transitions and
  essential trajectories.
- `TopologicalSpace.CombinatorialMultivectorField.invariantPart`,
  `TopologicalSpace.CombinatorialMultivectorField.IsInvariant`,
  `TopologicalSpace.CombinatorialMultivectorField.Isolates`,
  `TopologicalSpace.CombinatorialMultivectorField.IsIsolatedInvariant`: invariant and isolated
  invariant sets.
- `TopologicalSpace.CombinatorialMultivectorField.hull`,
  `TopologicalSpace.CombinatorialMultivectorField.alphaLimit`,
  `TopologicalSpace.CombinatorialMultivectorField.omegaLimit`,
  `TopologicalSpace.CombinatorialMultivectorField.IsMorseDecomposition`: the `𝒱`-hull,
  combinatorial limit sets, and Morse decompositions.
- `TopologicalSpace.CombinatorialMultivectorField.Multivector`,
  `TopologicalSpace.CombinatorialMultivectorField.mGraphQuiver`,
  `TopologicalSpace.CombinatorialMultivectorField.sccUnion`,
  `TopologicalSpace.CombinatorialMultivectorField.coarsenMap`: the M-graph transition quiver,
  strongly connected component spatial unions, and coarsening map.

## Main results

- `TopologicalSpace.CombinatorialMultivectorField.isCompatible_iff_isUnionOfStrata`:
  characterization of `𝒱`-compatible subsets as unions of strata and their Boolean closure.
- `TopologicalSpace.CombinatorialMultivectorField.coarsens_iff_block_subset`: block-inclusion
  characterization and partial order properties of coarsening.
- `TopologicalSpace.CombinatorialMultivectorField.isEssential_const_iff`,
  `TopologicalSpace.CombinatorialMultivectorField.invariantPart_idempotent`: basic properties of
  essential solutions and the invariant part operator.
- `TopologicalSpace.CombinatorialMultivectorField.isLocallyClosed_hull`,
  `TopologicalSpace.CombinatorialMultivectorField.hull_idempotent`,
  `TopologicalSpace.CombinatorialMultivectorField.hull_eq_self_iff`: closure operator properties
  of the `𝒱`-hull on Alexandrov-discrete spaces.
- `TopologicalSpace.CombinatorialMultivectorField.isLocallyClosed_sccUnion`,
  `TopologicalSpace.CombinatorialMultivectorField.coarsenMap_hom`,
  `TopologicalSpace.CombinatorialMultivectorField.exists_sccUnion_subset_of_coarsens`: local
  closedness of M-graph strongly connected component unions on Alexandrov-discrete $T_0$ spaces
  and nesting of strongly connected component unions under coarsening.

## References

- M. Lipiński, J. Kubica, M. Mrożek, and T. Wanner, *Conley-Morse-Forman theory for generalized
  combinatorial multivector fields on finite topological spaces*, J. Appl. Comput. Topol. 7
  (2022), no. 2, 139–184, doi:10.1007/s41468-022-00102-9.
- M. Mrożek, *Conley–Morse–Forman Theory for Combinatorial Multivector Fields on Lefschetz
  Complexes*, Found. Comput. Math. 17 (2016), no. 6, 1585–1633,
  doi:10.1007/s10208-016-9330-z.
- C. C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Regional Conference Series in
  Mathematics 38, Amer. Math. Soc., Providence, RI, 1978, doi:10.1090/cbms/038.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4.
* Donald Woukeng, *Persistent homology of Morse decomposition in Markov chains based on
  combinatorial multivector fields*, arXiv:2503.22308 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology

namespace TopologicalSpace

/-- A **combinatorial multivector field** on a topological space $X$ is a locally closed
partition of $X$ into nonempty, pairwise disjoint, locally closed strata (multivectors). -/
abbrev CombinatorialMultivectorField (X : Type*) [TopologicalSpace X] :=
  LocallyClosedPartition X

namespace CombinatorialMultivectorField

/-! ### Point blocks and $\mathcal{V}$-compatible subsets -/

section BlocksAndCompatibility

variable {X : Type*} [TopologicalSpace X]

/-- Every point $x \in X$ belongs to at least one stratum of a combinatorial multivector field
$\mathcal{V}$. -/
theorem exists_mem_strata (V : CombinatorialMultivectorField X) (x : X) :
    ∃ W ∈ V.strata, x ∈ W :=
  mem_sUnion.mp (V.sUnion_eq_univ ▸ mem_univ x)

/-- The **$\mathcal{V}$-block** (unique multivector) `[x]_𝒱` of a point $x \in X$, defined as the
unique stratum $W \in \mathcal{V}.\mathrm{strata}$ containing $x$. -/
@[expose]
noncomputable def block (V : CombinatorialMultivectorField X) (x : X) : Set X :=
  Classical.choose (V.exists_mem_strata x)

/-- The $\mathcal{V}$-block of any point $x \in X$ belongs to `V.strata`. -/
theorem block_mem_strata (V : CombinatorialMultivectorField X) (x : X) :
    V.block x ∈ V.strata :=
  (Classical.choose_spec (V.exists_mem_strata x)).1

/-- Every point $x \in X$ belongs to its own $\mathcal{V}$-block `V.block x`. -/
theorem mem_block (V : CombinatorialMultivectorField X) (x : X) :
    x ∈ V.block x :=
  (Classical.choose_spec (V.exists_mem_strata x)).2

/-- The $\mathcal{V}$-block of any point $x \in X$ is nonempty. -/
theorem nonempty_block (V : CombinatorialMultivectorField X) (x : X) :
    (V.block x).Nonempty :=
  ⟨x, V.mem_block x⟩

/-- The $\mathcal{V}$-block of any point $x \in X$ is locally closed in $X$. -/
theorem isLocallyClosed_block (V : CombinatorialMultivectorField X) (x : X) :
    IsLocallyClosed (V.block x) :=
  V.isLocallyClosed_of_mem _ (V.block_mem_strata x)

/-- Any stratum $W \in V.\mathrm{strata}$ containing $x$ coincides with `V.block x`. -/
theorem eq_block_of_mem {V : CombinatorialMultivectorField X} {W : Set X} (hW : W ∈ V.strata)
    {x : X} (hx : x ∈ W) : W = V.block x := by
  by_contra hne
  exact disjoint_left.mp (V.pairwiseDisjoint hW (V.block_mem_strata x) hne) hx (V.mem_block x)

/-- If $y \in V.\mathrm{block}\;x$, then `V.block y = V.block x`. -/
theorem block_eq_of_mem {V : CombinatorialMultivectorField X} {x y : X} (hy : y ∈ V.block x) :
    V.block y = V.block x :=
  (V.eq_block_of_mem (V.block_mem_strata x) hy).symm

/-- Two points $x, y \in X$ have the same $\mathcal{V}$-block if and only if
$y \in V.\mathrm{block}\;x$. -/
theorem block_eq_block_iff {V : CombinatorialMultivectorField X} {x y : X} :
    V.block x = V.block y ↔ y ∈ V.block x :=
  ⟨fun h ↦ h ▸ V.mem_block y, fun hy ↦ (V.block_eq_of_mem hy).symm⟩

/-- For any two points $x, y \in X$, their $\mathcal{V}$-blocks are either disjoint or equal. -/
theorem block_disjoint_or_eq (V : CombinatorialMultivectorField X) (x y : X) :
    Disjoint (V.block x) (V.block y) ∨ V.block x = V.block y := by
  by_cases h : V.block x = V.block y
  · exact Or.inr h
  · exact Or.inl (V.pairwiseDisjoint (V.block_mem_strata x) (V.block_mem_strata y) h)

/-- The range of `V.block` over $X$ equals `V.strata`. -/
theorem range_block_eq_strata (V : CombinatorialMultivectorField X) :
    Set.range V.block = V.strata := by
  ext W
  refine ⟨?_, fun hW ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact V.block_mem_strata x
  · obtain ⟨x, hx⟩ := V.nonempty_of_mem W hW
    exact ⟨x, (V.eq_block_of_mem hW hx).symm⟩

/-- The union of `V.block x` over all $x \in X$ is `Set.univ`. -/
theorem iUnion_block_eq_univ (V : CombinatorialMultivectorField X) :
    ⋃ x : X, V.block x = Set.univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, V.mem_block x⟩

/-- A subset $A \subseteq X$ is **$\mathcal{V}$-compatible** if every point block `V.block x` is
either disjoint from $A$ or contained in $A$. -/
@[expose]
def IsCompatible (V : CombinatorialMultivectorField X) (A : Set X) : Prop :=
  ∀ x : X, Disjoint (V.block x) A ∨ V.block x ⊆ A

/-- Unfolding characterization of `CombinatorialMultivectorField.IsCompatible`. -/
@[grind =]
theorem isCompatible_iff {V : CombinatorialMultivectorField X} {A : Set X} :
    V.IsCompatible A ↔ ∀ x : X, Disjoint (V.block x) A ∨ V.block x ⊆ A :=
  Iff.rfl

/-- A subset $A \subseteq X$ is $\mathcal{V}$-compatible if and only if $A$ is a union of strata of
$\mathcal{V}$. -/
theorem isCompatible_iff_isUnionOfStrata {V : CombinatorialMultivectorField X} {A : Set X} :
    V.IsCompatible A ↔ V.IsUnionOfStrata A := by
  rw [isCompatible_iff, LocallyClosedPartition.isUnionOfStrata_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨B, hBV, hBA⟩ x ↦ ?_⟩
  · refine ⟨{W : Set X | W ∈ V.strata ∧ W ⊆ A}, fun _ hW ↦ hW.1, ?_⟩
    ext x
    simp only [mem_sUnion, mem_ofPred_eq]
    refine ⟨fun hxA ↦ ?_, ?_⟩
    · have hsub : V.block x ⊆ A :=
        (hA x).resolve_left fun hdisj ↦ disjoint_left.mp hdisj (V.mem_block x) hxA
      exact ⟨V.block x, ⟨V.block_mem_strata x, hsub⟩, V.mem_block x⟩
    · rintro ⟨W, ⟨_, hWA⟩, hxW⟩
      exact hWA hxW
  · by_cases hB : V.block x ∈ B
    · exact Or.inr (hBA ▸ subset_sUnion_of_mem hB)
    · refine Or.inl (disjoint_left.mpr fun y hyx hyA ↦ ?_)
      rw [hBA, mem_sUnion] at hyA
      obtain ⟨W, hWB, hyW⟩ := hyA
      have hWeq : W = V.block x :=
        (V.eq_block_of_mem (hBV hWB) hyW).trans (V.block_eq_of_mem hyx)
      exact hB (hWeq ▸ hWB)

/-- The empty subset is $\mathcal{V}$-compatible. -/
theorem isCompatible_empty (V : CombinatorialMultivectorField X) : V.IsCompatible ∅ :=
  isCompatible_iff_isUnionOfStrata.mpr (LocallyClosedPartition.isUnionOfStrata_empty V)

/-- The ambient space `Set.univ` is $\mathcal{V}$-compatible. -/
theorem isCompatible_univ (V : CombinatorialMultivectorField X) : V.IsCompatible Set.univ :=
  isCompatible_iff_isUnionOfStrata.mpr (LocallyClosedPartition.isUnionOfStrata_univ V)

/-- Every point block `V.block x` is $\mathcal{V}$-compatible. -/
theorem isCompatible_block (V : CombinatorialMultivectorField X) (x : X) :
    V.IsCompatible (V.block x) := fun y ↦
  (V.block_disjoint_or_eq y x).imp_right fun h ↦ h.subset

/-- Complements of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.compl {V : CombinatorialMultivectorField X} {A : Set X}
    (hA : V.IsCompatible A) : V.IsCompatible Aᶜ :=
  isCompatible_iff_isUnionOfStrata.mpr
    (LocallyClosedPartition.IsUnionOfStrata.compl (isCompatible_iff_isUnionOfStrata.mp hA))

/-- Binary unions of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.union {V : CombinatorialMultivectorField X} {A B : Set X}
    (hA : V.IsCompatible A) (hB : V.IsCompatible B) : V.IsCompatible (A ∪ B) :=
  isCompatible_iff_isUnionOfStrata.mpr
    ((isCompatible_iff_isUnionOfStrata.mp hA).union (isCompatible_iff_isUnionOfStrata.mp hB))

/-- Binary intersections of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.inter {V : CombinatorialMultivectorField X} {A B : Set X}
    (hA : V.IsCompatible A) (hB : V.IsCompatible B) : V.IsCompatible (A ∩ B) :=
  isCompatible_iff_isUnionOfStrata.mpr
    ((isCompatible_iff_isUnionOfStrata.mp hA).inter (isCompatible_iff_isUnionOfStrata.mp hB))

/-- Set differences of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.sdiff {V : CombinatorialMultivectorField X} {A B : Set X}
    (hA : V.IsCompatible A) (hB : V.IsCompatible B) : V.IsCompatible (A \ B) :=
  isCompatible_iff_isUnionOfStrata.mpr
    ((isCompatible_iff_isUnionOfStrata.mp hA).sdiff (isCompatible_iff_isUnionOfStrata.mp hB))

/-- Arbitrary unions of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.sUnion {V : CombinatorialMultivectorField X} {ℱ : Set (Set X)}
    (hℱ : ∀ A ∈ ℱ, V.IsCompatible A) : V.IsCompatible (⋃₀ ℱ) := by
  intro x
  by_cases h : ∃ A ∈ ℱ, V.block x ⊆ A
  · obtain ⟨A, hAF, hsub⟩ := h
    exact Or.inr (hsub.trans (subset_sUnion_of_mem hAF))
  · push Not at h
    refine Or.inl (disjoint_sUnion_right.mpr fun A hAF ↦ ?_)
    exact (hℱ A hAF x).resolve_right (h A hAF)

/-- Arbitrary intersections of $\mathcal{V}$-compatible subsets are $\mathcal{V}$-compatible. -/
theorem IsCompatible.sInter {V : CombinatorialMultivectorField X} {ℱ : Set (Set X)}
    (hℱ : ∀ A ∈ ℱ, V.IsCompatible A) : V.IsCompatible (⋂₀ ℱ) := by
  intro x
  by_cases h : ∀ A ∈ ℱ, V.block x ⊆ A
  · exact Or.inr (subset_sInter h)
  · push Not at h
    obtain ⟨A, hAF, hnsub⟩ := h
    exact Or.inl (((hℱ A hAF x).resolve_right hnsub).mono_right (sInter_subset_of_mem hAF))

end BlocksAndCompatibility

/-! ### Coarsening partial order -/

section Coarsening

variable {X : Type*} [TopologicalSpace X]

/-- `V₁.Coarsens V₂` holds when `V₁` coarsens `V₂` (equivalently, `V₂` refines `V₁`),
meaning every stratum of `V₁` is a union of strata of `V₂`. -/
@[expose]
def Coarsens (V₁ V₂ : CombinatorialMultivectorField X) : Prop :=
  V₂.Refines V₁

/-- `V₁.Coarsens V₂` holds if and only if every point block `V₂.block x` is contained in
`V₁.block x`. -/
theorem coarsens_iff_block_subset {V₁ V₂ : CombinatorialMultivectorField X} :
    V₁.Coarsens V₂ ↔ ∀ x : X, V₂.block x ⊆ V₁.block x := by
  rw [Coarsens, LocallyClosedPartition.refines_iff]
  refine ⟨fun h x ↦ ?_, fun h T hT ↦ ?_⟩
  · obtain ⟨B, hBV₂, hB⟩ := h (V₁.block x) (V₁.block_mem_strata x)
    have hx : x ∈ ⋃₀ B := hB ▸ V₁.mem_block x
    obtain ⟨W, hWB, hxW⟩ := mem_sUnion.mp hx
    have hWeq : W = V₂.block x := V₂.eq_block_of_mem (hBV₂ hWB) hxW
    exact hWeq ▸ hB ▸ subset_sUnion_of_mem hWB
  · refine ⟨{W : Set X | W ∈ V₂.strata ∧ W ⊆ T}, fun _ hW ↦ hW.1, ?_⟩
    ext x
    simp only [mem_sUnion, mem_ofPred_eq]
    refine ⟨fun hxT ↦ ?_, ?_⟩
    · have hTeq : T = V₁.block x := V₁.eq_block_of_mem hT hxT
      exact ⟨V₂.block x, ⟨V₂.block_mem_strata x, hTeq ▸ h x⟩, V₂.mem_block x⟩
    · rintro ⟨W, ⟨_, hWT⟩, hxW⟩
      exact hWT hxW

/-- Coarsening is reflexive. -/
theorem Coarsens.refl (V : CombinatorialMultivectorField X) : V.Coarsens V :=
  LocallyClosedPartition.Refines.refl V

/-- Coarsening is transitive. -/
theorem Coarsens.trans {V₁ V₂ V₃ : CombinatorialMultivectorField X}
    (h₁₂ : V₁.Coarsens V₂) (h₂₃ : V₂.Coarsens V₃) : V₁.Coarsens V₃ :=
  LocallyClosedPartition.Refines.trans h₂₃ h₁₂

/-- Coarsening is antisymmetric: mutually coarsening multivector fields are identical. -/
theorem Coarsens.antisymm {V₁ V₂ : CombinatorialMultivectorField X}
    (h₁₂ : V₁.Coarsens V₂) (h₂₁ : V₂.Coarsens V₁) : V₁ = V₂ := by
  have h1 := coarsens_iff_block_subset.mp h₁₂
  have h2 := coarsens_iff_block_subset.mp h₂₁
  have hblock : V₁.block = V₂.block := funext fun x ↦ Subset.antisymm (h2 x) (h1 x)
  ext : 1
  rw [← V₁.range_block_eq_strata, ← V₂.range_block_eq_strata, hblock]

/-- Any subset compatible with `V₁` remains compatible with any finer multivector field `V₂`
satisfying `V₁.Coarsens V₂`. -/
theorem IsCompatible.of_coarsens {V₁ V₂ : CombinatorialMultivectorField X}
    (h : V₁.Coarsens V₂) {A : Set X} (hA : V₁.IsCompatible A) : V₂.IsCompatible A :=
  isCompatible_iff_isUnionOfStrata.mpr
    ((isCompatible_iff_isUnionOfStrata.mp hA).of_refines h)

end Coarsening

/-! ### Multivalued dynamics, solutions, and essential solutions -/

section DynamicsAndSolutions

variable {X : Type*} [TopologicalSpace X]

/-- The **multivalued step map** $\Pi_{\mathcal{V}}(x) := [x]_{\mathcal{V}} \cup \overline{\{x\}}$
of a combinatorial multivector field $\mathcal{V}$. -/
@[expose]
noncomputable def step (V : CombinatorialMultivectorField X) (x : X) : Set X :=
  V.block x ∪ closure ({x} : Set X)

/-- Unfolding characterization of `CombinatorialMultivectorField.step`. -/
@[simp, grind =]
theorem step_def (V : CombinatorialMultivectorField X) (x : X) :
    V.step x = V.block x ∪ closure ({x} : Set X) := by
  rfl

/-- Every point $x \in X$ belongs to `V.step x`. -/
theorem mem_step_self (V : CombinatorialMultivectorField X) (x : X) :
    x ∈ V.step x :=
  Or.inl (V.mem_block x)

/-- The $\mathcal{V}$-block of $x$ is contained in `V.step x`. -/
theorem block_subset_step (V : CombinatorialMultivectorField X) (x : X) :
    V.block x ⊆ V.step x :=
  subset_union_left

/-- The topological closure of $\{x\}$ is contained in `V.step x`. -/
theorem closure_singleton_subset_step (V : CombinatorialMultivectorField X) (x : X) :
    closure ({x} : Set X) ⊆ V.step x :=
  subset_union_right

/-- A sequence $\varphi : \mathbb{Z} \to X$ is a **solution on** $I \subseteq \mathbb{Z}$ if
$I$ is order-convex (`Set.OrdConnected`) and $\varphi(i + 1) \in \Pi_{\mathcal{V}}(\varphi(i))$
whenever $i, i + 1 \in I$. -/
@[expose]
def IsSolutionOn (V : CombinatorialMultivectorField X) (I : Set ℤ) (φ : ℤ → X) : Prop :=
  Set.OrdConnected I ∧ ∀ i : ℤ, i ∈ I → i + 1 ∈ I → φ (i + 1) ∈ V.step (φ i)

/-- A sequence $\varphi : \mathbb{Z} \to X$ is a **path from $a$ to $b$** if it is a solution on
the closed integer interval `Set.Icc a b`. -/
@[expose]
def IsPath (V : CombinatorialMultivectorField X) (a b : ℤ) (φ : ℤ → X) : Prop :=
  V.IsSolutionOn (Set.Icc a b) φ

/-- Explicit step characterization of `CombinatorialMultivectorField.IsPath`. -/
theorem isPath_iff {V : CombinatorialMultivectorField X} {a b : ℤ} {φ : ℤ → X} :
    V.IsPath a b φ ↔ ∀ i : ℤ, a ≤ i → i < b → φ (i + 1) ∈ V.step (φ i) := by
  simp only [IsPath, IsSolutionOn, ordConnected_Icc, true_and, mem_Icc]
  refine ⟨fun h i hai hib ↦ h i ⟨hai, hib.le⟩ ⟨by omega, hib⟩,
    fun h i ⟨hai, _⟩ ⟨_, hib1⟩ ↦ h i hai (by omega)⟩

/-- Restricting a path on $[a, b]$ to a subinterval $[a', b'] \subseteq [a, b]$ yields a path on
$[a', b']$. -/
theorem IsPath.subinterval {V : CombinatorialMultivectorField X} {a b a' b' : ℤ} {φ : ℤ → X}
    (hφ : V.IsPath a b φ) (ha : a ≤ a') (hb : b' ≤ b) : V.IsPath a' b' φ :=
  isPath_iff.mpr fun i ha'i hib' ↦
    isPath_iff.mp hφ i (ha.trans ha'i) (lt_of_lt_of_le hib' hb)

/-- Concatenation of paths across a shared endpoint: if $\varphi$ is a path on $[a, b]$ and on
$[b, c]$, then $\varphi$ is a path on $[a, c]$. -/
theorem IsPath.trans {V : CombinatorialMultivectorField X} {a b c : ℤ} {φ : ℤ → X}
    (hab : V.IsPath a b φ) (hbc : V.IsPath b c φ) : V.IsPath a c φ := by
  refine isPath_iff.mpr fun i hai hic ↦ ?_
  by_cases hib : i < b
  · exact isPath_iff.mp hab i hai hib
  · exact isPath_iff.mp hbc i (by omega) hic

/-- A **full solution** of $\mathcal{V}$ is a solution on all of $\mathbb{Z}$. -/
@[expose]
def IsFullSolution (V : CombinatorialMultivectorField X) (φ : ℤ → X) : Prop :=
  V.IsSolutionOn Set.univ φ

/-- Unfolding characterization of `CombinatorialMultivectorField.IsFullSolution`. -/
theorem isFullSolution_iff {V : CombinatorialMultivectorField X} {φ : ℤ → X} :
    V.IsFullSolution φ ↔ ∀ i : ℤ, φ (i + 1) ∈ V.step (φ i) := by
  simp only [IsFullSolution, IsSolutionOn, ordConnected_univ, mem_univ, forall_true_left,
    true_and]

/-- Every full solution restricts to a path on every closed integer interval $[a, b]$. -/
theorem IsFullSolution.isPath {V : CombinatorialMultivectorField X} {φ : ℤ → X}
    (hφ : V.IsFullSolution φ) (a b : ℤ) : V.IsPath a b φ :=
  isPath_iff.mpr fun i _ _ ↦ isFullSolution_iff.mp hφ i

/-- Every constant sequence $t \mapsto x$ is a solution on every order-convex subset
$I \subseteq \mathbb{Z}$. -/
theorem isSolutionOn_const (V : CombinatorialMultivectorField X) (x : X) {I : Set ℤ}
    (hI : I.OrdConnected) : V.IsSolutionOn I (fun _ ↦ x) :=
  ⟨hI, fun _ _ _ ↦ V.mem_step_self x⟩

/-- Every constant sequence $t \mapsto x$ is a full solution. -/
theorem isFullSolution_const (V : CombinatorialMultivectorField X) (x : X) :
    V.IsFullSolution (fun _ ↦ x) :=
  V.isSolutionOn_const x ordConnected_univ

/-- A full solution $\varphi : \mathbb{Z} \to X$ is **left-essential** (with respect to
`isCritical`) if whenever $x \in \mathrm{range}(\varphi)$ lies in a non-critical block
`V.block x`, the set of times $\{t \in \mathbb{Z} \mid \varphi(t) \notin V.\mathrm{block}\;x\}$
is not bounded below in $\mathbb{Z}$. -/
@[expose]
def IsLeftEssential (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (φ : ℤ → X) : Prop :=
  V.IsFullSolution φ ∧
    ∀ x ∈ Set.range φ, ¬ isCritical (V.block x) → ¬ BddBelow {t : ℤ | φ t ∉ V.block x}

/-- A full solution $\varphi : \mathbb{Z} \to X$ is **right-essential** (with respect to
`isCritical`) if whenever $x \in \mathrm{range}(\varphi)$ lies in a non-critical block
`V.block x`, the set of times $\{t \in \mathbb{Z} \mid \varphi(t) \notin V.\mathrm{block}\;x\}$
is not bounded above in $\mathbb{Z}$. -/
@[expose]
def IsRightEssential (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (φ : ℤ → X) : Prop :=
  V.IsFullSolution φ ∧
    ∀ x ∈ Set.range φ, ¬ isCritical (V.block x) → ¬ BddAbove {t : ℤ | φ t ∉ V.block x}

/-- A sequence $\varphi : \mathbb{Z} \to X$ is **essential** if it is both left-essential and
right-essential. -/
@[expose]
def IsEssential (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (φ : ℤ → X) : Prop :=
  V.IsLeftEssential isCritical φ ∧ V.IsRightEssential isCritical φ

/-- A constant sequence $t \mapsto x$ is essential if and only if its block `V.block x` is
critical. -/
theorem isEssential_const_iff {V : CombinatorialMultivectorField X}
    {isCritical : Set X → Prop} {x : X} :
    V.IsEssential isCritical (fun _ ↦ x) ↔ isCritical (V.block x) := by
  refine ⟨fun h ↦ ?_, fun hcrit ↦ ?_⟩
  · by_contra hncrit
    have hempty : {t : ℤ | x ∉ V.block x} = ∅ :=
      eq_empty_of_forall_notMem fun _ ht ↦ ht (V.mem_block x)
    exact h.1.2 x ⟨0, rfl⟩ hncrit (hempty ▸ bddBelow_empty)
  · refine ⟨⟨V.isFullSolution_const x, ?_⟩, ⟨V.isFullSolution_const x, ?_⟩⟩ <;>
      rintro y ⟨_, rfl⟩ hncrit
    · exact absurd hcrit hncrit
    · exact absurd hcrit hncrit

end DynamicsAndSolutions

/-! ### Invariant sets, isolating sets, and isolated invariant sets -/

section InvariantAndIsolated

variable {X : Type*} [TopologicalSpace X]

/-- The **invariant part** of a subset $A \subseteq X$, defined as the union of the images of all
essential solutions contained in $A$. -/
@[expose]
def invariantPart (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (A : Set X) : Set X :=
  ⋃ (φ : ℤ → X) (_ : V.IsEssential isCritical φ ∧ Set.range φ ⊆ A), Set.range φ

/-- Membership characterization of `CombinatorialMultivectorField.invariantPart`. -/
theorem mem_invariantPart_iff {V : CombinatorialMultivectorField X}
    {isCritical : Set X → Prop} {A : Set X} {x : X} :
    x ∈ V.invariantPart isCritical A ↔
      ∃ φ : ℤ → X, V.IsEssential isCritical φ ∧ Set.range φ ⊆ A ∧ x ∈ Set.range φ := by
  simp only [invariantPart, mem_iUnion, exists_prop, and_assoc]

/-- The invariant part of $A$ is always a subset of $A$. -/
theorem invariantPart_subset (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (A : Set X) : V.invariantPart isCritical A ⊆ A := by
  intro x hx
  obtain ⟨φ, _, hφA, hxφ⟩ := mem_invariantPart_iff.mp hx
  exact hφA hxφ

/-- Monotonicity of `CombinatorialMultivectorField.invariantPart` under set inclusion. -/
theorem invariantPart_mono (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    {A B : Set X} (hAB : A ⊆ B) :
    V.invariantPart isCritical A ⊆ V.invariantPart isCritical B := by
  intro x hx
  obtain ⟨φ, hess, hφA, hxφ⟩ := mem_invariantPart_iff.mp hx
  exact mem_invariantPart_iff.mpr ⟨φ, hess, hφA.trans hAB, hxφ⟩

/-- Idempotence of `CombinatorialMultivectorField.invariantPart`. -/
theorem invariantPart_idempotent (V : CombinatorialMultivectorField X)
    (isCritical : Set X → Prop) (A : Set X) :
    V.invariantPart isCritical (V.invariantPart isCritical A) = V.invariantPart isCritical A := by
  refine Subset.antisymm (V.invariantPart_subset isCritical _) fun x hx ↦ ?_
  obtain ⟨φ, hess, hφA, hxφ⟩ := mem_invariantPart_iff.mp hx
  refine mem_invariantPart_iff.mpr ⟨φ, hess, fun y hy ↦ ?_, hxφ⟩
  exact mem_invariantPart_iff.mpr ⟨φ, hess, hφA, hy⟩

/-- A subset $A \subseteq X$ is **invariant** if it equals its own invariant part. -/
@[expose]
def IsInvariant (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (A : Set X) : Prop :=
  V.invariantPart isCritical A = A

/-- A subset $A \subseteq X$ is invariant iff $A \subseteq V.\mathrm{invariantPart}\;A$. -/
theorem isInvariant_iff_subset {V : CombinatorialMultivectorField X}
    {isCritical : Set X → Prop} {A : Set X} :
    V.IsInvariant isCritical A ↔ A ⊆ V.invariantPart isCritical A :=
  ⟨fun h ↦ h.symm.subset, fun h ↦ Subset.antisymm (V.invariantPart_subset isCritical A) h⟩

/-- The invariant part of any subset $A \subseteq X$ is invariant. -/
theorem isInvariant_invariantPart (V : CombinatorialMultivectorField X)
    (isCritical : Set X → Prop) (A : Set X) :
    V.IsInvariant isCritical (V.invariantPart isCritical A) :=
  V.invariantPart_idempotent isCritical A

/-- Arbitrary unions of invariant subsets are invariant. -/
theorem IsInvariant.sUnion {V : CombinatorialMultivectorField X}
    {isCritical : Set X → Prop} {ℱ : Set (Set X)}
    (hℱ : ∀ A ∈ ℱ, V.IsInvariant isCritical A) :
    V.IsInvariant isCritical (⋃₀ ℱ) := by
  refine isInvariant_iff_subset.mpr fun x hx ↦ ?_
  obtain ⟨A, hAF, hxA⟩ := mem_sUnion.mp hx
  have hxinv : x ∈ V.invariantPart isCritical A := (hℱ A hAF).symm ▸ hxA
  exact V.invariantPart_mono isCritical (subset_sUnion_of_mem hAF) hxinv

/-- The empty subset is invariant. -/
theorem isInvariant_empty (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop) :
    V.IsInvariant isCritical ∅ :=
  Subset.antisymm (V.invariantPart_subset isCritical ∅) (empty_subset _)

/-- A closed subset $N \subseteq X$ **isolates** a subset $S \subseteq X$ if $S \subseteq N$,
every path in $N$ whose endpoints lie in $S$ stays in $S$, and `V.step x ⊆ N` for every
$x \in S$. -/
@[expose]
def Isolates (V : CombinatorialMultivectorField X) (N S : Set X) : Prop :=
  IsClosed N ∧ S ⊆ N ∧
    (∀ (a b : ℤ) (φ : ℤ → X), V.IsPath a b φ → Set.MapsTo φ (Set.Icc a b) N →
      φ a ∈ S → φ b ∈ S → Set.MapsTo φ (Set.Icc a b) S) ∧
    (∀ x ∈ S, V.step x ⊆ N)

/-- A subset $S \subseteq X$ is an **isolated invariant set** if it is invariant and admits an
isolating closed superset $N \subseteq X$. -/
@[expose]
def IsIsolatedInvariant (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (S : Set X) : Prop :=
  V.IsInvariant isCritical S ∧ ∃ N : Set X, V.Isolates N S

/-- The empty subset is an isolated invariant set (isolated by `∅`). -/
theorem isIsolatedInvariant_empty (V : CombinatorialMultivectorField X)
    (isCritical : Set X → Prop) :
    V.IsIsolatedInvariant isCritical ∅ := by
  refine ⟨V.isInvariant_empty isCritical, ∅, isClosed_empty, empty_subset _, ?_, ?_⟩
  · intro _ _ _ _ _ ha _
    exact False.elim ha
  · intro _ hx
    exact False.elim hx

end InvariantAndIsolated

/-! ### $\mathcal{V}$-hull, combinatorial limit sets, and Morse decompositions -/

section HullAndMorse

variable {X : Type*} [TopologicalSpace X]

/-- The **$\mathcal{V}$-hull** of a subset $A \subseteq X$, defined as the intersection of all
locally closed, $\mathcal{V}$-compatible supersets of $A$. -/
@[expose]
def hull (V : CombinatorialMultivectorField X) (A : Set X) : Set X :=
  ⋂₀ {B : Set X | IsLocallyClosed B ∧ V.IsCompatible B ∧ A ⊆ B}

/-- Every subset $A \subseteq X$ is contained in its $\mathcal{V}$-hull `V.hull A`. -/
theorem subset_hull (V : CombinatorialMultivectorField X) (A : Set X) :
    A ⊆ V.hull A :=
  subset_sInter fun _ hB ↦ hB.2.2

/-- Minimality of `V.hull A`: every locally closed, $\mathcal{V}$-compatible superset of $A$
contains `V.hull A`. -/
theorem hull_minimal {V : CombinatorialMultivectorField X} {A B : Set X}
    (hlc : IsLocallyClosed B) (hcomp : V.IsCompatible B) (hAB : A ⊆ B) :
    V.hull A ⊆ B :=
  sInter_subset_of_mem ⟨hlc, hcomp, hAB⟩

/-- Monotonicity of `CombinatorialMultivectorField.hull` under set inclusion. -/
theorem hull_mono (V : CombinatorialMultivectorField X) {A B : Set X} (hAB : A ⊆ B) :
    V.hull A ⊆ V.hull B :=
  sInter_subset_sInter fun _ hC ↦ ⟨hC.1, hC.2.1, hAB.trans hC.2.2⟩

/-- The $\mathcal{V}$-hull of any subset $A \subseteq X$ is $\mathcal{V}$-compatible. -/
theorem isCompatible_hull (V : CombinatorialMultivectorField X) (A : Set X) :
    V.IsCompatible (V.hull A) :=
  IsCompatible.sInter fun _ hB ↦ hB.2.1

private theorem isLocallyClosed_sInter_of_alexandrovDiscrete [AlexandrovDiscrete X]
    {𝒮 : Set (Set X)} (h𝒮 : ∀ B ∈ 𝒮, IsLocallyClosed B) :
    IsLocallyClosed (⋂₀ 𝒮) := by
  choose U F hU hF hUF using fun B : 𝒮 ↦ h𝒮 B.val B.property
  have heq : ⋂₀ 𝒮 = (⋂ B : 𝒮, U B) ∩ (⋂ B : 𝒮, F B) := by
    ext x
    simp only [mem_sInter, mem_inter_iff, mem_iInter]
    refine ⟨fun hx ↦ ⟨fun B ↦ (hUF B ▸ hx B.val B.property).1,
      fun B ↦ (hUF B ▸ hx B.val B.property).2⟩,
      fun ⟨hxU, hxF⟩ B hB ↦ (show B = _ from hUF ⟨B, hB⟩).symm ▸ ⟨hxU ⟨B, hB⟩, hxF ⟨B, hB⟩⟩⟩
  rw [heq]
  exact (isOpen_iInter hU).isLocallyClosed.inter (isClosed_iInter hF).isLocallyClosed

/-- On any Alexandrov-discrete topological space $X$, the $\mathcal{V}$-hull of every subset
$A \subseteq X$ is locally closed. -/
theorem isLocallyClosed_hull [AlexandrovDiscrete X] (V : CombinatorialMultivectorField X)
    (A : Set X) : IsLocallyClosed (V.hull A) :=
  isLocallyClosed_sInter_of_alexandrovDiscrete fun _ hB ↦ hB.1

/-- On an Alexandrov-discrete space $X$, taking the $\mathcal{V}$-hull is idempotent. -/
theorem hull_idempotent [AlexandrovDiscrete X] (V : CombinatorialMultivectorField X)
    (A : Set X) : V.hull (V.hull A) = V.hull A :=
  Subset.antisymm (V.hull_minimal (V.isLocallyClosed_hull A) (V.isCompatible_hull A) Subset.rfl)
    (V.subset_hull _)

/-- On an Alexandrov-discrete space $X$, `V.hull A = A` if and only if $A$ is both locally closed
and $\mathcal{V}$-compatible. -/
theorem hull_eq_self_iff [AlexandrovDiscrete X] {V : CombinatorialMultivectorField X}
    {A : Set X} : V.hull A = A ↔ IsLocallyClosed A ∧ V.IsCompatible A :=
  ⟨fun h ↦ h ▸ ⟨V.isLocallyClosed_hull A, V.isCompatible_hull A⟩,
    fun ⟨hlc, hcomp⟩ ↦ Subset.antisymm (V.hull_minimal hlc hcomp Subset.rfl) (V.subset_hull A)⟩

/-- The **combinatorial $\alpha$-limit set** of $\varphi : \mathbb{Z} \to X$, defined as the
$\mathcal{V}$-hull of $\bigcap_{t < 0} \varphi((-\infty, t])$. -/
@[expose]
def alphaLimit (V : CombinatorialMultivectorField X) (φ : ℤ → X) : Set X :=
  V.hull (⋂ t : {t : ℤ // t < 0}, φ '' Set.Iic t.val)

/-- The **combinatorial $\omega$-limit set** of $\varphi : \mathbb{Z} \to X$, defined as the
$\mathcal{V}$-hull of $\bigcap_{t > 0} \varphi([t, \infty))$. -/
@[expose]
def omegaLimit (V : CombinatorialMultivectorField X) (φ : ℤ → X) : Set X :=
  V.hull (⋂ t : {t : ℤ // 0 < t}, φ '' Set.Ici t.val)

/-- The combinatorial $\alpha$-limit set of any sequence $\varphi$ is $\mathcal{V}$-compatible. -/
theorem isCompatible_alphaLimit (V : CombinatorialMultivectorField X) (φ : ℤ → X) :
    V.IsCompatible (V.alphaLimit φ) :=
  V.isCompatible_hull _

/-- The combinatorial $\omega$-limit set of any sequence $\varphi$ is $\mathcal{V}$-compatible. -/
theorem isCompatible_omegaLimit (V : CombinatorialMultivectorField X) (φ : ℤ → X) :
    V.IsCompatible (V.omegaLimit φ) :=
  V.isCompatible_hull _

/-- On an Alexandrov-discrete space $X$, `V.alphaLimit φ` is locally closed. -/
theorem isLocallyClosed_alphaLimit [AlexandrovDiscrete X] (V : CombinatorialMultivectorField X)
    (φ : ℤ → X) : IsLocallyClosed (V.alphaLimit φ) :=
  V.isLocallyClosed_hull _

/-- On an Alexandrov-discrete space $X$, `V.omegaLimit φ` is locally closed. -/
theorem isLocallyClosed_omegaLimit [AlexandrovDiscrete X] (V : CombinatorialMultivectorField X)
    (φ : ℤ → X) : IsLocallyClosed (V.omegaLimit φ) :=
  V.isLocallyClosed_hull _

/-- `V.alphaLimit φ` is contained in `V.hull (Set.range φ)`. -/
theorem alphaLimit_subset_hull_range (V : CombinatorialMultivectorField X) (φ : ℤ → X) :
    V.alphaLimit φ ⊆ V.hull (Set.range φ) := by
  refine V.hull_mono ?_
  exact (iInter_subset _ ⟨-1, by omega⟩).trans (image_subset_range _ _)

/-- `V.omegaLimit φ` is contained in `V.hull (Set.range φ)`. -/
theorem omegaLimit_subset_hull_range (V : CombinatorialMultivectorField X) (φ : ℤ → X) :
    V.omegaLimit φ ⊆ V.hull (Set.range φ) := by
  refine V.hull_mono ?_
  exact (iInter_subset _ ⟨1, by omega⟩).trans (image_subset_range _ _)

/-- A family $(M_p)_{p \in P}$ indexed by a finite poset $P$ is a **Morse decomposition** of a
$\mathcal{V}$-compatible invariant set $S$ if each $M_p \subseteq S$ is isolated invariant, the
sets $M_p$ are pairwise disjoint, and every essential solution in $S$ either stays in a single
$M_r$ or connects $M_q$ in backward time to $M_p$ in forward time for some $p < q$. -/
@[expose]
def IsMorseDecomposition (V : CombinatorialMultivectorField X) (isCritical : Set X → Prop)
    (S : Set X) (P : Type*) [PartialOrder P] (M : P → Set X) : Prop :=
  Finite P ∧ V.IsCompatible S ∧ V.IsInvariant isCritical S ∧
    (∀ p, M p ⊆ S ∧ V.IsIsolatedInvariant isCritical (M p)) ∧
    Pairwise (fun p q ↦ Disjoint (M p) (M q)) ∧
    ∀ φ : ℤ → X, V.IsEssential isCritical φ → Set.range φ ⊆ S →
      (∃ r : P, Set.range φ ⊆ M r) ∨
        (∃ p q : P, p < q ∧ V.alphaLimit φ ⊆ M q ∧ V.omegaLimit φ ⊆ M p)

/-- The empty family indexed by any finite poset forms a Morse decomposition of `∅`. -/
theorem isMorseDecomposition_empty (V : CombinatorialMultivectorField X)
    (isCritical : Set X → Prop) (P : Type*) [PartialOrder P] [Finite P] :
    V.IsMorseDecomposition isCritical ∅ P (fun _ ↦ ∅) := by
  refine ⟨inferInstance, V.isCompatible_empty, V.isInvariant_empty isCritical, ?_, ?_, ?_⟩
  · intro _
    exact ⟨Subset.rfl, V.isIsolatedInvariant_empty isCritical⟩
  · intro _ _ _
    exact disjoint_empty ∅
  · intro φ _ hφ
    exact False.elim (hφ ⟨0, rfl⟩)

end HullAndMorse

/-! ### The M-graph transition quiver and coarsening SCC nesting -/

section MGraph

variable {X : Type*} [TopologicalSpace X]

/-- The subtype of multivectors (strata) of a combinatorial multivector field $\mathcal{V}$. -/
abbrev Multivector (V : CombinatorialMultivectorField X) :=
  {W : Set X // W ∈ V.strata}

/-- The **M-graph** quiver of $\mathcal{V}$, whose vertices are the multivectors $W \in \mathcal{V}$
and whose directed edges $W_1 \to W_2$ witness either $W_1 = W_2$ or
$W_2 \cap \mathrm{mouth}(W_1) \neq \emptyset$. -/
@[expose, instance_reducible]
def mGraphQuiver (V : CombinatorialMultivectorField X) : Quiver V.Multivector where
  Hom W₁ W₂ := PLift (W₁ = W₂ ∨ (W₂.val ∩ TopologicalSpace.mouth W₁.val).Nonempty)

/-- Characterization of directed edges in `V.mGraphQuiver`. -/
theorem nonempty_mGraphQuiver_hom_iff {V : CombinatorialMultivectorField X}
    {W₁ W₂ : V.Multivector} :
    Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver W₁ W₂) ↔
      W₁ = W₂ ∨ (W₂.val ∩ TopologicalSpace.mouth W₁.val).Nonempty :=
  ⟨fun ⟨e⟩ ↦ e.down, fun h ↦ ⟨PLift.up h⟩⟩

/-- The spatial union in $X$ of all multivectors belonging to a strongly connected component $C$
of `V.mGraphQuiver`. -/
@[expose]
def sccUnion (V : CombinatorialMultivectorField X)
    (C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver) : Set X :=
  ⋃ (W : V.Multivector)
    (_ : @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W = C), W.val

/-- Membership characterization for `CombinatorialMultivectorField.sccUnion`. -/
theorem mem_sccUnion_iff {V : CombinatorialMultivectorField X}
    {C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver} {x : X} :
    x ∈ V.sccUnion C ↔
      ∃ W : V.Multivector,
        @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W = C ∧ x ∈ W.val := by
  simp only [sccUnion, mem_iUnion, exists_prop]

/-- Every strongly connected component union `V.sccUnion C` is nonempty. -/
theorem sccUnion_nonempty (V : CombinatorialMultivectorField X)
    (C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver) :
    (V.sccUnion C).Nonempty := by
  induction C using Quotient.inductionOn with
  | h W =>
    obtain ⟨x, hx⟩ := V.nonempty_of_mem W.val W.property
    exact ⟨x, mem_sccUnion_iff.mpr ⟨W, rfl, hx⟩⟩

/-- Distinct strongly connected components of `V.mGraphQuiver` have disjoint spatial unions. -/
theorem sccUnion_disjoint {V : CombinatorialMultivectorField X}
    {C₁ C₂ : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver} (hne : C₁ ≠ C₂) :
    Disjoint (V.sccUnion C₁) (V.sccUnion C₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨W₁, hW₁, hxW₁⟩ := mem_sccUnion_iff.mp hx₁
  obtain ⟨W₂, hW₂, hxW₂⟩ := mem_sccUnion_iff.mp hx₂
  have hWeq : W₁ = W₂ := Subtype.ext <|
    (V.eq_block_of_mem W₁.property hxW₁).trans (V.eq_block_of_mem W₂.property hxW₂).symm
  exact hne (hW₁.symm.trans ((congrArg _ hWeq).trans hW₂))

/-- Every strongly connected component union `V.sccUnion C` is $\mathcal{V}$-compatible. -/
theorem isCompatible_sccUnion (V : CombinatorialMultivectorField X)
    (C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver) :
    V.IsCompatible (V.sccUnion C) := by
  rw [isCompatible_iff_isUnionOfStrata, LocallyClosedPartition.isUnionOfStrata_iff]
  refine ⟨{W : Set X | ∃ M : V.Multivector,
      @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver M = C ∧ M.val = W},
    ?_, ?_⟩
  · rintro W ⟨M, _, rfl⟩
    exact M.property
  · ext x
    simp only [mem_sccUnion_iff, mem_sUnion, mem_ofPred_eq]
    refine ⟨fun ⟨M, hMC, hxM⟩ ↦ ⟨M.val, ⟨M, hMC, rfl⟩, hxM⟩, ?_⟩
    rintro ⟨W, ⟨M, hMC, rfl⟩, hxM⟩
    exact ⟨M, hMC, hxM⟩

private noncomputable def blockMultivector (V : CombinatorialMultivectorField X) (x : X) :
    V.Multivector :=
  ⟨V.block x, V.block_mem_strata x⟩

/-- The strongly connected component unions of `V.mGraphQuiver` cover `Set.univ`. -/
theorem iUnion_sccUnion_eq_univ (V : CombinatorialMultivectorField X) :
    (⋃ C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver,
      V.sccUnion C) = Set.univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr
    ⟨@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver (V.blockMultivector x),
      mem_sccUnion_iff.mpr ⟨V.blockMultivector x, rfl, V.mem_block x⟩⟩

private theorem scc_mk_blockMultivector_eq {V : CombinatorialMultivectorField X}
    {C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver} {a : X}
    (ha : a ∈ V.sccUnion C) :
    @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver (V.blockMultivector a) =
      C := by
  obtain ⟨W, hWC, haW⟩ := mem_sccUnion_iff.mp ha
  have hWeq : V.blockMultivector a = W := Subtype.ext (V.eq_block_of_mem W.property haW).symm
  exact (congrArg (@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver) hWeq).trans
    hWC

private theorem nonempty_mGraphQuiver_hom_of_mem_closure_singleton
    (V : CombinatorialMultivectorField X) {a b : X} (hab : a ∈ closure ({b} : Set X)) :
    Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver
      (V.blockMultivector b) (V.blockMultivector a)) := by
  by_cases ha : a ∈ V.block b
  · exact nonempty_mGraphQuiver_hom_iff.mpr (Or.inl (Subtype.ext (V.block_eq_of_mem ha).symm))
  · refine nonempty_mGraphQuiver_hom_iff.mpr (Or.inr ⟨a, V.mem_block a, ?_⟩)
    rw [TopologicalSpace.mem_mouth_iff]
    exact ⟨closure_mono (singleton_subset_iff.mpr (V.mem_block b)) hab, ha⟩

/-- On any Alexandrov-discrete $T_0$ topological space (in particular on any finite $T_0$ space),
the spatial union of every strongly connected component of the M-graph is locally closed. -/
theorem isLocallyClosed_sccUnion [AlexandrovDiscrete X] [T0Space X]
    (V : CombinatorialMultivectorField X)
    (C : @Quiver.StronglyConnectedComponent V.Multivector V.mGraphQuiver) :
    IsLocallyClosed (V.sccUnion C) := by
  let _ : PartialOrder X := specializationOrder X
  -- Step 1: Show `V.sccUnion C` is order-convex under the specialization partial order.
  have hord : @Set.OrdConnected X (specializationOrder X).toPreorder (V.sccUnion C) := by
    refine ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩
    have hmkx := scc_mk_blockMultivector_eq hx
    have hmky := scc_mk_blockMultivector_eq hy
    obtain ⟨eyz⟩ := V.nonempty_mGraphQuiver_hom_of_mem_closure_singleton
      (specializationOrder_le_iff.mp hzy)
    obtain ⟨ezx⟩ := V.nonempty_mGraphQuiver_hom_of_mem_closure_singleton
      (specializationOrder_le_iff.mp hxz)
    obtain ⟨pxy, _⟩ := (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector
      V.mGraphQuiver (V.blockMultivector x) (V.blockMultivector y)).mp (hmkx.trans hmky.symm)
    have hpz_y : Nonempty (@Quiver.Path V.Multivector V.mGraphQuiver
        (V.blockMultivector z) (V.blockMultivector y)) :=
      ⟨@Quiver.Path.comp V.Multivector V.mGraphQuiver _ _ _
        (@Quiver.Hom.toPath V.Multivector V.mGraphQuiver _ _ ezx) pxy.some⟩
    have hpy_z : Nonempty (@Quiver.Path V.Multivector V.mGraphQuiver
        (V.blockMultivector y) (V.blockMultivector z)) :=
      ⟨@Quiver.Hom.toPath V.Multivector V.mGraphQuiver _ _ eyz⟩
    have hmkz : @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver
          (V.blockMultivector z) =
        @Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver
          (V.blockMultivector y) :=
      (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector V.mGraphQuiver _ _).mpr
        ⟨hpz_y, hpy_z⟩
    exact mem_sccUnion_iff.mpr ⟨V.blockMultivector z, hmkz.trans hmky, V.mem_block z⟩
  -- Step 2: Transfer order-convexity to local closedness via Alexandroff--Birkhoff duality.
  have hlc : @IsLocallyClosed X
      (@Topology.upperSet X (specializationOrder X).toPreorder)
      (V.sccUnion C) :=
    isLocallyClosed_upperSet_iff_ordConnected.mpr hord
  rwa [upperSet_specializationOrder_of_alexandrovDiscrete X] at hlc

/-- On any partial order equipped with `Topology.upperSet P`, the spatial union of every
strongly connected component of the M-graph is locally closed. -/
theorem isLocallyClosed_sccUnion_upperSet {P : Type*} [PartialOrder P]
    (V : @CombinatorialMultivectorField P (Topology.upperSet P))
    (C : @Quiver.StronglyConnectedComponent (@Multivector P (Topology.upperSet P) V)
      (@mGraphQuiver P (Topology.upperSet P) V)) :
    @IsLocallyClosed P (Topology.upperSet P)
      (@sccUnion P (Topology.upperSet P) V C) :=
  @isLocallyClosed_sccUnion P (Topology.upperSet P)
    (@Topology.IsUpperSet.toAlexandrovDiscrete P _ (Topology.upperSet P) inferInstance)
    (t0Space_upperSet P) V C

/-- `V₁.coarsenMap V₂` sends each multivector $W \in \mathcal{V}_1$ to the $\mathcal{V}_2$-block
of a chosen element of $W$ (when `V₂.Coarsens V₁`, this is the unique multivector in
$\mathcal{V}_2$ containing $W$). -/
@[expose]
noncomputable def coarsenMap (V₁ V₂ : CombinatorialMultivectorField X)
    (W : V₁.Multivector) : V₂.Multivector :=
  ⟨V₂.block (V₁.nonempty_of_mem W.val W.property).some, V₂.block_mem_strata _⟩

/-- When `V₂.Coarsens V₁`, every multivector $W \in \mathcal{V}_1$ is a subset of its image
`V₁.coarsenMap V₂ W` in $\mathcal{V}_2$. -/
theorem subset_coarsenMap {V₁ V₂ : CombinatorialMultivectorField X}
    (h : V₂.Coarsens V₁) (W : V₁.Multivector) :
    W.val ⊆ (V₁.coarsenMap V₂ W).val := by
  let x₀ := (V₁.nonempty_of_mem W.val W.property).some
  have hx₀ : x₀ ∈ W.val := (V₁.nonempty_of_mem W.val W.property).some_mem
  have hW : W.val = V₁.block x₀ := V₁.eq_block_of_mem W.property hx₀
  exact hW ▸ coarsens_iff_block_subset.mp h x₀

/-- When `V₂.Coarsens V₁`, `V₁.coarsenMap V₂` preserves directed edges of the M-graph quiver. -/
theorem coarsenMap_hom {V₁ V₂ : CombinatorialMultivectorField X} (h : V₂.Coarsens V₁)
    {W₁ W₁' : V₁.Multivector}
    (he : Nonempty (@Quiver.Hom V₁.Multivector V₁.mGraphQuiver W₁ W₁')) :
    Nonempty (@Quiver.Hom V₂.Multivector V₂.mGraphQuiver
      (V₁.coarsenMap V₂ W₁) (V₁.coarsenMap V₂ W₁')) := by
  obtain ⟨e⟩ := he
  rcases e.down with rfl | ⟨x, hxW₁', hxmouth⟩
  · exact ⟨PLift.up (Or.inl rfl)⟩
  · rw [TopologicalSpace.mem_mouth_iff] at hxmouth
    have hxcl : x ∈ closure (V₁.coarsenMap V₂ W₁).val :=
      closure_mono (V₁.subset_coarsenMap h W₁) hxmouth.1
    have hxU₂ : x ∈ (V₁.coarsenMap V₂ W₁').val := V₁.subset_coarsenMap h W₁' hxW₁'
    by_cases hxU₁ : x ∈ (V₁.coarsenMap V₂ W₁).val
    · have hUeq : V₁.coarsenMap V₂ W₁ = V₁.coarsenMap V₂ W₁' := Subtype.ext <|
        (V₂.eq_block_of_mem (V₁.coarsenMap V₂ W₁).property hxU₁).trans
          (V₂.eq_block_of_mem (V₁.coarsenMap V₂ W₁').property hxU₂).symm
      exact ⟨PLift.up (Or.inl hUeq)⟩
    · refine ⟨PLift.up (Or.inr ⟨x, hxU₂, ?_⟩)⟩
      exact TopologicalSpace.mem_mouth_iff.mpr ⟨hxcl, hxU₁⟩

private theorem coarsenMap_path {V₁ V₂ : CombinatorialMultivectorField X} (h : V₂.Coarsens V₁)
    {W₁ W₁' : V₁.Multivector}
    (hp : Nonempty (@Quiver.Path V₁.Multivector V₁.mGraphQuiver W₁ W₁')) :
    Nonempty (@Quiver.Path V₂.Multivector V₂.mGraphQuiver
      (V₁.coarsenMap V₂ W₁) (V₁.coarsenMap V₂ W₁')) := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact ⟨@Quiver.Path.nil V₂.Multivector V₂.mGraphQuiver _⟩
  | cons _ e ih =>
    obtain ⟨q'⟩ := ih
    obtain ⟨e'⟩ := V₁.coarsenMap_hom h ⟨e⟩
    exact ⟨@Quiver.Path.cons V₂.Multivector V₂.mGraphQuiver _ _ _ q' e'⟩

private theorem coarsenMap_mk_eq {V₁ V₂ : CombinatorialMultivectorField X} (h : V₂.Coarsens V₁)
    {W₁ W₁' : V₁.Multivector}
    (heq : @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W₁ =
      @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W₁') :
    @Quiver.StronglyConnectedComponent.mk V₂.Multivector V₂.mGraphQuiver
        (V₁.coarsenMap V₂ W₁) =
      @Quiver.StronglyConnectedComponent.mk V₂.Multivector V₂.mGraphQuiver
        (V₁.coarsenMap V₂ W₁') := by
  obtain ⟨hab, hba⟩ :=
    (@Quiver.StronglyConnectedComponent.mk_eq_mk V₁.Multivector V₁.mGraphQuiver W₁ W₁').mp heq
  exact (@Quiver.StronglyConnectedComponent.mk_eq_mk V₂.Multivector V₂.mGraphQuiver _ _).mpr
    ⟨V₁.coarsenMap_path h hab, V₁.coarsenMap_path h hba⟩

/-- Whenever `V₂.Coarsens V₁`, the spatial union `V₁.sccUnion C₁` of every strongly connected
component `C₁` of `V₁.mGraphQuiver` is contained in `V₂.sccUnion C₂` for some strongly connected
component `C₂` of `V₂.mGraphQuiver`. -/
theorem exists_sccUnion_subset_of_coarsens {V₁ V₂ : CombinatorialMultivectorField X}
    (h : V₂.Coarsens V₁)
    (C₁ : @Quiver.StronglyConnectedComponent V₁.Multivector V₁.mGraphQuiver) :
    ∃ C₂ : @Quiver.StronglyConnectedComponent V₂.Multivector V₂.mGraphQuiver,
      V₁.sccUnion C₁ ⊆ V₂.sccUnion C₂ := by
  induction C₁ using Quotient.inductionOn with
  | h W₀ =>
    refine ⟨@Quiver.StronglyConnectedComponent.mk V₂.Multivector V₂.mGraphQuiver
      (V₁.coarsenMap V₂ W₀), fun x hx ↦ ?_⟩
    simp only [sccUnion, mem_iUnion] at hx ⊢
    obtain ⟨W, hW, hxW⟩ := hx
    exact ⟨V₁.coarsenMap V₂ W, V₁.coarsenMap_mk_eq h hW, V₁.subset_coarsenMap h W hxW⟩

/-- Concrete non-vacuity witness on $\mathbb{R}$: the binary multivector field
$\mathcal{V}_1 = \{(0, \infty), (-\infty, 0]\}$ has a strict directed M-graph transition from
$(0, \infty)$ to $(-\infty, 0]$ (witnessed by $0 \in (-\infty, 0] \cap \mathrm{mouth}((0, \infty))$)
and no reverse path, placing them in strictly ordered strongly connected components that both
nest inside the unique component of `LocallyClosedPartition.trivial ℝ` under coarsening. -/
theorem real_binary_mGraph_scc_witness :
    let V₁ : CombinatorialMultivectorField ℝ :=
      LocallyClosedPartition.ofLocallyClosedPair (X := ℝ) (U := Ioi 0)
        isOpen_Ioi.isLocallyClosed isOpen_Ioi.isClosed_compl.isLocallyClosed
    let V₂ : CombinatorialMultivectorField ℝ := LocallyClosedPartition.trivial ℝ
    ∃ (W_pos W_neg : V₁.Multivector),
      W_pos.val = Ioi (0 : ℝ) ∧ W_neg.val = (Ioi (0 : ℝ))ᶜ ∧
      @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W_pos <
        @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W_neg ∧
      V₂.Coarsens V₁ ∧
      ∀ C₁ : @Quiver.StronglyConnectedComponent V₁.Multivector V₁.mGraphQuiver,
        ∃ C₂ : @Quiver.StronglyConnectedComponent V₂.Multivector V₂.mGraphQuiver,
          V₁.sccUnion C₁ ⊆ V₂.sccUnion C₂ := by
  intro V₁ V₂
  let W_pos : V₁.Multivector := ⟨Ioi (0 : ℝ), by simp [V₁]⟩
  let W_neg : V₁.Multivector := ⟨(Ioi (0 : ℝ))ᶜ, by simp [V₁]⟩
  -- Step 1: Exhibit the forward edge `W_pos ⟶ W_neg` via `0 ∈ W_neg ∩ mouth W_pos`.
  have hpos_neg : Nonempty (@Quiver.Hom V₁.Multivector V₁.mGraphQuiver W_pos W_neg) := by
    refine ⟨PLift.up (Or.inr ⟨0, lt_irrefl (0 : ℝ), ?_⟩)⟩
    rw [TopologicalSpace.mem_mouth_iff, closure_Ioi]
    exact ⟨mem_Ici.mpr le_rfl, lt_irrefl (0 : ℝ)⟩
  -- Step 2: Rule out any reverse path leaving `W_neg`, since `W_neg` is closed.
  have hno_back : ∀ W : V₁.Multivector,
      Nonempty (@Quiver.Path V₁.Multivector V₁.mGraphQuiver W_neg W) → W = W_neg := by
    intro W ⟨p⟩
    induction p with
    | nil => rfl
    | @cons U₁ U₂ _ e ih =>
      subst ih
      rcases e.down with rfl | ⟨x, _, hxmouth⟩
      · rfl
      · rw [TopologicalSpace.mem_mouth_iff, isOpen_Ioi.isClosed_compl.closure_eq] at hxmouth
        exact absurd hxmouth.1 hxmouth.2
  have hlt : @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W_pos <
      @Quiver.StronglyConnectedComponent.mk V₁.Multivector V₁.mGraphQuiver W_neg := by
    refine lt_of_le_of_ne ?_ ?_
    · exact (@Quiver.StronglyConnectedComponent.mk_le_mk V₁.Multivector V₁.mGraphQuiver
        W_pos W_neg).mpr ⟨@Quiver.Hom.toPath V₁.Multivector V₁.mGraphQuiver _ _ hpos_neg.some⟩
    · intro heq
      obtain ⟨_, hback⟩ := (@Quiver.StronglyConnectedComponent.mk_eq_mk V₁.Multivector
        V₁.mGraphQuiver W_pos W_neg).mp heq
      have hval : Ioi (0 : ℝ) = (Ioi (0 : ℝ))ᶜ := congrArg Subtype.val (hno_back W_pos hback)
      have h1 : (1 : ℝ) ∈ (Ioi (0 : ℝ))ᶜ := hval ▸ (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
      exact h1 (zero_lt_one : (0 : ℝ) < 1)
  -- Step 3: Verify trivial coarsening and apply SCC nesting.
  have hcoarsens : V₂.Coarsens V₁ := by
    rw [coarsens_iff_block_subset]
    intro x
    have hmem := V₂.block_mem_strata x
    rw [LocallyClosedPartition.trivial_strata] at hmem
    rw [hmem.1]
    exact subset_univ _
  exact ⟨W_pos, W_neg, rfl, rfl, hlt, hcoarsens,
    V₁.exists_sccUnion_subset_of_coarsens hcoarsens⟩

end MGraph

end CombinatorialMultivectorField

end TopologicalSpace
