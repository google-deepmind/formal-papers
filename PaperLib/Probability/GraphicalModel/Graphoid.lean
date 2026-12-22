module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Graphoids, Vertex Separation, and Measure-Theoretic Conditional Independence
Axiomatic, combinatorial, measure-theoretic, and discrete-algebraic foundations of conditional
independence for probabilistic graphical models.

## Main declarations
- `ProbabilityTheory.IsSemiGraphoid`, `ProbabilityTheory.IsGraphoid`, `SimpleGraph.SetSeparates`,
  `ProbabilityTheory.IsCompositionalGraphoid`, `SimpleGraph.isCompositionalGraphoid_separates`,
  `SimpleGraph.separates_singleton_iff_not_reachable_induce_compl`
- `ProbabilityTheory.SubsigmaCondIndep`, `ProbabilityTheory.subsigmaCondIndep_iff_condIndep`,
  `ProbabilityTheory.subsigmaCondIndep_iff_condExp_indicator_eq`,
  `ProbabilityTheory.SubsigmaCondIndep.sup_right`, `ProbabilityTheory.CondIndep.sup_right`,
  `ProbabilityTheory.blockCondIndep`, `ProbabilityTheory.isSemiGraphoid_blockCondIndep`
- `ProbabilityTheory.patchConfig`, `DependsOn.inter`, `ProbabilityTheory.cylinderMarginal`,
  `ProbabilityTheory.dependsOn_cylinderMarginal`, `ProbabilityTheory.configMeasure`,
  `ProbabilityTheory.configCondIndep`, `ProbabilityTheory.configCondIndep_iff_cylinderMarginal`,
  `ProbabilityTheory.isGraphoid_configCondIndep_of_pos`, `ProbabilityTheory.diagTripleDist`,
  `ProbabilityTheory.boolParitySign`, `ProbabilityTheory.noisyXorTripleDist`

## References

* Kayvan Sadeghi, Terry Soo, *Conditions and Assumptions for Constraint-based Causal Structure
  Learning*, arXiv:2103.13521 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
open MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal
namespace ProbabilityTheory
/-! ### 1. Semi-Graphoids, Graphoids, and Compositional Graphoids -/
section GraphoidCalculi
variable {V W ι : Type*}
/-- Semi-graphoid axioms: triviality, symmetry, decomposition, weak union, and contraction. -/
def IsSemiGraphoid (I : Set V → Set V → Set V → Prop) : Prop :=
  (∀ A C, I A ∅ C) ∧ (∀ ⦃A B C⦄, I A B C → I B A C) ∧ (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
    (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
    (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C)

/-- Definitional equality for `IsSemiGraphoid`. -/
lemma isSemiGraphoid_def (I : Set V → Set V → Set V → Prop) : IsSemiGraphoid I =
    ((∀ A C, I A ∅ C) ∧ (∀ ⦃A B C⦄, I A B C → I B A C) ∧ (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
      (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
      (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C)) := rfl

/-- Characterization of `IsSemiGraphoid I` by the five semi-graphoid axioms. -/
@[simp, grind =] lemma isSemiGraphoid_iff {I : Set V → Set V → Set V → Prop} : IsSemiGraphoid I ↔
    (∀ A C, I A ∅ C) ∧ (∀ ⦃A B C⦄, I A B C → I B A C) ∧ (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
      (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
      (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C) := Iff.rfl

/-- A semi-graphoid on $V$ satisfying intersection for disjoint $B, D \subseteq V$. -/
def IsGraphoid (I : Set V → Set V → Set V → Prop) : Prop := IsSemiGraphoid I ∧
  ∀ ⦃A B D C⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C

/-- Definitional equality for `IsGraphoid`. -/
lemma isGraphoid_def (I : Set V → Set V → Set V → Prop) : IsGraphoid I = (IsSemiGraphoid I ∧
    ∀ ⦃A B D C⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C) := rfl

/-- Characterization of `IsGraphoid I` as a semi-graphoid satisfying intersection. -/
@[simp, grind =] lemma isGraphoid_iff {I : Set V → Set V → Set V → Prop} :
    IsGraphoid I ↔ IsSemiGraphoid I ∧
      ∀ ⦃A B D C⦄, Disjoint B D → I A B (C ∪ D) → I A D (C ∪ B) → I A (B ∪ D) C := Iff.rfl

/-- A graphoid satisfying $I(A, B, C) \land I(A, D, C) \Rightarrow I(A, B \cup D, C)$. -/
def IsCompositionalGraphoid (I : Set V → Set V → Set V → Prop) : Prop :=
  IsGraphoid I ∧ ∀ ⦃A B D C⦄, I A B C → I A D C → I A (B ∪ D) C

/-- Definitional equality for `IsCompositionalGraphoid`. -/
lemma isCompositionalGraphoid_def (I : Set V → Set V → Set V → Prop) : IsCompositionalGraphoid I =
    (IsGraphoid I ∧ ∀ ⦃A B D C⦄, I A B C → I A D C → I A (B ∪ D) C) := rfl

/-- Characterization of `IsCompositionalGraphoid I` as a graphoid satisfying composition. -/
@[simp, grind =] lemma isCompositionalGraphoid_iff {I : Set V → Set V → Set V → Prop} :
    IsCompositionalGraphoid I ↔
      IsGraphoid I ∧ ∀ ⦃A B D C⦄, I A B C → I A D C → I A (B ∪ D) C := Iff.rfl
section SemiGraphoidAPI
variable {I J : Set V → Set V → Set V → Prop}
/-- Right triviality $I(A, \emptyset, C)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.trivial_right (hI : IsSemiGraphoid I) (A C : Set V) : I A ∅ C := hI.1 A C

/-- Symmetry $I(A, B, C) \Rightarrow I(B, A, C)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.symm (hI : IsSemiGraphoid I) {A B C} (h : I A B C) : I B A C := hI.2.1 h

/-- Left triviality $I(\emptyset, B, C)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.trivial_left (hI : IsSemiGraphoid I) (B C) : I ∅ B C := hI.symm (hI.1 B C)

/-- Right decomposition $I(A, B \cup D, C) \Rightarrow I(A, B, C)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.decomp (hI : IsSemiGraphoid I) {A B D C} (h : I A (B ∪ D) C) : I A B C :=
  hI.2.2.1 h

/-- Left decomposition $I(A \cup D, B, C) \Rightarrow I(A, B, C)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.decomp_left (hI : IsSemiGraphoid I) {A D B C} (h : I (A ∪ D) B C) : I A B C :=
  hI.symm (hI.decomp (hI.symm h))

/-- Right subset monotonicity in a semi-graphoid. -/
lemma IsSemiGraphoid.mono_right (hI : IsSemiGraphoid I) {A B B' C} (hB : B' ⊆ B) (h : I A B C) :
    I A B' C := hI.decomp ((Set.union_eq_self_of_subset_left hB).symm ▸ h)

/-- Left subset monotonicity in a semi-graphoid. -/
lemma IsSemiGraphoid.mono_left (hI : IsSemiGraphoid I) {A A' B C} (hA : A' ⊆ A) (h : I A B C) :
    I A' B C := hI.symm (hI.mono_right hA (hI.symm h))

/-- Two-sided monotonicity in a semi-graphoid. -/
lemma IsSemiGraphoid.mono (hI : IsSemiGraphoid I) {A A' B B' C} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : I A B C) : I A' B' C := hI.mono_left hA (hI.mono_right hB h)

/-- Weak union $I(A, B \cup D, C) \Rightarrow I(A, B, C \cup D)$ in a semi-graphoid. -/
lemma IsSemiGraphoid.weak_union (hI : IsSemiGraphoid I) {A B D C} (h : I A (B ∪ D) C) :
    I A B (C ∪ D) := hI.2.2.2.1 h

/-- Simultaneous two-sided weak union in a semi-graphoid. -/
lemma IsSemiGraphoid.weak_union_both (hI : IsSemiGraphoid I) {A A' B B' C}
    (h : I (A ∪ A') (B ∪ B') C) : I A B (C ∪ A' ∪ B') :=
  hI.symm (Set.union_right_comm C B' A' ▸ hI.weak_union (hI.symm (hI.weak_union h)))

/-- Contraction $I(A, B, C) \land I(A, D, B \cup C) \Rightarrow I(A, B \cup D, C)$. -/
lemma IsSemiGraphoid.contraction (hI : IsSemiGraphoid I) {A B D C} (h₁ : I A B C)
    (h₂ : I A D (B ∪ C)) : I A (B ∪ D) C := hI.2.2.2.2 h₁ h₂

/-- Contraction with commuted conditioning union $C \cup B$. -/
lemma IsSemiGraphoid.contraction' (hI : IsSemiGraphoid I) {A B D C} (h₁ : I A B C)
    (h₂ : I A D (C ∪ B)) : I A (B ∪ D) C := hI.contraction h₁ (Set.union_comm C B ▸ h₂)

/-- Every graphoid is a semi-graphoid. -/
lemma IsGraphoid.isSemiGraphoid (hI : IsGraphoid I) : IsSemiGraphoid I := hI.1

/-- Intersection axiom $I(A, B, C \cup D) \land I(A, D, C \cup B) \Rightarrow I(A, B \cup D, C)$
for disjoint $B$ and $D$ in a graphoid. -/
lemma IsGraphoid.intersection (hI : IsGraphoid I) {A B D C} (hBD : Disjoint B D)
    (h₁ : I A B (C ∪ D)) (h₂ : I A D (C ∪ B)) : I A (B ∪ D) C := hI.2 hBD h₁ h₂

/-- Every compositional graphoid is a graphoid. -/
lemma IsCompositionalGraphoid.isGraphoid (hI : IsCompositionalGraphoid I) : IsGraphoid I := hI.1

/-- Every compositional graphoid is a semi-graphoid. -/
lemma IsCompositionalGraphoid.isSemiGraphoid (hI : IsCompositionalGraphoid I) : IsSemiGraphoid I :=
  hI.1.1

/-- Composition axiom $I(A, B, C) \land I(A, D, C) \Rightarrow I(A, B \cup D, C)$ in a
compositional graphoid. -/
lemma IsCompositionalGraphoid.composition (hI : IsCompositionalGraphoid I) {A B D C} (h₁ : I A B C)
    (h₂ : I A D C) : I A (B ∪ D) C := hI.2 h₁ h₂

/-- Pointwise conjunction of two semi-graphoids is a semi-graphoid. -/
lemma IsSemiGraphoid.and (hI : IsSemiGraphoid I) (hJ : IsSemiGraphoid J) :
    IsSemiGraphoid (fun A B C ↦ I A B C ∧ J A B C) := ⟨fun A C ↦ ⟨hI.1 A C, hJ.1 A C⟩,
  fun _ _ _ h ↦ ⟨hI.symm h.1, hJ.symm h.2⟩, fun _ _ _ _ h ↦ ⟨hI.decomp h.1, hJ.decomp h.2⟩,
  fun _ _ _ _ h ↦ ⟨hI.weak_union h.1, hJ.weak_union h.2⟩,
  fun _ _ _ _ h₁ h₂ ↦ ⟨hI.contraction h₁.1 h₂.1, hJ.contraction h₁.2 h₂.2⟩⟩

/-- Pointwise conjunction of two graphoids is a graphoid. -/
lemma IsGraphoid.and (hI : IsGraphoid I) (hJ : IsGraphoid J) :
    IsGraphoid (fun A B C ↦ I A B C ∧ J A B C) := ⟨hI.1.and hJ.1,
  fun _ _ _ _ hBD h₁ h₂ ↦ ⟨hI.intersection hBD h₁.1 h₂.1, hJ.intersection hBD h₁.2 h₂.2⟩⟩

/-- Pointwise conjunction of two compositional graphoids is a compositional graphoid. -/
lemma IsCompositionalGraphoid.and (hI : IsCompositionalGraphoid I)
    (hJ : IsCompositionalGraphoid J) : IsCompositionalGraphoid (fun A B C ↦ I A B C ∧ J A B C) :=
  ⟨hI.1.and hJ.1, fun _ _ _ _ h₁ h₂ ↦ ⟨hI.composition h₁.1 h₂.1, hJ.composition h₁.2 h₂.2⟩⟩
end SemiGraphoidAPI
/-- Arbitrary indexed intersection of semi-graphoids is a semi-graphoid. -/
lemma IsSemiGraphoid.forall {I : ι → Set V → Set V → Set V → Prop}
    (hI : ∀ i, IsSemiGraphoid (I i)) : IsSemiGraphoid (fun A B C ↦ ∀ i, I i A B C) :=
  ⟨fun A C i ↦ (hI i).1 A C, fun _ _ _ h i ↦ (hI i).symm (h i),
    fun _ _ _ _ h i ↦ (hI i).decomp (h i), fun _ _ _ _ h i ↦ (hI i).weak_union (h i),
    fun _ _ _ _ h₁ h₂ i ↦ (hI i).contraction (h₁ i) (h₂ i)⟩

/-- Pulling back a semi-graphoid along $e : V \simeq W$ via preimages yields a semi-graphoid. -/
lemma IsSemiGraphoid.comap_equiv {I : Set W → Set W → Set W → Prop} (hI : IsSemiGraphoid I)
    (e : V ≃ W) : IsSemiGraphoid (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) :=
  ⟨fun A C ↦ hI.1 (e.symm ⁻¹' A) (e.symm ⁻¹' C), fun _ _ _ h ↦ hI.symm h,
    fun _ B D _ h ↦ hI.decomp (B := e.symm ⁻¹' B) (D := e.symm ⁻¹' D) h,
    fun _ B D _ h ↦ hI.weak_union (B := e.symm ⁻¹' B) (D := e.symm ⁻¹' D) h,
    fun _ B D _ h₁ h₂ ↦ hI.contraction (B := e.symm ⁻¹' B) (D := e.symm ⁻¹' D) h₁ h₂⟩

/-- Arbitrary indexed intersection of graphoids is a graphoid. -/
lemma IsGraphoid.forall {I : ι → Set V → Set V → Set V → Prop} (hI : ∀ i, IsGraphoid (I i)) :
    IsGraphoid (fun A B C ↦ ∀ i, I i A B C) := ⟨IsSemiGraphoid.forall fun i ↦ (hI i).1,
  fun _ _ _ _ hBD h₁ h₂ i ↦ (hI i).intersection hBD (h₁ i) (h₂ i)⟩

/-- Pulling back a graphoid along $e : V \simeq W$ via preimages yields a graphoid. -/
lemma IsGraphoid.comap_equiv {I : Set W → Set W → Set W → Prop} (hI : IsGraphoid I) (e : V ≃ W) :
    IsGraphoid (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) :=
  ⟨hI.1.comap_equiv e, fun _ B D _ hBD h₁ h₂ ↦
    hI.intersection (B := e.symm ⁻¹' B) (D := e.symm ⁻¹' D) (hBD.preimage _) h₁ h₂⟩

/-- Arbitrary indexed intersection of compositional graphoids is a compositional graphoid. -/
lemma IsCompositionalGraphoid.forall {I : ι → Set V → Set V → Set V → Prop}
    (hI : ∀ i, IsCompositionalGraphoid (I i)) :
    IsCompositionalGraphoid (fun A B C ↦ ∀ i, I i A B C) :=
  ⟨IsGraphoid.forall fun i ↦ (hI i).1, fun _ _ _ _ h₁ h₂ i ↦ (hI i).composition (h₁ i) (h₂ i)⟩

/-- Pulling back a compositional graphoid along $e : V \simeq W$ yields a compositional graphoid. -/
lemma IsCompositionalGraphoid.comap_equiv {I : Set W → Set W → Set W → Prop}
    (hI : IsCompositionalGraphoid I) (e : V ≃ W) :
    IsCompositionalGraphoid (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) :=
  ⟨hI.1.comap_equiv e, fun _ B D _ h₁ h₂ ↦
    hI.composition (B := e.symm ⁻¹' B) (D := e.symm ⁻¹' D) h₁ h₂⟩
end GraphoidCalculi
end ProbabilityTheory
/-! ### 2. Combinatorial Vertex Separation in Undirected Graphs -/
namespace SimpleGraph
section VertexSeparation
variable {V : Type*} {G : SimpleGraph V}
/-- $C$ separates $A$ from $B$ in $G$ if every walk from $a \in A$ to $b \in B$ meets $C$. -/
def SetSeparates (G : SimpleGraph V) (A B C : Set V) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ C

/-- Definitional equality for `SimpleGraph.SetSeparates`. -/
lemma separates_def (G : SimpleGraph V) (A B C : Set V) : G.SetSeparates A B C =
    (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ C) := rfl

/-- Walk-intersection characterization of `SimpleGraph.SetSeparates`. -/
@[simp, grind =] lemma setSeparates_iff {A B C : Set V} : G.SetSeparates A B C ↔
    ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ C := Iff.rfl

/-- Symmetry of undirected vertex separation in its first two arguments. -/
@[symm] lemma SetSeparates.symm {A B C} (h : G.SetSeparates A B C) : G.SetSeparates B A C :=
  fun _ hb _ ha p ↦ let ⟨v, hv, hvC⟩ := h ha hb p.reverse; ⟨v, by simpa using hv, hvC⟩

/-- Equivalence form of symmetry for `SimpleGraph.SetSeparates`. -/
lemma separates_comm {A B C} : G.SetSeparates A B C ↔ G.SetSeparates B A C := ⟨.symm, .symm⟩

/-- The empty set is separated from every subset $B$ by any $C$ in $G$. -/
lemma separates_empty_left (B C : Set V) : G.SetSeparates ∅ B C := by simp

/-- Every subset $A$ is separated from the empty set by any $C$ in $G$. -/
lemma separates_empty_right (A C : Set V) : G.SetSeparates A ∅ C := by simp

/-- Left reflexivity: $A \subseteq C$ implies `G.SetSeparates A B C`. -/
lemma separates_of_subset_left {A B C : Set V} (hAC : A ⊆ C) : G.SetSeparates A B C :=
  fun _ ha _ _ p ↦ ⟨_, p.start_mem_support, hAC ha⟩

/-- Right reflexivity: $B \subseteq C$ implies `G.SetSeparates A B C`. -/
lemma separates_of_subset_right {A B C : Set V} (hBC : B ⊆ C) : G.SetSeparates A B C :=
  fun _ _ _ hb p ↦ ⟨_, p.end_mem_support, hBC hb⟩

/-- Left subset monotonicity of `SimpleGraph.SetSeparates`. -/
lemma SetSeparates.mono_left {A A' B C} (hA : A' ⊆ A) (h : G.SetSeparates A B C) :
    G.SetSeparates A' B C :=
  fun _ ha _ hb p ↦ h (hA ha) hb p

/-- Right subset monotonicity of `SimpleGraph.SetSeparates`. -/
lemma SetSeparates.mono_right {A B B' C} (hB : B' ⊆ B) (h : G.SetSeparates A B C) :
    G.SetSeparates A B' C :=
  fun _ ha _ hb p ↦ h ha (hB hb) p

/-- Enlarging the separator preserves `SimpleGraph.SetSeparates`. -/
lemma SetSeparates.mono_sep {A B C C'} (hC : C ⊆ C') (h : G.SetSeparates A B C) :
    G.SetSeparates A B C' :=
  fun _ ha _ hb p ↦ let ⟨v, hv, hvC⟩ := h ha hb p; ⟨v, hv, hC hvC⟩

/-- If $C$ separates $A$ from $B$ in $G$, then $A \setminus C$ and $B \setminus C$ are disjoint. -/
lemma SetSeparates.disjoint_sdiff {A B C} (h : G.SetSeparates A B C) :
    Disjoint (A \ C) (B \ C) := by
  rw [Set.disjoint_left]; rintro x ⟨hxA, hxC⟩ ⟨hxB, -⟩; obtain ⟨v, hv, hvC⟩ := h hxA hxB .nil
  rw [Walk.support_nil, List.mem_singleton] at hv; exact hxC (hv ▸ hvC)

/-- Removing $C$ from $A$ and $B$ leaves `G.SetSeparates A B C` unchanged. -/
lemma separates_sdiff_iff {A B C : Set V} : G.SetSeparates (A \ C) (B \ C) C ↔
    G.SetSeparates A B C := ⟨fun h a ha b hb p ↦ by_cases (fun haC : a ∈ C ↦
  ⟨a, p.start_mem_support, haC⟩) fun haC ↦ by_cases (fun hbC : b ∈ C ↦
  ⟨b, p.end_mem_support, hbC⟩) fun hbC ↦ h ⟨ha, haC⟩ ⟨hb, hbC⟩ p,
  fun h ↦ h.mono_left Set.sdiff_subset |>.mono_right Set.sdiff_subset⟩

/-- Vertices $u, v \notin C$ separated by $C$ in $G$ are not adjacent in $G$. -/
lemma not_adj_of_separates_singleton {u v : V} {C : Set V} (hu : u ∉ C) (hv : v ∉ C)
    (hsep : G.SetSeparates {u} {v} C) : ¬ G.Adj u v := fun hadj ↦ by
  obtain ⟨w, hw, hwC⟩ := hsep (Set.mem_singleton u) (Set.mem_singleton v) hadj.toWalk
  simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
  exact hw.elim (fun h ↦ hu (h ▸ hwC)) fun h ↦ hv (h ▸ hwC)

/-- For $u, v \notin C$, `G.SetSeparates {u} {v} C` coincides with `G.IsVertexSep u v C`. -/
lemma separates_singleton_iff_isVertexSep {u v : V} {C : Set V} (hu : u ∉ C) (hv : v ∉ C) :
    G.SetSeparates {u} {v} C ↔ G.IsVertexSep u v C := by simp [hu, hv]

/-- For $u, v \notin C$, $C$ separates $\{u\}$ and $\{v\}$ iff they are disconnected outside $C$. -/
theorem separates_singleton_iff_not_reachable_induce_compl {u v : V} {C : Set V} (hu : u ∉ C)
    (hv : v ∉ C) : G.SetSeparates {u} {v} C ↔ ¬ (G.induce Cᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [separates_singleton_iff_isVertexSep hu hv, isVertexSep_iff_not_reachable_induce_compl]
  exact ⟨fun ⟨_, _, hn⟩ ↦ hn, fun hn ↦ ⟨hu, hv, hn⟩⟩

private lemma exists_prefix_first_mem {a b : V} (S : Set V) (p : G.Walk a b)
    (hp : ∃ w ∈ p.support, w ∈ S) : ∃ (u : V) (q : G.Walk a u), u ∈ S ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧ ∀ z ∈ q.support, z ≠ u → z ∉ S := by
  induction p with
  | nil => obtain ⟨w, hw, hwS⟩ := hp; rw [Walk.support_nil, List.mem_singleton] at hw; subst hw
           exact ⟨_, .nil, hwS, fun _ hz ↦ hz, by simp⟩
  | @cons x y b hadj r ih =>
    by_cases hxS : x ∈ S
    · exact ⟨x, .nil, hxS, fun z hz ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact Walk.start_mem_support _,
        by simp⟩
    · obtain ⟨w, hw, hwS⟩ := hp; rw [Walk.support_cons, List.mem_cons] at hw
      obtain ⟨u, q, huS, hqp, hqS⟩ := ih ⟨w, hw.resolve_left fun h ↦ hxS (h ▸ hwS), hwS⟩
      refine ⟨u, .cons hadj q, huS, fun z hz ↦ ?_, fun z hz hzu ↦ ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hz ⊢; exact hz.imp_right (hqp z)
      · rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h hzS ↦ hxS (h ▸ hzS)) fun h ↦ hqS z h hzu

/-- Combinatorial vertex separation in any simple graph $G$ forms a compositional graphoid. -/
theorem isCompositionalGraphoid_separates (G : SimpleGraph V) :
    ProbabilityTheory.IsCompositionalGraphoid G.SetSeparates := by
  refine ⟨⟨⟨separates_empty_right, fun _ _ _ h ↦ h.symm,
    fun _ _ _ _ h ↦ h.mono_right Set.subset_union_left,
    fun _ _ _ _ h ↦ (h.mono_right Set.subset_union_left).mono_sep Set.subset_union_left, ?_⟩,
    ?_⟩, fun _ _ _ _ hAB hAD _ ha _ hx p ↦ hx.elim (hAB ha · p) (hAD ha · p)⟩
  · intro A B D C hAB hAD a ha x hx p; refine hx.elim (hAB ha · p) fun hxD ↦ ?_
    obtain ⟨w, hw, hwB | hwC⟩ := hAD ha hxD p
    · classical
      obtain ⟨v, hv, hvC⟩ := hAB ha hwB (p.takeUntil w hw)
      exact ⟨v, p.support_takeUntil_subset_support hw hv, hvC⟩
    · exact ⟨w, hw, hwC⟩
  · intro A B D C hBD hAB hAD a ha x hx p
    obtain ⟨u, q, huB | huD, hqp, hqfirst⟩ :=
      exists_prefix_first_mem (B ∪ D) p ⟨x, p.end_mem_support, hx⟩
    · obtain ⟨v, hvq, hvC | hvD⟩ := hAB ha huB q
      · exact ⟨v, hqp v hvq, hvC⟩
      · exact (by_cases (fun h : v = u ↦ Set.disjoint_left.mp hBD huB (h ▸ hvD))
          fun h ↦ hqfirst v hvq h (Or.inr hvD)).elim
    · obtain ⟨v, hvq, hvC | hvB⟩ := hAD ha huD q
      · exact ⟨v, hqp v hvq, hvC⟩
      · exact (by_cases (fun h : v = u ↦ Set.disjoint_left.mp hBD (h ▸ hvB) huD)
          fun h ↦ hqfirst v hvq h (Or.inl hvB)).elim

/-- Undirected vertex separation in $G$ is a graphoid on $V$. -/
lemma isGraphoid_separates (G : SimpleGraph V) : ProbabilityTheory.IsGraphoid G.SetSeparates :=
  (isCompositionalGraphoid_separates G).isGraphoid

/-- Undirected vertex separation in $G$ is a semi-graphoid on $V$. -/
lemma isSemiGraphoid_separates (G : SimpleGraph V) :
    ProbabilityTheory.IsSemiGraphoid G.SetSeparates :=
  (isCompositionalGraphoid_separates G).isSemiGraphoid
end VertexSeparation
end SimpleGraph
/-! ### 3. Unconditional Measure-Theoretic Contraction and Dawid's Semi-Graphoid Theorem -/
namespace ProbabilityTheory
section SubsigmaCondIndep
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Conditional independence of sub-$\sigma$-algebras $m_1$ and $m_2$ given $m'$ under $\mu$,
defined via indicator conditional expectations without `[StandardBorelSpace Ω]`. -/
def SubsigmaCondIndep (m' m₁ m₂ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) : Prop :=
  ∀ ⦃t₁⦄, MeasurableSet[m₁] t₁ → ∀ ⦃t₂⦄, MeasurableSet[m₂] t₂ →
    μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
      μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']

/-- Definitional equality for `SubsigmaCondIndep`. -/
lemma subsigmaCondIndep_def (m' m₁ m₂ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) :
    SubsigmaCondIndep m' m₁ m₂ μ = (∀ ⦃t₁⦄, MeasurableSet[m₁] t₁ → ∀ ⦃t₂⦄, MeasurableSet[m₂] t₂ →
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']) := rfl

/-- Indicator conditional-expectation characterization of `SubsigmaCondIndep`. -/
@[simp, grind =] lemma subsigmaCondIndep_iff {m' m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ ∀ ⦃t₁⦄, MeasurableSet[m₁] t₁ → ∀ ⦃t₂⦄, MeasurableSet[m₂] t₂ →
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] := Iff.rfl

/-- Symmetry of `SubsigmaCondIndep` in its two conditioned sub-$\sigma$-algebras. -/
@[symm] lemma SubsigmaCondIndep.symm {m' m₁ m₂} {μ : @Measure Ω mΩ}
    (h : SubsigmaCondIndep m' m₁ m₂ μ) : SubsigmaCondIndep m' m₂ m₁ μ := fun _ ht₂ _ ht₁ ↦ by
  rw [Set.inter_comm]; exact (h ht₁ ht₂).trans (Filter.EventuallyEq.of_eq (mul_comm _ _))

/-- Equivalence form of symmetry for `SubsigmaCondIndep`. -/
lemma subsigmaCondIndep_comm {m' m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ SubsigmaCondIndep m' m₂ m₁ μ :=
  ⟨SubsigmaCondIndep.symm, SubsigmaCondIndep.symm⟩

/-- Left monotonicity of `SubsigmaCondIndep` under coarsening the first sub-$\sigma$-algebra. -/
lemma SubsigmaCondIndep.mono_left {m' m₁ m₁' m₂} {μ : @Measure Ω mΩ}
    (h : SubsigmaCondIndep m' m₁ m₂ μ) (hle : m₁' ≤ m₁) : SubsigmaCondIndep m' m₁' m₂ μ :=
  fun _ ht₁ _ ht₂ ↦ h (hle _ ht₁) ht₂

/-- Right monotonicity of `SubsigmaCondIndep` under coarsening the second sub-$\sigma$-algebra. -/
lemma SubsigmaCondIndep.mono_right {m' m₁ m₂ m₂'} {μ : @Measure Ω mΩ}
    (h : SubsigmaCondIndep m' m₁ m₂ μ) (hle : m₂' ≤ m₂) : SubsigmaCondIndep m' m₁ m₂' μ :=
  fun _ ht₁ _ ht₂ ↦ h ht₁ (hle _ ht₂)

private lemma mul_indicator_one_eq_indicator (s : Set Ω) (φ : Ω → ℝ) :
    φ * s.indicator (fun _ ↦ (1 : ℝ)) = s.indicator φ := by
  funext ω; rw [Pi.mul_apply, ← Set.indicator_mul_right]; simp

/-- Any sub-$\sigma$-algebra $m_1$ is conditionally independent of $\bot$ given $m' \le m_\Omega$
under a finite measure $\mu$. -/
lemma subsigmaCondIndep_bot_right (m' m₁ : MeasurableSpace Ω) {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) : SubsigmaCondIndep m' m₁ ⊥ μ := fun _ _ t₂ ht₂ ↦ by
  rcases MeasurableSpace.measurableSet_bot_iff.mp ht₂ with rfl | rfl
  · simp only [Set.inter_empty, Set.indicator_empty]
    have h0 : μ[(0 : Ω → ℝ) | m'] = 0 := condExp_zero
    filter_upwards with ω; change μ[(0 : Ω → ℝ) | m'] ω = _ * μ[(0 : Ω → ℝ) | m'] ω; simp [h0]
  · simp only [Set.inter_univ, Set.indicator_univ, condExp_const hm' (1 : ℝ)]
    filter_upwards with ω; simp

/-- The trivial $\sigma$-algebra $\bot$ is conditionally independent of any $m_2$ given
$m' \le m_\Omega$ under a finite measure $\mu$. -/
lemma subsigmaCondIndep_bot_left (m' m₂) {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) :
    SubsigmaCondIndep m' ⊥ m₂ μ := (subsigmaCondIndep_bot_right m' m₂ hm').symm

/-- Left reflexivity: $m_1 \le m' \le m_\Omega$ and $m_2 \le m_\Omega$ imply
`SubsigmaCondIndep m' m₁ m₂ μ` for a finite measure $\mu$. -/
lemma subsigmaCondIndep_of_le_left {m' m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ m') (hm₂ : m₂ ≤ mΩ) :
    SubsigmaCondIndep m' m₁ m₂ μ := fun t₁ ht₁ t₂ ht₂ ↦ by
  have hf₁ : StronglyMeasurable[m'] (t₁.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator (hm₁ _ ht₁)
  have hp : (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) =
      t₁.indicator (fun _ ↦ (1 : ℝ)) * t₂.indicator (fun _ ↦ (1 : ℝ)) := Set.inter_indicator_one
  rw [hp, condExp_of_stronglyMeasurable hm' hf₁
    ((integrable_const 1).indicator (hm' _ (hm₁ _ ht₁)))]
  exact condExp_mul_of_stronglyMeasurable_left hf₁ (hp ▸ (integrable_const 1).indicator
    ((hm' _ (hm₁ _ ht₁)).inter (hm₂ _ ht₂))) ((integrable_const 1).indicator (hm₂ _ ht₂))

/-- Right reflexivity: $m_2 \le m' \le m_\Omega$ and $m_1 \le m_\Omega$ imply
`SubsigmaCondIndep m' m₁ m₂ μ` for a finite measure $\mu$. -/
lemma subsigmaCondIndep_of_le_right {m' m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ m') :
    SubsigmaCondIndep m' m₁ m₂ μ := (subsigmaCondIndep_of_le_left hm' hm₂ hm₁).symm

/-- On a standard Borel space, `SubsigmaCondIndep` coincides with Mathlib's `CondIndep`. -/
theorem subsigmaCondIndep_iff_condIndep [StandardBorelSpace Ω] {m' m₁ m₂ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ CondIndep m' m₁ m₂ hm' μ := by
  rw [condIndep_iff m' m₁ m₂ hm' hm₁ hm₂ μ, subsigmaCondIndep_iff]
  exact ⟨fun h t₁ t₂ ht₁ ht₂ ↦ h ht₁ ht₂, fun h t₁ ht₁ t₂ ht₂ ↦ h t₁ t₂ ht₁ ht₂⟩

private lemma setIntegral_condExp_indicator_eq_of_measurableSet_sup {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    (hm₂ : m₂ ≤ mΩ) (hCI : SubsigmaCondIndep m' m₁ m₂ μ) {t₁ : Set Ω} (ht₁ : MeasurableSet[m₁] t₁)
    {s : Set Ω} (hs : MeasurableSet[m₂ ⊔ m'] s) : ∫ x in s, (μ[t₁.indicator (fun _ ↦ (1 : ℝ)) |
      m']) x ∂μ = ∫ x in s, t₁.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  set f : Ω → ℝ := t₁.indicator (fun _ ↦ (1 : ℝ)); have hm_le : m₂ ⊔ m' ≤ mΩ := sup_le hm₂ hm'
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hm₁ _ ht₁)
  refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ ∫ x in s, (μ[f | m']) x ∂μ =
    ∫ x in s, f x ∂μ) (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₂ m')
    (MeasurableSpace.isPiSystem_inter_measurableSet m₂ m') (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨t₂, t', ht₂, ht', rfl⟩; set gB : Ω → ℝ := t₂.indicator (fun _ ↦ (1 : ℝ)) with hgB
    have hint_ceg : Integrable (μ[f | m'] * gB) μ := by
      rw [hgB, mul_indicator_one_eq_indicator]; exact integrable_condExp.indicator (hm₂ _ ht₂)
    have hfg : f * gB = (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := Set.inter_indicator_one.symm
    have h_pull := condExp_mul_of_aestronglyMeasurable_left (stronglyMeasurable_condExp (μ := μ)
      (m := m') (f := f)).aestronglyMeasurable hint_ceg ((integrable_const 1).indicator (hm₂ _ ht₂))
    have hrect : ∀ φ : Ω → ℝ, ∫ x in t₂ ∩ t', φ x ∂μ = ∫ x in t', (φ * gB) x ∂μ := fun φ ↦ by
      rw [hgB, mul_indicator_one_eq_indicator, setIntegral_indicator (hm₂ _ ht₂), Set.inter_comm]
    calc ∫ x in t₂ ∩ t', (μ[f | m']) x ∂μ = ∫ x in t', (μ[f | m'] * gB) x ∂μ := hrect _
      _ = ∫ x in t', μ[μ[f | m'] * gB | m'] x ∂μ := (setIntegral_condExp hm' hint_ceg ht').symm
      _ = ∫ x in t', μ[f * gB | m'] x ∂μ := setIntegral_congr_ae (hm' _ ht') <| by
            filter_upwards [h_pull, hfg.symm ▸ hCI ht₁ ht₂] with x h1 h2 _; rw [h1, h2]
      _ = ∫ x in t', (f * gB) x ∂μ := setIntegral_condExp hm'
            (hfg.symm ▸ (integrable_const 1).indicator ((hm₁ _ ht₁).inter (hm₂ _ ht₂))) ht'
      _ = ∫ x in t₂ ∩ t', f x ∂μ := (hrect f).symm
  · intro t htm _; linarith [integral_add_compl₀ (hm_le _ htm).nullMeasurableSet
        (integrable_condExp : Integrable (μ[f | m']) μ),
      integral_add_compl₀ (hm_le _ htm).nullMeasurableSet hf_int,
      (integral_condExp hm' : ∫ x, (μ[f | m']) x ∂μ = ∫ x, f x ∂μ)]
  · intro ts hdisj htm hi
    exact (hasSum_integral_iUnion (fun i ↦ hm_le _ (htm i)) hdisj
      (integrable_condExp : Integrable (μ[f | m']) μ).integrableOn).unique
      ((funext hi : (fun i ↦ ∫ x in ts i, (μ[f | m']) x ∂μ) = fun i ↦ ∫ x in ts i, f x ∂μ) ▸
        hasSum_integral_iUnion (fun i ↦ hm_le _ (htm i)) hdisj hf_int.integrableOn)

/-- Indicator conditional-expectation projection characterization on any finite measure space. -/
theorem subsigmaCondIndep_iff_condExp_indicator_eq {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ ∀ ⦃t₁⦄, MeasurableSet[m₁] t₁ →
      μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m₂ ⊔ m'] =ᵐ[μ] μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] := by
  refine ⟨fun hCI t₁ ht₁ ↦ (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hm₂ hm')
      ((integrable_const 1).indicator (hm₁ _ ht₁)) (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun s hs _ ↦ setIntegral_condExp_indicator_eq_of_measurableSet_sup hm' hm₁ hm₂ hCI ht₁ hs)
      (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_right)).symm,
    fun hProj ↦ SubsigmaCondIndep.symm fun t₂ ht₂ t₁ ht₁ ↦ ?_⟩
  set f₂ : Ω → ℝ := t₂.indicator (fun _ ↦ (1 : ℝ)) with hf₂
  set f₁ : Ω → ℝ := t₁.indicator (fun _ ↦ (1 : ℝ))
  have hf₂₁ : f₂ * f₁ = (t₂ ∩ t₁).indicator (fun _ ↦ (1 : ℝ)) := Set.inter_indicator_one.symm
  have hf₂₁_int : Integrable (f₂ * f₁) μ :=
    hf₂₁.symm ▸ (integrable_const 1).indicator ((hm₂ _ ht₂).inter (hm₁ _ ht₁))
  have h_tower : μ[f₂ * f₁ | m'] =ᵐ[μ] μ[μ[f₂ * f₁ | m₂ ⊔ m'] | m'] :=
    (condExp_condExp_of_le (μ := μ) (hm₁₂ := le_sup_right) (hm₂ := sup_le hm₂ hm')
      (f := f₂ * f₁)).symm
  have h_mid : μ[f₂ * f₁ | m₂ ⊔ m'] =ᵐ[μ] f₂ * μ[f₁ | m'] :=
    (condExp_mul_of_aestronglyMeasurable_left (μ := μ) (m := m₂ ⊔ m')
      ((stronglyMeasurable_const.indicator ht₂).aestronglyMeasurable.mono le_sup_left) hf₂₁_int
      ((integrable_const 1).indicator (hm₁ _ ht₁))).trans <|
        Filter.EventuallyEq.mul .rfl (hProj ht₁)
  have hf₂_ce : Integrable (f₂ * μ[f₁ | m']) μ := by
    rw [hf₂, mul_comm, mul_indicator_one_eq_indicator]
    exact (integrable_condExp (μ := μ) (m := m') (f := f₁)).indicator (hm₂ _ ht₂)
  exact hf₂₁ ▸ h_tower.trans ((condExp_congr_ae h_mid).trans <|
    condExp_mul_of_aestronglyMeasurable_right (stronglyMeasurable_condExp (μ := μ) (m := m')
      (f := f₁)).aestronglyMeasurable hf₂_ce ((integrable_const 1).indicator (hm₂ _ ht₂)))

/-- Measure-theoretic weak union on an arbitrary finite measure space. -/
theorem SubsigmaCondIndep.weak_union_sup {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ m₃ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm₃ : m₃ ≤ mΩ) (h : SubsigmaCondIndep m' m₁ (m₂ ⊔ m₃) μ) :
    SubsigmaCondIndep (m' ⊔ m₃) m₁ m₂ μ := by
  rw [subsigmaCondIndep_iff_condExp_indicator_eq (sup_le hm' hm₃) hm₁ hm₂]; intro t₁ ht₁
  have hproj := (subsigmaCondIndep_iff_condExp_indicator_eq hm' hm₁ (sup_le hm₂ hm₃)).mp h ht₁
  rw [show m₂ ⊔ (m' ⊔ m₃) = (m₂ ⊔ m₃) ⊔ m' by ac_rfl]
  exact hproj.trans (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le le_sup_left
    (sup_le le_sup_right (le_sup_right.trans le_sup_left)) (sup_le (sup_le hm₂ hm₃) hm') hproj).symm

/-- Sub-$\sigma$-algebra contraction on any finite measure space. -/
theorem SubsigmaCondIndep.sup_right {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ m₃ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm₃ : m₃ ≤ mΩ) (h₁₂ : SubsigmaCondIndep m' m₁ m₂ μ)
    (h₁₃ : SubsigmaCondIndep (m₂ ⊔ m') m₁ m₃ μ) : SubsigmaCondIndep m' m₁ (m₂ ⊔ m₃) μ := by
  rw [subsigmaCondIndep_iff_condExp_indicator_eq hm' hm₁ (sup_le hm₂ hm₃)]; intro t₁ ht₁
  rw [show (m₂ ⊔ m₃) ⊔ m' = m₃ ⊔ (m₂ ⊔ m') by ac_rfl]
  exact ((subsigmaCondIndep_iff_condExp_indicator_eq (sup_le hm₂ hm') hm₁ hm₃).mp h₁₃ ht₁).trans
    ((subsigmaCondIndep_iff_condExp_indicator_eq hm' hm₁ hm₂).mp h₁₂ ht₁)

/-- Left sub-$\sigma$-algebra contraction on any finite measure space. -/
theorem SubsigmaCondIndep.sup_left {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ m₃ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm₃ : m₃ ≤ mΩ) (h₁₃ : SubsigmaCondIndep m' m₁ m₃ μ)
    (h₂₃ : SubsigmaCondIndep (m₁ ⊔ m') m₂ m₃ μ) : SubsigmaCondIndep m' (m₁ ⊔ m₂) m₃ μ :=
  (SubsigmaCondIndep.sup_right hm' hm₃ hm₁ hm₂ h₁₃.symm h₂₃.symm).symm

/-- Standard-Borel specialization of sub-$\sigma$-algebra contraction for `CondIndep`. -/
theorem CondIndep.sup_right [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ m₃ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm₃ : m₃ ≤ mΩ) (h₁₂ : CondIndep m' m₁ m₂ hm' μ)
    (h₁₃ : CondIndep (m₂ ⊔ m') m₁ m₃ (sup_le hm₂ hm') μ) : CondIndep m' m₁ (m₂ ⊔ m₃) hm' μ :=
  (subsigmaCondIndep_iff_condIndep hm' hm₁ (sup_le hm₂ hm₃)).mp <| SubsigmaCondIndep.sup_right hm'
    hm₁ hm₂ hm₃ ((subsigmaCondIndep_iff_condIndep hm' hm₁ hm₂).mpr h₁₂)
    ((subsigmaCondIndep_iff_condIndep (sup_le hm₂ hm') hm₁ hm₃).mpr h₁₃)
end SubsigmaCondIndep
/-- The block sub-$\sigma$-algebra over `S ∪ T` is the supremum of those over `S` and `T`. -/
lemma blockSigma_union {Ω V : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (X : ∀ v, Ω → α v) (S T : Set V) : blockSigma X (S ∪ T) = blockSigma X S ⊔ blockSigma X T := by
  simp only [blockSigma_def, iSup_union]
section BlockCondIndep
variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
/-- Block conditional independence $I_{X, \mu}(A, B, C)$ under $\mu$. -/
def blockCondIndep (X : ∀ v, Ω → α v) (μ : Measure Ω) (A B C : Set V) : Prop :=
  SubsigmaCondIndep (blockSigma X C) (blockSigma X A) (blockSigma X B) μ

/-- Definitional equality for `blockCondIndep`. -/
lemma blockCondIndep_def (X : ∀ v, Ω → α v) (μ : Measure Ω) (A B C : Set V) : blockCondIndep X μ
    A B C = SubsigmaCondIndep (blockSigma X C) (blockSigma X A) (blockSigma X B) μ := rfl

/-- Sub-$\sigma$-algebra characterization of `blockCondIndep`. -/
@[simp, grind =] lemma blockCondIndep_iff {X : ∀ v, Ω → α v} {μ : Measure Ω} {A B C : Set V} :
    blockCondIndep X μ A B C ↔
      SubsigmaCondIndep (blockSigma X C) (blockSigma X A) (blockSigma X B) μ := Iff.rfl

/-- Bridge from `ProbabilityTheory.blockCondIndep` to Mathlib's `ProbabilityTheory.CondIndep`. -/
theorem blockCondIndep_iff_condIndep [StandardBorelSpace Ω] {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : ∀ v, Measurable (X v)) (A B C : Set V) :
    blockCondIndep X μ A B C ↔ CondIndep (blockSigma X C) (blockSigma X A) (blockSigma X B)
      (blockSigma_le C fun v _ ↦ hX v) μ :=
  subsigmaCondIndep_iff_condIndep (blockSigma_le C fun v _ ↦ hX v)
    (blockSigma_le A fun v _ ↦ hX v) (blockSigma_le B fun v _ ↦ hX v)
section BlockFiniteMeasure
variable {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsFiniteMeasure μ]
/-- Reflexivity on the left: $A \subseteq C$ implies $I_{X, \mu}(A, B, C)$. -/
theorem blockCondIndep_of_subset_left (hX : ∀ v, Measurable (X v)) {A B C : Set V} (hAC : A ⊆ C) :
    blockCondIndep X μ A B C := subsigmaCondIndep_of_le_left (blockSigma_le C fun v _ ↦ hX v)
  (blockSigma_mono hAC) (blockSigma_le B fun v _ ↦ hX v)

/-- Reflexivity on the right: $B \subseteq C$ implies $I_{X, \mu}(A, B, C)$. -/
theorem blockCondIndep_of_subset_right (hX : ∀ v, Measurable (X v)) {A B C : Set V} (hBC : B ⊆ C) :
    blockCondIndep X μ A B C := subsigmaCondIndep_of_le_right (blockSigma_le C fun v _ ↦ hX v)
  (blockSigma_le A fun v _ ↦ hX v) (blockSigma_mono hBC)

/-- Dawid's semi-graphoid theorem for block coordinate sub-$\sigma$-algebras. -/
theorem isSemiGraphoid_blockCondIndep (hX : ∀ v, Measurable (X v)) :
    IsSemiGraphoid (blockCondIndep X μ) := by
  have hle : ∀ S, blockSigma X S ≤ mΩ := fun S ↦ blockSigma_le S fun v _ ↦ hX v
  refine ⟨fun A C ↦ ?_, fun _ _ _ h ↦ h.symm, fun _ _ _ _ h ↦
    h.mono_right (blockSigma_mono Set.subset_union_left), fun _ _ _ _ h ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · rw [blockCondIndep_iff, blockSigma_empty]; exact subsigmaCondIndep_bot_right _ _ (hle C)
  · rw [blockCondIndep_iff, blockSigma_union] at h ⊢
    exact h.weak_union_sup (hle _) (hle _) (hle _) (hle _)
  · intro h₁ h₂; rw [blockCondIndep_iff, blockSigma_union] at h₂ ⊢
    exact SubsigmaCondIndep.sup_right (hle _) (hle _) (hle _) (hle _) h₁ h₂

/-- Removing `C` from the left argument leaves `blockCondIndep X μ` unchanged. -/
theorem blockCondIndep_sdiff_left_iff (hX : ∀ v, Measurable (X v)) (A B C : Set V) :
    blockCondIndep X μ (A \ C) B C ↔ blockCondIndep X μ A B C := by
  have hsemi := isSemiGraphoid_blockCondIndep (μ := μ) hX
  refine ⟨fun h ↦ ?_, fun h ↦ hsemi.mono_left Set.sdiff_subset h⟩
  have hrefl : blockCondIndep X μ (A ∩ C) B ((A \ C) ∪ C) :=
    blockCondIndep_of_subset_left hX (Set.inter_subset_right.trans Set.subset_union_right)
  simpa [Set.sdiff_union_inter] using hsemi.symm (hsemi.contraction h.symm hrefl.symm)

/-- Removing `C` from the right argument leaves `blockCondIndep X μ` unchanged. -/
theorem blockCondIndep_sdiff_right_iff (hX : ∀ v, Measurable (X v)) (A B C : Set V) :
    blockCondIndep X μ A (B \ C) C ↔ blockCondIndep X μ A B C := by
  have hsemi := isSemiGraphoid_blockCondIndep (μ := μ) hX
  exact ⟨fun h ↦ hsemi.symm ((blockCondIndep_sdiff_left_iff hX B A C).mp (hsemi.symm h)),
    fun h ↦ hsemi.mono_right Set.sdiff_subset h⟩
end BlockFiniteMeasure
end BlockCondIndep
/-! ### 4. Discrete Product Spaces, Marginals, Strict-Positivity Graphoid, and Counterexamples -/
section DiscreteConfigs
variable {V β : Type*} {α : V → Type*}
/-- Patched configuration agreeing with $x$ on $A \subseteq V$ and with $x_0$ on $V \setminus A$. -/
noncomputable def patchConfig (A : Set V) (x x₀ : ∀ v, α v) (v : V) : α v := by
  classical exact if v ∈ A then x v else x₀ v

/-- Definitional equality for `patchConfig`. -/
lemma patchConfig_def (A : Set V) (x x₀ : ∀ v, α v) :
    patchConfig A x x₀ = fun v ↦ by classical exact if v ∈ A then x v else x₀ v := rfl

/-- On coordinates `v ∈ A`, `patchConfig A x x₀ v` equals `x v`. -/
@[simp, grind =] lemma patchConfig_of_mem {A : Set V} (x x₀ : ∀ v, α v) {v : V} (hv : v ∈ A) :
    patchConfig A x x₀ v = x v := by dsimp only [patchConfig]; simp [hv]

/-- On coordinates `v ∉ A`, `patchConfig A x x₀ v` equals `x₀ v`. -/
@[simp, grind =] lemma patchConfig_of_notMem {A : Set V} (x x₀ : ∀ v, α v) {v : V} (hv : v ∉ A) :
    patchConfig A x x₀ v = x₀ v := by dsimp only [patchConfig]; simp [hv]

/-- Patching on `∅` returns the base configuration `x₀`. -/
@[simp] lemma patchConfig_empty (x x₀ : ∀ v, α v) : patchConfig ∅ x x₀ = x₀ := by ext; simp

/-- Patching on `Set.univ` returns `x`. -/
@[simp] lemma patchConfig_univ (x x₀ : ∀ v, α v) : patchConfig Set.univ x x₀ = x := by ext; simp

/-- Patching `x` with itself leaves `x` unchanged. -/
@[simp] lemma patchConfig_self (A : Set V) (x : ∀ v, α v) : patchConfig A x x = x :=
  funext fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]

/-- If `φ` depends only on `A` and only on `B`, then `φ` depends only on `A ∩ B`. -/
lemma _root_.DependsOn.inter {φ : (∀ v, α v) → β} {A B : Set V} (hA : DependsOn φ A)
    (hB : DependsOn φ B) : DependsOn φ (A ∩ B) := fun x y hxy ↦
  (hA fun _ hv ↦ (patchConfig_of_mem x y hv).symm).trans <| hB fun v hvB ↦ by
    by_cases hvA : v ∈ A
    · rw [patchConfig_of_mem x y hvA, hxy v ⟨hvA, hvB⟩]
    · exact patchConfig_of_notMem x y hvA
end DiscreteConfigs
section DiscreteMarginals
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
/-- Marginal sum $p_S(x) = \sum_{y : y|_S = x|_S} p(y)$ over the cylinder fiber of $x$ on $S$. -/
noncomputable def cylinderMarginal (p : (∀ v, α v) → ℝ) (S : Set V) (x : ∀ v, α v) : ℝ := by
  classical exact ∑ y : ∀ v, α v, (if ∀ v ∈ S, y v = x v then 1 else 0) * p y

/-- Definitional equality for `cylinderMarginal`. -/
lemma cylinderMarginal_def (p : (∀ v, α v) → ℝ) (S : Set V) (x : ∀ v, α v) :
    cylinderMarginal p S x =
      (by classical exact ∑ y : ∀ v, α v, (if ∀ v ∈ S, y v = x v then 1 else 0) * p y) := rfl

/-- Decidable finite-sum formula for `cylinderMarginal p S x` over the cylinder fiber of `x`. -/
lemma cylinderMarginal_eq_sum [DecidableEq V] [∀ v, DecidableEq (α v)] (p : (∀ v, α v) → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (x : ∀ v, α v) :
    cylinderMarginal p S x = ∑ y : ∀ v, α v, if ∀ v ∈ S, y v = x v then p y else 0 := by
  dsimp only [cylinderMarginal]; refine (congrArg (fun i : Fintype (∀ v, α v) ↦
    @Finset.sum _ ℝ _ (@Finset.univ _ i) _) (Subsingleton.elim _ Pi.instFintype)).trans
    (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)

/-- The empty-set cylinder marginal `cylinderMarginal p ∅ x` equals the total sum `∑ y, p y`. -/
@[simp] lemma cylinderMarginal_empty [Fintype (∀ v, α v)] (p : (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    cylinderMarginal p ∅ x = ∑ y : ∀ v, α v, p y := by
  dsimp only [cylinderMarginal]; simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte, one_mul]
  exact congrArg (fun i ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) p) (Subsingleton.elim _ _)

/-- The full-set cylinder marginal `cylinderMarginal p Set.univ x` recovers `p x`. -/
@[simp] lemma cylinderMarginal_univ (p : (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    cylinderMarginal p Set.univ x = p x := by
  classical
  rw [cylinderMarginal_eq_sum, Finset.sum_eq_single x]; exacts [by simp,
    fun _ _ hyx ↦ ite_eq_right (fun h ↦ hyx (funext fun v ↦ h v trivial)),
    fun hmem ↦ (hmem (Finset.mem_univ x)).elim]

/-- The cylinder marginal `cylinderMarginal p S` depends only on coordinates in `S`. -/
lemma dependsOn_cylinderMarginal (p : (∀ v, α v) → ℝ) (S : Set V) :
    DependsOn (cylinderMarginal p S) S := fun _ _ hx ↦ by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦
    ite_congr (propext <| forall₂_congr fun v hv ↦ by rw [hx v hv]) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If `p` is pointwise nonnegative, then `cylinderMarginal p S x` is nonnegative. -/
lemma cylinderMarginal_nonneg {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Set V)
    (x : ∀ v, α v) : 0 ≤ cylinderMarginal p S x := by
  classical
  rw [cylinderMarginal_eq_sum]; refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs; exacts [hp y, le_rfl]

/-- For pointwise nonnegative `p`, `cylinderMarginal p` is antitone in the coordinate set `S`. -/
lemma cylinderMarginal_mono_subset {p : (∀ v, α v) → ℝ} (hp : ∀ x, 0 ≤ p x) {S T : Set V}
    (hST : S ⊆ T) (x : ∀ v, α v) : cylinderMarginal p T x ≤ cylinderMarginal p S x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hT : ∀ v ∈ T, y v = x v
  · rw [ite_eq_left hT, ite_eq_left fun v hv ↦ hT v (hST hv)]
  · rw [ite_eq_right hT]; split_ifs; exacts [hp y, le_rfl]
end DiscreteMarginals
section DiscreteCondIndep
variable {V : Type*} {α : V → Type*} [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
/-- Discrete probability measure $\mu_p$ on $\prod_{v \in V} \alpha_v$ equipped with $\top$. -/
noncomputable def configMeasure (hp : IsProbDist p) : @Measure (∀ v, α v) ⊤ :=
  @PMF.toMeasure (∀ v, α v) ⊤ hp.toPMF

/-- Definitional equality for `configMeasure`. -/
lemma configMeasure_def (hp : IsProbDist p) : configMeasure hp = @PMF.toMeasure _ ⊤ hp.toPMF := rfl

/-- Coordinate-projection conditional independence $I_{\pi, \mu_p}(A, B, C)$ under $p$. -/
def configCondIndep (hp : IsProbDist p) (A B C : Set V) : Prop :=
  @blockCondIndep (∀ v, α v) V ⊤ α (fun _ ↦ ⊤) (fun v x ↦ x v) (configMeasure hp) A B C

/-- Definitional equality for `configCondIndep`. -/
lemma configCondIndep_def (hp : IsProbDist p) (A B C : Set V) : configCondIndep hp A B C =
    @blockCondIndep (∀ v, α v) V ⊤ α (fun _ ↦ ⊤) (fun v x ↦ x v) (configMeasure hp) A B C := rfl

/-- Block-conditional-independence characterization of `configCondIndep`. -/
@[simp, grind =] lemma configCondIndep_iff {hp : IsProbDist p} {A B C} : configCondIndep hp A B C ↔
    @blockCondIndep (∀ v, α v) V ⊤ α (fun _ ↦ ⊤) (fun v x ↦ x v) (configMeasure hp) A B C := Iff.rfl

/-- For any finite probability distribution $p$, `configCondIndep hp` is a semi-graphoid on $V$. -/
theorem isSemiGraphoid_configCondIndep (hp : IsProbDist p) :
    IsSemiGraphoid (configCondIndep hp) := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤; let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := PMF.toMeasure.isProbabilityMeasure _
  exact isSemiGraphoid_blockCondIndep (μ := configMeasure hp) fun _ _ _ ↦ trivial

private lemma apply_eq_of_ae_eq_configMeasure (hp : IsProbDist p) {β : Type*} {f g : (∀ v, α v) → β}
    (hfg : f =ᵐ[configMeasure hp] g) {x : ∀ v, α v} (hx : 0 < p x) : f x = g x := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤; by_contra hne
  have hle := (measure_mono (Set.singleton_subset_iff.mpr hne)).trans_eq
    (hfg : configMeasure hp {y | f y ≠ g y} = 0)
  have hsing : configMeasure hp {x} = ENNReal.ofReal (p x) := by
    simpa [configMeasure] using PMF.toMeasure_apply_singleton hp.toPMF x trivial
  rw [hsing, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle; linarith
end DiscreteCondIndep
private lemma discrete_eq_top {X : Type*} [mX : MeasurableSpace X] [DiscreteMeasurableSpace X] :
    mX = ⊤ := le_antisymm le_top fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet s

/-- Bridge to `blockCondIndep` when each $\alpha_v$ carries a discrete measurable space. -/
lemma configCondIndep_iff_blockCondIndep {V : Type*} [Countable V] {α : V → Type*}
    [mα : ∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)] [Fintype (∀ v, α v)]
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (A B C : Set V) : configCondIndep hp A B C ↔
      blockCondIndep (fun v (x : ∀ w, α w) ↦ x v) hp.toPMF.toMeasure A B C := by
  have hmα : mα = fun _ ↦ ⊤ := funext fun _ ↦ discrete_eq_top; subst hmα
  have hpi : (@MeasurableSpace.pi V α fun _ ↦ ⊤) = (⊤ : MeasurableSpace (∀ v, α v)) := by
    let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
    have _ : ∀ v, MeasurableSingletonClass (α v) := fun _ ↦ inferInstance
    have _ : MeasurableSingletonClass (∀ v, α v) := inferInstance
    have _ : DiscreteMeasurableSpace (∀ v, α v) := inferInstance; exact discrete_eq_top
  change configCondIndep hp A B C ↔ @blockCondIndep (∀ v, α v) V (@MeasurableSpace.pi V α
    fun _ ↦ ⊤) α (fun _ ↦ ⊤) (fun v x ↦ x v)
    (@PMF.toMeasure (∀ v, α v) (@MeasurableSpace.pi V α fun _ ↦ ⊤) hp.toPMF) A B C
  rw [hpi, configCondIndep_def, configMeasure_def]
section DiscreteBlockSigma
variable {V : Type*} [Finite V] {α : V → Type*} [∀ v, Finite (α v)]
private lemma blockSigma_coord_eq_comap (S : Set V) :
    @blockSigma (∀ v, α v) V α (fun _ ↦ ⊤) (fun v x ↦ x v) S =
      MeasurableSpace.comap (S.domRestrict (π := α)) ⊤ := by
  let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : ∀ v, MeasurableSingletonClass (α v) := fun _ ↦ inferInstance
  have _ : MeasurableSingletonClass (∀ v : S, α v) := inferInstance
  have _ : DiscreteMeasurableSpace (∀ v : S, α v) := inferInstance
  have hpi : (inferInstance : MeasurableSpace (∀ v : S, α v)) = ⊤ := discrete_eq_top
  rw [blockSigma_eq_comap_restrict, hpi]; rfl

private lemma measurable_blockSigma_iff_dependsOn {S : Set V} {g : (∀ v, α v) → ℝ} :
    Measurable[@blockSigma (∀ v, α v) V α (fun _ ↦ ⊤) (fun v x ↦ x v) S] g ↔ DependsOn g S := by
  rw [blockSigma_coord_eq_comap]; let _ : MeasurableSpace (∀ v : S, α v) := ⊤
  refine ⟨fun hg _ _ hxy ↦ hg.factorsThrough (funext fun v ↦ hxy v.val v.property), fun hg ↦ ?_⟩
  classical
  rcases isEmpty_or_nonempty (∀ v, α v) with _ | hne
  · exact fun _ _ ↦ ⟨∅, trivial, Subsingleton.elim _ _⟩
  · let lift : (∀ v : S, α v) → (∀ v, α v) := fun z v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else hne.some v
    have hfac : g = (g ∘ lift) ∘ S.domRestrict := funext fun x ↦ hg fun v hv ↦ by simp [lift, hv]
    rw [hfac]; exact fun U _ ↦ ⟨(g ∘ lift) ⁻¹' U, trivial, rfl⟩

/-- Strict-positivity graphoid theorem (Dawid and Pearl–Paz): if $p(x) > 0$ for every $x$, then
`configCondIndep hp` is a graphoid on $V$. -/
theorem isGraphoid_configCondIndep_of_pos [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) : IsGraphoid (configCondIndep hp) := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤; let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := PMF.toMeasure.isProbabilityMeasure _
  refine ⟨isSemiGraphoid_configCondIndep hp, fun A B D C hBD hAB hAD ↦ ?_⟩
  let m : Set V → MeasurableSpace (∀ v, α v) := blockSigma (fun v (x : ∀ w, α w) ↦ x v)
  have hm_le : ∀ S : Set V, m S ≤ (⊤ : MeasurableSpace (∀ v, α v)) := fun _ ↦ le_top
  change SubsigmaCondIndep (m C) (m A) (m (B ∪ D)) (configMeasure hp)
  rw [subsigmaCondIndep_iff_condExp_indicator_eq (hm_le C) (hm_le A) (hm_le (B ∪ D))]; intro E hE
  set indE : (∀ v, α v) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  set g : (∀ v, α v) → ℝ := (configMeasure hp)[indE | m (B ∪ D) ⊔ m C]
  have hp₁ := (subsigmaCondIndep_iff_condExp_indicator_eq (hm_le _) (hm_le A) (hm_le B)).mp hAB hE
  have hp₂ := (subsigmaCondIndep_iff_condExp_indicator_eq (hm_le _) (hm_le A) (hm_le D)).mp hAD hE
  rw [show m B ⊔ m (C ∪ D) = m (B ∪ D) ⊔ m C by simp only [m, blockSigma_union]; ac_rfl] at hp₁
  rw [show m D ⊔ m (C ∪ B) = m (B ∪ D) ⊔ m C by simp only [m, blockSigma_union]; ac_rfl] at hp₂
  have hg₁ : g = (configMeasure hp)[indE | m (C ∪ D)] :=
    funext fun x ↦ apply_eq_of_ae_eq_configMeasure hp hp₁ (hpos x)
  have hg₂ : g = (configMeasure hp)[indE | m (C ∪ B)] :=
    funext fun x ↦ apply_eq_of_ae_eq_configMeasure hp hp₂ (hpos x)
  have hdep₁ : DependsOn g (C ∪ D) :=
    hg₁ ▸ measurable_blockSigma_iff_dependsOn.mp stronglyMeasurable_condExp.measurable
  have hdep₂ : DependsOn g (C ∪ B) :=
    hg₂ ▸ measurable_blockSigma_iff_dependsOn.mp stronglyMeasurable_condExp.measurable
  have hinter : (C ∪ D) ∩ (C ∪ B) = C := by
    rw [← Set.union_inter_distrib_left, hBD.symm.inter_eq, Set.union_empty]
  have hgC := measurable_blockSigma_iff_dependsOn.mpr (hinter ▸ hdep₁.inter hdep₂)
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hm_le C) hgC.stronglyMeasurable
    Integrable.of_finite).symm |>.trans
      (condExp_condExp_of_le le_sup_right (sup_le (hm_le (B ∪ D)) (hm_le C)))
end DiscreteBlockSigma
section DiscreteMarginalFactorization
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
private lemma condExp_configMeasure_ae_eq {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (S : Set V)
    (f : (∀ v, α v) → ℝ) : (configMeasure hp)[f |
      @blockSigma (∀ v, α v) V α (fun _ ↦ ⊤) (fun v x ↦ x v) S] =ᵐ[configMeasure hp]
      fun x ↦ cylinderMarginal (fun y ↦ p y * f y) S x / cylinderMarginal p S x := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤; let _ : MeasurableSpace (∀ v : S, α v) := ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := PMF.toMeasure.isProbabilityMeasure _
  set g := fun x ↦ cylinderMarginal (fun y ↦ p y * f y) S x / cylinderMarginal p S x
  have hg_dep : DependsOn g S := fun _ _ h ↦ by
    simp only [g, dependsOn_cylinderMarginal _ S h]
  have hg_meas := (measurable_blockSigma_iff_dependsOn (S := S) (g := g)).mpr hg_dep
  rw [blockSigma_coord_eq_comap] at hg_meas ⊢
  have hmeas_res : Measurable (S.domRestrict (π := α)) := fun _ _ ↦ trivial
  have _ : SigmaFinite ((configMeasure hp).trim hmeas_res.comap_le) :=
    (inferInstance : IsFiniteMeasure ((configMeasure hp).trim hmeas_res.comap_le)).toSigmaFinite
  have _ : Countable (∀ v : S, α v) := inferInstance
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (μ := configMeasure hp) (X := S.domRestrict (π := α)) hmeas_res Integrable.of_finite
    Integrable.of_finite hg_meas.stronglyMeasurable.aestronglyMeasurable fun z ↦ ?_).symm
  classical
  let xz : ∀ v, α v := fun v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else hp.nonempty.some v
  have hxz : ∀ y : ∀ v, α v, S.domRestrict y = z ↔ ∀ v ∈ S, y v = xz v := fun y ↦ by
    simp only [funext_iff, Set.domRestrict_apply, Subtype.forall]
    exact forall₂_congr fun v hv ↦ by simp [xz, hv]
  have hint : ∀ h : (∀ v, α v) → ℝ, ∫ y in S.domRestrict ⁻¹' {z}, h y ∂(configMeasure hp) =
      cylinderMarginal (fun y ↦ p y * h y) S xz := fun h ↦ by
    rw [← integral_indicator (s := S.domRestrict ⁻¹' {z}) trivial, cylinderMarginal_eq_sum]
    dsimp only [configMeasure]; rw [PMF.integral_eq_sum]
    refine (congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [hp.toReal_toPMF_apply, smul_eq_mul]; by_cases hy : S.domRestrict y = z
    · rw [Set.indicator_of_mem (hy : y ∈ S.domRestrict ⁻¹' {z}), ite_eq_left ((hxz y).mp hy)]
    · rw [Set.indicator_of_notMem (hy : y ∉ S.domRestrict ⁻¹' {z}), mul_zero,
        ite_eq_right (mt (hxz y).mpr hy)]
  rw [hint g, hint f]
  have hsub : cylinderMarginal (fun y ↦ p y * g y) S xz = g xz * cylinderMarginal p S xz := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy; exacts [by rw [hg_dep hy, mul_comm], by simp]
  rw [hsub]; dsimp only [g]; by_cases h0 : cylinderMarginal p S xz = 0
  · have hpf0 : cylinderMarginal (fun y ↦ p y * f y) S xz = 0 := by
      rw [cylinderMarginal_eq_sum] at h0 ⊢
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
        split_ifs; exacts [hp.nonneg y, le_rfl]).mp h0
      refine Finset.sum_eq_zero fun y hy ↦ ?_; have hy0 := hall0 y hy
      split_ifs at hy0 ⊢; exacts [by simp [hy0], rfl]
    rw [h0, hpf0, div_zero, zero_mul]
  · exact div_mul_cancel₀ _ h0

private lemma configCondIndep_iff_cylinderMarginal_of_pairwise_disjoint {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C) :
    configCondIndep hp A B C ↔ ∀ x : ∀ v, α v,
      cylinderMarginal p (A ∪ B ∪ C) x * cylinderMarginal p C x =
        cylinderMarginal p (A ∪ C) x * cylinderMarginal p (B ∪ C) x := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤
  let m : Set V → MeasurableSpace (∀ v, α v) := @blockSigma (∀ v, α v) V α (fun _ ↦ ⊤) fun v x ↦ x v
  have hfib : ∀ (x z : ∀ v, α v) (D U : Set V), (∀ v ∈ D, z v = x v) → cylinderMarginal
      (fun y ↦ p y * ({y : ∀ v, α v | ∀ v ∈ U, y v = x v}).indicator (fun _ ↦ (1 : ℝ)) y) D z =
        cylinderMarginal p (U ∪ D) x := fun x z D U hzD ↦ by
    classical
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heq : ((∀ v ∈ U, y v = x v) ∧ (∀ v ∈ D, y v = z v)) ↔ ∀ v ∈ U ∪ D, y v = x v :=
      ⟨fun ⟨hU, hD⟩ v hv ↦ hv.elim (hU v) fun hvD ↦ (hD v hvD).trans (hzD v hvD), fun h ↦
        ⟨fun v hvU ↦ h v (Or.inl hvU), fun v hvD ↦ (h v (Or.inr hvD)).trans (hzD v hvD).symm⟩⟩
    by_cases hU : ∀ v ∈ U, y v = x v
    · rw [Set.indicator_of_mem (hU : y ∈ {y | ∀ v ∈ U, y v = x v}), mul_one]
      by_cases hD : ∀ v ∈ D, y v = z v
      · rw [ite_eq_left hD, ite_eq_left (heq.mp ⟨hU, hD⟩)]
      · rw [ite_eq_right hD, ite_eq_right fun h ↦ hD (heq.mpr h).2]
    · rw [Set.indicator_of_notMem (hU : y ∉ {y | ∀ v ∈ U, y v = x v}), mul_zero, ite_self,
        ite_eq_right fun h ↦ hU (heq.mpr h).1]
  refine ⟨fun hCI x ↦ ?_, fun hfac ↦ ?_⟩
  · by_cases hC0 : cylinderMarginal p C x = 0
    · rw [hC0, le_antisymm ((cylinderMarginal_mono_subset hp.nonneg Set.subset_union_right
        x).trans_eq hC0) (cylinderMarginal_nonneg hp.nonneg (A ∪ C) x), mul_zero, zero_mul]
    · have ⟨y₀, hy₀C, hy₀_pos⟩ : ∃ y₀ : ∀ v, α v, (∀ v ∈ C, y₀ v = x v) ∧ 0 < p y₀ := by
        classical
        by_contra! hall; apply hC0; rw [cylinderMarginal_eq_sum]
        exact Finset.sum_eq_zero fun y _ ↦ by
          split_ifs with hy; exacts [le_antisymm (hall y hy) (hp.nonneg y), rfl]
      have ht : ∀ U : Set V, MeasurableSet[m U] {y : ∀ v, α v | ∀ v ∈ U, y v = x v} := fun U ↦ by
        change MeasurableSet[@blockSigma (∀ v, α v) V α (fun _ ↦ ⊤) (fun v x ↦ x v) U] _
        rw [blockSigma_coord_eq_comap]
        exact ⟨{U.domRestrict x}, trivial, by ext; simp [funext_iff]⟩
      have hinter : {y : ∀ v, α v | ∀ v ∈ A, y v = x v} ∩ {y | ∀ v ∈ B, y v = x v} =
          {y | ∀ v ∈ A ∪ B, y v = x v} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨ha, hb⟩ v hv ↦ hv.elim (ha v) (hb v),
          fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩⟩
      have hae := hinter ▸ hCI (ht A) (ht B)
      have hy₀_eq := apply_eq_of_ae_eq_configMeasure hp ((condExp_configMeasure_ae_eq hp C _).symm
        |>.trans (hae.trans (Filter.EventuallyEq.mul (condExp_configMeasure_ae_eq hp C _)
          (condExp_configMeasure_ae_eq hp C _)))) hy₀_pos
      dsimp only [Pi.mul_apply] at hy₀_eq; rw [hfib x y₀ C (A ∪ B) hy₀C, hfib x y₀ C A hy₀C,
        hfib x y₀ C B hy₀C, dependsOn_cylinderMarginal p C hy₀C] at hy₀_eq
      field_simp [hC0] at hy₀_eq; linarith
  · have _ : IsProbabilityMeasure (configMeasure hp) := PMF.toMeasure.isProbabilityMeasure _
    let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
    change SubsigmaCondIndep (m C) (m A) (m B) (configMeasure hp)
    rw [subsigmaCondIndep_iff_condExp_indicator_eq le_top le_top le_top, ← blockSigma_union]
    intro t₁ ht₁; have hae_pos : ∀ᵐ x ∂(configMeasure hp), 0 < p x := by
      rw [ae_iff]; dsimp only [configMeasure]
      rw [PMF.toMeasure_apply_eq_zero_iff hp.toPMF trivial, Set.disjoint_left]
      intro x hx hle; rw [PMF.mem_support_iff, hp.toPMF_apply] at hx
      exact hx (ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle))
    refine (condExp_configMeasure_ae_eq hp (B ∪ C) _).trans (Filter.EventuallyEq.trans
      (hae_pos.mono fun x hpx ↦ ?_) (condExp_configMeasure_ae_eq hp C _).symm)
    have hBC_pos : 0 < cylinderMarginal p (B ∪ C) x := hpx.trans_le (cylinderMarginal_univ p x ▸
      cylinderMarginal_mono_subset hp.nonneg (Set.subset_univ _) x)
    have hC_pos : 0 < cylinderMarginal p C x :=
      hBC_pos.trans_le (cylinderMarginal_mono_subset hp.nonneg Set.subset_union_right x)
    classical
    dsimp only; rw [div_eq_div_iff hBC_pos.ne' hC_pos.ne']
    have hdep : DependsOn (t₁.indicator fun _ ↦ (1 : ℝ)) A :=
      measurable_blockSigma_iff_dependsOn.mp (stronglyMeasurable_const.indicator ht₁).measurable
    let rep : Finset (∀ v, α v) := Finset.univ.filter fun w ↦ ∀ v ∉ A, w v = x v
    have hsum_D : ∀ D : Set V, Disjoint A D →
        cylinderMarginal (fun y ↦ p y * t₁.indicator (fun _ ↦ (1 : ℝ)) y) D x =
        ∑ w ∈ rep, t₁.indicator (fun _ ↦ (1 : ℝ)) w * cylinderMarginal p (A ∪ D) w := fun D hAD ↦ by
      rw [cylinderMarginal_eq_sum]
      have hsy : ∀ y : ∀ v, α v, (if ∀ v ∈ D, y v = x v then p y * t₁.indicator
          (fun _ ↦ (1 : ℝ)) y else 0) = ∑ w ∈ rep, t₁.indicator (fun _ ↦ (1 : ℝ)) w *
            if ∀ v ∈ A ∪ D, y v = w v then p y else 0 := fun y ↦ by
        rw [Finset.sum_eq_single (patchConfig A y x)]
        · by_cases hyD : ∀ v ∈ D, y v = x v
          · have hyAD : ∀ v ∈ A ∪ D, y v = patchConfig A y x v := fun v hv ↦ hv.elim
              (fun hvA ↦ (patchConfig_of_mem y x hvA).symm) fun hvD ↦ by
                rw [patchConfig_of_notMem y x (Set.disjoint_right.mp hAD hvD), hyD v hvD]
            rw [ite_eq_left hyD, ite_eq_left hyAD,
              hdep fun v hvA ↦ (patchConfig_of_mem y x hvA).symm, mul_comm]
          · have hnAD : ¬ ∀ v ∈ A ∪ D, y v = patchConfig A y x v := fun h ↦ hyD fun v hvD ↦ by
              simpa [patchConfig_of_notMem y x (Set.disjoint_right.mp hAD hvD)] using h _ (.inr hvD)
            rw [ite_eq_right hyD, ite_eq_right hnAD, mul_zero]
        · intro w hw hne; have hnAD : ¬ ∀ v ∈ A ∪ D, y v = w v := fun h ↦ hne <| funext fun v ↦ by
            by_cases hvA : v ∈ A
            · rw [patchConfig_of_mem y x hvA, (h v (Or.inl hvA)).symm]
            · rw [patchConfig_of_notMem y x hvA, (Finset.mem_filter.mp hw).2 v hvA]
          rw [ite_eq_right hnAD, mul_zero]
        · exact fun h ↦ (h (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun v hvA ↦ patchConfig_of_notMem y x hvA⟩)).elim
      simp_rw [hsy]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, ← cylinderMarginal_eq_sum]
    rw [hsum_D (B ∪ C) (hAB.union_right hAC), hsum_D C hAC, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; have hwA := (Finset.mem_filter.mp hw).2
    have hBCw : cylinderMarginal p (B ∪ C) x = cylinderMarginal p (B ∪ C) w :=
      dependsOn_cylinderMarginal p _ fun v hv ↦
        (hwA v (Set.disjoint_right.mp (hAB.union_right hAC) hv)).symm
    have hCw : cylinderMarginal p C x = cylinderMarginal p C w :=
      dependsOn_cylinderMarginal p C fun v hvC ↦ (hwA v (Set.disjoint_right.mp hAC hvC)).symm
    rw [← Set.union_assoc, hCw, hBCw, mul_assoc, hfac w, ← mul_assoc]

/-- Discrete marginal criterion for $(A \setminus C) \cap (B \setminus C) = \emptyset$. -/
theorem configCondIndep_iff_cylinderMarginal {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {A B C : Set V} (hdisj : Disjoint (A \ C) (B \ C)) : configCondIndep hp A B C ↔
      ∀ x : ∀ v, α v, cylinderMarginal p ((A \ C) ∪ (B \ C) ∪ C) x * cylinderMarginal p C x =
        cylinderMarginal p ((A \ C) ∪ C) x * cylinderMarginal p ((B \ C) ∪ C) x := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤; let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := PMF.toMeasure.isProbabilityMeasure _
  have hcoord : ∀ v : V, Measurable (fun x : ∀ w, α w ↦ x v) := fun _ _ _ ↦ trivial
  rw [configCondIndep_iff, ← blockCondIndep_sdiff_left_iff hcoord,
    ← blockCondIndep_sdiff_right_iff hcoord, ← configCondIndep_iff]
  exact configCondIndep_iff_cylinderMarginal_of_pairwise_disjoint hp hdisj Set.disjoint_sdiff_left

/-- Simplified discrete marginal criterion when $A$ and $B$ are disjoint (`Disjoint A B`). -/
theorem configCondIndep_iff_cylinderMarginal_of_disjoint {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {A B C : Set V} (hAB : Disjoint A B) : configCondIndep hp A B C ↔
      ∀ x : ∀ v, α v, cylinderMarginal p (A ∪ B ∪ C) x * cylinderMarginal p C x =
        cylinderMarginal p (A ∪ C) x * cylinderMarginal p (B ∪ C) x := by
  rw [configCondIndep_iff_cylinderMarginal hp (hAB.mono Set.sdiff_subset Set.sdiff_subset)]
  simp only [Set.sdiff_union_self,
    show (A \ C) ∪ (B \ C) ∪ C = A ∪ B ∪ C by ext; simp only [Set.mem_union, Set.mem_sdiff]; tauto]
end DiscreteMarginalFactorization
section SharpSeparationWitnesses
/-- Equivalence between `Bool × Bool × Bool` and three-bit configurations `Fin 3 → Bool`. -/
def finThreeBoolEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
  ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2, fun x ↦ (x 0, x 1, x 2),
    fun ⟨_, _, _⟩ ↦ rfl, fun x ↦ by funext i; fin_cases i <;> rfl⟩

/-- Coordinate evaluation of `finThreeBoolEquiv` at an index `i : Fin 3`. -/
@[simp] lemma finThreeBoolEquiv_apply (t : Bool × Bool × Bool) (i : Fin 3) :
    finThreeBoolEquiv t i = match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2 := rfl

/-- Rewrites a sum over `Fin 3 → Bool` as an iterated sum over three `Bool` coordinates. -/
lemma sum_fin_three_bool (f : (Fin 3 → Bool) → ℝ) : (∑ x : Fin 3 → Bool, f x) =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f (finThreeBoolEquiv (a, b, c)) :=
  (finThreeBoolEquiv.sum_comp f).symm.trans <| (Fintype.sum_prod_type _).trans <|
    Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Expands `cylinderMarginal p S x` on `Fin 3 → Bool` as a triple sum over `Bool`. -/
lemma cylinderMarginal_fin_three_set (p : (Fin 3 → Bool) → ℝ) (S : Set (Fin 3))
    [DecidablePred (· ∈ S)] (x : Fin 3 → Bool) : cylinderMarginal p S x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if ((0 : Fin 3) ∈ S → a = x 0) ∧ ((1 : Fin 3) ∈ S → b = x 1) ∧
            ((2 : Fin 3) ∈ S → c = x 2) then p (finThreeBoolEquiv (a, b, c)) else 0 := by
  rw [cylinderMarginal_eq_sum, sum_fin_three_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

/-- Diagonal uniform three-bit distribution assigning mass $1/2$ to $(0, 0, 0)$ and $(1, 1, 1)$. -/
noncomputable def diagTripleDist (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 / 2 else 0

/-- Evaluation formula for `diagTripleDist` at a three-bit configuration `x`. -/
@[simp, grind =] lemma diagTripleDist_apply (x : Fin 3 → Bool) :
    diagTripleDist x = if x 0 = x 1 ∧ x 1 = x 2 then 1 / 2 else 0 := rfl

/-- Rewrites `diagTripleDist x` as `1 / 2` on constant configurations and `0` elsewhere. -/
lemma diagTripleDist_eq_ite_const (x : Fin 3 → Bool) :
    diagTripleDist x = if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then 1 / 2 else 0 := by
  dsimp only [diagTripleDist]; congr 1
  refine propext ⟨fun ⟨_, _⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  cases hx0 : x 0 <;> [left; right] <;> (funext i; fin_cases i <;> simp_all)

/-- `diagTripleDist` is a valid probability distribution on `Fin 3 → Bool`. -/
lemma isProbDist_diagTripleDist : IsProbDist diagTripleDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ by dsimp only [diagTripleDist]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_three_bool]
  simp only [Fintype.sum_bool, diagTripleDist, finThreeBoolEquiv_apply]; norm_num

/-- Under `diagTripleDist`, `{0}` and `{1}` are conditionally independent given `{2}`. -/
lemma configCondIndep_diagTripleDist_zero_one :
    configCondIndep isProbDist_diagTripleDist {0} {1} {2} := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_diagTripleDist (by simp)]
  intro x; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_singleton_iff,
    diagTripleDist, finThreeBoolEquiv_apply]; cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Under `diagTripleDist`, `{0}` and `{2}` are conditionally independent given `{1}`. -/
lemma configCondIndep_diagTripleDist_zero_two :
    configCondIndep isProbDist_diagTripleDist {0} {2} {1} := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_diagTripleDist (by simp)]
  intro x; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_singleton_iff,
    diagTripleDist, finThreeBoolEquiv_apply]; cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Under `diagTripleDist`, `{0}` and `{1, 2}` are not marginally independent. -/
lemma not_configCondIndep_diagTripleDist_zero_one_two :
    ¬ configCondIndep isProbDist_diagTripleDist {0} {1, 2} ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_diagTripleDist (by simp)]
  push Not; refine ⟨fun _ ↦ false, ?_⟩; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, diagTripleDist, finThreeBoolEquiv_apply]
  norm_num

/-- `diagTripleDist` induces a semi-graphoid that fails intersection and is not a graphoid. -/
theorem not_isGraphoid_diagTripleDist :
    ¬ IsGraphoid (configCondIndep isProbDist_diagTripleDist) := fun hG ↦
  not_configCondIndep_diagTripleDist_zero_one_two <|
    (show ({1} : Set (Fin 3)) ∪ {2} = {1, 2} by ext i; fin_cases i <;> simp) ▸
      hG.intersection (by simp) (by simpa using configCondIndep_diagTripleDist_zero_one)
        (by simpa using configCondIndep_diagTripleDist_zero_two)

/-- Three-bit parity sign $(-1)^{x_0 + x_1 + x_2} \in \{-1, 1\}$ on `Fin 3 → Bool`. -/
def boolParitySign (x : Fin 3 → Bool) : ℝ :=
  (if x 0 then -1 else 1) * (if x 1 then -1 else 1) * (if x 2 then -1 else 1)

/-- Evaluation formula for `boolParitySign` at a three-bit configuration `x`. -/
@[simp, grind =] lemma boolParitySign_apply (x : Fin 3 → Bool) : boolParitySign x =
    (if x 0 then -1 else 1) * (if x 1 then -1 else 1) * (if x 2 then -1 else 1) := rfl

/-- Expresses `boolParitySign x` as the product `∏ i, if x i then -1 else 1`. -/
lemma boolParitySign_eq_prod (x : Fin 3 → Bool) :
    boolParitySign x = ∏ i, if x i then (-1 : ℝ) else 1 := by rw [Fin.prod_univ_three]; rfl

/-- Noisy exclusive-or distribution $p_\varepsilon(x) = (1 + \varepsilon (-1)^{x_0 + x_1 + x_2})/8$
on `Fin 3 → Bool`, recovering Bernstein's pure XOR law at $\varepsilon = 1$. -/
noncomputable def noisyXorTripleDist (ε : ℝ) (x : Fin 3 → Bool) : ℝ :=
  (1 + ε * boolParitySign x) / 8

/-- Evaluation formula for `noisyXorTripleDist ε` at a three-bit configuration `x`. -/
@[simp, grind =] lemma noisyXorTripleDist_apply (ε : ℝ) (x : Fin 3 → Bool) :
    noisyXorTripleDist ε x = (1 + ε * boolParitySign x) / 8 := rfl

/-- For `|ε| ≤ 1`, `noisyXorTripleDist ε` is a valid probability distribution on `Fin 3 → Bool`. -/
lemma isProbDist_noisyXorTripleDist {ε : ℝ} (hε : |ε| ≤ 1) : IsProbDist (noisyXorTripleDist ε) := by
  rw [isProbDist_iff]; have h1 := abs_le.mp hε; refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only [noisyXorTripleDist, boolParitySign]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> linarith
  · rw [sum_fin_three_bool]; simp only [Fintype.sum_bool, noisyXorTripleDist, boolParitySign,
      finThreeBoolEquiv_apply]; norm_num; ring

/-- For `|ε| < 1`, `noisyXorTripleDist ε` is strictly positive at every configuration. -/
lemma noisyXorTripleDist_pos {ε : ℝ} (hε : |ε| < 1) (x : Fin 3 → Bool) :
    0 < noisyXorTripleDist ε x := by
  have h1 := abs_lt.mp hε; dsimp only [noisyXorTripleDist, boolParitySign]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> linarith

/-- For $|\varepsilon| < 1$, `noisyXorTripleDist ε` induces a graphoid on `Fin 3`. -/
theorem isGraphoid_noisyXorTripleDist {ε : ℝ} (hε : |ε| < 1) :
    IsGraphoid (configCondIndep (isProbDist_noisyXorTripleDist hε.le)) :=
  isGraphoid_configCondIndep_of_pos _ (noisyXorTripleDist_pos hε)

/-- For `|ε| ≤ 1`, `{2}` and `{0}` are marginally independent under `noisyXorTripleDist ε`. -/
lemma configCondIndep_noisyXorTripleDist_two_zero {ε : ℝ} (hε : |ε| ≤ 1) :
    configCondIndep (isProbDist_noisyXorTripleDist hε) {2} {0} ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint _ (by simp)]; intro x; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, noisyXorTripleDist, boolParitySign, finThreeBoolEquiv_apply]
  cases x 0 <;> cases x 2 <;> norm_num <;> ring

/-- For `|ε| ≤ 1`, `{2}` and `{1}` are marginally independent under `noisyXorTripleDist ε`. -/
lemma configCondIndep_noisyXorTripleDist_two_one {ε : ℝ} (hε : |ε| ≤ 1) :
    configCondIndep (isProbDist_noisyXorTripleDist hε) {2} {1} ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint _ (by simp)]; intro x; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, noisyXorTripleDist, boolParitySign, finThreeBoolEquiv_apply]
  cases x 1 <;> cases x 2 <;> norm_num <;> ring

/-- For `|ε| ≤ 1` (`ε ≠ 0`), `{2}` and `{0, 1}` are not independent under `noisyXorTripleDist ε`. -/
lemma not_configCondIndep_noisyXorTripleDist_two_zero_one {ε : ℝ} (hε : |ε| ≤ 1) (hne : ε ≠ 0) :
    ¬ configCondIndep (isProbDist_noisyXorTripleDist hε) {2} {0, 1} ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint _ (by simp)]; push Not
  refine ⟨fun _ ↦ false, ?_⟩; classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, noisyXorTripleDist, boolParitySign,
    finThreeBoolEquiv_apply]; norm_num; intro heq; apply hne; linarith

/-- For nonzero $\varepsilon$ ($|\varepsilon| \le 1$), `noisyXorTripleDist ε` fails composition. -/
theorem not_isCompositionalGraphoid_noisyXorTripleDist {ε : ℝ} (hε : |ε| ≤ 1) (hne : ε ≠ 0) :
    ¬ IsCompositionalGraphoid (configCondIndep (isProbDist_noisyXorTripleDist hε)) := fun hcomp ↦ by
  have h := hcomp.composition (configCondIndep_noisyXorTripleDist_two_zero hε)
    (configCondIndep_noisyXorTripleDist_two_one hε)
  rw [show ({0} : Set (Fin 3)) ∪ {1} = {0, 1} by ext i; fin_cases i <;> simp] at h
  exact not_configCondIndep_noisyXorTripleDist_two_zero_one hε hne h

/-- Bernstein's pure exclusive-or law ($\varepsilon = 1$) is not a compositional graphoid. -/
theorem not_isCompositionalGraphoid_bernsteinXor : ¬ IsCompositionalGraphoid
    (configCondIndep (isProbDist_noisyXorTripleDist (ε := 1) (by norm_num))) :=
  not_isCompositionalGraphoid_noisyXorTripleDist (by norm_num) one_ne_zero

/-- Strict hierarchy separation on nontrivial carriers (`Fin 3` and `Fin 2 → Bool`). -/
theorem exists_nontrivial_graphoid_separations :
    (∃ I : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop, ¬ IsSemiGraphoid I) ∧
      (∃ I : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop, IsSemiGraphoid I ∧ ¬ IsGraphoid I) ∧
      (∃ I : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop,
        IsGraphoid I ∧ ¬ IsCompositionalGraphoid I) ∧
      (∃ G : SimpleGraph (Fin 3), IsCompositionalGraphoid G.SetSeparates ∧
        G.SetSeparates {0} {2} {1} ∧ ¬ G.SetSeparates {0} {2} ∅) ∧
      (∃ φ : (Fin 2 → Bool) → ℝ, DependsOn φ {0} ∧ ¬ DependsOn φ ∅) := by
  let pathG := SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))
  refine ⟨⟨fun _ _ _ ↦ False, fun h ↦ h.trivial_right ∅ ∅⟩,
    ⟨configCondIndep isProbDist_diagTripleDist, isSemiGraphoid_configCondIndep
      isProbDist_diagTripleDist, not_isGraphoid_diagTripleDist⟩,
    ⟨configCondIndep (isProbDist_noisyXorTripleDist (ε := 1 / 2) (by norm_num)),
      isGraphoid_noisyXorTripleDist (by norm_num),
      not_isCompositionalGraphoid_noisyXorTripleDist (by norm_num) (by norm_num)⟩,
    ⟨pathG, SimpleGraph.isCompositionalGraphoid_separates _, ?_, ?_⟩,
    ⟨fun x ↦ if x 0 then 1 else 0, fun _ _ h ↦ by simp [h 0 (Set.mem_singleton 0)], fun h0 ↦ by
      have heq := h0 (x := fun _ ↦ true) (y := fun _ ↦ false) (by simp); norm_num at heq⟩⟩
  · rintro _ rfl _ rfl (_ | @⟨_, w, _, hadj, _⟩)
    rw [SimpleGraph.fromRel_adj] at hadj; fin_cases w
    exacts [(hadj.1 rfl).elim, ⟨1, by simp, Set.mem_singleton 1⟩, by simp at hadj]
  · intro hsep; exact (hsep (Set.mem_singleton 0) (Set.mem_singleton 2)
      (.cons ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩
        (.cons ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩ .nil))).choose_spec.2
end SharpSeparationWitnesses
end ProbabilityTheory
