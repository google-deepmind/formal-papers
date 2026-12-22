module

public import PaperLib.Combinatorics.Digraph.Kernel

/-!
# Chvátal–Lovász Steps, Extendable Sets, and CL Subgraphs

This module develops the general theory of Chvátal–Lovász (CL) step and unstep operations,
extendable sets and vertices, and CL subgraphs on directed graphs (`Digraph`), proved entirely
under standard Lean axioms.

Given a digraph `D` and a vertex set `S`, a CL step removes the closed out-neighborhood
`D.closedOutImage S` to leave `D.clStepSet S`, while the companion CL unstep lifts any subset `Q'`
of `D.clStepSet S` back to `D.clUnstepSet S Q'`. When `S` is a stable set, unstepping preserves
quasi-kernels (`D.IsStepKernel 2`). Iterating single-vertex CL steps from `Set.univ` generates the
inductive family `D.IsCLSubset` of CL subsets, whose induced subdigraphs support lifting of
quasi-kernels, extendable sets, extendable vertices, and uniform upper bounds on closed
out-neighborhood sizes.

## Main declarations

- `Digraph.closedOutImage_sdiff_self`, `Digraph.mem_reverse_extBoundary_iff`,
  `Digraph.two_le_card_of_isLoopless_of_not_isSource`
- `Digraph.isStepKernel_two_iff_closedOutImage`, `Digraph.IsStepKernel.exists_maximal_superset`,
  `Digraph.IsLoopless.exists_maximal_isStepKernel_two`,
  `Digraph.IsLoopless.one_le_of_forall_ncard_closedOutImage_le`
- `Digraph.clStepSet`, `Digraph.clUnstepSet`, `Digraph.clUnstepSet_singleton_eq`,
  `Digraph.isStepKernel_two_clUnstepSet`
- `Digraph.IsExtendableSet`, `Digraph.IsExtendableVert`, `Digraph.extendableVertSet`
- `Digraph.IsCLSubset`, `Digraph.IsCLSubset.step_stableSet`, `Digraph.IsCLSubset.clStepSet`,
  `Digraph.IsCLSubset.trans_induce`, `Digraph.IsCLSubset.exists_isStepKernel_superset`,
  `Digraph.IsCLSubset.isExtendableSet_image`, `Digraph.IsCLSubset.isExtendableVert_val`,
  `Digraph.IsCLSubset.ncard_closedOutImage_induce_le`,
  `Digraph.IsCLSubset.ncard_closedOutImage_of_isExtendableSet`

## References

* Daniel Rutschmann, *Small and Large Quasi-Kernels in General Digraphs*, arXiv:2610.29659
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

/-! ### 1. Neighborhoods, Source-Freeness, and Maximal Quasi-Kernels -/

section NeighborhoodsAndQuasiKernels

variable {V : Type*}

/-- Removing `S` from its closed out-neighborhood `D.closedOutImage S` yields the open exterior
out-boundary `D.extBoundary S`. -/
theorem closedOutImage_sdiff_self (D : Digraph V) (S : Set V) :
    D.closedOutImage S \ S = D.extBoundary S := by
  rw [D.closedOutImage_def, Set.union_sdiff_left, D.extBoundary_def]

/-- Membership in the open in-neighborhood `D.reverse.extBoundary S` ($N^-_D(S)$) holds if and only
if `v ∉ S` and some `s ∈ S` receives a directed arc from `v`. -/
theorem mem_reverse_extBoundary_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ D.reverse.extBoundary S ↔ v ∉ S ∧ ∃ s ∈ S, D.Adj v s := by
  rw [mem_extBoundary_iff, mem_outImage_iff, and_comm]
  simp only [reverse_adj]

/-- Every nonempty finite loopless digraph with no source vertex has at least two vertices. -/
theorem two_le_card_of_isLoopless_of_not_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) (hsrc : ∀ v : V, ¬ D.IsSource v) : 2 ≤ Nat.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := hsrc v
  rw [isSource_iff] at hv
  push Not at hv
  obtain ⟨u, huv⟩ := hv
  have hne : u ≠ v := hD.ne_of_adj huv
  have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair hne
  have hle : ({u, v} : Set V).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  rwa [hpair, Set.ncard_univ] at hle

/-- A vertex subset `Q` is a quasi-kernel (`D.IsStepKernel 2 Q`) if and only if `Q` is a stable set
and the two-step closed out-image `D.closedOutImage (D.closedOutImage Q)` covers `Set.univ`. -/
theorem isStepKernel_two_iff_closedOutImage {D : Digraph V} {Q : Set V} :
    D.IsStepKernel 2 Q ↔
      D.IsStableSet Q ∧ D.closedOutImage (D.closedOutImage Q) = Set.univ := by
  rw [isStepKernel_iff, stepCovers_two_iff, Set.eq_univ_iff_forall]
  refine and_congr_right' (forall_congr' fun y ↦ ?_)
  simp only [Set.mem_univ, forall_const, mem_closedOutImage_iff]
  constructor
  · rintro (hy | ⟨x, hx, hxy⟩ | ⟨x, hx, u, hxu, huy⟩)
    · exact .inl (.inl hy)
    · exact .inl (.inr ⟨x, hx, hxy⟩)
    · exact .inr ⟨u, .inr ⟨x, hx, hxu⟩, huy⟩
  · rintro ((hy | ⟨x, hx, hxy⟩) | ⟨u, hu | ⟨x, hx, hxu⟩, huy⟩)
    · exact .inl hy
    · exact .inr (.inl ⟨x, hx, hxy⟩)
    · exact .inr (.inl ⟨u, hu, huy⟩)
    · exact .inr (.inr ⟨x, hx, u, hxu, huy⟩)

/-- Every `k`-step kernel of a finite digraph extends to an inclusion-maximal `k`-step kernel. -/
theorem IsStepKernel.exists_maximal_superset [Finite V] {D : Digraph V} {k : ℕ} {Q₀ : Set V}
    (hQ₀ : D.IsStepKernel k Q₀) : ∃ Q : Set V, Q₀ ⊆ Q ∧ Maximal (D.IsStepKernel k) Q :=
  Finite.exists_le_maximal hQ₀

/-- Every finite loopless digraph possesses at least one inclusion-maximal quasi-kernel. -/
theorem IsLoopless.exists_maximal_isStepKernel_two [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ Q : Set V, Maximal (D.IsStepKernel 2) Q := by
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_isStepKernel_two
  obtain ⟨Q, -, hmax⟩ := hQ₀.exists_maximal_superset
  exact ⟨Q, hmax⟩

/-- In a nonempty finite loopless digraph where every quasi-kernel `Q` satisfies
`(D.closedOutImage Q).ncard ≤ A`, one has `1 ≤ A`. -/
theorem IsLoopless.one_le_of_forall_ncard_closedOutImage_le [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) : 1 ≤ A := by
  obtain ⟨Q, hQ⟩ := hD.exists_isStepKernel_two
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨q, hq, -⟩ := hQ.stepCovers (Set.mem_univ v)
  have hpos : 0 < (D.closedOutImage Q).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨q, D.subset_closedOutImage Q hq⟩
  exact hpos.trans_le (hQA Q hQ)

end NeighborhoodsAndQuasiKernels

/-! ### 2. Chvátal–Lovász Steps and Unsteps -/

section CLSteps

variable {V : Type*}

/-- The vertex set remaining after performing a Chvátal–Lovász step at `S`, namely the complement
`(D.closedOutImage S)ᶜ` ($V(D) \setminus N^+_D[S]$). -/
@[expose] def clStepSet (D : Digraph V) (S : Set V) : Set V := (D.closedOutImage S)ᶜ

/-- Definitional unfolding of `clStepSet`. -/
lemma clStepSet_def (D : Digraph V) (S : Set V) :
    D.clStepSet S = (D.closedOutImage S)ᶜ := rfl

/-- Membership characterization for `clStepSet`. -/
@[simp, grind =] theorem mem_clStepSet_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ D.clStepSet S ↔ v ∉ D.closedOutImage S := .rfl

/-- Performing a Chvátal–Lovász step at a singleton `{u}` leaves `(D.closedOutNeighborhood u)ᶜ`. -/
theorem clStepSet_singleton (D : Digraph V) (u : V) :
    D.clStepSet {u} = (D.closedOutNeighborhood u)ᶜ := by
  rw [clStepSet_def, D.closedOutImage_singleton]

/-- Partition of `Nat.card V` between `D.clStepSet S` and `D.closedOutImage S`. -/
theorem ncard_clStepSet [Finite V] (D : Digraph V) (S : Set V) :
    (D.clStepSet S).ncard + (D.closedOutImage S).ncard = Nat.card V := by
  rw [clStepSet_def, add_comm, Set.ncard_add_ncard_compl]

/-- The Chvátal–Lovász unstep operation lifting a subset `Q'` of `D.clStepSet S` to `D` by adjoining
all vertices of `S` not already covered in one step from `Q'`. -/
@[expose] def clUnstepSet (D : Digraph V) (S : Set V) (Q' : Set (D.clStepSet S)) : Set V :=
  ((↑) '' Q') ∪ (S \ D.closedOutImage ((↑) '' Q'))

/-- Definitional unfolding of `clUnstepSet`. -/
lemma clUnstepSet_def (D : Digraph V) (S : Set V) (Q' : Set (D.clStepSet S)) :
    D.clUnstepSet S Q' = ((↑) '' Q') ∪ (S \ D.closedOutImage ((↑) '' Q')) := rfl

/-- Membership characterization for `clUnstepSet`. -/
@[simp, grind =] theorem mem_clUnstepSet_iff {D : Digraph V} {S : Set V}
    {Q' : Set (D.clStepSet S)} {v : V} :
    v ∈ D.clUnstepSet S Q' ↔
      v ∈ ((↑) '' Q') ∨ (v ∈ S ∧ v ∉ D.closedOutImage ((↑) '' Q')) := .rfl

/-- The lifted set `(↑) '' Q'` is contained in `D.clUnstepSet S Q'`. -/
theorem image_subset_clUnstepSet (D : Digraph V) (S : Set V) (Q' : Set (D.clStepSet S)) :
    ((↑) '' Q') ⊆ D.clUnstepSet S Q' :=
  Set.subset_union_left

/-- `D.clUnstepSet S Q'` is contained in `((↑) '' Q') ∪ S`. -/
theorem clUnstepSet_subset_union (D : Digraph V) (S : Set V) (Q' : Set (D.clStepSet S)) :
    D.clUnstepSet S Q' ⊆ ((↑) '' Q') ∪ S :=
  Set.union_subset_union_right _ Set.sdiff_subset

/-- `D.clUnstepSet S Q'` is disjoint from the open out-neighborhood `D.extBoundary S`. -/
theorem disjoint_clUnstepSet_extBoundary (D : Digraph V) (S : Set V)
    (Q' : Set (D.clStepSet S)) : Disjoint (D.clUnstepSet S Q') (D.extBoundary S) := by
  refine Set.disjoint_left.mpr fun v hv hvb ↦ ?_
  rcases hv with ⟨⟨_, hw⟩, -, rfl⟩ | ⟨hvS, -⟩
  · exact hw (.inr hvb.1)
  · exact hvb.2 hvS

/-- Every vertex of `S` lies in the closed out-image of `D.clUnstepSet S Q'`. -/
theorem subset_closedOutImage_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (D.clStepSet S)) : S ⊆ D.closedOutImage (D.clUnstepSet S Q') := by
  intro s hs
  by_cases hcov : s ∈ D.closedOutImage ((↑) '' Q')
  · exact D.closedOutImage_mono_right (D.image_subset_clUnstepSet S Q') hcov
  · exact D.subset_closedOutImage _ (.inr ⟨hs, hcov⟩)

/-- Monotonicity of closed out-images from `(↑) '' Q'` to `D.clUnstepSet S Q'`. -/
theorem closedOutImage_image_subset_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (D.clStepSet S)) :
    D.closedOutImage ((↑) '' Q') ⊆ D.closedOutImage (D.clUnstepSet S Q') :=
  D.closedOutImage_mono_right (D.image_subset_clUnstepSet S Q')

/-- The ambient image of the induced closed out-image of `Q'` in `D.induce (D.clStepSet S)` is
contained in `D.closedOutImage (D.clUnstepSet S Q')`. -/
theorem image_closedOutImage_induce_subset_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (D.clStepSet S)) :
    ((↑) '' ((D.induce (D.clStepSet S)).closedOutImage Q')) ⊆
      D.closedOutImage (D.clUnstepSet S Q') := by
  refine Set.Subset.trans ?_ (D.closedOutImage_image_subset_clUnstepSet S Q')
  rintro _ ⟨x, hx | ⟨y, hy, hyx⟩, rfl⟩
  · exact .inl ⟨x, hx, rfl⟩
  · exact .inr ⟨y.val, ⟨y, hy, rfl⟩, induce_adj.mp hyx⟩

/-- Cardinality upper bound `(D.clUnstepSet S Q').ncard ≤ Q'.ncard + S.ncard` on finite types. -/
theorem ncard_clUnstepSet_le [Finite V] (D : Digraph V) (S : Set V)
    (Q' : Set (D.clStepSet S)) : (D.clUnstepSet S Q').ncard ≤ Q'.ncard + S.ncard := by
  calc
    (D.clUnstepSet S Q').ncard ≤ (((↑) '' Q' : Set V) ∪ S).ncard :=
      Set.ncard_le_ncard (D.clUnstepSet_subset_union S Q') (Set.toFinite _)
    _ ≤ ((↑) '' Q' : Set V).ncard + S.ncard := Set.ncard_union_le _ _
    _ = Q'.ncard + S.ncard := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Single-vertex Chvátal–Lovász unstep formula: unstepping `Q'` at `{u}` yields `(↑) '' Q'` if `u`
is already in `D.closedOutImage ((↑) '' Q')`, and `insert u ((↑) '' Q')` otherwise. -/
theorem clUnstepSet_singleton_eq (D : Digraph V) (u : V) (Q' : Set (D.clStepSet {u}))
    [Decidable (u ∈ D.closedOutImage ((↑) '' Q'))] :
    D.clUnstepSet {u} Q' =
      if u ∈ D.closedOutImage ((↑) '' Q') then (↑) '' Q' else insert u ((↑) '' Q') := by
  ext v
  split_ifs with hu
  · simp only [mem_clUnstepSet_iff, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨rfl, hnot⟩
    exact (hnot hu).elim
  · simp only [mem_clUnstepSet_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (hv | ⟨rfl, -⟩)
      · exact .inr hv
      · exact .inl rfl
    · rintro (rfl | hv)
      · exact .inr ⟨rfl, hu⟩
      · exact .inl hv

/-- **Chvátal–Lovász unstep theorem**: if `S` is a stable set of `D` and `Q'` is a quasi-kernel of
`D.induce (D.clStepSet S)`, then `D.clUnstepSet S Q'` is a quasi-kernel of `D`. -/
theorem isStepKernel_two_clUnstepSet {D : Digraph V} {S : Set V} (hS : D.IsStableSet S)
    {Q' : Set (D.clStepSet S)} (hQ' : (D.induce (D.clStepSet S)).IsStepKernel 2 Q') :
    D.IsStepKernel 2 (D.clUnstepSet S Q') := by
  obtain ⟨hst₀, hcov₀⟩ := hQ'.image_val_of_induce
  rw [isStepKernel_two_iff_closedOutImage]
  refine ⟨fun a ha b hb hab ↦ ?_, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  · rcases ha with ⟨x, hx, rfl⟩ | ⟨haS, haNot⟩ <;>
      rcases hb with ⟨y, hy, rfl⟩ | ⟨hbS, hbNot⟩
    · exact hst₀ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hab
    · exact hbNot (.inr ⟨x.val, ⟨x, hx, rfl⟩, hab⟩)
    · exact y.property (.inr ⟨a, haS, hab⟩)
    · exact hS haS hbS hab
  · by_cases hv : v ∈ D.clStepSet S
    · have hv_cov : v ∈ D.closedOutImage (D.closedOutImage ((↑) '' Q')) := by
        rcases (stepCovers_two_iff.mp hcov₀) v hv with
          hv0 | ⟨x, hx, hxv⟩ | ⟨x, hx, u, hxu, huv⟩
        · exact .inl (.inl hv0)
        · exact .inl (.inr ⟨x, hx, hxv⟩)
        · exact .inr ⟨u, .inr ⟨x, hx, hxu⟩, huv⟩
      exact D.closedOutImage_mono_right
        (D.closedOutImage_image_subset_clUnstepSet S Q') hv_cov
    · rw [mem_clStepSet_iff, not_not] at hv
      exact D.closedOutImage_mono_right (D.subset_closedOutImage_clUnstepSet S Q') hv

end CLSteps

private def isoInduceUniv {V : Type*} (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun := Subtype.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    simp only [induce_adj]
    rfl

/-! ### 3. Extendable Sets, Extendable Vertices, and CL Subgraphs -/

section ExtendableAndCLSubgraphs

variable {V W : Type*}

/-- A vertex subset `S` of `D` is extendable if it is contained in some quasi-kernel of `D`. -/
@[expose] def IsExtendableSet (D : Digraph V) (S : Set V) : Prop :=
  ∃ Q : Set V, S ⊆ Q ∧ D.IsStepKernel 2 Q

/-- Definitional unfolding of `IsExtendableSet`. -/
lemma isExtendableSet_def (D : Digraph V) (S : Set V) :
    D.IsExtendableSet S = ∃ Q : Set V, S ⊆ Q ∧ D.IsStepKernel 2 Q := rfl

/-- Characterization of `IsExtendableSet`. -/
@[grind =] theorem isExtendableSet_iff {D : Digraph V} {S : Set V} :
    D.IsExtendableSet S ↔ ∃ Q : Set V, S ⊆ Q ∧ D.IsStepKernel 2 Q := .rfl

/-- Every quasi-kernel of `D` is an extendable set. -/
theorem IsStepKernel.isExtendableSet {D : Digraph V} {Q : Set V} (hQ : D.IsStepKernel 2 Q) :
    D.IsExtendableSet Q := ⟨Q, le_rfl, hQ⟩

/-- Every extendable set of `D` is a stable set. -/
theorem IsExtendableSet.isStableSet {D : Digraph V} {S : Set V} (hS : D.IsExtendableSet S) :
    D.IsStableSet S :=
  let ⟨_, hSQ, hQ⟩ := hS
  hQ.isStableSet.subset hSQ

/-- Downward monotonicity of `IsExtendableSet` under subset inclusion. -/
theorem IsExtendableSet.mono {D : Digraph V} {S T : Set V} (hT : D.IsExtendableSet T)
    (hST : S ⊆ T) : D.IsExtendableSet S :=
  let ⟨Q, hTQ, hQ⟩ := hT
  ⟨Q, hST.trans hTQ, hQ⟩

/-- Digraph isomorphisms preserve and reflect extendable sets under set image. -/
theorem Iso.isExtendableSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsExtendableSet (φ '' S) ↔ D.IsExtendableSet S := by
  constructor
  · rintro ⟨Q', hSQ', hQ'⟩
    refine ⟨φ.symm '' Q', ?_, ?_⟩
    · intro x hx
      exact ⟨φ x, hSQ' ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
    · exact (Iso.isStepKernel_image_iff φ.symm).mpr hQ'
  · rintro ⟨Q, hSQ, hQ⟩
    exact ⟨φ '' Q, Set.image_mono hSQ, (Iso.isStepKernel_image_iff φ).mpr hQ⟩

/-- A vertex `u` of `D` is extendable if `{u}` is an extendable set, i.e., `u` belongs to some
quasi-kernel of `D`. -/
@[expose] def IsExtendableVert (D : Digraph V) (u : V) : Prop := D.IsExtendableSet {u}

/-- Definitional unfolding of `IsExtendableVert`. -/
lemma isExtendableVert_def (D : Digraph V) (u : V) :
    D.IsExtendableVert u = D.IsExtendableSet {u} := rfl

/-- Characterization of `IsExtendableVert`. -/
@[grind =] theorem isExtendableVert_iff {D : Digraph V} {u : V} :
    D.IsExtendableVert u ↔ ∃ Q : Set V, u ∈ Q ∧ D.IsStepKernel 2 Q := by
  simp only [isExtendableVert_def, isExtendableSet_iff, Set.singleton_subset_iff]

/-- Every member of an extendable set is an extendable vertex. -/
theorem IsExtendableSet.isExtendableVert_of_mem {D : Digraph V} {S : Set V}
    (hS : D.IsExtendableSet S) {u : V} (hu : u ∈ S) : D.IsExtendableVert u :=
  hS.mono (Set.singleton_subset_iff.mpr hu)

/-- Every nonempty finite loopless digraph possesses at least one extendable vertex. -/
theorem IsLoopless.exists_isExtendableVert [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ u : V, D.IsExtendableVert u := by
  obtain ⟨Q, hQ⟩ := hD.exists_isStepKernel_two
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, huQ, -⟩ := hQ.stepCovers (Set.mem_univ v)
  exact ⟨u, isExtendableVert_iff.mpr ⟨Q, huQ, hQ⟩⟩

/-- Digraph isomorphisms preserve and reflect extendable vertices. -/
theorem Iso.isExtendableVert_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    E.IsExtendableVert (φ u) ↔ D.IsExtendableVert u := by
  rw [isExtendableVert_def, isExtendableVert_def, ← Set.image_singleton]
  exact Iso.isExtendableSet_image_iff φ

/-- The set of all extendable vertices of `D`. -/
@[expose] def extendableVertSet (D : Digraph V) : Set V := {u : V | D.IsExtendableVert u}

/-- Definitional unfolding of `extendableVertSet`. -/
lemma extendableVertSet_def (D : Digraph V) :
    D.extendableVertSet = {u : V | D.IsExtendableVert u} := rfl

/-- Membership characterization for `extendableVertSet`. -/
@[simp, grind =] theorem mem_extendableVertSet_iff {D : Digraph V} {u : V} :
    u ∈ D.extendableVertSet ↔ D.IsExtendableVert u := .rfl

/-- Digraph isomorphisms intertwine `extendableVertSet` with set image. -/
theorem Iso.image_extendableVertSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' D.extendableVertSet = E.extendableVertSet := by
  ext w
  simp only [Set.mem_image, mem_extendableVertSet_iff]
  refine ⟨?_, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact (Iso.isExtendableVert_iff φ).mpr hu
  · exact (Iso.isExtendableVert_iff φ.symm).mpr hw

/-- Every extendable set is contained in `D.extendableVertSet`. -/
theorem IsExtendableSet.subset_extendableVertSet {D : Digraph V} {S : Set V}
    (hS : D.IsExtendableSet S) : S ⊆ D.extendableVertSet :=
  fun _ hu ↦ hS.isExtendableVert_of_mem hu

/-- Inductive predicate characterizing vertex subsets `U ⊆ V` whose induced subdigraph `D.induce U`
is a Chvátal–Lovász subgraph of `D`, obtained from `Set.univ` by zero or more single-vertex CL
steps. -/
inductive IsCLSubset (D : Digraph V) : Set V → Prop where
  /-- Zero CL steps yield the full vertex set `Set.univ`. -/
  | refl : IsCLSubset D Set.univ
  /-- Performing a single-vertex CL step at `u ∈ U` removes `D.closedOutNeighborhood u` from `U`. -/
  | step {U : Set V} {u : V} (hu : u ∈ U) :
      IsCLSubset D U → IsCLSubset D (U \ D.closedOutNeighborhood u)

/-- Performing a simultaneous CL step at a stable subset `S ⊆ U` on a finite digraph preserves
`IsCLSubset`, decomposing into single-vertex CL steps over the elements of `S`. -/
theorem IsCLSubset.step_stableSet [Finite V] {D : Digraph V} {U S : Set V}
    (hU : D.IsCLSubset U) (hSU : S ⊆ U) (hS : D.IsStableSet S) :
    D.IsCLSubset (U \ D.closedOutImage S) := by
  suffices hrec : ∀ (m : ℕ) (U T : Set V), T.ncard = m →
      D.IsCLSubset U → T ⊆ U → D.IsStableSet T → D.IsCLSubset (U \ D.closedOutImage T) from
    hrec S.ncard U S rfl hU hSU hS
  intro m
  induction m with
  | zero =>
    intro U T hm hU _ _
    have hT : T = ∅ := (Set.ncard_eq_zero (Set.toFinite T)).mp hm
    subst hT
    simpa using hU
  | succ m ih =>
    intro U T hm hU hTU hT
    have hne : T.Nonempty := (Set.ncard_pos (Set.toFinite T)).mp (by omega)
    obtain ⟨u, huT⟩ := hne
    let T' : Set V := T \ {u}
    have hT_eq : T = insert u T' := (Set.insert_sdiff_self_of_mem huT).symm
    have hu_not_T' : u ∉ T' := fun h ↦ h.2 rfl
    have hm' : T'.ncard = m := by
      have h1 : T.ncard = (insert u T').ncard := congrArg Set.ncard hT_eq
      rw [Set.ncard_insert_of_notMem hu_not_T' (Set.toFinite _)] at h1
      omega
    have hstep1 : D.IsCLSubset (U \ D.closedOutNeighborhood u) := hU.step (hTU huT)
    have hT'_sub : T' ⊆ U \ D.closedOutNeighborhood u := by
      intro x ⟨hxT, hxu⟩
      refine ⟨hTU hxT, ?_⟩
      rw [mem_closedOutNeighborhood_iff]
      rintro (rfl | hux)
      · exact hxu rfl
      · exact hT huT hxT hux
    have hT'_st : D.IsStableSet T' := hT.subset Set.sdiff_subset
    have hstep2 := ih (U \ D.closedOutNeighborhood u) T' hm' hstep1 hT'_sub hT'_st
    have heq_set :
        (U \ D.closedOutNeighborhood u) \ D.closedOutImage T' = U \ D.closedOutImage T := by
      rw [hT_eq, Set.insert_eq, D.closedOutImage_union, D.closedOutImage_singleton]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    rwa [heq_set] at hstep2

/-- For any stable set `S` in a finite digraph `D`, `D.clStepSet S` is a CL subset of `D`. -/
theorem IsCLSubset.clStepSet [Finite V] {D : Digraph V} {S : Set V} (hS : D.IsStableSet S) :
    D.IsCLSubset (D.clStepSet S) := by
  have h := (IsCLSubset.refl (D := D)).step_stableSet (Set.subset_univ S) hS
  rwa [← Set.compl_eq_univ_sdiff, ← clStepSet_def] at h

/-- For any vertex `u` in `D`, `D.clStepSet {u}` is a CL subset of `D`. -/
theorem IsCLSubset.clStepSet_singleton (D : Digraph V) (u : V) :
    D.IsCLSubset (D.clStepSet {u}) := by
  have h := (IsCLSubset.refl (D := D)).step (Set.mem_univ u)
  rwa [← Set.compl_eq_univ_sdiff, ← Digraph.clStepSet_singleton] at h

/-- Transitivity of CL subgraphs: if `U` is a CL subset of `D` and `W` is a CL subset of
`D.induce U`, then `(↑) '' W` is a CL subset of `D`. -/
theorem IsCLSubset.trans_induce {D : Digraph V} {U : Set V} (hU : D.IsCLSubset U)
    {W : Set U} (hW : (D.induce U).IsCLSubset W) : D.IsCLSubset ((↑) '' W) := by
  induction hW with
  | refl => simpa only [Subtype.coe_image_univ] using hU
  | @step W' u hu _ ih =>
    have hstep : D.IsCLSubset (((↑) '' W') \ D.closedOutNeighborhood u.val) :=
      ih.step ⟨u, hu, rfl⟩
    have heq : ((↑) '' (W' \ (D.induce U).closedOutNeighborhood u)) =
        ((↑) '' W') \ D.closedOutNeighborhood u.val := by
      ext v
      simp only [Set.mem_image, Set.mem_sdiff, mem_closedOutNeighborhood_iff,
        Subtype.ext_iff, induce_adj]
      constructor
      · rintro ⟨x, ⟨hxW', hxNot⟩, rfl⟩
        exact ⟨⟨x, hxW', rfl⟩, hxNot⟩
      · rintro ⟨⟨x, hxW', rfl⟩, hxNot⟩
        exact ⟨x, ⟨hxW', hxNot⟩, rfl⟩
    rwa [heq]

/-- Every quasi-kernel `Q'` of a CL subgraph `D.induce U` of a loopless digraph `D` lifts via
iterated CL unsteps to a quasi-kernel `Q` of `D` containing `(↑) '' Q'` whose closed out-image in
`D` contains `(↑) '' ((D.induce U).closedOutImage Q')`. -/
theorem IsCLSubset.exists_isStepKernel_superset {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : D.IsCLSubset U) {Q' : Set U}
    (hQ' : (D.induce U).IsStepKernel 2 Q') :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ ((↑) '' Q') ⊆ Q ∧
      ((↑) '' ((D.induce U).closedOutImage Q')) ⊆ D.closedOutImage Q := by
  induction hU with
  | refl =>
    let φ := isoInduceUniv D
    refine ⟨φ '' Q', (Iso.isStepKernel_image_iff φ).mpr hQ', le_rfl, ?_⟩
    have himg := Iso.image_closedOutImage φ Q'
    exact himg.le
  | @step U₀ u hu _ ih =>
    let u₀ : U₀ := ⟨u, hu⟩
    let S₀ : Set U₀ := (D.induce U₀).clStepSet {u₀}
    let φ : (D.induce (U₀ \ D.closedOutNeighborhood u)).Iso ((D.induce U₀).induce S₀) :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, by
          rw [mem_clStepSet_iff, closedOutImage_singleton,
            mem_closedOutNeighborhood_iff, Subtype.ext_iff, induce_adj]
          exact x.property.2⟩
        invFun := fun y ↦ ⟨y.val.val, y.val.property, by
          have hy := y.property
          rw [mem_clStepSet_iff, closedOutImage_singleton,
            mem_closedOutNeighborhood_iff, Subtype.ext_iff, induce_adj] at hy
          exact hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          simp only [induce_adj]
          rfl }
    have hQ'_iso : ((D.induce U₀).induce S₀).IsStepKernel 2 (φ '' Q') :=
      (Iso.isStepKernel_image_iff φ).mpr hQ'
    let Q₀ : Set U₀ := (D.induce U₀).clUnstepSet {u₀} (φ '' Q')
    have hQ₀ : (D.induce U₀).IsStepKernel 2 Q₀ :=
      isStepKernel_two_clUnstepSet ((hD.induce U₀).isStableSet_singleton u₀) hQ'_iso
    obtain ⟨Q, hQ, hQ₀_sub, hcov_sub⟩ := ih hQ₀
    refine ⟨Q, hQ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hQ₀_sub ⟨⟨x.val, x.property.1⟩, image_subset_clUnstepSet _ _ _ ⟨φ x, ⟨x, hx, rfl⟩,
          rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx_iso : φ x ∈ ((D.induce U₀).induce S₀).closedOutImage (φ '' Q') := by
        rw [← Iso.image_closedOutImage φ]
        exact ⟨x, hx, rfl⟩
      have hx_Q₀ : (φ x).val ∈ (D.induce U₀).closedOutImage Q₀ :=
        image_closedOutImage_induce_subset_clUnstepSet (D.induce U₀) {u₀} (φ '' Q')
          ⟨φ x, hx_iso, rfl⟩
      exact hcov_sub ⟨(φ x).val, hx_Q₀, rfl⟩

/-- Any extendable set `S` in a CL subgraph `D.induce U` of a loopless digraph `D` pushes forward
to an extendable set `(↑) '' S` in `D`. -/
theorem IsCLSubset.isExtendableSet_image {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : D.IsCLSubset U) {S : Set U}
    (hS : (D.induce U).IsExtendableSet S) : D.IsExtendableSet ((↑) '' S) := by
  obtain ⟨Q', hSQ', hQ'⟩ := hS
  obtain ⟨Q, hQ, hQ'_sub, -⟩ := hU.exists_isStepKernel_superset hD hQ'
  exact ⟨Q, (Set.image_mono hSQ').trans hQ'_sub, hQ⟩

/-- Any extendable vertex `u` in a CL subgraph `D.induce U` of a loopless digraph `D` is an
extendable vertex in `D`. -/
theorem IsCLSubset.isExtendableVert_val {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : D.IsCLSubset U) {u : U}
    (hu : (D.induce U).IsExtendableVert u) : D.IsExtendableVert u.val := by
  rw [isExtendableVert_def, ← Set.image_singleton]
  exact hU.isExtendableSet_image hD hu

/-- If every quasi-kernel `Q` of `D` satisfies `(D.closedOutImage Q).ncard ≤ A`, then every
quasi-kernel `Q'` of any CL subgraph `D.induce U` satisfies
`((D.induce U).closedOutImage Q').ncard ≤ A`. -/
theorem IsCLSubset.ncard_closedOutImage_induce_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {A : ℕ} (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {U : Set V} (hU : D.IsCLSubset U) {Q' : Set U}
    (hQ' : (D.induce U).IsStepKernel 2 Q') :
    ((D.induce U).closedOutImage Q').ncard ≤ A := by
  obtain ⟨Q, hQ, -, hcov_sub⟩ := hU.exists_isStepKernel_superset hD hQ'
  calc
    ((D.induce U).closedOutImage Q').ncard =
        (((↑) '' ((D.induce U).closedOutImage Q') : Set V)).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (D.closedOutImage Q).ncard := Set.ncard_le_ncard hcov_sub (Set.toFinite _)
    _ ≤ A := hQA Q hQ

/-- If every quasi-kernel `Q` of `D` satisfies `(D.closedOutImage Q).ncard ≤ A`, then for every
extendable set `S` in a CL subgraph `D.induce U` of `D`, its ambient closed out-image satisfies
`(D.closedOutImage ((↑) '' S)).ncard ≤ A`. -/
theorem IsCLSubset.ncard_closedOutImage_of_isExtendableSet [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {U : Set V} (hU : D.IsCLSubset U) {S : Set U}
    (hS : (D.induce U).IsExtendableSet S) :
    (D.closedOutImage ((↑) '' S)).ncard ≤ A := by
  obtain ⟨Q, hSQ, hQ⟩ := hU.isExtendableSet_image hD hS
  exact (Set.ncard_le_ncard (D.closedOutImage_mono_right hSQ) (Set.toFinite _)).trans (hQA Q hQ)

end ExtendableAndCLSubgraphs

end Digraph
