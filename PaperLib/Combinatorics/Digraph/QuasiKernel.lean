module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Quasi-Kernels, Independent Sets, Two-Step Neighborhoods, and Chvátal–Lovász

This module develops the theory of independent sets, set-level directed neighborhoods and two-step
in-neighborhoods, sink-free and source-free digraphs, and quasi-kernels (`Digraph.IsQuasiKernel`)
on arbitrary and finite vertex types, building on `PaperLib.Combinatorics.Digraph.Basic`,
`Connectivity`, `MetricGirth`, and `Tournament`:

1. **Independent sets and maximal independent sets**:
   `Digraph.IsIndepSet` (forbidding self-loops inside the set, matching acyclic independence),
   hereditary monotonicity, converse invariance, acyclicity of induced subdigraphs, bridge to
   `SimpleGraph.IsIndepSet` on `D.toSimpleGraphInclusive` under `D.IsLoopless`, characterization as
   subsingletons in tournaments, and `Digraph.IsMaximalIndepSet` with Zorn extension
   (`Digraph.IsIndepSet.exists_isMaximalIndepSet_superset`) and loopless neighborhood covering.
2. **Set neighborhoods and two-step in-neighborhoods**:
   `Digraph.openInNeighborSet`, `Digraph.closedInNeighborSet`, `Digraph.openOutNeighborSet`,
   `Digraph.closedOutNeighborSet`, `Digraph.twoStepInNeighborSet`, and
   `Digraph.closedTwoStepInNeighborSet`, together with empty/singleton/union/converse identities,
   exact `Digraph.edist` infimum characterizations (`sInf ((D.edist u ·) '' S)` equals `1`, `≤ 1`,
   `2`, or `≤ 2`), and singleton agreement with `Digraph.closedInNeighborhood`.
3. **Sink-free, source-free, and non-sink source sets**:
   `Digraph.IsSinkFree`, `Digraph.IsSourceFree`, and `Digraph.nonSinkSourceSet`, with converse
   duality, adjacency and finite-degree characterizations, and isomorphism invariance.
4. **Quasi-kernels, minimal quasi-kernels, and Chvátal–Lovász**:
   `Digraph.IsQuasiKernel`, `Digraph.IsMinimalQuasiKernel`, partition of `V` into
   `Q ⊔ N⁻(Q) ⊔ N⁻⁻(Q)`, mandatory containment of sinks, tournament singleton-king equivalence,
   lifting from induced subdigraphs modulo closed in-neighborhoods of sinks, minimal quasi-kernel
   pruning for covered in-neighborhoods, the **Chvátal–Lovász theorem**
   (`Digraph.IsLoopless.exists_isQuasiKernel`), finite minimal quasi-kernel existence, and explicit
   witnesses showing sharpness of `[Finite V]` (via `(<)` on `ℕ`), sharpness of `IsLoopless`
   (via a 1-vertex self-loop), and singleton quasi-kernels in the cyclic `3`-tournament.

## Main declarations

- `Digraph.IsIndepSet`, `Digraph.IsMaximalIndepSet`, `Digraph.IsIndepSet.isAcyclic_induce`,
  `Digraph.IsLoopless.isIndepSet_iff_toSimpleGraphInclusive`,
  `Digraph.IsTournament.isIndepSet_iff_subsingleton`,
  `Digraph.IsIndepSet.exists_isMaximalIndepSet_superset`,
  `Digraph.IsLoopless.openInNeighborSet_union_openOutNeighborSet_of_isMaximalIndepSet`
- `Digraph.openInNeighborSet`, `Digraph.closedInNeighborSet`, `Digraph.openOutNeighborSet`,
  `Digraph.closedOutNeighborSet`, `Digraph.twoStepInNeighborSet`,
  `Digraph.closedTwoStepInNeighborSet`,
  `Digraph.mem_openInNeighborSet_iff_sInf_edist_eq_one`,
  `Digraph.mem_closedTwoStepInNeighborSet_iff_sInf_edist_le_two`
- `Digraph.IsSinkFree`, `Digraph.IsSourceFree`, `Digraph.nonSinkSourceSet`
- `Digraph.IsQuasiKernel`, `Digraph.IsMinimalQuasiKernel`,
  `Digraph.IsQuasiKernel.isSink_mem`, `Digraph.IsTournament.isQuasiKernel_iff_exists_singleton`,
  `Digraph.IsQuasiKernel.insert_isSink`,
  `Digraph.IsMinimalQuasiKernel.not_adj_openInNeighborSet_of_covered`,
  `Digraph.IsLoopless.exists_isQuasiKernel`,
  `Digraph.IsLoopless.exists_isMinimalQuasiKernel`
- `Digraph.exists_fin_one_not_isLoopless_not_exists_isQuasiKernel`,
  `Digraph.not_exists_isQuasiKernel_lt_nat`,
  `Digraph.cycTournamentFinThree_isQuasiKernel_singleton`

## References

* Jiangdong Ai, Xiangzhou Liu, Fei Peng, *A variable version of the quasi-kernel conjecture*,
  arXiv:2406.04887 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Independent Sets and Maximal Independent Sets -/

section IndependentSets
variable {V W : Type*}

/-- A vertex subset `I : Set V` is independent in `D` if no directed arc of `D` joins two vertices
of `I` (including self-loops). -/
def IsIndepSet (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v

/-- Definitional unfolding of `Digraph.IsIndepSet`. -/
lemma isIndepSet_def (D : Digraph V) (I : Set V) :
    D.IsIndepSet I = ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v := rfl

/-- Characterization of `Digraph.IsIndepSet`. -/
@[grind =] theorem isIndepSet_iff {D : Digraph V} {I : Set V} :
    D.IsIndepSet I ↔ ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v := .rfl

/-- The empty vertex set is independent in every digraph. -/
@[simp] theorem isIndepSet_empty (D : Digraph V) : D.IsIndepSet ∅ := by simp [isIndepSet_iff]

/-- Subsets of independent sets are independent. -/
theorem IsIndepSet.mono {D : Digraph V} {I₁ I₂ : Set V} (hsub : I₁ ⊆ I₂)
    (h : D.IsIndepSet I₂) : D.IsIndepSet I₁ :=
  fun _ hu _ hv ↦ h (hsub hu) (hsub hv)

/-- Independence is downward closed under spanning subdigraph inclusion. -/
theorem IsIndepSet.anti_digraph {D₁ D₂ : Digraph V} {I : Set V} (hle : D₁ ≤ D₂)
    (h : D₂.IsIndepSet I) : D₁.IsIndepSet I :=
  fun _ hu _ hv hadj ↦ h hu hv (hle hadj)

/-- No member of an independent set has a self-loop. -/
theorem IsIndepSet.not_adj_self {D : Digraph V} {I : Set V} (h : D.IsIndepSet I)
    {v : V} (hv : v ∈ I) : ¬ D.Adj v v :=
  h hv hv

/-- A singleton `{v}` is independent in `D` if and only if `v` has no self-loop. -/
@[simp] theorem isIndepSet_singleton_iff {D : Digraph V} {v : V} :
    D.IsIndepSet {v} ↔ ¬ D.Adj v v := by
  simp only [isIndepSet_iff, Set.mem_singleton_iff, forall_eq]

/-- In a loopless digraph, every singleton is independent. -/
theorem IsLoopless.isIndepSet_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.IsIndepSet {v} :=
  isIndepSet_singleton_iff.mpr (hD v)

/-- Inserting a vertex `v` into `I` yields an independent set if and only if `v` has no self-loop,
`I` is independent, and no arc connects `v` to or from `I`. -/
theorem isIndepSet_insert_iff {D : Digraph V} {v : V} {I : Set V} :
    D.IsIndepSet (insert v I) ↔
      ¬ D.Adj v v ∧ D.IsIndepSet I ∧ ∀ u ∈ I, ¬ D.Adj v u ∧ ¬ D.Adj u v := by
  simp only [isIndepSet_iff, Set.mem_insert_iff]
  constructor
  · intro h
    refine ⟨h (.inl rfl) (.inl rfl), fun u hu w hw ↦ h (.inr hu) (.inr hw),
      fun u hu ↦ ⟨h (.inl rfl) (.inr hu), h (.inr hu) (.inl rfl)⟩⟩
  · rintro ⟨hv, hI, hcross⟩ u (rfl | hu) w (rfl | hw)
    exacts [hv, (hcross w hw).1, (hcross u hu).2, hI hu hw]

/-- Arc reversal preserves and reflects independent sets. -/
@[simp] theorem isIndepSet_reverse_iff {D : Digraph V} {I : Set V} :
    D.reverse.IsIndepSet I ↔ D.IsIndepSet I :=
  ⟨fun h _ hu _ hv hadj ↦ h hv hu hadj, fun h _ hu _ hv hadj ↦ h hv hu hadj⟩

/-- Every independent set induces an empty (hence acyclic) subdigraph. -/
theorem IsIndepSet.induce_eq_bot {D : Digraph V} {I : Set V} (h : D.IsIndepSet I) :
    D.induce I = ⊥ := by
  ext x y
  simp only [induce_adj, bot_adj, iff_false]
  exact h x.property y.property

/-- Every independent set induces an acyclic subdigraph. -/
theorem IsIndepSet.isAcyclic_induce {D : Digraph V} {I : Set V} (h : D.IsIndepSet I) :
    (D.induce I).IsAcyclic := by
  rw [h.induce_eq_bot]
  exact isAcyclic_bot

/-- An independent set in `D` is independent in the inclusive underlying simple graph. -/
theorem IsIndepSet.toSimpleGraphInclusive {D : Digraph V} {I : Set V} (h : D.IsIndepSet I) :
    D.toSimpleGraphInclusive.IsIndepSet I := by
  rintro u hu v hv _ ⟨_, huv | hvu⟩
  exacts [h hu hv huv, h hv hu hvu]

/-- In a loopless digraph `D`, independence in `D` agrees with independence in
`D.toSimpleGraphInclusive`. -/
theorem IsLoopless.isIndepSet_iff_toSimpleGraphInclusive {D : Digraph V} (hD : D.IsLoopless)
    {I : Set V} : D.IsIndepSet I ↔ D.toSimpleGraphInclusive.IsIndepSet I := by
  refine ⟨IsIndepSet.toSimpleGraphInclusive, fun h u hu v hv hadj ↦ ?_⟩
  exact h hu hv (hD.ne_of_adj hadj) ⟨hD.ne_of_adj hadj, .inl hadj⟩

/-- In a tournament, every independent set is a subsingleton. -/
theorem IsTournament.isIndepSet_iff_subsingleton {D : Digraph V} (hD : D.IsTournament)
    {I : Set V} : D.IsIndepSet I ↔ I.Subsingleton := by
  refine ⟨fun h u hu v hv ↦ by_contra fun hne ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · rcases hD.adj_or_adj hne with huv | hvu
    exacts [h hu hv huv, h hv hu hvu]
  · rw [h hu hv]
    exact hD.isLoopless v

/-- Digraph isomorphisms preserve and reflect independent sets. -/
theorem Iso.isIndepSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {I : Set V} :
    E.IsIndepSet (φ '' I) ↔ D.IsIndepSet I := by
  refine ⟨fun h u hu v hv huv ↦ h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.map_rel_iff.mpr huv), ?_⟩
  rintro h x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ hxy
  exact h hu hv (φ.map_rel_iff.mp hxy)

/-- Lifting an independent set along a digraph homomorphism whose codomain restricts adjacency. -/
theorem IsIndepSet.induce_iff {D : Digraph V} {S : Set V} {I : Set S} :
    (D.induce S).IsIndepSet I ↔ D.IsIndepSet (Subtype.val '' I) := by
  refine ⟨?_, fun h x hx y hy hxy ↦ h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (induce_adj.mp hxy)⟩
  rintro h u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ huv
  exact h hx hy (induce_adj.mpr huv)

/-- A vertex subset `I` is a maximal independent set of `D` if it is maximally independent under
subset inclusion. -/
def IsMaximalIndepSet (D : Digraph V) (I : Set V) : Prop :=
  Maximal D.IsIndepSet I

/-- Definitional unfolding of `Digraph.IsMaximalIndepSet`. -/
lemma isMaximalIndepSet_def (D : Digraph V) (I : Set V) :
    D.IsMaximalIndepSet I = Maximal D.IsIndepSet I := rfl

/-- Characterization of `Digraph.IsMaximalIndepSet` by non-extendability via single vertices. -/
theorem isMaximalIndepSet_iff_insert {D : Digraph V} {I : Set V} :
    D.IsMaximalIndepSet I ↔ D.IsIndepSet I ∧ ∀ v : V, v ∉ I → ¬ D.IsIndepSet (insert v I) := by
  refine ⟨fun h ↦ ⟨h.prop, fun v hv hins ↦ ?_⟩, fun ⟨hI, hno⟩ ↦ ⟨hI, fun J hJ hIJ v hvJ ↦ ?_⟩⟩
  · exact hv (h.le_of_ge hins (Set.subset_insert v I) (Set.mem_insert v I))
  · by_contra hvI
    exact hno v hvI (hJ.mono (Set.insert_subset_iff.mpr ⟨hvJ, hIJ⟩))

/-- Every maximal independent set is independent. -/
theorem IsMaximalIndepSet.isIndepSet {D : Digraph V} {I : Set V} (h : D.IsMaximalIndepSet I) :
    D.IsIndepSet I := h.prop

/-- Every independent set `I₀` of any digraph `D` extends to a maximal independent set containing
`I₀`. -/
theorem IsIndepSet.exists_isMaximalIndepSet_superset {D : Digraph V} {I₀ : Set V}
    (hI₀ : D.IsIndepSet I₀) : ∃ I : Set V, I₀ ⊆ I ∧ D.IsMaximalIndepSet I := by
  have hchain : ∀ c ⊆ Set.ofPred D.IsIndepSet, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Set.ofPred D.IsIndepSet, ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, fun u ⟨I, hIc, hu⟩ v ⟨J, hJc, hv⟩ ↦ ?_, fun _ hz ↦ Set.subset_sUnion_of_mem hz⟩
    rcases hch.total hIc hJc with hIJ | hJI
    exacts [hc hJc (hIJ hu) hv, hc hIc hu (hJI hv)]
  obtain ⟨I, hsub, hmax⟩ := zorn_subset_nonempty (Set.ofPred D.IsIndepSet) hchain I₀ hI₀
  exact ⟨I, hsub, hmax⟩

end IndependentSets

/-! ### 2. Set Neighborhoods and Two-Step In-Neighborhoods -/

section SetNeighborhoods
variable {V : Type*}

/-- The open in-neighborhood `N⁻(S)` of `S`: vertices outside `S` having at least one out-neighbor
in `S`. -/
def openInNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  {u : V | u ∉ S ∧ ∃ v ∈ S, D.Adj u v}

/-- Definitional unfolding of `Digraph.openInNeighborSet`. -/
lemma openInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.openInNeighborSet S = {u : V | u ∉ S ∧ ∃ v ∈ S, D.Adj u v} := rfl

/-- Membership characterization for `Digraph.openInNeighborSet`. -/
@[simp, grind =] theorem mem_openInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.openInNeighborSet S ↔ u ∉ S ∧ ∃ v ∈ S, D.Adj u v := .rfl

/-- The closed in-neighborhood `N⁻[S] := S ∪ N⁻(S)` of `S`. -/
def closedInNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  S ∪ D.openInNeighborSet S

/-- Definitional unfolding of `Digraph.closedInNeighborSet`. -/
lemma closedInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.closedInNeighborSet S = S ∪ D.openInNeighborSet S := rfl

/-- Membership characterization for `Digraph.closedInNeighborSet`. -/
@[simp, grind =] theorem mem_closedInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.closedInNeighborSet S ↔ u ∈ S ∨ ∃ v ∈ S, D.Adj u v := by
  simp only [closedInNeighborSet_def, Set.mem_union, mem_openInNeighborSet_iff]
  exact ⟨fun h ↦ h.imp id And.right, fun h ↦
    h.elim .inl fun hex ↦ by by_cases hu : u ∈ S; exacts [.inl hu, .inr ⟨hu, hex⟩]⟩

/-- The open out-neighborhood `N⁺(S)` of `S`: vertices outside `S` having at least one in-neighbor
in `S`. -/
def openOutNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  {w : V | w ∉ S ∧ ∃ v ∈ S, D.Adj v w}

/-- Definitional unfolding of `Digraph.openOutNeighborSet`. -/
lemma openOutNeighborSet_def (D : Digraph V) (S : Set V) :
    D.openOutNeighborSet S = {w : V | w ∉ S ∧ ∃ v ∈ S, D.Adj v w} := rfl

/-- Membership characterization for `Digraph.openOutNeighborSet`. -/
@[simp, grind =] theorem mem_openOutNeighborSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.openOutNeighborSet S ↔ w ∉ S ∧ ∃ v ∈ S, D.Adj v w := .rfl

/-- The closed out-neighborhood `N⁺[S] := S ∪ N⁺(S)` of `S`. -/
def closedOutNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  S ∪ D.openOutNeighborSet S

/-- Definitional unfolding of `Digraph.closedOutNeighborSet`. -/
lemma closedOutNeighborSet_def (D : Digraph V) (S : Set V) :
    D.closedOutNeighborSet S = S ∪ D.openOutNeighborSet S := rfl

/-- Membership characterization for `Digraph.closedOutNeighborSet`. -/
@[simp, grind =] theorem mem_closedOutNeighborSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.closedOutNeighborSet S ↔ w ∈ S ∨ ∃ v ∈ S, D.Adj v w := by
  simp only [closedOutNeighborSet_def, Set.mem_union, mem_openOutNeighborSet_iff]
  exact ⟨fun h ↦ h.imp id And.right, fun h ↦
    h.elim .inl fun hex ↦ by by_cases hw : w ∈ S; exacts [.inl hw, .inr ⟨hw, hex⟩]⟩

/-- The strict two-step in-neighborhood `N⁻⁻(S)` of `S`: vertices at shortest directed distance
`2` from `S`. -/
def twoStepInNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  {u : V | u ∉ D.closedInNeighborSet S ∧ ∃ w ∈ D.openInNeighborSet S, D.Adj u w}

/-- Definitional unfolding of `Digraph.twoStepInNeighborSet`. -/
lemma twoStepInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.twoStepInNeighborSet S =
      {u : V | u ∉ D.closedInNeighborSet S ∧ ∃ w ∈ D.openInNeighborSet S, D.Adj u w} := rfl

/-- Membership characterization for `Digraph.twoStepInNeighborSet`. -/
@[simp, grind =] theorem mem_twoStepInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.twoStepInNeighborSet S ↔
      u ∉ D.closedInNeighborSet S ∧ ∃ w ∈ D.openInNeighborSet S, D.Adj u w := .rfl

/-- The closed two-step in-neighborhood `N⁻⁻[S] := N⁻[S] ∪ N⁻⁻(S)` of `S`. -/
def closedTwoStepInNeighborSet (D : Digraph V) (S : Set V) : Set V :=
  D.closedInNeighborSet S ∪ D.twoStepInNeighborSet S

/-- Definitional unfolding of `Digraph.closedTwoStepInNeighborSet`. -/
lemma closedTwoStepInNeighborSet_def (D : Digraph V) (S : Set V) :
    D.closedTwoStepInNeighborSet S = D.closedInNeighborSet S ∪ D.twoStepInNeighborSet S := rfl

/-- Membership characterization for `Digraph.closedTwoStepInNeighborSet`. -/
@[simp, grind =] theorem mem_closedTwoStepInNeighborSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.closedTwoStepInNeighborSet S ↔
      u ∈ S ∨ (∃ v ∈ S, D.Adj u v) ∨ ∃ w : V, D.Adj u w ∧ ∃ v ∈ S, D.Adj w v := by
  simp only [closedTwoStepInNeighborSet_def, Set.mem_union, mem_twoStepInNeighborSet_iff,
    mem_closedInNeighborSet_iff, mem_openInNeighborSet_iff]
  constructor
  · rintro ((hu | hu) | ⟨-, w, ⟨_, v, hv, hwv⟩, huw⟩)
    exacts [.inl hu, .inr (.inl hu), .inr (.inr ⟨w, huw, v, hv, hwv⟩)]
  · rintro (hu | hu | ⟨w, huw, v, hv, hwv⟩)
    · exact .inl (.inl hu)
    · exact .inl (.inr hu)
    · by_cases hcl : u ∈ S ∨ ∃ x ∈ S, D.Adj u x
      · exact .inl hcl
      · have hwS : w ∉ S := fun hw ↦ hcl (.inr ⟨w, hw, huw⟩)
        exact .inr ⟨hcl, w, ⟨hwS, v, hv, hwv⟩, huw⟩

@[simp] theorem openInNeighborSet_empty (D : Digraph V) : D.openInNeighborSet ∅ = ∅ := by
  ext; simp

@[simp] theorem closedInNeighborSet_empty (D : Digraph V) : D.closedInNeighborSet ∅ = ∅ := by
  ext; simp

@[simp] theorem openOutNeighborSet_empty (D : Digraph V) : D.openOutNeighborSet ∅ = ∅ := by
  ext; simp

@[simp] theorem closedOutNeighborSet_empty (D : Digraph V) : D.closedOutNeighborSet ∅ = ∅ := by
  ext; simp

@[simp] theorem twoStepInNeighborSet_empty (D : Digraph V) : D.twoStepInNeighborSet ∅ = ∅ := by
  ext; simp

@[simp] theorem closedTwoStepInNeighborSet_empty (D : Digraph V) :
    D.closedTwoStepInNeighborSet ∅ = ∅ := by
  ext; simp

/-- The open out-neighborhood of `S` in `D` equals the open in-neighborhood of `S` in `D.reverse`.
-/
theorem openOutNeighborSet_eq_openInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.openOutNeighborSet S = D.reverse.openInNeighborSet S := rfl

/-- The closed out-neighborhood of `S` in `D` equals the closed in-neighborhood of `S` in
`D.reverse`. -/
theorem closedOutNeighborSet_eq_closedInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.closedOutNeighborSet S = D.reverse.closedInNeighborSet S := rfl

@[simp] theorem openInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.openInNeighborSet S = D.openOutNeighborSet S := rfl

@[simp] theorem closedInNeighborSet_reverse (D : Digraph V) (S : Set V) :
    D.reverse.closedInNeighborSet S = D.closedOutNeighborSet S := rfl

/-- `S` is disjoint from its open in-neighborhood. -/
theorem disjoint_openInNeighborSet (D : Digraph V) (S : Set V) :
    Disjoint S (D.openInNeighborSet S) :=
  Set.disjoint_left.mpr fun _ hx h ↦ h.1 hx

/-- `S` is disjoint from its open out-neighborhood. -/
theorem disjoint_openOutNeighborSet (D : Digraph V) (S : Set V) :
    Disjoint S (D.openOutNeighborSet S) :=
  Set.disjoint_left.mpr fun _ hx h ↦ h.1 hx

/-- `D.closedInNeighborSet S` is disjoint from `D.twoStepInNeighborSet S`. -/
theorem disjoint_closedInNeighborSet_twoStepInNeighborSet (D : Digraph V) (S : Set V) :
    Disjoint (D.closedInNeighborSet S) (D.twoStepInNeighborSet S) :=
  Set.disjoint_left.mpr fun _ hx h ↦ h.1 hx

/-- Every set is contained in its closed in-neighborhood. -/
theorem subset_closedInNeighborSet (D : Digraph V) (S : Set V) : S ⊆ D.closedInNeighborSet S :=
  Set.subset_union_left

/-- Every closed in-neighborhood is contained in the closed two-step in-neighborhood. -/
theorem closedInNeighborSet_subset_closedTwoStepInNeighborSet (D : Digraph V) (S : Set V) :
    D.closedInNeighborSet S ⊆ D.closedTwoStepInNeighborSet S :=
  Set.subset_union_left

/-- Monotonicity of `closedInNeighborSet` under subset inclusion. -/
theorem closedInNeighborSet_mono {D : Digraph V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    D.closedInNeighborSet S₁ ⊆ D.closedInNeighborSet S₂ := by
  rintro u hu
  rw [mem_closedInNeighborSet_iff] at hu ⊢
  rcases hu with hu | ⟨v, hv, huv⟩
  exacts [.inl (h hu), .inr ⟨v, h hv, huv⟩]

/-- Monotonicity of `closedTwoStepInNeighborSet` under subset inclusion. -/
theorem closedTwoStepInNeighborSet_mono {D : Digraph V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    D.closedTwoStepInNeighborSet S₁ ⊆ D.closedTwoStepInNeighborSet S₂ := by
  rintro u hu
  rw [mem_closedTwoStepInNeighborSet_iff] at hu ⊢
  rcases hu with hu | ⟨v, hv, huv⟩ | ⟨w, huw, v, hv, hwv⟩
  exacts [.inl (h hu), .inr (.inl ⟨v, h hv, huv⟩), .inr (.inr ⟨w, huw, v, h hv, hwv⟩)]

/-- Closed in-neighborhoods of singletons agree with `Digraph.closedInNeighborhood`. -/
@[simp] theorem closedInNeighborSet_singleton_eq (D : Digraph V) (v : V) :
    D.closedInNeighborSet {v} = D.closedInNeighborhood v := by
  ext u
  simp only [mem_closedInNeighborSet_iff, Set.mem_singleton_iff, exists_eq_left,
    mem_closedInNeighborhood_iff]

/-- Open in-neighborhoods of singletons in a loopless digraph agree with `Digraph.inNeighborSet`. -/
theorem IsLoopless.openInNeighborSet_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.openInNeighborSet {v} = D.inNeighborSet v := by
  ext u
  simp only [mem_openInNeighborSet_iff, Set.mem_singleton_iff, exists_eq_left,
    mem_inNeighborSet_iff, and_iff_right_iff_imp]
  exact fun huv heq ↦ hD.not_adj_self v (heq ▸ huv)

/-- Open out-neighborhoods of singletons in a loopless digraph agree with `Digraph.outNeighborSet`.
-/
theorem IsLoopless.openOutNeighborSet_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.openOutNeighborSet {v} = D.outNeighborSet v :=
  (isLoopless_reverse_iff.mpr hD).openInNeighborSet_singleton v

/-- If `D.IsMaximalIndepSet I` and `D.IsLoopless`, then `I` together with its open in- and
out-neighborhoods covers all of `V`. -/
theorem IsLoopless.openInNeighborSet_union_openOutNeighborSet_of_isMaximalIndepSet
    {D : Digraph V} (hD : D.IsLoopless) {I : Set V} (hI : D.IsMaximalIndepSet I) :
    D.openInNeighborSet I ∪ D.openOutNeighborSet I = Iᶜ := by
  ext v
  simp only [Set.mem_union, mem_openInNeighborSet_iff, mem_openOutNeighborSet_iff,
    Set.mem_compl_iff]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    have hnot : ¬ D.IsIndepSet (insert v I) := (isMaximalIndepSet_iff_insert.mp hI).2 v hv
    rw [isIndepSet_insert_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu, hcross⟩ := hnot (hD v) hI.isIndepSet
    by_cases hvu : D.Adj v u
    exacts [.inl ⟨hv, u, hu, hvu⟩, .inr ⟨hv, u, hu, hcross hvu⟩]

/-- An open in-neighborhood of a set `S` consists precisely of vertices at extended directed
distance `1` from `S`. -/
theorem mem_openInNeighborSet_iff_sInf_edist_eq_one {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.openInNeighborSet S ↔ sInf ((fun v ↦ D.edist u v) '' S) = 1 := by
  constructor
  · rintro ⟨huS, v, hvS, huv⟩
    refine le_antisymm ?_ (le_sInf ?_)
    · exact (sInf_le (s := (fun x ↦ D.edist u x) '' S) ⟨v, hvS, rfl⟩).trans (edist_le_of_adj huv)
    · rintro _ ⟨w, hwS, rfl⟩
      exact Order.one_le_iff_pos.mpr (edist_pos_of_ne fun heq ↦ huS (heq ▸ hwS))
  · intro hinf
    have hne : ((fun v ↦ D.edist u v) '' S).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, sInf_empty] at hinf
      exact ENat.top_ne_one hinf
    obtain ⟨v, hvS, hv⟩ := csInf_mem hne
    change D.edist u v = _ at hv
    rw [hinf] at hv
    obtain ⟨huv, _⟩ := edist_eq_one_iff.mp hv
    refine ⟨fun huS ↦ ?_, v, hvS, huv⟩
    have hle : sInf ((fun w ↦ D.edist u w) '' S) ≤ 0 :=
      (sInf_le (s := (fun w ↦ D.edist u w) '' S) ⟨u, huS, rfl⟩).trans_eq (edist_self D u)
    rw [hinf] at hle
    exact ENat.one_ne_top (by simp at hle)

/-- A closed in-neighborhood of a set `S` consists precisely of vertices at extended directed
distance at most `1` from `S`. -/
theorem mem_closedInNeighborSet_iff_sInf_edist_le_one {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.closedInNeighborSet S ↔ sInf ((fun v ↦ D.edist u v) '' S) ≤ 1 := by
  rw [mem_closedInNeighborSet_iff]
  constructor
  · rintro (huS | ⟨v, hvS, huv⟩)
    · exact ((sInf_le (s := (fun w ↦ D.edist u w) '' S) ⟨u, huS, rfl⟩).trans_eq
        (edist_self D u)).trans zero_le_one
    · exact (sInf_le (s := (fun w ↦ D.edist u w) '' S) ⟨v, hvS, rfl⟩).trans (edist_le_of_adj huv)
  · intro hle
    have hne : ((fun v ↦ D.edist u v) '' S).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, sInf_empty, top_le_iff] at hle
      exact ENat.one_ne_top hle
    obtain ⟨v, hvS, hv⟩ := csInf_mem hne
    change D.edist u v = _ at hv
    have hle_v : D.edist u v ≤ 1 := hv ▸ hle
    by_cases huv : u = v
    · exact .inl (huv ▸ hvS)
    · have hge : (1 : ℕ∞) ≤ D.edist u v := Order.one_le_iff_pos.mpr (edist_pos_of_ne huv)
      exact .inr ⟨v, hvS, (edist_eq_one_iff.mp (le_antisymm hle_v hge)).1⟩

/-- A strict two-step in-neighborhood of a set `S` consists precisely of vertices at extended
directed distance `2` from `S`. -/
theorem mem_twoStepInNeighborSet_iff_sInf_edist_eq_two {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.twoStepInNeighborSet S ↔ sInf ((fun v ↦ D.edist u v) '' S) = 2 := by
  rw [mem_twoStepInNeighborSet_iff]
  constructor
  · rintro ⟨hncl, w, hw, huw⟩
    rw [mem_openInNeighborSet_iff] at hw
    obtain ⟨_, v, hvS, hwv⟩ := hw
    have hle : sInf ((fun x ↦ D.edist u x) '' S) ≤ 2 := by
      refine (sInf_le (s := (fun x ↦ D.edist u x) '' S) ⟨v, hvS, rfl⟩).trans ?_
      calc
        D.edist u v ≤ D.edist u w + D.edist w v := edist_triangle D u w v
        _ ≤ 1 + 1 := add_le_add (edist_le_of_adj huw) (edist_le_of_adj hwv)
        _ = 2 := rfl
    have hnotle : ¬ sInf ((fun x ↦ D.edist u x) '' S) ≤ 1 := by
      rwa [← mem_closedInNeighborSet_iff_sInf_edist_le_one]
    have hge : (2 : ℕ∞) ≤ sInf ((fun x ↦ D.edist u x) '' S) := by
      by_contra hlt
      exact hnotle (Order.le_of_lt_add_one (not_le.mp hlt))
    exact le_antisymm hle hge
  · intro hinf
    have hncl : u ∉ D.closedInNeighborSet S := by
      rw [mem_closedInNeighborSet_iff_sInf_edist_le_one, hinf]
      decide
    refine ⟨hncl, ?_⟩
    have hne : ((fun v ↦ D.edist u v) '' S).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, sInf_empty] at hinf
      exact ENat.top_ne_natCast 2 hinf
    obtain ⟨v, hvS, hv⟩ := csInf_mem hne
    change D.edist u v = _ at hv
    obtain ⟨p, -, hplen⟩ := exists_isPath_length_eq_of_edist_eq_coe (n := 2) (hv.trans hinf)
    cases p with
    | nil => simp at hplen
    | @cons w _ q e =>
      cases q with
      | nil => simp at hplen
      | @cons x _ r e' =>
        have hr : TauCeti.ArrowWalk.length r = 0 := by
          simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hplen ⊢
          omega
        have hux : u = x := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u x r hr
        have huw : D.Adj u w := hux ▸ e'.down
        have hwS : w ∉ S := fun hwS ↦
          hncl ((mem_closedInNeighborSet_iff).mpr (.inr ⟨w, hwS, huw⟩))
        exact ⟨w, ⟨hwS, v, hvS, e.down⟩, huw⟩

/-- A closed two-step in-neighborhood of a set `S` consists precisely of vertices at extended
directed distance at most `2` from `S`. -/
theorem mem_closedTwoStepInNeighborSet_iff_sInf_edist_le_two {D : Digraph V} {S : Set V}
    {u : V} : u ∈ D.closedTwoStepInNeighborSet S ↔ sInf ((fun v ↦ D.edist u v) '' S) ≤ 2 := by
  rw [closedTwoStepInNeighborSet_def, Set.mem_union,
    mem_closedInNeighborSet_iff_sInf_edist_le_one, mem_twoStepInNeighborSet_iff_sInf_edist_eq_two]
  constructor
  · rintro (hle | heq)
    · exact hle.trans (by decide)
    · exact heq.le
  · intro hle
    rcases le_iff_lt_or_eq.mp hle with hlt | heq
    · exact .inl (Order.le_of_lt_add_one hlt)
    · exact .inr heq

/-- Closed two-step in-neighborhoods in an induced subdigraph embed into those of the ambient
digraph. -/
theorem subtype_val_mem_closedTwoStepInNeighborSet_of_induce {D : Digraph V} {U : Set V}
    {Q : Set U} {x : U} (hx : x ∈ (D.induce U).closedTwoStepInNeighborSet Q) :
    x.val ∈ D.closedTwoStepInNeighborSet (Subtype.val '' Q) := by
  rw [mem_closedTwoStepInNeighborSet_iff] at hx ⊢
  rcases hx with hx | ⟨y, hy, hxy⟩ | ⟨z, hxz, y, hy, hzy⟩
  · exact .inl ⟨x, hx, rfl⟩
  · exact .inr (.inl ⟨y.val, ⟨y, hy, rfl⟩, induce_adj.mp hxy⟩)
  · exact .inr (.inr ⟨z.val, induce_adj.mp hxz, y.val, ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩)

/-- Digraph isomorphisms commute with `closedInNeighborSet`. -/
theorem Iso.closedInNeighborSet_image {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) : E.closedInNeighborSet (φ '' S) = φ '' (D.closedInNeighborSet S) := by
  ext w
  obtain ⟨u, rfl⟩ := φ.surjective w
  simp only [mem_closedInNeighborSet_iff, Set.mem_image, φ.injective.eq_iff, exists_eq_right]
  constructor
  · rintro (hu | ⟨_, ⟨v, hv, rfl⟩, huv⟩)
    exacts [.inl hu, .inr ⟨v, hv, φ.map_rel_iff.mp huv⟩]
  · rintro (hu | ⟨v, hv, huv⟩)
    exacts [.inl hu, .inr ⟨φ v, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr huv⟩]

/-- Digraph isomorphisms commute with `openInNeighborSet`. -/
theorem Iso.openInNeighborSet_image {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) : E.openInNeighborSet (φ '' S) = φ '' (D.openInNeighborSet S) := by
  ext w
  obtain ⟨u, rfl⟩ := φ.surjective w
  simp only [mem_openInNeighborSet_iff, Set.mem_image, φ.injective.eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hu, _, ⟨v, hv, rfl⟩, huv⟩
    exact ⟨hu, v, hv, φ.map_rel_iff.mp huv⟩
  · rintro ⟨hu, v, hv, huv⟩
    exact ⟨hu, φ v, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr huv⟩

/-- Digraph isomorphisms commute with `closedTwoStepInNeighborSet`. -/
theorem Iso.closedTwoStepInNeighborSet_image {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) :
    E.closedTwoStepInNeighborSet (φ '' S) = φ '' (D.closedTwoStepInNeighborSet S) := by
  ext w
  obtain ⟨u, rfl⟩ := φ.surjective w
  simp only [mem_closedTwoStepInNeighborSet_iff, Set.mem_image, φ.injective.eq_iff,
    exists_eq_right]
  constructor
  · rintro (hu | ⟨_, ⟨v, hv, rfl⟩, huv⟩ | ⟨z, huz, _, ⟨v, hv, rfl⟩, hzv⟩)
    · exact .inl hu
    · exact .inr (.inl ⟨v, hv, φ.map_rel_iff.mp huv⟩)
    · obtain ⟨y, rfl⟩ := φ.surjective z
      exact .inr (.inr ⟨y, φ.map_rel_iff.mp huz, v, hv, φ.map_rel_iff.mp hzv⟩)
  · rintro (hu | ⟨v, hv, huv⟩ | ⟨y, huy, v, hv, hyv⟩)
    · exact .inl hu
    · exact .inr (.inl ⟨φ v, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr huv⟩)
    · exact .inr (.inr ⟨φ y, φ.map_rel_iff.mpr huy, φ v, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr hyv⟩)

end SetNeighborhoods

/-! ### 3. Sink-Free and Source-Free Digraphs -/

section SinksAndSources
variable {V W : Type*}

/-- A digraph `D` is sink-free if no vertex is a sink (every vertex has an outgoing arc). -/
def IsSinkFree (D : Digraph V) : Prop := ∀ v : V, ¬ D.IsSink v

/-- Definitional unfolding of `Digraph.IsSinkFree`. -/
lemma isSinkFree_def (D : Digraph V) : D.IsSinkFree = ∀ v : V, ¬ D.IsSink v := rfl

/-- Characterization of `Digraph.IsSinkFree` via outgoing neighbors at every vertex. -/
@[grind =] theorem isSinkFree_iff {D : Digraph V} :
    D.IsSinkFree ↔ ∀ v : V, ∃ w : V, D.Adj v w := by
  simp only [isSinkFree_def, isSink_iff, not_forall, not_not]

/-- A digraph `D` is source-free if no vertex is a source (every vertex has an incoming arc). -/
def IsSourceFree (D : Digraph V) : Prop := ∀ v : V, ¬ D.IsSource v

/-- Definitional unfolding of `Digraph.IsSourceFree`. -/
lemma isSourceFree_def (D : Digraph V) : D.IsSourceFree = ∀ v : V, ¬ D.IsSource v := rfl

/-- Characterization of `Digraph.IsSourceFree` via incoming neighbors at every vertex. -/
@[grind =] theorem isSourceFree_iff {D : Digraph V} :
    D.IsSourceFree ↔ ∀ v : V, ∃ u : V, D.Adj u v := by
  simp only [isSourceFree_def, isSource_iff, not_forall, not_not]

@[simp] theorem isSinkFree_reverse_iff {D : Digraph V} : D.reverse.IsSinkFree ↔ D.IsSourceFree := by
  simp only [isSinkFree_iff, isSourceFree_iff, reverse_adj]

@[simp] theorem isSourceFree_reverse_iff {D : Digraph V} : D.reverse.IsSourceFree ↔ D.IsSinkFree :=
  by simp only [isSourceFree_iff, isSinkFree_iff, reverse_adj]

/-- Being sink-free is upward closed under spanning subdigraph inclusion. -/
theorem IsSinkFree.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsSinkFree) :
    D₂.IsSinkFree := fun v hs ↦ h v (hs.anti hle)

/-- Every sink-free digraph on a finite vertex type has positive outdegree everywhere. -/
theorem isSinkFree_iff_forall_outDegree_pos [Fintype V] {D : Digraph V} :
    D.IsSinkFree ↔ ∀ v : V, 0 < D.outDegree v := by
  simp only [isSinkFree_iff, outDegree_pos_iff]

/-- Every source-free digraph on a finite vertex type has positive indegree everywhere. -/
theorem isSourceFree_iff_forall_inDegree_pos [Fintype V] {D : Digraph V} :
    D.IsSourceFree ↔ ∀ v : V, 0 < D.inDegree v := by
  simp only [isSourceFree_iff, inDegree_pos_iff]

/-- Digraph isomorphisms preserve and reflect sink-freeness. -/
theorem Iso.isSinkFree_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsSinkFree ↔ E.IsSinkFree := by
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ h (φ v) (φ.isSink_iff.mpr hv)⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact h v (φ.isSink_iff.mp hw)

/-- The set of vertices in `D` that are sources (`D.IsSource v`) and not sinks (`¬ D.IsSink v`).
-/
def nonSinkSourceSet (D : Digraph V) : Set V := {v : V | D.IsSource v ∧ ¬ D.IsSink v}

/-- Definitional unfolding of `Digraph.nonSinkSourceSet`. -/
lemma nonSinkSourceSet_def (D : Digraph V) :
    D.nonSinkSourceSet = {v : V | D.IsSource v ∧ ¬ D.IsSink v} := rfl

/-- Membership characterization for `Digraph.nonSinkSourceSet`. -/
@[simp, grind =] theorem mem_nonSinkSourceSet_iff {D : Digraph V} {v : V} :
    v ∈ D.nonSinkSourceSet ↔ D.IsSource v ∧ ¬ D.IsSink v := .rfl

/-- In a sink-free digraph, `D.nonSinkSourceSet` is the set of all sources. -/
theorem IsSinkFree.nonSinkSourceSet_eq {D : Digraph V} (h : D.IsSinkFree) :
    D.nonSinkSourceSet = {v : V | D.IsSource v} := by
  ext v
  simp [h v]

/-- Digraph isomorphisms transport `D.nonSinkSourceSet` via `φ ''`. -/
theorem Iso.nonSinkSourceSet_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.nonSinkSourceSet = φ '' D.nonSinkSourceSet := by
  ext w
  obtain ⟨v, rfl⟩ := φ.surjective w
  simp [φ.isSource_iff, φ.isSink_iff]

end SinksAndSources

/-! ### 4. Quasi-Kernels, Minimal Quasi-Kernels, and Chvátal–Lovász -/

section QuasiKernels
variable {V W : Type*}

/-- A vertex subset `Q : Set V` is a quasi-kernel of `D` if it is independent and every vertex in
`V` reaches `Q` in at most two directed steps (`D.closedTwoStepInNeighborSet Q = Set.univ`). -/
def IsQuasiKernel (D : Digraph V) (Q : Set V) : Prop :=
  D.IsIndepSet Q ∧ D.closedTwoStepInNeighborSet Q = Set.univ

/-- Definitional unfolding of `Digraph.IsQuasiKernel`. -/
lemma isQuasiKernel_def (D : Digraph V) (Q : Set V) :
    D.IsQuasiKernel Q = (D.IsIndepSet Q ∧ D.closedTwoStepInNeighborSet Q = Set.univ) := rfl

/-- Characterization of `Digraph.IsQuasiKernel`. -/
@[grind =] theorem isQuasiKernel_iff {D : Digraph V} {Q : Set V} :
    D.IsQuasiKernel Q ↔ D.IsIndepSet Q ∧ D.closedTwoStepInNeighborSet Q = Set.univ := .rfl

/-- Pointwise characterization of `Digraph.IsQuasiKernel`. -/
theorem isQuasiKernel_iff_forall {D : Digraph V} {Q : Set V} :
    D.IsQuasiKernel Q ↔
      D.IsIndepSet Q ∧ ∀ u : V, u ∈ Q ∨ (∃ v ∈ Q, D.Adj u v) ∨
        ∃ w : V, D.Adj u w ∧ ∃ v ∈ Q, D.Adj w v := by
  simp only [isQuasiKernel_def, Set.eq_univ_iff_forall, mem_closedTwoStepInNeighborSet_iff]

/-- Every quasi-kernel is independent. -/
theorem IsQuasiKernel.isIndepSet {D : Digraph V} {Q : Set V} (h : D.IsQuasiKernel Q) :
    D.IsIndepSet Q := h.1

/-- Every vertex lies in the closed two-step in-neighborhood of any quasi-kernel. -/
theorem IsQuasiKernel.mem_closedTwoStepInNeighborSet {D : Digraph V} {Q : Set V}
    (h : D.IsQuasiKernel Q) (u : V) : u ∈ D.closedTwoStepInNeighborSet Q :=
  h.2 ▸ Set.mem_univ u

/-- The empty set is a quasi-kernel of `D` if and only if `V` is empty. -/
@[simp] theorem isQuasiKernel_empty_iff {D : Digraph V} : D.IsQuasiKernel ∅ ↔ IsEmpty V := by
  simp [isQuasiKernel_iff, Set.eq_univ_iff_forall, isEmpty_iff]

/-- Every quasi-kernel of a digraph on a nonempty vertex type is nonempty. -/
theorem IsQuasiKernel.nonempty [Nonempty V] {D : Digraph V} {Q : Set V} (h : D.IsQuasiKernel Q) :
    Q.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact not_isEmpty_of_nonempty V (isQuasiKernel_empty_iff.mp h)

/-- Every sink of `D` belongs to every quasi-kernel of `D`. -/
theorem IsQuasiKernel.isSink_mem {D : Digraph V} {Q : Set V} (hQ : D.IsQuasiKernel Q) {v : V}
    (hv : D.IsSink v) : v ∈ Q := by
  rcases (isQuasiKernel_iff_forall.mp hQ).2 v with hvQ | ⟨w, -, hvw⟩ | ⟨w, hvw, -⟩
  exacts [hvQ, (hv w hvw).elim, (hv w hvw).elim]

/-- Every quasi-kernel `Q` partitions `V` into `Q`, `D.openInNeighborSet Q`, and
`D.twoStepInNeighborSet Q`. -/
theorem IsQuasiKernel.union_eq_univ {D : Digraph V} {Q : Set V} (hQ : D.IsQuasiKernel Q) :
    Q ∪ D.openInNeighborSet Q ∪ D.twoStepInNeighborSet Q = Set.univ := by
  simpa only [closedTwoStepInNeighborSet_def, closedInNeighborSet_def] using hQ.2

/-- A singleton `{q}` is a quasi-kernel of `D` if and only if `q` has no self-loop and `q` is a
king in `D.reverse`. -/
theorem isQuasiKernel_singleton_iff_reverse_isKing {D : Digraph V} {q : V} :
    D.IsQuasiKernel {q} ↔ ¬ D.Adj q q ∧ D.reverse.IsKing q := by
  rw [isQuasiKernel_iff_forall, isIndepSet_singleton_iff, isKing_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left, reverse_adj, and_comm]

/-- In a nonempty tournament `D`, `Q` is a quasi-kernel of `D` if and only if `Q = {q}` for some
king `q` of `D.reverse`. -/
theorem IsTournament.isQuasiKernel_iff_exists_singleton [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) {Q : Set V} :
    D.IsQuasiKernel Q ↔ ∃ q : V, Q = {q} ∧ D.reverse.IsKing q := by
  constructor
  · intro hQ
    have hsub : Q.Subsingleton := (hD.isIndepSet_iff_subsingleton).mp hQ.isIndepSet
    rcases hsub.eq_empty_or_singleton with rfl | ⟨q, rfl⟩
    · exact ((not_isEmpty_of_nonempty V) (isQuasiKernel_empty_iff.mp hQ)).elim
    · exact ⟨q, rfl, (isQuasiKernel_singleton_iff_reverse_isKing.mp hQ).2⟩
  · rintro ⟨q, rfl, hq⟩
    exact isQuasiKernel_singleton_iff_reverse_isKing.mpr ⟨hD.isLoopless q, hq⟩

/-- Digraph isomorphisms preserve and reflect quasi-kernels. -/
theorem Iso.isQuasiKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {Q : Set V} :
    E.IsQuasiKernel (φ '' Q) ↔ D.IsQuasiKernel Q := by
  rw [isQuasiKernel_iff, isQuasiKernel_iff, φ.isIndepSet_image_iff,
    φ.closedTwoStepInNeighborSet_image]
  refine and_congr_right' ?_
  rw [← Set.image_univ_of_surjective φ.surjective, Set.image_eq_image φ.injective]

/-- Lifting a quasi-kernel of `D[(D.closedInNeighborSet {v})ᶜ]` together with a sink `v` of `D`.
-/
theorem IsQuasiKernel.insert_isSink {D : Digraph V} {v : V} (hv_loop : ¬ D.Adj v v)
    (hv : D.IsSink v) {Q : Set ((D.closedInNeighborSet {v})ᶜ : Set V)}
    (hQ : (D.induce (D.closedInNeighborSet {v})ᶜ).IsQuasiKernel Q) :
    D.IsQuasiKernel (insert v (Subtype.val '' Q)) := by
  rw [isQuasiKernel_iff_forall]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [isIndepSet_insert_iff]
    refine ⟨hv_loop, IsIndepSet.induce_iff.mp hQ.isIndepSet, fun w ⟨y, _, hyw⟩ ↦ ?_⟩
    exact ⟨fun hvw ↦ hv w hvw, fun hwv ↦ y.property (hyw ▸ (closedInNeighborSet_singleton_eq D v ▸
      mem_closedInNeighborhood_of_adj hwv))⟩
  · by_cases hu : u ∈ D.closedInNeighborSet {v}
    · rw [mem_closedInNeighborSet_iff] at hu
      rcases hu with huv | ⟨w, hw, huw⟩
      · exact .inl (Set.mem_insert_iff.mpr (.inl (Set.mem_singleton_iff.mp huv)))
      · exact .inr (.inl ⟨v, Set.mem_insert v _, (Set.mem_singleton_iff.mp hw) ▸ huw⟩)
    · have hmem := subtype_val_mem_closedTwoStepInNeighborSet_of_induce
        (hQ.mem_closedTwoStepInNeighborSet ⟨u, hu⟩)
      rw [mem_closedTwoStepInNeighborSet_iff] at hmem
      rcases hmem with h1 | ⟨w, hw, huw⟩ | ⟨z, huz, w, hw, hzw⟩
      · exact .inl (.inr h1)
      · exact .inr (.inl ⟨w, .inr hw, huw⟩)
      · exact .inr (.inr ⟨z, huz, w, .inr hw, hzw⟩)

/-- A vertex subset `Q` is a minimal quasi-kernel of `D` if it is a minimal element under
inclusion among quasi-kernels of `D`. -/
def IsMinimalQuasiKernel (D : Digraph V) (Q : Set V) : Prop :=
  Minimal D.IsQuasiKernel Q

/-- Definitional unfolding of `Digraph.IsMinimalQuasiKernel`. -/
lemma isMinimalQuasiKernel_def (D : Digraph V) (Q : Set V) :
    D.IsMinimalQuasiKernel Q = Minimal D.IsQuasiKernel Q := rfl

/-- Characterization of `Digraph.IsMinimalQuasiKernel`. -/
theorem isMinimalQuasiKernel_iff {D : Digraph V} {Q : Set V} :
    D.IsMinimalQuasiKernel Q ↔ D.IsQuasiKernel Q ∧ ∀ Q' ⊂ Q, ¬ D.IsQuasiKernel Q' :=
  ⟨fun h ↦ ⟨h.1, fun _ hss hQ' ↦ hss.not_subset (h.2 hQ' hss.subset)⟩,
    fun ⟨hQ, hno⟩ ↦ ⟨hQ, fun Q' hQ' hsub ↦ by_contra fun hn ↦
      hno Q' (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hn (heq ▸ le_rfl)⟩) hQ'⟩⟩

/-- Every minimal quasi-kernel is a quasi-kernel. -/
theorem IsMinimalQuasiKernel.isQuasiKernel {D : Digraph V} {Q : Set V}
    (h : D.IsMinimalQuasiKernel Q) : D.IsQuasiKernel Q := h.prop

/-- **Minimal quasi-kernel pruning lemma**: if `Q` is a minimal quasi-kernel of `D`, `q ∈ Q`, and
every `n ∈ D.openInNeighborSet Q` has an out-neighbor in `Q \ {q}`, then `q` has no out-neighbor
in `D.openInNeighborSet Q`. -/
theorem IsMinimalQuasiKernel.not_adj_openInNeighborSet_of_covered {D : Digraph V} {Q : Set V}
    (hQ : D.IsMinimalQuasiKernel Q) {q : V} (hq : q ∈ Q)
    (hcov : ∀ n ∈ D.openInNeighborSet Q, ∃ q₁ ∈ Q \ {q}, D.Adj n q₁)
    {n : V} (hn : n ∈ D.openInNeighborSet Q) : ¬ D.Adj q n := by
  intro hqn
  have hdrop : D.IsQuasiKernel (Q \ {q}) := by
    rw [isQuasiKernel_iff_forall]
    refine ⟨hQ.isQuasiKernel.isIndepSet.mono Set.sdiff_subset, fun u ↦ ?_⟩
    rcases eq_or_ne u q with rfl | huq
    · obtain ⟨q₁, hq₁, hnq₁⟩ := hcov n hn
      exact .inr (.inr ⟨n, hqn, q₁, hq₁, hnq₁⟩)
    · rcases (isQuasiKernel_iff_forall.mp hQ.isQuasiKernel).2 u with hu | ⟨v, hv, huv⟩ |
          ⟨w, huw, v, hv, hwv⟩
      · exact .inl ⟨hu, huq⟩
      · by_cases hvq : v = q
        · have huN : u ∈ D.openInNeighborSet Q := by
            refine ⟨fun huQ ↦ hQ.isQuasiKernel.isIndepSet huQ hv huv, v, hv, huv⟩
          obtain ⟨q₁, hq₁, huq₁⟩ := hcov u huN
          exact .inr (.inl ⟨q₁, hq₁, huq₁⟩)
        · exact .inr (.inl ⟨v, ⟨hv, hvq⟩, huv⟩)
      · by_cases hwQ : w ∈ Q
        · exact .inr (.inl ⟨w, ⟨hwQ, fun heq ↦ hQ.isQuasiKernel.isIndepSet hwQ hv (heq ▸ hwv)⟩,
            huw⟩)
        · obtain ⟨q₁, hq₁, hwq₁⟩ := hcov w ⟨hwQ, v, hv, hwv⟩
          exact .inr (.inr ⟨w, huw, q₁, hq₁, hwq₁⟩)
  have hss : Q \ {q} ⊂ Q := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hq).2 rfl⟩
  exact (isMinimalQuasiKernel_iff.mp hQ).2 (Q \ {q}) hss hdrop

/-- On a finite vertex type, every quasi-kernel `Q₀` contains a minimal quasi-kernel `Q ⊆ Q₀`. -/
theorem IsQuasiKernel.exists_isMinimalQuasiKernel_subset [Finite V] {D : Digraph V} {Q₀ : Set V}
    (hQ₀ : D.IsQuasiKernel Q₀) : ∃ Q : Set V, Q ⊆ Q₀ ∧ D.IsMinimalQuasiKernel Q := by
  cases nonempty_fintype V
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun F ↦ (F : Set V) ⊆ Q₀ ∧ D.IsQuasiKernel F
  have hS : S.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := Q₀.toFinite.exists_finset_coe
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ ▸ Set.Subset.rfl, hF₀ ▸ hQ₀⟩⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image S Finset.card hS
  rw [Finset.mem_filter] at hF
  refine ⟨F, hF.2.1, isMinimalQuasiKernel_iff.mpr ⟨hF.2.2, fun Q' hss hQ' ↦ ?_⟩⟩
  obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
  have hF'S : F' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hF' ▸ hss.subset.trans hF.2.1, hF' ▸ hQ'⟩
  have hcard : F'.card < F.card := Finset.card_lt_card (by
    rw [← Finset.coe_ssubset, hF']; exact hss)
  exact (Nat.not_lt_of_ge (hmin F' hF'S)) hcard

/-- **Chvátal–Lovász Theorem (1974)**: every finite loopless digraph possesses at least one
quasi-kernel. -/
theorem IsLoopless.exists_isQuasiKernel [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsQuasiKernel Q := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V D with
  | ind n ih =>
    by_cases hem : IsEmpty V
    · exact ⟨∅, isQuasiKernel_empty_iff.mpr hem⟩
    · rw [not_isEmpty_iff] at hem
      obtain ⟨v⟩ := hem
      let U : Set V := (D.closedInNeighborSet {v})ᶜ
      have hvU : v ∉ U := by
        simp only [U, Set.mem_compl_iff, not_not, closedInNeighborSet_singleton_eq]
        exact D.self_mem_closedInNeighborhood v
      have hcard : Nat.card U < n := by
        subst hn
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hU ↦ hvU (hU ▸ Set.mem_univ v))
      obtain ⟨Q_U, hQ_U⟩ := ih (Nat.card U) hcard (hD.induce U) rfl
      by_cases hex : ∃ q ∈ Subtype.val '' Q_U, D.Adj v q
      · obtain ⟨q₀, hq₀, hvq₀⟩ := hex
        refine ⟨Subtype.val '' Q_U, isQuasiKernel_iff_forall.mpr
          ⟨IsIndepSet.induce_iff.mp hQ_U.isIndepSet, fun x ↦ ?_⟩⟩
        by_cases hx : x ∈ U
        · have hmem := subtype_val_mem_closedTwoStepInNeighborSet_of_induce
            (hQ_U.mem_closedTwoStepInNeighborSet ⟨x, hx⟩)
          rw [mem_closedTwoStepInNeighborSet_iff] at hmem
          exact hmem
        · simp only [U, Set.mem_compl_iff, not_not, mem_closedInNeighborSet_iff,
            Set.mem_singleton_iff, exists_eq_left] at hx
          rcases hx with rfl | hxv
          · exact .inr (.inl ⟨q₀, hq₀, hvq₀⟩)
          · exact .inr (.inr ⟨v, hxv, q₀, hq₀, hvq₀⟩)
      · push Not at hex
        refine ⟨insert v (Subtype.val '' Q_U), isQuasiKernel_iff_forall.mpr ⟨?_, fun x ↦ ?_⟩⟩
        · rw [isIndepSet_insert_iff]
          refine ⟨hD v, IsIndepSet.induce_iff.mp hQ_U.isIndepSet, fun w ⟨y, _, hyw⟩ ↦ ?_⟩
          refine ⟨hex w ⟨y, ‹_›, hyw⟩, fun hwv ↦ y.property ?_⟩
          rw [closedInNeighborSet_singleton_eq, hyw]
          exact mem_closedInNeighborhood_of_adj hwv
        · by_cases hx : x ∈ U
          · have hmem := subtype_val_mem_closedTwoStepInNeighborSet_of_induce
              (hQ_U.mem_closedTwoStepInNeighborSet ⟨x, hx⟩)
            rw [mem_closedTwoStepInNeighborSet_iff] at hmem
            rcases hmem with h1 | ⟨y, hy, hxy⟩ | ⟨z, hxz, y, hy, hzy⟩
            · exact .inl (.inr h1)
            · exact .inr (.inl ⟨y, .inr hy, hxy⟩)
            · exact .inr (.inr ⟨z, hxz, y, .inr hy, hzy⟩)
          · simp only [U, Set.mem_compl_iff, not_not, mem_closedInNeighborSet_iff,
              Set.mem_singleton_iff, exists_eq_left] at hx
            rcases hx with rfl | hxv
            · exact .inl (.inl rfl)
            · exact .inr (.inl ⟨v, .inl rfl, hxv⟩)

/-- Every finite loopless digraph possesses at least one minimal quasi-kernel. -/
theorem IsLoopless.exists_isMinimalQuasiKernel [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsMinimalQuasiKernel Q := by
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_isQuasiKernel
  obtain ⟨Q, -, hQ⟩ := hQ₀.exists_isMinimalQuasiKernel_subset
  exact ⟨Q, hQ⟩

/-- Finite-set (`Finset V`) version of the Chvátal–Lovász theorem. -/
theorem IsLoopless.exists_isQuasiKernel_finset [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Finset V, D.IsQuasiKernel (Q : Set V) := by
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_isQuasiKernel
  obtain ⟨Q, hQ⟩ := Q₀.toFinite.exists_finset_coe
  exact ⟨Q, hQ ▸ hQ₀⟩

end QuasiKernels

/-! ### 5. Finite Cardinality Bridges -/

section FinsetBridges
variable {V : Type*}

/-- Closed two-step in-neighborhood decomposes as the disjoint union of `Q`, `N⁻(Q)`, and `N⁻⁻(Q)`.
-/
theorem closedTwoStepInNeighborSet_partition [Finite V] (D : Digraph V) (Q : Set V) :
    (D.closedTwoStepInNeighborSet Q).ncard =
      Q.ncard + (D.openInNeighborSet Q).ncard + (D.twoStepInNeighborSet Q).ncard := by
  have h1 : (D.closedInNeighborSet Q).ncard = Q.ncard + (D.openInNeighborSet Q).ncard := by
    rw [closedInNeighborSet_def]
    exact Set.ncard_union_eq (D.disjoint_openInNeighborSet Q) Q.toFinite
      (D.openInNeighborSet Q).toFinite
  rw [closedTwoStepInNeighborSet_def,
    Set.ncard_union_eq (D.disjoint_closedInNeighborSet_twoStepInNeighborSet Q)
      (D.closedInNeighborSet Q).toFinite (D.twoStepInNeighborSet Q).toFinite, h1]

/-- For a finite digraph `D` and set `S`, `(D.closedInNeighborSet S).ncard` equals
`S.ncard + (D.openInNeighborSet S).ncard`. -/
theorem ncard_closedInNeighborSet [Finite V] (D : Digraph V) (S : Set V) :
    (D.closedInNeighborSet S).ncard = S.ncard + (D.openInNeighborSet S).ncard := by
  rw [closedInNeighborSet_def]
  exact Set.ncard_union_eq (D.disjoint_openInNeighborSet S) S.toFinite
    (D.openInNeighborSet S).toFinite

/-- For a maximal independent set `I` in a finite loopless digraph `D`,
`D.openInNeighborSet I` and `D.openOutNeighborSet I` cover `Iᶜ`. -/
theorem IsLoopless.card_le_ncard_add_ncard_of_isMaximalIndepSet [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {I : Set V} (hI : D.IsMaximalIndepSet I) :
    Fintype.card V ≤
      I.ncard + (D.openInNeighborSet I).ncard + (D.openOutNeighborSet I).ncard := by
  have huniv : I ∪ (D.openInNeighborSet I ∪ D.openOutNeighborSet I) = Set.univ := by
    rw [hD.openInNeighborSet_union_openOutNeighborSet_of_isMaximalIndepSet hI,
      Set.union_compl_self]
  have hle : (Set.univ : Set V).ncard ≤
      I.ncard + ((D.openInNeighborSet I).ncard + (D.openOutNeighborSet I).ncard) := by
    rw [← huniv]
    exact (Set.ncard_union_le I _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

end FinsetBridges

/-! ### 6. Nontrivial Witnesses and Sharpness Boundaries -/

section Witnesses

/-- Sharpness of `IsLoopless`: a single vertex with a self-loop has no quasi-kernel. -/
theorem exists_fin_one_not_isLoopless_not_exists_isQuasiKernel :
    ∃ D : Digraph (Fin 1), ¬ D.IsLoopless ∧ ¬ ∃ Q : Set (Fin 1), D.IsQuasiKernel Q := by
  refine ⟨⊤, fun h ↦ h 0 trivial, ?_⟩
  rintro ⟨Q, hQ⟩
  obtain ⟨x, hx⟩ := hQ.nonempty
  have : x = 0 := Subsingleton.elim x 0
  exact hQ.isIndepSet.not_adj_self hx (by simp [this])

/-- Sharpness of `[Finite V]`: the infinite strict-order digraph `(ℕ, <)` is loopless yet admits
no quasi-kernel. -/
theorem not_exists_isQuasiKernel_lt_nat :
    ∃ D : Digraph ℕ, D.IsLoopless ∧ ¬ ∃ Q : Set ℕ, D.IsQuasiKernel Q := by
  refine ⟨⟨fun u v ↦ u < v⟩, fun v ↦ Nat.lt_irrefl v, ?_⟩
  rintro ⟨Q, hQ⟩
  obtain ⟨q, hq⟩ := hQ.nonempty
  rcases (isQuasiKernel_iff_forall.mp hQ).2 (q + 1) with h1 | ⟨v, hv, hqv⟩ |
      ⟨w, hqw, v, hv, hwv⟩
  · exact hQ.isIndepSet hq h1 (Nat.lt_succ_self q)
  · have : q < v := Nat.lt_trans (Nat.lt_succ_self q) hqv
    exact hQ.isIndepSet hq hv this
  · have : q < v := Nat.lt_trans (Nat.lt_succ_self q) (Nat.lt_trans hqw hwv)
    exact hQ.isIndepSet hq hv this

/-- Nontrivial witness on `Fin 3`: in the cyclic `3`-tournament `Digraph.cycTournamentFinThree`,
every singleton `{v}` is a quasi-kernel. -/
theorem cycTournamentFinThree_isQuasiKernel_singleton (v : Fin 3) :
    cycTournamentFinThree.IsQuasiKernel {v} := by
  refine isQuasiKernel_iff_forall.mpr
    ⟨isTournament_cycTournamentFinThree.isLoopless.isIndepSet_singleton v, fun u ↦ ?_⟩
  fin_cases v <;> fin_cases u <;> simp [cycTournamentFinThree_adj]

/-- Every quasi-kernel of `Digraph.cycTournamentFinThree` is a singleton `{v}`. -/
theorem cycTournamentFinThree_isQuasiKernel_iff {Q : Set (Fin 3)} :
    cycTournamentFinThree.IsQuasiKernel Q ↔ ∃ v : Fin 3, Q = {v} := by
  refine ⟨fun hQ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ cycTournamentFinThree_isQuasiKernel_singleton v⟩
  obtain ⟨v, hv, -⟩ :=
    isTournament_cycTournamentFinThree.isQuasiKernel_iff_exists_singleton.mp hQ
  exact ⟨v, hv⟩

end Witnesses

end Digraph
