module

public import PaperLib.Combinatorics.Hypergraph.HighGirthMulticolor
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact

/-!
# De Bruijn–Erdős Compactness for Hypergraph Coloring

This module extends `Hypergraph.IsKColorable`
(`PaperLib.Combinatorics.Hypergraph.HighGirthMulticolor`) with vertex-induced restriction and
boundary characterizations, proves the **De Bruijn–Erdős compactness theorem** for set-based
undirected hypergraphs with finite hyperedges via Tychonoff's theorem on `V → Fin k`, bridges
`SimpleGraph.toHypergraph` to `SimpleGraph.Colorable`, and exhibits positive and sharpness
counterexample witnesses on `ℕ`.

## Main declarations

- `Hypergraph.IsKColorable.induce`, `Hypergraph.isKColorable_zero_iff`,
  `Hypergraph.isKColorable_one_iff`, `Hypergraph.trivialOn_isKColorable_iff`: vertex-induced
  subhypergraph inheritance and `k = 0, 1` boundary characterizations for `Hypergraph.IsKColorable`.
- `Hypergraph.isKColorable_of_forall_finite_induce`,
  `Hypergraph.isKColorable_of_forall_finset_induce`,
  `Hypergraph.isKColorable_iff_forall_finite_induce`,
  `Hypergraph.isKColorable_iff_forall_finset_induce`: the **De Bruijn–Erdős compactness theorem**
  for hypergraphs whose hyperedges are all finite.
- `SimpleGraph.isProperColoring_toHypergraph_iff`,
  `SimpleGraph.isKColorable_toHypergraph_iff`,
  `SimpleGraph.isKColorable_toHypergraph_induce_iff`,
  `SimpleGraph.colorable_of_forall_finite_subset_induce`: bridge from `SimpleGraph.toHypergraph`
  to `SimpleGraph.Colorable` and the induced-subgraph compactness corollary.
- `Hypergraph.natTriplePathHypergraph`, `Hypergraph.natTriplePathHypergraph_isKColorable_two`,
  `Hypergraph.infiniteSubsetsHypergraph`,
  `Hypergraph.isKColorable_induce_infiniteSubsetsHypergraph_of_finite`,
  `Hypergraph.not_isKColorable_infiniteSubsetsHypergraph`,
  `Hypergraph.infiniteSubsetsHypergraph_nat_sharpness`: infinite `3`-uniform `2`-colorable witness
  on `ℕ` and infinite-hyperedge sharpness witness refuting compactness without finite hyperedges.

## References

* Otfried Cheong, Xavier Goaoc, Andreas F. Holmsen, *No weak epsilon nets for lines and convex
  sets in space*, arXiv:2202.02719 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Hypergraph

section BasicKColorable

variable {V : Type*}

/-- Every vertex-induced subhypergraph of a `k`-colorable hypergraph is `k`-colorable. -/
theorem IsKColorable.induce {H : Hypergraph V} {k : ℕ} (hc : H.IsKColorable k) (X : Set V) :
    (H.induce X).IsKColorable k :=
  hc.of_isSubhypergraph (H.isSubhypergraph_induce X)

/-- A hypergraph `H` on `V` is `0`-colorable iff `V` is empty and `E(H) = ∅`. -/
theorem isKColorable_zero_iff {H : Hypergraph V} :
    H.IsKColorable 0 ↔ IsEmpty V ∧ E(H) = ∅ := by
  constructor
  · rintro ⟨c, hc⟩
    have : IsEmpty V := ⟨fun v ↦ Fin.elim0 (c v)⟩
    refine ⟨inferInstance, Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
    obtain ⟨u, _, _⟩ := (isProperColoring_def H c).mp hc e he
    exact Fin.elim0 (c u)
  · rintro ⟨hV, hE⟩
    exact ⟨isEmptyElim, (isProperColoring_def H isEmptyElim).mpr fun _ he ↦
      (hE ▸ he).elim⟩

/-- A hypergraph `H` is `1`-colorable iff `E(H) = ∅`. -/
theorem isKColorable_one_iff {H : Hypergraph V} :
    H.IsKColorable 1 ↔ E(H) = ∅ := by
  constructor
  · rintro ⟨c, hc⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨u, _, v, _, huv⟩ := (isProperColoring_def H c).mp hc e he
    exact huv (Subsingleton.elim (c u) (c v))
  · intro hE
    exact isKColorable_of_empty_edges le_rfl hE

/-- The edgeless hypergraph `trivialOn s` on `V` is `k`-colorable iff `IsEmpty V` or `1 ≤ k`. -/
theorem trivialOn_isKColorable_iff (s : Set V) {k : ℕ} :
    (trivialOn s).IsKColorable k ↔ IsEmpty V ∨ 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact iff_of_true (trivialOn_isKColorable s hk) (Or.inr hk)

end BasicKColorable

section DeBruijnErdos

variable {V : Type*}

/-- **De Bruijn–Erdős Compactness Theorem for hypergraphs.** A hypergraph `H` on an arbitrary
(possibly uncountable) ground type `V` whose hyperedges are all finite is `k`-colorable whenever
every finite vertex-induced subhypergraph `H.induce W` (`W.Finite`) is `k`-colorable. -/
theorem isKColorable_of_forall_finite_induce
    {H : Hypergraph V} {k : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite)
    (hind : ∀ W : Set V, W.Finite → (H.induce W).IsKColorable k) :
    H.IsKColorable k := by
  classical
  let instTop : TopologicalSpace (Fin k) := ⊥
  have instDiscr : DiscreteTopology (Fin k) := discreteTopology_bot _
  have instCompact : CompactSpace (Fin k) := Finite.compactSpace
  let edgeValid (e : E(H)) : Set (V → Fin k) :=
    {c : V → Fin k | ∃ u ∈ (e : Set V), ∃ v ∈ (e : Set V), c u ≠ c v}
  have hclosed : ∀ e : E(H), IsClosed (edgeValid e) := by
    intro e
    have he_eq : edgeValid e =
        ⋃ u ∈ (e : Set V), ⋃ v ∈ (e : Set V), {c : V → Fin k | c u ≠ c v} := by
      ext c
      simp [edgeValid]
    rw [he_eq]
    refine (hfin e.val e.property).isClosed_biUnion fun u _ ↦
      (hfin e.val e.property).isClosed_biUnion fun v _ ↦ ?_
    have hpre : {c : V → Fin k | c u ≠ c v} =
        (fun c : V → Fin k ↦ (c u, c v)) ⁻¹' (Set.diagonal (Fin k))ᶜ := rfl
    rw [hpre]
    exact (isClosed_discrete _).preimage
      ((continuous_apply u).prodMk (continuous_apply v))
  have hFIP : ∀ F : Finset E(H), (Set.univ ∩ ⋂ e ∈ F, edgeValid e).Nonempty := by
    intro F
    let W : Set V := ⋃ e ∈ F, (e : Set V)
    have hWfin : W.Finite := F.finite_toSet.biUnion fun e _ ↦ hfin e.val e.property
    obtain ⟨c, hc⟩ := hind W hWfin
    refine ⟨c, trivial, ?_⟩
    simp only [Set.mem_iInter]
    intro e heF
    have heW : (e : Set V) ∈ E(H.induce W) :=
      mem_induce_edgeSet_iff.mpr
        ⟨e.property, Set.subset_biUnion_of_mem (u := fun x : E(H) ↦ x.val) heF⟩
    exact (isProperColoring_def (H.induce W) c).mp hc e.val heW
  have hcomp : IsCompact (Set.univ : Set (V → Fin k)) := isCompact_univ
  obtain ⟨c, -, hc⟩ := hcomp.inter_iInter_nonempty edgeValid hclosed hFIP
  refine ⟨c, (isProperColoring_def H c).mpr fun e he ↦ ?_⟩
  exact Set.mem_iInter.mp hc ⟨e, he⟩

/-- `Finset`-indexed form of `Hypergraph.isKColorable_of_forall_finite_induce`. -/
theorem isKColorable_of_forall_finset_induce
    {H : Hypergraph V} {k : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite)
    (hind : ∀ W : Finset V, (H.induce (W : Set V)).IsKColorable k) :
    H.IsKColorable k :=
  isKColorable_of_forall_finite_induce hfin fun W hW ↦ by simpa using hind hW.toFinset

/-- Characterization of `k`-colorability via finite vertex-induced subhypergraphs when every
hyperedge of `H` is finite. -/
theorem isKColorable_iff_forall_finite_induce
    {H : Hypergraph V} {k : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite) :
    H.IsKColorable k ↔ ∀ W : Set V, W.Finite → (H.induce W).IsKColorable k :=
  ⟨fun hc W _ ↦ hc.induce W, isKColorable_of_forall_finite_induce hfin⟩

/-- `Finset`-indexed characterization of `k`-colorability when every hyperedge of `H` is finite. -/
theorem isKColorable_iff_forall_finset_induce
    {H : Hypergraph V} {k : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite) :
    H.IsKColorable k ↔ ∀ W : Finset V, (H.induce (W : Set V)).IsKColorable k :=
  ⟨fun hc W ↦ hc.induce (W : Set V), isKColorable_of_forall_finset_induce hfin⟩

end DeBruijnErdos

end Hypergraph

namespace SimpleGraph

open scoped Hypergraph

section HypergraphColoringBridge

variable {V : Type*}

/-- A coloring `c : V → C` is a proper hypergraph coloring of `G.toHypergraph` iff it assigns
distinct colors to adjacent vertices in `G`. -/
theorem isProperColoring_toHypergraph_iff {G : SimpleGraph V} {C : Type*} {c : V → C} :
    G.toHypergraph.IsProperColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [Hypergraph.isProperColoring_def, toHypergraph_edgeSet]
  constructor
  · intro hc u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hc {u, v} ⟨u, v, huv, rfl⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hxy
  · intro hadj
    rintro _ ⟨u, v, huv, rfl⟩
    exact ⟨u, Set.mem_insert u {v},
      v, Set.mem_insert_of_mem u (Set.mem_singleton v), hadj huv⟩

/-- The `2`-uniform hypergraph `G.toHypergraph` is `k`-colorable iff `G` is `k`-colorable. -/
theorem isKColorable_toHypergraph_iff {G : SimpleGraph V} {k : ℕ} :
    G.toHypergraph.IsKColorable k ↔ G.Colorable k := by
  rw [Hypergraph.isKColorable_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk c fun {_ _} h ↦ isProperColoring_toHypergraph_iff.mp hc h⟩
  · rintro ⟨C⟩
    exact ⟨C, isProperColoring_toHypergraph_iff.mpr fun _ _ h ↦ C.valid h⟩

/-- For `1 ≤ k` and every subset `W : Set V`, `G.toHypergraph.induce W` is `k`-colorable iff
the induced simple graph `G.induce W` is `k`-colorable. -/
theorem isKColorable_toHypergraph_induce_iff {G : SimpleGraph V} {W : Set V} {k : ℕ}
    (hk : 1 ≤ k) :
    (G.toHypergraph.induce W).IsKColorable k ↔ (G.induce W).Colorable k := by
  classical
  rw [Hypergraph.isKColorable_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Coloring.mk (fun v : W ↦ c v.val) fun {u v} hadj ↦ ?_⟩
    have heMem : ({u.val, v.val} : Set V) ∈ E(G.toHypergraph.induce W) := by
      rw [Hypergraph.mem_induce_edgeSet_iff, pair_mem_toHypergraph_edgeSet_iff]
      exact ⟨hadj, Set.pair_subset u.property v.property⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := (Hypergraph.isProperColoring_def _ c).mp hc _ heMem
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hxy
  · rintro ⟨C⟩
    refine ⟨fun v ↦ if hv : v ∈ W then C ⟨v, hv⟩ else ⟨0, hk⟩, ?_⟩
    rw [Hypergraph.isProperColoring_def]
    intro e he
    rw [Hypergraph.mem_induce_edgeSet_iff, toHypergraph_edgeSet] at he
    rcases he with ⟨⟨u, v, huv, rfl⟩, huvW⟩
    have huW : u ∈ W := huvW (Set.mem_insert u {v})
    have hvW : v ∈ W := huvW (Set.mem_insert_of_mem u (Set.mem_singleton v))
    refine ⟨u, Set.mem_insert u {v},
      v, Set.mem_insert_of_mem u (Set.mem_singleton v), ?_⟩
    simpa [huW, hvW] using C.valid (v := ⟨u, huW⟩) (w := ⟨v, hvW⟩) huv

/-- **De Bruijn–Erdős compactness specialization to `SimpleGraph`** (deduced from
`Hypergraph.isKColorable_of_forall_finite_induce`): a simple graph `G` on an arbitrary vertex
type `V` is `k`-colorable whenever every finite vertex-induced subgraph `G.induce W` (`W.Finite`)
is `k`-colorable. -/
theorem colorable_of_forall_finite_subset_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hind : ∀ W : Set V, W.Finite → (G.induce W).Colorable k) :
    G.Colorable k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEmpty : IsEmpty V := ⟨fun v ↦ by
      obtain ⟨C⟩ := hind {v} (Set.finite_singleton v)
      exact Fin.elim0 (C ⟨v, Set.mem_singleton v⟩)⟩
    exact ⟨Coloring.mk isEmptyElim fun {u} ↦ (hEmpty.false u).elim⟩
  · rw [← isKColorable_toHypergraph_iff]
    refine Hypergraph.isKColorable_of_forall_finite_induce
      (fun e he ↦ G.toHypergraph_isUniform.finite_of_mem he) fun W hW ↦ ?_
    rw [isKColorable_toHypergraph_induce_iff hk]
    exact hind W hW

end HypergraphColoringBridge

end SimpleGraph

namespace Hypergraph

section Witnesses

/-- The infinite `3`-uniform triple-path hypergraph on `ℕ`, with vertex set `Set.univ` and
hyperedges `{n, n + 1, n + 2}` for `n : ℕ`. -/
@[expose] def natTriplePathHypergraph : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := {e : Set ℕ | ∃ n : ℕ, e = {n, n + 1, n + 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.natTriplePathHypergraph`. -/
lemma natTriplePathHypergraph_def :
    natTriplePathHypergraph =
      { vertexSet := Set.univ
        edgeSet := {e : Set ℕ | ∃ n : ℕ, e = {n, n + 1, n + 2}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :=
  rfl

/-- The vertex set of `natTriplePathHypergraph` is `Set.univ`. -/
@[simp]
theorem natTriplePathHypergraph_vertexSet : V(natTriplePathHypergraph) = Set.univ :=
  rfl

/-- The hyperedge set of `natTriplePathHypergraph`. -/
theorem natTriplePathHypergraph_edgeSet :
    E(natTriplePathHypergraph) = {e : Set ℕ | ∃ n : ℕ, e = {n, n + 1, n + 2}} :=
  rfl

/-- Membership characterization for hyperedges of `natTriplePathHypergraph`. -/
@[simp, grind =]
theorem mem_natTriplePathHypergraph_edgeSet_iff {e : Set ℕ} :
    e ∈ E(natTriplePathHypergraph) ↔ ∃ n : ℕ, e = {n, n + 1, n + 2} :=
  Iff.rfl

/-- `natTriplePathHypergraph` is `3`-uniform (hence every hyperedge is finite). -/
theorem natTriplePathHypergraph_isUniform_three : natTriplePathHypergraph.IsUniform 3 := by
  rw [isUniform_def]
  rintro e ⟨n, rfl⟩
  refine ⟨(((Set.finite_singleton (n + 2)).insert (n + 1)).insert n), ?_⟩
  have h12 : n + 1 ≠ n + 2 := by omega
  have hn12 : n ∉ ({n + 1, n + 2} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [Set.ncard_insert_of_notMem hn12, Set.ncard_pair h12]

/-- `natTriplePathHypergraph` has nonempty hyperedges. -/
theorem natTriplePathHypergraph_hasNonemptyEdges : natTriplePathHypergraph.HasNonemptyEdges :=
  natTriplePathHypergraph_isUniform_three.hasNonemptyEdges (by decide)

/-- Every induced subhypergraph of `natTriplePathHypergraph` is `2`-colorable via parity. -/
theorem natTriplePathHypergraph_induce_isKColorable_two (W : Set ℕ) :
    (natTriplePathHypergraph.induce W).IsKColorable 2 := by
  refine ⟨fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩, ?_⟩
  rw [isProperColoring_def]
  rintro _ ⟨⟨n, rfl⟩, -⟩
  refine ⟨n, Set.mem_insert n _, n + 1, Set.mem_insert_of_mem n (Set.mem_insert _ _), ?_⟩
  intro heq
  have hval : n % 2 = (n + 1) % 2 := congrArg Fin.val heq
  omega

/-- Positive infinite witness: `natTriplePathHypergraph` is an infinite `3`-uniform hypergraph on
`ℕ` that is `2`-colorable (via De Bruijn–Erdős compactness). -/
theorem natTriplePathHypergraph_isKColorable_two : natTriplePathHypergraph.IsKColorable 2 :=
  isKColorable_of_forall_finite_induce
    (fun _ he ↦ natTriplePathHypergraph_isUniform_three.finite_of_mem he)
    fun W _ ↦ natTriplePathHypergraph_induce_isKColorable_two W

/-- `natTriplePathHypergraph` has infinitely many hyperedges. -/
theorem natTriplePathHypergraph_infinite_edgeSet : E(natTriplePathHypergraph).Infinite := by
  have heq :
      E(natTriplePathHypergraph) = Set.range fun n : ℕ ↦ ({n, n + 1, n + 2} : Set ℕ) := by
    ext e
    simp [Set.mem_range, eq_comm]
  rw [heq]
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have hm : m ∈ ({n, n + 1, n + 2} : Set ℕ) := hmn ▸ Set.mem_insert m _
  have hn : n ∈ ({m, m + 1, m + 2} : Set ℕ) := hmn.symm ▸ Set.mem_insert n _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hn
  omega

/-- Sharpness of `2` colors for `natTriplePathHypergraph`: it is not `1`-colorable. -/
theorem not_natTriplePathHypergraph_isKColorable_one :
    ¬ natTriplePathHypergraph.IsKColorable 1 := by
  rw [isKColorable_one_iff]
  intro hE
  have h0 : ({0, 1, 2} : Set ℕ) ∈ E(natTriplePathHypergraph) := ⟨0, rfl⟩
  rw [hE] at h0
  exact h0

/-- The *infinite-subsets hypergraph* on `V`: vertex set `Set.univ` and hyperedge set consisting of
all infinite subsets of `V`, i.e. `{S : Set V | ¬ S.Finite}`. -/
@[expose] def infiniteSubsetsHypergraph (V : Type*) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {S : Set V | ¬ S.Finite}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.infiniteSubsetsHypergraph`. -/
lemma infiniteSubsetsHypergraph_def (V : Type*) :
    infiniteSubsetsHypergraph V =
      { vertexSet := Set.univ
        edgeSet := {S : Set V | ¬ S.Finite}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :=
  rfl

/-- The vertex set of `infiniteSubsetsHypergraph V` is `Set.univ`. -/
@[simp]
theorem infiniteSubsetsHypergraph_vertexSet (V : Type*) :
    V(infiniteSubsetsHypergraph V) = Set.univ :=
  rfl

/-- The hyperedge set of `infiniteSubsetsHypergraph V`. -/
theorem infiniteSubsetsHypergraph_edgeSet (V : Type*) :
    E(infiniteSubsetsHypergraph V) = {S : Set V | ¬ S.Finite} :=
  rfl

/-- Membership characterization for hyperedges of `infiniteSubsetsHypergraph V`. -/
@[simp, grind =]
theorem mem_infiniteSubsetsHypergraph_edgeSet_iff {V : Type*} {S : Set V} :
    S ∈ E(infiniteSubsetsHypergraph V) ↔ ¬ S.Finite :=
  Iff.rfl

/-- Every hyperedge of `infiniteSubsetsHypergraph V` is nonempty. -/
theorem hasNonemptyEdges_infiniteSubsetsHypergraph (V : Type*) :
    (infiniteSubsetsHypergraph V).HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff_empty_notMem, mem_infiniteSubsetsHypergraph_edgeSet_iff]
  exact not_not.mpr Set.finite_empty

/-- Restricting `infiniteSubsetsHypergraph V` to any finite subset `W` eliminates all hyperedges,
producing `trivialOn W`. -/
theorem infiniteSubsetsHypergraph_induce_of_finite {V : Type*} {W : Set V} (hW : W.Finite) :
    (infiniteSubsetsHypergraph V).induce W = trivialOn W := by
  ext x
  · simp
  · simp only [mem_induce_edgeSet_iff, mem_infiniteSubsetsHypergraph_edgeSet_iff,
      trivialOn_edgeSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hinf hsub
    exact hinf (hW.subset hsub)

/-- For every `1 ≤ k` and every finite subset `W : Set V`, the induced subhypergraph
`(infiniteSubsetsHypergraph V).induce W` is `k`-colorable. -/
theorem isKColorable_induce_infiniteSubsetsHypergraph_of_finite {V : Type*} {k : ℕ}
    (hk : 1 ≤ k) {W : Set V} (hW : W.Finite) :
    ((infiniteSubsetsHypergraph V).induce W).IsKColorable k := by
  rw [infiniteSubsetsHypergraph_induce_of_finite hW]
  exact trivialOn_isKColorable W hk

/-- On any infinite ground type `V`, `infiniteSubsetsHypergraph V` is not `k`-colorable for any
`k : ℕ` (by infinite pigeonhole when `1 ≤ k`, and because `V` is nonempty when `k = 0`). -/
theorem not_isKColorable_infiniteSubsetsHypergraph (V : Type*) [Infinite V] (k : ℕ) :
    ¬ (infiniteSubsetsHypergraph V).IsKColorable k := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [isKColorable_zero_iff]
    exact fun h ↦ absurd h.1 (not_isEmpty_of_nonempty V)
  · rw [isKColorable_iff]
    rintro ⟨c, hc⟩
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
    have hS : (c ⁻¹' {i} : Set V) ∈ E(infiniteSubsetsHypergraph V) :=
      Set.infinite_coe_iff.mp hi
    obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def _ c).mp hc _ hS
    exact huv (hu.trans hv.symm)

/-- Sharpness witness on `ℕ`: for every `k ≥ 1`, every finite induced subhypergraph of
`infiniteSubsetsHypergraph ℕ` is `k`-colorable, yet `infiniteSubsetsHypergraph ℕ` itself is not
`k`-colorable, demonstrating necessity of the finite-hyperedges hypothesis in De Bruijn–Erdős
compactness. -/
theorem infiniteSubsetsHypergraph_nat_sharpness :
    ∀ k : ℕ, 1 ≤ k →
      (∀ W : Set ℕ, W.Finite → ((infiniteSubsetsHypergraph ℕ).induce W).IsKColorable k) ∧
        ¬ (infiniteSubsetsHypergraph ℕ).IsKColorable k :=
  fun k hk ↦ ⟨fun _ hW ↦ isKColorable_induce_infiniteSubsetsHypergraph_of_finite hk hW,
    not_isKColorable_infiniteSubsetsHypergraph ℕ k⟩

end Witnesses

end Hypergraph
