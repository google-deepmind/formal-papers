module

public import PaperLib.Combinatorics.Hypergraph.Kneser
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Logic.Equiv.Set

/-!
# Complete and Complete Bipartite Uniform Hypergraphs

Canonical constructors, structural predicates, isomorphism transport, counting formulas, and
adjacency criteria for complete `r`-uniform hypergraphs (`Hypergraph.completeUniformOn`,
`Hypergraph.IsCompleteUniform`) and complete bipartite `r`-uniform hypergraphs
(`Hypergraph.completeBipartiteUniform`, `Hypergraph.completeBipartiteUniformOn`,
`Hypergraph.IsCompleteBipartiteUniform`) on arbitrary vertex types, together with bridges to
`TauCeti.UniformHypergraph.complete` and Mathlib's `completeBipartiteGraph`. All results are proved
under standard Lean axioms.

## Main declarations

- `Hypergraph.completeUniformOn`, `Hypergraph.IsCompleteUniform`: complete `r`-uniform hypergraphs
  on arbitrary vertex subsets, hyperedge membership, isomorphism to `completeUniform V(H) r`,
  invariance under `Hypergraph.Iso`, binomial edge count `H.size = H.order.choose r`, pairwise
  adjacency for `2 ≤ r ≤ H.order`, and non-isolation for `1 ≤ r ≤ H.order`.
- `Hypergraph.uniformHypergraph_complete_toHypergraph`: bridge identifying
  `(TauCeti.UniformHypergraph.complete r V).toHypergraph` with `Hypergraph.completeUniform V r`.
- `Hypergraph.completeBipartiteUniform`, `Hypergraph.completeBipartiteUniformOn`,
  `Hypergraph.IsCompleteBipartiteUniform`: complete bipartite `r`-uniform hypergraphs on `X ⊕ Y`
  and on disjoint vertex subsets `X, Y ⊆ V`, isomorphism to `completeBipartiteUniform ↥X ↥Y r`,
  invariance under `Hypergraph.Iso`, vertex-cover membership of both sides, order and size formulas
  (`size_eq_choose_sub`, `size_eq_sum_choose`, `size_eq_of_ncard_eq_rank`,
  `even_size_of_ncard_eq_rank`), cross-side adjacency for `2 ≤ r`, and full pairwise adjacency for
  `3 ≤ r ≤ H.order` (`adj_of_three_le`).
- `Hypergraph.completeBipartiteGraph_toHypergraph`: bridge identifying
  `(completeBipartiteGraph X Y).toHypergraph` with `completeBipartiteUniform X Y 2`.
- `Hypergraph.completeUniform_fin_three_two_witness`,
  `Hypergraph.completeBipartiteUniform_fin_two_three_witness`,
  `Hypergraph.completeBipartiteUniform_fin_two_two_sharpness_witness`: non-vacuity and sharpness
  witnesses on `Fin 3` and `Fin 2 ⊕ Fin 2`.

## References

* Smruti Prava Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform
  Hypergraphs*, arXiv:2009.02783 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Hypergraph

namespace Hypergraph

section PrivateHelpers

variable {V : Type*}

private lemma toFinset_card_eq_ncard {S : Set V} (hS : S.Finite) : hS.toFinset.card = S.ncard := by
  rw [← Set.ncard_coe_finset, hS.coe_toFinset]

private lemma setOf_subset_finite_ncard_eq_image_powersetCard {S : Set V} (hS : S.Finite)
    (r : ℕ) :
    {e : Set V | e ⊆ S ∧ e.Finite ∧ e.ncard = r} =
      (fun t : Finset V ↦ (t : Set V)) '' (hS.toFinset.powersetCard r : Set (Finset V)) := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard]
  refine ⟨fun ⟨heS, hefin, hecard⟩ ↦ ⟨hefin.toFinset,
    ⟨fun x hx ↦ hS.mem_toFinset.mpr (heS (hefin.mem_toFinset.mp hx)),
      by rw [toFinset_card_eq_ncard, hecard]⟩, hefin.coe_toFinset⟩, ?_⟩
  rintro ⟨t, ⟨htS, htcard⟩, rfl⟩
  exact ⟨fun x hx ↦ hS.mem_toFinset.mp (htS hx), t.finite_toSet,
    by rw [Set.ncard_coe_finset, htcard]⟩

private lemma exists_finite_subset_sdiff_ncard {S A : Set V} (hS : S.Finite) (hA : A ⊆ S)
    {k : ℕ} (hk : k ≤ S.ncard - A.ncard) :
    ∃ T : Set V, T ⊆ S \ A ∧ T.Finite ∧ T.ncard = k := by
  have hSdiff : (S \ A).Finite := hS.sdiff
  have hcard : k ≤ hSdiff.toFinset.card := by
    rw [toFinset_card_eq_ncard, Set.ncard_sdiff hA (hS.subset hA)]
    exact hk
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨(t : Set V), fun x hx ↦ hSdiff.mem_toFinset.mp (htSub hx), t.finite_toSet,
    by rw [Set.ncard_coe_finset, htCard]⟩

private lemma even_two_mul_choose_self (r : ℕ) (hr : 1 ≤ r) : Even ((2 * r).choose r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_of_eq_add (n := 2 * k + 1) (a := k + 1) (b := k) (by omega)]
  exact ⟨(2 * k + 1).choose k, by omega⟩

end PrivateHelpers

section CompleteUniform

variable {V W : Type*}

/-- The *complete `r`-uniform hypergraph on a vertex subset* `S : Set V`, with vertex set `S` and
hyperedges all finite `r`-element subsets of `S`. -/
def completeUniformOn (S : Set V) (r : ℕ) : Hypergraph V where
  vertexSet := S
  edgeSet := {e : Set V | e ⊆ S ∧ e.Finite ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- Definitional unfolding of `Hypergraph.completeUniformOn`. -/
lemma completeUniformOn_def (S : Set V) (r : ℕ) :
    completeUniformOn S r =
      ⟨S, {e : Set V | e ⊆ S ∧ e.Finite ∧ e.ncard = r}, fun _ he ↦ he.1⟩ := by rfl

@[simp] theorem completeUniformOn_vertexSet (S : Set V) (r : ℕ) :
    V(completeUniformOn S r) = S := by rfl

theorem completeUniformOn_edgeSet (S : Set V) (r : ℕ) :
    E(completeUniformOn S r) = {e : Set V | e ⊆ S ∧ e.Finite ∧ e.ncard = r} := by rfl

@[simp, grind =] theorem mem_completeUniformOn_edgeSet_iff {S e : Set V} {r : ℕ} :
    e ∈ E(completeUniformOn S r) ↔ e ⊆ S ∧ e.Finite ∧ e.ncard = r := by rfl

/-- `completeUniformOn Set.univ r` coincides with `completeUniform V r`. -/
theorem completeUniformOn_univ (r : ℕ) :
    completeUniformOn (Set.univ : Set V) r = completeUniform V r := by
  ext v
  · simp [completeUniform_vertexSet]
  · simp [mem_completeUniformOn_edgeSet_iff]

/-- Every `completeUniformOn S r` is `r`-uniform. -/
theorem isUniform_completeUniformOn (S : Set V) (r : ℕ) :
    (completeUniformOn S r).IsUniform r := by
  rw [isUniform_def]
  exact fun _ he ↦ ⟨he.2.1, he.2.2⟩

/-- For `1 ≤ r`, `completeUniformOn S r` has nonempty hyperedges. -/
theorem hasNonemptyEdges_completeUniformOn (S : Set V) {r : ℕ} (hr : 1 ≤ r) :
    (completeUniformOn S r).HasNonemptyEdges :=
  (isUniform_completeUniformOn S r).hasNonemptyEdges hr

/-- Predicate stating that `H` is the complete `r`-uniform hypergraph on its vertex set `V(H)`. -/
def IsCompleteUniform (H : Hypergraph V) (r : ℕ) : Prop :=
  E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r}

/-- Definitional unfolding of `Hypergraph.IsCompleteUniform`. -/
lemma isCompleteUniform_def (H : Hypergraph V) (r : ℕ) :
    H.IsCompleteUniform r ↔ E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r} := Iff.rfl

@[simp, grind =] theorem isCompleteUniform_iff {H : Hypergraph V} {r : ℕ} :
    H.IsCompleteUniform r ↔ E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r} := Iff.rfl

/-- Membership characterization of hyperedges in a complete `r`-uniform hypergraph. -/
theorem IsCompleteUniform.mem_edgeSet_iff {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) {e : Set V} :
    e ∈ E(H) ↔ e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r := by
  rw [isCompleteUniform_iff.mp h]
  rfl

/-- `completeUniform V r` satisfies `IsCompleteUniform r`. -/
theorem isCompleteUniform_completeUniform (V : Type*) (r : ℕ) :
    (completeUniform V r).IsCompleteUniform r := by
  rw [isCompleteUniform_def]
  ext e
  simp [completeUniform_vertexSet]

/-- `completeUniformOn S r` satisfies `IsCompleteUniform r`. -/
theorem isCompleteUniform_completeUniformOn (S : Set V) (r : ℕ) :
    (completeUniformOn S r).IsCompleteUniform r := by
  rw [isCompleteUniform_def, completeUniformOn_vertexSet, completeUniformOn_edgeSet]

/-- A complete `r`-uniform hypergraph `H` equals `completeUniformOn V(H) r`. -/
theorem IsCompleteUniform.eq_completeUniformOn {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) : H = completeUniformOn V(H) r := by
  ext v
  · rfl
  · simp [h.mem_edgeSet_iff]

/-- Every complete `r`-uniform hypergraph is `r`-uniform. -/
theorem IsCompleteUniform.isUniform {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) : H.IsUniform r := by
  rw [h.eq_completeUniformOn]
  exact isUniform_completeUniformOn V(H) r

/-- For `1 ≤ r`, every complete `r`-uniform hypergraph has nonempty hyperedges. -/
theorem IsCompleteUniform.hasNonemptyEdges {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hr : 1 ≤ r) : H.HasNonemptyEdges :=
  h.isUniform.hasNonemptyEdges hr

/-- Every complete `r`-uniform hypergraph `H` is isomorphic to `completeUniform V(H) r`. -/
def IsCompleteUniform.isoCompleteUniform {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) : H.Iso (completeUniform V(H) r) :=
  let eV : V(H) ≃ V(completeUniform V(H) r) :=
    { toFun := fun v ↦ ⟨v, by simp⟩
      invFun := fun v ↦ v.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  Iso.ofBijectiveEdges eV
    (fun e he ↦ by
      have hsub := H.subset_vertexSet_of_mem_edgeSet he
      rw [h.mem_edgeSet_iff] at he
      rw [mem_completeUniform_edgeSet_iff, finite_mapSet_iff _ hsub, ncard_mapSet _ hsub]
      exact ⟨he.2.1, he.2.2⟩)
    (fun f hf ↦ by
      have hsub : f ⊆ V(completeUniform V(H) r) :=
        (completeUniform V(H) r).subset_vertexSet_of_mem_edgeSet hf
      rw [mem_completeUniform_edgeSet_iff] at hf
      rw [h.mem_edgeSet_iff]
      exact ⟨mapSet_subset_vertexSet _ f, (finite_mapSet_iff _ hsub).mpr hf.1,
        by rw [ncard_mapSet _ hsub, hf.2]⟩)

private theorem Iso.isCompleteUniform {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {r : ℕ} (hG : G.IsCompleteUniform r) : H.IsCompleteUniform r := by
  rw [isCompleteUniform_def]
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf
    have hsub := H.subset_vertexSet_of_mem_edgeSet hf
    have hGmem := φ.symm_mapSet_mem_edgeSet hf
    rw [hG.mem_edgeSet_iff, φ.symm.mapSet_def, finite_mapSet_iff _ hsub,
      ncard_mapSet _ hsub] at hGmem
    exact ⟨hsub, hGmem.2.1, hGmem.2.2⟩
  · rintro ⟨hsub, hfin, hcard⟩
    have hGmem : φ.symm.mapSet f ∈ E(G) := by
      rw [hG.mem_edgeSet_iff, φ.symm.mapSet_def, finite_mapSet_iff _ hsub, ncard_mapSet _ hsub]
      exact ⟨mapSet_subset_vertexSet _ f, hfin, hcard⟩
    have hHmem := φ.mapSet_mem_edgeSet hGmem
    rwa [φ.mapSet_symm_mapSet hsub] at hHmem

/-- Hypergraph isomorphisms preserve and reflect `IsCompleteUniform r`. -/
theorem Iso.isCompleteUniform_iff {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {r : ℕ} : G.IsCompleteUniform r ↔ H.IsCompleteUniform r :=
  ⟨φ.isCompleteUniform, φ.symm.isCompleteUniform⟩

/-- A finite complete `r`-uniform hypergraph has `H.order.choose r` hyperedges. -/
theorem IsCompleteUniform.size_eq_choose {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) :
    H.size = H.order.choose r := by
  rw [size_def, order_def, isCompleteUniform_iff.mp h,
    setOf_subset_finite_ncard_eq_image_powersetCard hV r,
    Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset, Finset.card_powersetCard, toFinset_card_eq_ncard]

/-- In a finite complete `r`-uniform hypergraph with `2 ≤ r ≤ H.order`, any two distinct vertices
are adjacent. -/
theorem IsCompleteUniform.adj_of_ne {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr2 : 2 ≤ r) (hrn : r ≤ H.order)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) (hne : u ≠ v) : H.Adj u v := by
  have hk : r - 2 ≤ V(H).ncard - ({u, v} : Set V).ncard := by
    rw [Set.ncard_pair hne, ← order_def]; omega
  obtain ⟨T, hTsub, hTfin, hTcard⟩ :=
    exists_finite_subset_sdiff_ncard hV (Set.pair_subset hu hv) hk
  have huT : u ∉ T := fun hu' ↦ (hTsub hu').2 (Set.mem_insert u {v})
  have hvT : v ∉ T := fun hv' ↦ (hTsub hv').2 (Set.mem_insert_of_mem u (Set.mem_singleton v))
  refine ⟨hne, insert u (insert v T), ?_, Set.mem_insert u _,
    Set.mem_insert_of_mem u (Set.mem_insert v T)⟩
  rw [h.mem_edgeSet_iff]
  refine ⟨Set.insert_subset hu (Set.insert_subset hv (hTsub.trans Set.sdiff_subset)),
    (hTfin.insert v).insert u, ?_⟩
  rw [Set.ncard_insert_of_notMem (by simp [hne, huT]) (hTfin.insert v),
    Set.ncard_insert_of_notMem hvT hTfin, hTcard]
  omega

/-- In a finite complete `r`-uniform hypergraph with `1 ≤ r ≤ H.order`, no vertex is isolated. -/
theorem IsCompleteUniform.not_isIsolated {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr1 : 1 ≤ r) (hrn : r ≤ H.order)
    {v : V} (hv : v ∈ V(H)) : ¬ H.IsIsolated v := by
  intro hiso
  have hk : r - 1 ≤ V(H).ncard - ({v} : Set V).ncard := by
    rw [Set.ncard_singleton, ← order_def]; omega
  obtain ⟨T, hTsub, hTfin, hTcard⟩ :=
    exists_finite_subset_sdiff_ncard hV (Set.singleton_subset_iff.mpr hv) hk
  have hvT : v ∉ T := fun hv' ↦ (hTsub hv').2 (Set.mem_singleton v)
  have he : insert v T ∈ E(H) := by
    rw [h.mem_edgeSet_iff]
    refine ⟨Set.insert_subset hv (hTsub.trans Set.sdiff_subset), hTfin.insert v, ?_⟩
    rw [Set.ncard_insert_of_notMem hvT hTfin, hTcard]; omega
  exact hiso (insert v T) he (Set.mem_insert v T)

/-- Viewing `TauCeti.UniformHypergraph.complete r V` as a `Hypergraph V` recovers
`Hypergraph.completeUniform V r`. -/
theorem uniformHypergraph_complete_toHypergraph {V : Type*} [Fintype V] (r : ℕ) :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph = completeUniform V r := by
  ext v
  · simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet, completeUniform_vertexSet]
  · simp only [TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      TauCeti.UniformHypergraph.mem_edges_complete, mem_completeUniform_edgeSet_iff]
    refine ⟨?_, fun ⟨hfin, hcard⟩ ↦
      ⟨hfin.toFinset, by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard], hfin.coe_toFinset⟩⟩
    rintro ⟨f, hfc, rfl⟩
    exact ⟨f.finite_toSet, by rw [Set.ncard_coe_finset, hfc]⟩

end CompleteUniform

section CompleteBipartiteUniform

variable {V W X Y : Type*}

/-- The *complete bipartite `r`-uniform hypergraph* on `X ⊕ Y`, with vertex set `Set.univ` and
hyperedges all finite `r`-element subsets of `X ⊕ Y` meeting both `Sum.inl` and `Sum.inr`. -/
def completeBipartiteUniform (X Y : Type*) (r : ℕ) : Hypergraph (X ⊕ Y) where
  vertexSet := Set.univ
  edgeSet := {e : Set (X ⊕ Y) | e.Finite ∧ e.ncard = r ∧
    (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.completeBipartiteUniform`. -/
lemma completeBipartiteUniform_def (X Y : Type*) (r : ℕ) :
    completeBipartiteUniform X Y r =
      ⟨Set.univ, {e : Set (X ⊕ Y) | e.Finite ∧ e.ncard = r ∧
        (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)},
        fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp] theorem completeBipartiteUniform_vertexSet (X Y : Type*) (r : ℕ) :
    V(completeBipartiteUniform X Y r) = Set.univ := by rfl

theorem completeBipartiteUniform_edgeSet (X Y : Type*) (r : ℕ) :
    E(completeBipartiteUniform X Y r) =
      {e : Set (X ⊕ Y) | e.Finite ∧ e.ncard = r ∧
        (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)} := by rfl

@[simp, grind =] theorem mem_completeBipartiteUniform_edgeSet_iff {X Y : Type*} {r : ℕ}
    {e : Set (X ⊕ Y)} :
    e ∈ E(completeBipartiteUniform X Y r) ↔
      e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e) := by rfl

/-- `completeBipartiteUniform X Y r` is `r`-uniform. -/
theorem isUniform_completeBipartiteUniform (X Y : Type*) (r : ℕ) :
    (completeBipartiteUniform X Y r).IsUniform r := by
  rw [isUniform_def]
  exact fun _ he ↦ ⟨he.1, he.2.1⟩

/-- Every hyperedge of `completeBipartiteUniform X Y r` is nonempty (for every `r : ℕ`). -/
theorem hasNonemptyEdges_completeBipartiteUniform (X Y : Type*) (r : ℕ) :
    (completeBipartiteUniform X Y r).HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]
  intro _ he
  obtain ⟨x, hx⟩ := he.2.2.1
  exact ⟨Sum.inl x, hx⟩

/-- The *complete bipartite `r`-uniform hypergraph on vertex subsets* `X, Y : Set V`, with vertex
set `X ∪ Y` and hyperedges all finite `r`-element subsets of `X ∪ Y` meeting both `X` and `Y`. -/
def completeBipartiteUniformOn (X Y : Set V) (r : ℕ) : Hypergraph V where
  vertexSet := X ∪ Y
  edgeSet := {e : Set V | e ⊆ X ∪ Y ∧ e.Finite ∧ e.ncard = r ∧
    (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- Definitional unfolding of `Hypergraph.completeBipartiteUniformOn`. -/
lemma completeBipartiteUniformOn_def (X Y : Set V) (r : ℕ) :
    completeBipartiteUniformOn X Y r =
      ⟨X ∪ Y, {e : Set V | e ⊆ X ∪ Y ∧ e.Finite ∧ e.ncard = r ∧
        (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty}, fun _ he ↦ he.1⟩ := by rfl

@[simp] theorem completeBipartiteUniformOn_vertexSet (X Y : Set V) (r : ℕ) :
    V(completeBipartiteUniformOn X Y r) = X ∪ Y := by rfl

theorem completeBipartiteUniformOn_edgeSet (X Y : Set V) (r : ℕ) :
    E(completeBipartiteUniformOn X Y r) =
      {e : Set V | e ⊆ X ∪ Y ∧ e.Finite ∧ e.ncard = r ∧
        (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty} := by rfl

@[simp, grind =] theorem mem_completeBipartiteUniformOn_edgeSet_iff {X Y e : Set V} {r : ℕ} :
    e ∈ E(completeBipartiteUniformOn X Y r) ↔
      e ⊆ X ∪ Y ∧ e.Finite ∧ e.ncard = r ∧ (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty := by rfl

/-- `completeBipartiteUniformOn X Y r` is `r`-uniform. -/
theorem isUniform_completeBipartiteUniformOn (X Y : Set V) (r : ℕ) :
    (completeBipartiteUniformOn X Y r).IsUniform r := by
  rw [isUniform_def]
  exact fun _ he ↦ ⟨he.2.1, he.2.2.1⟩

/-- `completeBipartiteUniformOn X Y r` has nonempty hyperedges (for every `r : ℕ`). -/
theorem hasNonemptyEdges_completeBipartiteUniformOn (X Y : Set V) (r : ℕ) :
    (completeBipartiteUniformOn X Y r).HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]
  exact fun _ he ↦ he.2.2.2.1.mono Set.inter_subset_left

/-- Predicate stating that `H` is a complete bipartite `r`-uniform hypergraph with bipartition
`(X, Y)`. -/
def IsCompleteBipartiteUniform (H : Hypergraph V) (X Y : Set V) (r : ℕ) : Prop :=
  Disjoint X Y ∧ X ∪ Y = V(H) ∧
    E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r ∧
      (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty}

/-- Definitional unfolding of `Hypergraph.IsCompleteBipartiteUniform`. -/
lemma isCompleteBipartiteUniform_def (H : Hypergraph V) (X Y : Set V) (r : ℕ) :
    H.IsCompleteBipartiteUniform X Y r ↔
      Disjoint X Y ∧ X ∪ Y = V(H) ∧
        E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r ∧
          (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty} := Iff.rfl

@[simp, grind =] theorem isCompleteBipartiteUniform_iff {H : Hypergraph V} {X Y : Set V} {r : ℕ} :
    H.IsCompleteBipartiteUniform X Y r ↔
      Disjoint X Y ∧ X ∪ Y = V(H) ∧
        E(H) = {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r ∧
          (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty} := Iff.rfl

/-- The two parts `X` and `Y` of a complete bipartite `r`-uniform hypergraph are disjoint. -/
theorem IsCompleteBipartiteUniform.disjoint {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : Disjoint X Y := h.1

/-- The union `X ∪ Y` of the bipartition equals `V(H)`. -/
theorem IsCompleteBipartiteUniform.union_eq {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : X ∪ Y = V(H) := h.2.1

/-- Membership characterization of hyperedges in a complete bipartite `r`-uniform hypergraph. -/
theorem IsCompleteBipartiteUniform.mem_edgeSet_iff {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) {e : Set V} :
    e ∈ E(H) ↔ e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r ∧
      (e ∩ X).Nonempty ∧ (e ∩ Y).Nonempty := by
  rw [h.2.2]; rfl

/-- Swapping the two parts of a complete bipartite `r`-uniform hypergraph preserves the property. -/
theorem IsCompleteBipartiteUniform.symm {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : H.IsCompleteBipartiteUniform Y X r := by
  refine ⟨h.disjoint.symm, by rw [Set.union_comm, h.union_eq], ?_⟩
  ext e
  rw [h.mem_edgeSet_iff]
  simp only [Set.mem_ofPred_eq]
  tauto

/-- A complete bipartite `r`-uniform hypergraph with parts `X, Y` equals
`completeBipartiteUniformOn X Y r`. -/
theorem IsCompleteBipartiteUniform.eq_completeBipartiteUniformOn {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) :
    H = completeBipartiteUniformOn X Y r := by
  ext v
  · simp [h.union_eq]
  · simp [h.mem_edgeSet_iff, h.union_eq]

/-- Every complete bipartite `r`-uniform hypergraph is `r`-uniform. -/
theorem IsCompleteBipartiteUniform.isUniform {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : H.IsUniform r := by
  rw [h.eq_completeBipartiteUniformOn]
  exact isUniform_completeBipartiteUniformOn X Y r

/-- Every complete bipartite `r`-uniform hypergraph has nonempty hyperedges. -/
theorem IsCompleteBipartiteUniform.hasNonemptyEdges {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : H.HasNonemptyEdges := by
  rw [h.eq_completeBipartiteUniformOn]
  exact hasNonemptyEdges_completeBipartiteUniformOn X Y r

/-- `completeBipartiteUniform X Y r` satisfies `IsCompleteBipartiteUniform` with parts
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isCompleteBipartiteUniform_completeBipartiteUniform (X Y : Type*) (r : ℕ) :
    (completeBipartiteUniform X Y r).IsCompleteBipartiteUniform
      (Set.range Sum.inl) (Set.range Sum.inr) r := by
  refine ⟨Set.isCompl_range_inl_range_inr.disjoint, Set.range_inl_union_range_inr, ?_⟩
  ext e
  simp only [mem_completeBipartiteUniform_edgeSet_iff, completeBipartiteUniform_vertexSet,
    Set.mem_ofPred_eq, Set.subset_univ, true_and, Set.Nonempty, Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨hfin, hcard, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
      ⟨hfin, hcard, ⟨Sum.inl x, hx, x, rfl⟩, ⟨Sum.inr y, hy, y, rfl⟩⟩,
    fun ⟨hfin, hcard, ⟨_, hx, x, hzx⟩, ⟨_, hy, y, hzy⟩⟩ ↦
      ⟨hfin, hcard, ⟨x, hzx ▸ hx⟩, ⟨y, hzy ▸ hy⟩⟩⟩

/-- For disjoint sets `X, Y`, `completeBipartiteUniformOn X Y r` satisfies
`IsCompleteBipartiteUniform X Y r`. -/
theorem isCompleteBipartiteUniform_completeBipartiteUniformOn {X Y : Set V}
    (hXY : Disjoint X Y) (r : ℕ) :
    (completeBipartiteUniformOn X Y r).IsCompleteBipartiteUniform X Y r := by
  refine ⟨hXY, completeBipartiteUniformOn_vertexSet X Y r, ?_⟩
  rw [completeBipartiteUniformOn_edgeSet, completeBipartiteUniformOn_vertexSet]

/-- Every complete bipartite `r`-uniform hypergraph `H` with bipartition `(X, Y)` is isomorphic to
`completeBipartiteUniform ↥X ↥Y r`. -/
noncomputable def IsCompleteBipartiteUniform.isoCompleteBipartiteUniform {H : Hypergraph V}
    {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) :
    H.Iso (completeBipartiteUniform ↥X ↥Y r) := by
  classical
  let eU : V(H) ≃ ↥X ⊕ ↥Y :=
    (Equiv.subtypeEquivRight (fun v ↦ by rw [h.union_eq])).symm.trans (Equiv.Set.union h.disjoint)
  let eV : V(H) ≃ V(completeBipartiteUniform ↥X ↥Y r) :=
    { toFun := fun v ↦ ⟨eU v, by simp⟩
      invFun := fun w ↦ eU.symm w.val
      left_inv := fun v ↦ eU.symm_apply_apply v
      right_inv := fun w ↦ Subtype.ext (eU.apply_symm_apply w.val) }
  refine Iso.ofBijectiveEdges eV (fun e he ↦ ?_) (fun f hf ↦ ?_)
  · have hsub := H.subset_vertexSet_of_mem_edgeSet he
    rw [h.mem_edgeSet_iff] at he
    rw [mem_completeBipartiteUniform_edgeSet_iff, finite_mapSet_iff _ hsub, ncard_mapSet _ hsub]
    refine ⟨he.2.1, he.2.2.1, ?_, ?_⟩
    · obtain ⟨v, hvE, hvX⟩ := he.2.2.2.1
      refine ⟨⟨v, hvX⟩, (mem_mapSet_iff _).mpr ⟨⟨v, h.union_eq ▸ Or.inl hvX⟩, hvE, ?_⟩⟩
      exact Equiv.Set.union_apply_left h.disjoint hvX
    · obtain ⟨v, hvE, hvY⟩ := he.2.2.2.2
      refine ⟨⟨v, hvY⟩, (mem_mapSet_iff _).mpr ⟨⟨v, h.union_eq ▸ Or.inr hvY⟩, hvE, ?_⟩⟩
      exact Equiv.Set.union_apply_right h.disjoint hvY
  · have hsub : f ⊆ V(completeBipartiteUniform ↥X ↥Y r) :=
      (completeBipartiteUniform ↥X ↥Y r).subset_vertexSet_of_mem_edgeSet hf
    rw [mem_completeBipartiteUniform_edgeSet_iff] at hf
    rw [h.mem_edgeSet_iff]
    refine ⟨mapSet_subset_vertexSet _ f, (finite_mapSet_iff _ hsub).mpr hf.1,
      by rw [ncard_mapSet _ hsub, hf.2.1], ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hf.2.2.1
      refine ⟨x.val, (mem_mapSet_iff _).mpr ⟨⟨Sum.inl x, by simp⟩, hx, ?_⟩, x.property⟩
      exact congrArg Subtype.val (Equiv.Set.union_symm_apply_left h.disjoint x)
    · obtain ⟨y, hy⟩ := hf.2.2.2
      refine ⟨y.val, (mem_mapSet_iff _).mpr ⟨⟨Sum.inr y, by simp⟩, hy, ?_⟩, y.property⟩
      exact congrArg Subtype.val (Equiv.Set.union_symm_apply_right h.disjoint y)

private lemma Iso.mapSet_union {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) (A B : Set V) : φ.mapSet (A ∪ B) = φ.mapSet A ∪ φ.mapSet B := by
  ext w
  simp only [Iso.mem_mapSet_iff, Set.mem_union]
  exact ⟨fun ⟨hw, h⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨hw, ha⟩) (fun hb ↦ Or.inr ⟨hw, hb⟩),
    fun h ↦ h.elim (fun ⟨hw, ha⟩ ↦ ⟨hw, Or.inl ha⟩) (fun ⟨hw, hb⟩ ↦ ⟨hw, Or.inr hb⟩)⟩

private lemma Iso.mapSet_vertexSet {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) : φ.mapSet V(G) = V(H) := by
  ext w
  simp only [Iso.mem_mapSet_iff]
  exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, (φ.toEquiv.symm ⟨w, hw⟩).property⟩⟩

private theorem Iso.isCompleteBipartiteUniform {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {X Y : Set V} {r : ℕ} (hG : G.IsCompleteBipartiteUniform X Y r) :
    H.IsCompleteBipartiteUniform (φ.mapSet X) (φ.mapSet Y) r := by
  have hXsub : X ⊆ V(G) := hG.union_eq ▸ Set.subset_union_left
  have hYsub : Y ⊆ V(G) := hG.union_eq ▸ Set.subset_union_right
  refine ⟨Set.disjoint_left.mpr fun w hwX hwY ↦ ?_,
    by rw [← φ.mapSet_union, hG.union_eq, φ.mapSet_vertexSet], ?_⟩
  · rw [φ.mem_mapSet_iff] at hwX hwY
    exact Set.disjoint_left.mp hG.disjoint hwX.2 hwY.2
  · ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hf
      have hsub := H.subset_vertexSet_of_mem_edgeSet hf
      have hGmem := φ.symm_mapSet_mem_edgeSet hf
      rw [hG.mem_edgeSet_iff] at hGmem
      refine ⟨hsub, (finite_mapSet_iff _ hsub).mp hGmem.2.1,
        by rw [← ncard_mapSet φ.symm.toEquiv hsub]; exact hGmem.2.2.1, ?_, ?_⟩
      · obtain ⟨v, hvE, hvX⟩ := hGmem.2.2.2.1
        refine ⟨(φ.toEquiv ⟨v, hXsub hvX⟩ : W), ?_, φ.apply_mem_mapSet_iff.mpr hvX⟩
        have hv' : (φ.toEquiv ⟨v, hXsub hvX⟩ : W) ∈ φ.mapSet (φ.symm.mapSet f) :=
          φ.apply_mem_mapSet_iff.mpr hvE
        rwa [φ.mapSet_symm_mapSet hsub] at hv'
      · obtain ⟨v, hvE, hvY⟩ := hGmem.2.2.2.2
        refine ⟨(φ.toEquiv ⟨v, hYsub hvY⟩ : W), ?_, φ.apply_mem_mapSet_iff.mpr hvY⟩
        have hv' : (φ.toEquiv ⟨v, hYsub hvY⟩ : W) ∈ φ.mapSet (φ.symm.mapSet f) :=
          φ.apply_mem_mapSet_iff.mpr hvE
        rwa [φ.mapSet_symm_mapSet hsub] at hv'
    · rintro ⟨hsub, hfin, hcard, ⟨w₁, hw₁f, hw₁X⟩, ⟨w₂, hw₂f, hw₂Y⟩⟩
      have hGmem : φ.symm.mapSet f ∈ E(G) := by
        rw [hG.mem_edgeSet_iff, φ.symm.mapSet_def, finite_mapSet_iff _ hsub, ncard_mapSet _ hsub]
        refine ⟨mapSet_subset_vertexSet _ f, hfin, hcard, ?_, ?_⟩
        · rw [φ.mem_mapSet_iff] at hw₁X
          refine ⟨(φ.toEquiv.symm ⟨w₁, hw₁X.1⟩ : V), ?_, hw₁X.2⟩
          rw [← φ.symm.mapSet_def, φ.symm.mem_mapSet_iff]
          exact ⟨(φ.toEquiv.symm ⟨w₁, hw₁X.1⟩).property, by simpa [Iso.symm_toEquiv] using hw₁f⟩
        · rw [φ.mem_mapSet_iff] at hw₂Y
          refine ⟨(φ.toEquiv.symm ⟨w₂, hw₂Y.1⟩ : V), ?_, hw₂Y.2⟩
          rw [← φ.symm.mapSet_def, φ.symm.mem_mapSet_iff]
          exact ⟨(φ.toEquiv.symm ⟨w₂, hw₂Y.1⟩).property, by simpa [Iso.symm_toEquiv] using hw₂f⟩
      have hHmem := φ.mapSet_mem_edgeSet hGmem
      rwa [φ.mapSet_symm_mapSet hsub] at hHmem

/-- Hypergraph isomorphisms preserve and reflect `IsCompleteBipartiteUniform` on subsets of
`V(G)`. -/
theorem Iso.isCompleteBipartiteUniform_iff {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) {X Y : Set V} {r : ℕ} (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    H.IsCompleteBipartiteUniform (φ.mapSet X) (φ.mapSet Y) r ↔
      G.IsCompleteBipartiteUniform X Y r := by
  refine ⟨fun hH ↦ ?_, φ.isCompleteBipartiteUniform⟩
  have hG := φ.symm.isCompleteBipartiteUniform hH
  rwa [φ.symm_mapSet_mapSet hX, φ.symm_mapSet_mapSet hY] at hG

/-- The left part `X` is a vertex cover of a complete bipartite `r`-uniform hypergraph. -/
theorem IsCompleteBipartiteUniform.isVertexCover_left {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : H.IsVertexCover X := by
  rw [isVertexCover_iff]
  exact fun _ he ↦ (h.mem_edgeSet_iff.mp he).2.2.2.1

/-- The right part `Y` is a vertex cover of a complete bipartite `r`-uniform hypergraph. -/
theorem IsCompleteBipartiteUniform.isVertexCover_right {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) : H.IsVertexCover Y :=
  h.symm.isVertexCover_left

/-- The order of a finite complete bipartite `r`-uniform hypergraph equals `X.ncard + Y.ncard`. -/
theorem IsCompleteBipartiteUniform.order_eq {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) :
    H.order = X.ncard + Y.ncard := by
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  have hYfin : Y.Finite := hV.subset (h.union_eq ▸ Set.subset_union_right)
  rw [order_def, ← h.union_eq, Set.ncard_union_eq h.disjoint hXfin hYfin]

/-- For `1 ≤ r`, the number of hyperedges in a finite complete bipartite `r`-uniform hypergraph is
`(X.ncard + Y.ncard).choose r - (X.ncard.choose r + Y.ncard.choose r)`. -/
theorem IsCompleteBipartiteUniform.size_eq_choose_sub {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr : 1 ≤ r) :
    H.size = (X.ncard + Y.ncard).choose r - (X.ncard.choose r + Y.ncard.choose r) := by
  classical
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  have hYfin : Y.Finite := hV.subset (h.union_eq ▸ Set.subset_union_right)
  let S := hV.toFinset
  let A := hXfin.toFinset
  let B := hYfin.toFinset
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦
    Set.disjoint_left.mp h.disjoint (hXfin.mem_toFinset.mp hvA) (hYfin.mem_toFinset.mp hvB)
  have hAS : A ⊆ S := fun v hv ↦
    hV.mem_toFinset.mpr (h.union_eq ▸ Or.inl (hXfin.mem_toFinset.mp hv))
  have hBS : B ⊆ S := fun v hv ↦
    hV.mem_toFinset.mpr (h.union_eq ▸ Or.inr (hYfin.mem_toFinset.mp hv))
  let P := S.powersetCard r
  let PA := A.powersetCard r
  let PB := B.powersetCard r
  have hPAPB : Disjoint PA PB := Finset.disjoint_left.mpr fun t htA htB ↦ by
    rw [Finset.mem_powersetCard] at htA htB
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    exact Finset.disjoint_left.mp hAB (htA.1 hv) (htB.1 hv)
  have hE : E(H) = (fun t : Finset V ↦ (t : Set V)) ''
      ((P \ (PA ∪ PB) : Finset (Finset V)) : Set (Finset V)) := by
    ext e
    simp only [h.mem_edgeSet_iff, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_powersetCard, P, PA, PB]
    constructor
    · rintro ⟨heV, hefin, hecard, ⟨x, hxE, hxX⟩, ⟨y, hyE, hyY⟩⟩
      refine ⟨hefin.toFinset, ⟨⟨fun v hv ↦ hV.mem_toFinset.mpr (heV (hefin.mem_toFinset.mp hv)),
        by rw [toFinset_card_eq_ncard, hecard]⟩, ?_⟩, hefin.coe_toFinset⟩
      rintro (⟨hsubA, _⟩ | ⟨hsubB, _⟩)
      · exact Set.disjoint_left.mp h.disjoint
          (hXfin.mem_toFinset.mp (hsubA (hefin.mem_toFinset.mpr hyE))) hyY
      · exact Set.disjoint_left.mp h.disjoint hxX
          (hYfin.mem_toFinset.mp (hsubB (hefin.mem_toFinset.mpr hxE)))
    · rintro ⟨t, ⟨⟨htS, htcard⟩, hnot⟩, rfl⟩
      have htV : (t : Set V) ⊆ V(H) := fun v hv ↦ hV.mem_toFinset.mp (htS hv)
      refine ⟨htV, t.finite_toSet, by rw [Set.ncard_coe_finset, htcard], ?_, ?_⟩
      · by_contra hnoX
        refine hnot (Or.inr ⟨fun v hv ↦ ?_, htcard⟩)
        rcases (h.union_eq.symm ▸ htV hv : v ∈ X ∪ Y) with hvX | hvY
        · exact (hnoX ⟨v, hv, hvX⟩).elim
        · exact hYfin.mem_toFinset.mpr hvY
      · by_contra hnoY
        refine hnot (Or.inl ⟨fun v hv ↦ ?_, htcard⟩)
        rcases (h.union_eq.symm ▸ htV hv : v ∈ X ∪ Y) with hvX | hvY
        · exact hXfin.mem_toFinset.mpr hvX
        · exact (hnoY ⟨v, hv, hvY⟩).elim
  rw [size_def, hE, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset
      (Finset.union_subset (Finset.powersetCard_mono hAS) (Finset.powersetCard_mono hBS)),
    Finset.card_union_of_disjoint hPAPB]
  simp only [PA, PB, Finset.card_powersetCard, S, A, B, toFinset_card_eq_ncard,
    ← order_def, h.order_eq hV]

/-- Vandermonde expansion of the hyperedge count of a finite complete bipartite `r`-uniform
hypergraph (valid for every `r : ℕ`, including `r ≤ 1`). -/
theorem IsCompleteBipartiteUniform.size_eq_sum_choose {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) :
    H.size = ∑ a ∈ Finset.Icc 1 (r - 1), X.ncard.choose a * Y.ncard.choose (r - a) := by
  by_cases hr : r ≤ 1
  · have hIcc : Finset.Icc 1 (r - 1) = ∅ := by
      ext a; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIcc, Finset.sum_empty]
    have hEempty : E(H) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      rw [h.mem_edgeSet_iff] at he
      obtain ⟨x, hxE, hxX⟩ := he.2.2.2.1
      obtain ⟨y, hyE, hyY⟩ := he.2.2.2.2
      have hxy : x ≠ y := fun hEq ↦ Set.disjoint_left.mp h.disjoint hxX (hEq ▸ hyY)
      have hle : 2 ≤ e.ncard := by
        rw [← Set.ncard_pair hxy]
        exact Set.ncard_le_ncard (Set.pair_subset hxE hyE) he.2.1
      omega
    rw [size_def, hEempty, Set.ncard_empty]
  · rw [h.size_eq_choose_sub hV (by omega), Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit :
        ∑ a ∈ Finset.range (r + 1), X.ncard.choose a * Y.ncard.choose (r - a) =
          (X.ncard.choose r + Y.ncard.choose r) +
            ∑ a ∈ Finset.Icc 1 (r - 1), X.ncard.choose a * Y.ncard.choose (r - a) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < r)]
      have hIco : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco, Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.sub_self,
        Nat.choose_zero_right, mul_one]
      omega
    rw [hsplit, Nat.add_sub_cancel_left]

/-- When both sides have cardinality `r` with `2 ≤ r`, a finite complete bipartite `r`-uniform
hypergraph has `(2 * r).choose r - 2` hyperedges. -/
theorem IsCompleteBipartiteUniform.size_eq_of_ncard_eq_rank {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) (hr : 2 ≤ r) :
    H.size = (2 * r).choose r - 2 := by
  rw [h.size_eq_choose_sub hV (by omega), hX, hY, Nat.choose_self, ← two_mul]

/-- Whenever both sides of a finite complete bipartite `r`-uniform hypergraph have cardinality `r`,
its number of hyperedges is even (for every `r : ℕ`). -/
theorem IsCompleteBipartiteUniform.even_size_of_ncard_eq_rank {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) : Even H.size := by
  by_cases hr : r ≤ 1
  · rw [h.size_eq_sum_choose hV]
    have hIcc : Finset.Icc 1 (r - 1) = ∅ := by
      ext a; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIcc, Finset.sum_empty]
    exact ⟨0, rfl⟩
  · rw [h.size_eq_of_ncard_eq_rank hV hX hY (by omega)]
    obtain ⟨m, hm⟩ := even_two_mul_choose_self r (by omega)
    exact ⟨m - 1, by omega⟩

/-- In a finite complete bipartite `r`-uniform hypergraph with `2 ≤ r ≤ H.order`, any vertex in
`X` is adjacent to any vertex in `Y`. -/
theorem IsCompleteBipartiteUniform.adj_of_mem_left_right {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hr2 : 2 ≤ r) (hrn : r ≤ H.order) {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    H.Adj x y := by
  have hxV : x ∈ V(H) := h.union_eq ▸ Or.inl hx
  have hyV : y ∈ V(H) := h.union_eq ▸ Or.inr hy
  have hxy : x ≠ y := fun hEq ↦ Set.disjoint_left.mp h.disjoint hx (hEq ▸ hy)
  have hk : r - 2 ≤ V(H).ncard - ({x, y} : Set V).ncard := by
    rw [Set.ncard_pair hxy, ← order_def]; omega
  obtain ⟨T, hTsub, hTfin, hTcard⟩ :=
    exists_finite_subset_sdiff_ncard hV (Set.pair_subset hxV hyV) hk
  have hxT : x ∉ T := fun hx' ↦ (hTsub hx').2 (Set.mem_insert x {y})
  have hyT : y ∉ T := fun hy' ↦ (hTsub hy').2 (Set.mem_insert_of_mem x (Set.mem_singleton y))
  refine ⟨hxy, insert x (insert y T), ?_, Set.mem_insert x _,
    Set.mem_insert_of_mem x (Set.mem_insert y T)⟩
  rw [h.mem_edgeSet_iff]
  refine ⟨Set.insert_subset hxV (Set.insert_subset hyV (hTsub.trans Set.sdiff_subset)),
    (hTfin.insert y).insert x, ?_,
    ⟨x, Set.mem_insert x _, hx⟩,
    ⟨y, Set.mem_insert_of_mem x (Set.mem_insert y T), hy⟩⟩
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxT]) (hTfin.insert y),
    Set.ncard_insert_of_notMem hyT hTfin, hTcard]
  omega

private lemma IsCompleteBipartiteUniform.adj_of_three_le_same_left {H : Hypergraph V}
    {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hY : Y.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) : H.Adj u v := by
  obtain ⟨w, hwY⟩ := hY
  have huV : u ∈ V(H) := h.union_eq ▸ Or.inl hu
  have hvV : v ∈ V(H) := h.union_eq ▸ Or.inl hv
  have hwV : w ∈ V(H) := h.union_eq ▸ Or.inr hwY
  have huw : u ≠ w := fun hEq ↦ Set.disjoint_left.mp h.disjoint hu (hEq ▸ hwY)
  have hvw : v ≠ w := fun hEq ↦ Set.disjoint_left.mp h.disjoint hv (hEq ▸ hwY)
  have htriCard : ({u, v, w} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne, huw]) (Set.toFinite {v, w}), Set.ncard_pair hvw]
  have hk : r - 3 ≤ V(H).ncard - ({u, v, w} : Set V).ncard := by
    rw [htriCard, ← order_def]; omega
  obtain ⟨T, hTsub, hTfin, hTcard⟩ :=
    exists_finite_subset_sdiff_ncard hV (Set.insert_subset huV (Set.pair_subset hvV hwV)) hk
  have huT : u ∉ T := fun hu' ↦ (hTsub hu').2 (by simp)
  have hvT : v ∉ T := fun hv' ↦ (hTsub hv').2 (by simp)
  have hwT : w ∉ T := fun hw' ↦ (hTsub hw').2 (by simp)
  refine ⟨hne, insert u (insert v (insert w T)), ?_, Set.mem_insert u _,
    Set.mem_insert_of_mem u (Set.mem_insert v _)⟩
  rw [h.mem_edgeSet_iff]
  refine ⟨Set.insert_subset huV (Set.insert_subset hvV (Set.insert_subset hwV
      (hTsub.trans Set.sdiff_subset))),
    ((hTfin.insert w).insert v).insert u, ?_,
    ⟨u, Set.mem_insert u _, hu⟩,
    ⟨w, Set.mem_insert_of_mem u (Set.mem_insert_of_mem v (Set.mem_insert w T)), hwY⟩⟩
  rw [Set.ncard_insert_of_notMem (by simp [hne, huw, huT]) ((hTfin.insert w).insert v),
    Set.ncard_insert_of_notMem (by simp [hvw, hvT]) (hTfin.insert w),
    Set.ncard_insert_of_notMem hwT hTfin, hTcard]
  omega

/-- In a finite complete bipartite `r`-uniform hypergraph with both parts nonempty and
`3 ≤ r ≤ H.order`, every pair of distinct vertices is adjacent. -/
theorem IsCompleteBipartiteUniform.adj_of_three_le {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) (hne : u ≠ v) : H.Adj u v := by
  rcases (h.union_eq.symm ▸ hu : u ∈ X ∪ Y) with huX | huY <;>
    rcases (h.union_eq.symm ▸ hv : v ∈ X ∪ Y) with hvX | hvY
  · exact h.adj_of_three_le_same_left hV hY hr3 hrn huX hvX hne
  · exact h.adj_of_mem_left_right hV (by omega) hrn huX hvY
  · exact (h.adj_of_mem_left_right hV (by omega) hrn hvX huY).symm
  · exact h.symm.adj_of_three_le_same_left hV hX hr3 hrn huY hvY hne

/-- At rank `2`, no two distinct vertices on the same side `X` of a complete bipartite `2`-uniform
hypergraph are adjacent. -/
theorem IsCompleteBipartiteUniform.not_adj_of_rank_two_left {H : Hypergraph V} {X Y : Set V}
    (h : H.IsCompleteBipartiteUniform X Y 2) {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (hne : u ≠ v) : ¬ H.Adj u v := by
  rintro ⟨_, e, he, hue, hve⟩
  rw [h.mem_edgeSet_iff] at he
  obtain ⟨w, hwe, hwY⟩ := he.2.2.2.2
  have huw : u ≠ w := fun hEq ↦ Set.disjoint_left.mp h.disjoint hu (hEq ▸ hwY)
  have hvw : v ≠ w := fun hEq ↦ Set.disjoint_left.mp h.disjoint hv (hEq ▸ hwY)
  have hle : ({u, v, w} : Set V).ncard ≤ e.ncard :=
    Set.ncard_le_ncard (Set.insert_subset hue (Set.pair_subset hve hwe)) he.2.1
  rw [Set.ncard_insert_of_notMem (by simp [hne, huw]) (Set.toFinite {v, w}),
    Set.ncard_pair hvw, he.2.2.1] at hle
  omega

/-- Viewing Mathlib's `completeBipartiteGraph X Y` as a `Hypergraph (X ⊕ Y)` recovers
`completeBipartiteUniform X Y 2`. -/
theorem completeBipartiteGraph_toHypergraph (X Y : Type*) :
    (completeBipartiteGraph X Y).toHypergraph = completeBipartiteUniform X Y 2 := by
  ext v
  · simp [SimpleGraph.toHypergraph_vertexSet]
  · simp only [SimpleGraph.toHypergraph_edgeSet, mem_completeBipartiteUniform_edgeSet_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨(Set.finite_singleton b).insert a, Set.ncard_pair hab.ne, ?_, ?_⟩
      · rcases a with x | y <;> rcases b with x' | y'
        · simp [completeBipartiteGraph_adj] at hab
        · exact ⟨x, Set.mem_insert _ _⟩
        · exact ⟨x', Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
        · simp [completeBipartiteGraph_adj] at hab
      · rcases a with x | y <;> rcases b with x' | y'
        · simp [completeBipartiteGraph_adj] at hab
        · exact ⟨y', Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
        · exact ⟨y, Set.mem_insert _ _⟩
        · simp [completeBipartiteGraph_adj] at hab
    · rintro ⟨hfin, hcard, ⟨x, hx⟩, ⟨y, hy⟩⟩
      have hEq : ({Sum.inl x, Sum.inr y} : Set (X ⊕ Y)) = v :=
        Set.eq_of_subset_of_ncard_le (Set.pair_subset hx hy)
          (by rw [Set.ncard_pair Sum.inl_ne_inr, hcard]) hfin
      exact ⟨Sum.inl x, Sum.inr y, by simp [completeBipartiteGraph_adj], hEq.symm⟩

/-- On finite vertex types `X, Y`, the order of `completeBipartiteUniform X Y r` is
`Fintype.card X + Fintype.card Y`. -/
theorem completeBipartiteUniform_order [Fintype X] [Fintype Y] (r : ℕ) :
    (completeBipartiteUniform X Y r).order = Fintype.card X + Fintype.card Y := by
  rw [order_def, completeBipartiteUniform_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum]

/-- On finite vertex types `X, Y` with `1 ≤ r`, the hyperedge count of
`completeBipartiteUniform X Y r` equals `(m + n).choose r - (m.choose r + n.choose r)` where
`m = Fintype.card X` and `n = Fintype.card Y`. -/
theorem completeBipartiteUniform_size [Fintype X] [Fintype Y] {r : ℕ} (hr : 1 ≤ r) :
    (completeBipartiteUniform X Y r).size =
      (Fintype.card X + Fintype.card Y).choose r -
        ((Fintype.card X).choose r + (Fintype.card Y).choose r) := by
  have hcb := isCompleteBipartiteUniform_completeBipartiteUniform X Y r
  rw [hcb.size_eq_choose_sub (Set.toFinite _) hr]
  have hX : (Set.range (Sum.inl : X → X ⊕ Y)).ncard = Fintype.card X := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hY : (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = Fintype.card Y := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  rw [hX, hY]

end CompleteBipartiteUniform

section Witnesses

/-- Non-vacuity and separation witness on `Fin 3`: `completeUniform (Fin 3) 2` has order `3`,
size `3`, adjacent distinct vertices, no isolated vertices, and is not complete `3`-uniform. -/
theorem completeUniform_fin_three_two_witness :
    (completeUniform (Fin 3) 2).IsCompleteUniform 2 ∧
      (completeUniform (Fin 3) 2).order = 3 ∧
      (completeUniform (Fin 3) 2).size = 3 ∧
      (completeUniform (Fin 3) 2).Adj 0 1 ∧
      ¬ (completeUniform (Fin 3) 2).IsIsolated 0 ∧
      ¬ (completeUniform (Fin 3) 2).IsCompleteUniform 3 := by
  have hcu := isCompleteUniform_completeUniform (Fin 3) 2
  have hord : (completeUniform (Fin 3) 2).order = 3 := by
    rw [order_def, completeUniform_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine ⟨hcu, hord, ?_,
    hcu.adj_of_ne (Set.toFinite _) le_rfl (by omega) trivial trivial (by decide),
    hcu.not_isIsolated (Set.toFinite _) (by omega) (by omega) trivial, ?_⟩
  · rw [hcu.size_eq_choose (Set.toFinite _), hord]; decide
  · intro h3
    have hmem : (Set.univ : Set (Fin 3)) ∈ E(completeUniform (Fin 3) 2) := by
      rw [h3.mem_edgeSet_iff]
      exact ⟨Set.subset_univ _, Set.toFinite _,
        by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
    rw [mem_completeUniform_edgeSet_iff, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hmem
    omega

/-- Non-vacuity witness on `Fin 2 ⊕ Fin 2` at rank `3`: `completeBipartiteUniform (Fin 2) (Fin 2) 3`
has order `4`, size `4`, admits `Set.range Sum.inl` as a vertex cover, and makes the two left
vertices `Sum.inl 0` and `Sum.inl 1` adjacent. -/
theorem completeBipartiteUniform_fin_two_three_witness :
    (completeBipartiteUniform (Fin 2) (Fin 2) 3).IsCompleteBipartiteUniform
        (Set.range Sum.inl) (Set.range Sum.inr) 3 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).order = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).size = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).IsVertexCover (Set.range Sum.inl) ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).Adj (Sum.inl 0) (Sum.inl 1) := by
  have hcb := isCompleteBipartiteUniform_completeBipartiteUniform (Fin 2) (Fin 2) 3
  have hord : (completeBipartiteUniform (Fin 2) (Fin 2) 3).order = 4 := by
    rw [completeBipartiteUniform_order, Fintype.card_fin]
  refine ⟨hcb, hord, ?_, hcb.isVertexCover_left,
    hcb.adj_of_three_le (Set.toFinite _) ⟨Sum.inl 0, 0, rfl⟩ ⟨Sum.inr 0, 0, rfl⟩
      le_rfl (by omega) trivial trivial (by decide)⟩
  rw [completeBipartiteUniform_size (by omega), Fintype.card_fin]; decide

/-- Sharpness witness on `Fin 2 ⊕ Fin 2` at rank `2`: `completeBipartiteUniform (Fin 2) (Fin 2) 2`
equals `(completeBipartiteGraph (Fin 2) (Fin 2)).toHypergraph`, has even size `4`, makes cross-side
vertices adjacent, and fails same-side adjacency (`¬ Adj (Sum.inl 0) (Sum.inl 1)`), showing
sharpness of `3 ≤ r` in `IsCompleteBipartiteUniform.adj_of_three_le`. -/
theorem completeBipartiteUniform_fin_two_two_sharpness_witness :
    (completeBipartiteGraph (Fin 2) (Fin 2)).toHypergraph =
        completeBipartiteUniform (Fin 2) (Fin 2) 2 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).size = 4 ∧
      Even (completeBipartiteUniform (Fin 2) (Fin 2) 2).size ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).Adj (Sum.inl 0) (Sum.inr 0) ∧
      ¬ (completeBipartiteUniform (Fin 2) (Fin 2) 2).Adj (Sum.inl 0) (Sum.inl 1) := by
  have hcb := isCompleteBipartiteUniform_completeBipartiteUniform (Fin 2) (Fin 2) 2
  have hord : (completeBipartiteUniform (Fin 2) (Fin 2) 2).order = 4 := by
    rw [completeBipartiteUniform_order, Fintype.card_fin]
  have hsize : (completeBipartiteUniform (Fin 2) (Fin 2) 2).size = 4 := by
    rw [completeBipartiteUniform_size (by omega), Fintype.card_fin]; decide
  exact ⟨completeBipartiteGraph_toHypergraph (Fin 2) (Fin 2), hsize, ⟨2, by omega⟩,
    hcb.adj_of_mem_left_right (Set.toFinite _) le_rfl (by omega) ⟨0, rfl⟩ ⟨0, rfl⟩,
    hcb.not_adj_of_rank_two_left ⟨0, rfl⟩ ⟨1, rfl⟩ (by decide)⟩

end Witnesses

end Hypergraph
