/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.StarClique

/-!
# The $k$-Core of a Finite Simple Graph and Greedy Path Extension

This module develops the $k$-core (`SimpleGraph.kCoreVerts` and `SimpleGraph.kCore`) of a finite
simple graph `G : SimpleGraph V` obtained by iteratively removing vertices of induced degree
strictly less than `k`, proved under standard Lean axioms:

1. **Fixed-point characterization and maximality**: `G.kCoreVerts k` is a fixed point of the
   parallel `k`-stripping operator `G.kCoreStep k`, every vertex of `G.kCore k` has degree at
   least `k` in `G.kCore k`, and `G.kCoreVerts k` contains every vertex subset `S` whose induced
   subgraph has minimum degree at least `k`.
2. **Removed-edge peeling bound**: the set `G.incidentEdgeFinset (Finset.univ \ G.kCoreVerts k)`
   of edges incident to vertices removed during `k`-core peeling has cardinality at most
   `(k - 1) * #(Finset.univ \ G.kCoreVerts k)` (and at most `k * #(Finset.univ \ G.kCoreVerts k)`).
3. **Greedy path extension**: in any subset `S : Finset V` avoiding a forbidden set `F : Finset V`
   where every vertex of `S \ F` has at least `L + #F` neighbors in `S`, any starting vertex
   `x ∈ S \ F` begins a simple path of length `L` contained in `S \ F` (and in particular inside
   the `k`-core when `L + #F ≤ k`).
4. **Concrete witnesses**: evaluation of `kCoreVerts` on `pathGraph 4`, `cycleGraph 4`, and
   `completeGraph (Fin 4)`.

## Main definitions

* `SimpleGraph.kCoreStep`: one step of parallel `k`-core peeling on a vertex finset.
* `SimpleGraph.kCoreVerts`: the `k`-core vertex finset obtained by iterating `kCoreStep`.
* `SimpleGraph.kCore`: the induced subgraph on `G.kCoreVerts k`.

## Main results

* `SimpleGraph.kCoreStep_subset`, `SimpleGraph.kCoreStep_mono`,
  `SimpleGraph.kCoreStep_eq_self_iff`
* `SimpleGraph.kCoreStep_kCoreVerts`,
  `SimpleGraph.le_card_filter_adj_kCoreVerts`,
  `SimpleGraph.subset_kCoreVerts_of_minDegree`,
  `SimpleGraph.kCoreVerts_zero_eq_univ`
* `SimpleGraph.degree_kCore_eq`, `SimpleGraph.le_degree_kCore`,
  `SimpleGraph.le_minDegree_kCore`
* `SimpleGraph.card_incidentEdgeFinset_compl_kCoreVerts_le_mul_sub_one`,
  `SimpleGraph.card_incidentEdgeFinset_compl_kCoreVerts_le`
* `SimpleGraph.exists_isPath_of_forall_card_filter_adj`,
  `SimpleGraph.exists_isPath_in_kCoreVerts_avoiding`
* `SimpleGraph.kCoreVerts_pathGraph_four_two`,
  `SimpleGraph.kCoreVerts_cycleGraph_four_two`,
  `SimpleGraph.kCoreVerts_completeGraph_fin_four_three`,
  `SimpleGraph.kCoreVerts_completeGraph_fin_four_four`

## References

* S. B. Seidman, *Network structure and minimum degree*, Social Networks 5 (1983), 269–287.
* D. W. Matula and L. L. Beck, *Smallest-last ordering and clustering and graph coloring
  algorithms*, J. Assoc. Comput. Mach. 30 (1983), 417–427.
* Xiamiao Zhao, Yichen Wang, Mei Lu, *A generalization of Erdős-Hajnal problem on paths with
  equal-degree endpoints*, arXiv:2605.03825 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Parallel Peeling Step and Core Definitions -/

section KCoreDefs

variable {V : Type*}

/-- One step of parallel `k`-core peeling on a vertex finset `S`, retaining vertices with at least
`k` neighbors inside `S`. -/
@[expose]
def kCoreStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Finset V :=
  S.filter fun v ↦ k ≤ #(S.filter (G.Adj v))

/-- Definitional expansion of `SimpleGraph.kCoreStep`. -/
theorem kCoreStep_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    G.kCoreStep k S = S.filter fun v ↦ k ≤ #(S.filter (G.Adj v)) := rfl

/-- Membership characterization of `SimpleGraph.kCoreStep`. -/
@[grind =]
theorem mem_kCoreStep_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V}
    {v : V} : v ∈ G.kCoreStep k S ↔ v ∈ S ∧ k ≤ #(S.filter (G.Adj v)) := by
  simp [kCoreStep]

/-- Every `k`-core peeling step produces a subset of `S`. -/
theorem kCoreStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    G.kCoreStep k S ⊆ S :=
  fun _ hv ↦ (mem_kCoreStep_iff.mp hv).1

/-- `SimpleGraph.kCoreStep` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem kCoreStep_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : G.kCoreStep k S ⊆ G.kCoreStep k T := by
  intro v hv
  rcases mem_kCoreStep_iff.mp hv with ⟨hvS, hdeg⟩
  refine mem_kCoreStep_iff.mpr ⟨hST hvS, hdeg.trans ?_⟩
  exact Finset.card_le_card fun w hw ↦ by
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hST hw.1, hw.2⟩

/-- A subset `S` is fixed by `kCoreStep G k` if and only if every vertex in `S` has at least `k`
neighbors in `S`. -/
theorem kCoreStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    kCoreStep G k S = S ↔ ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
  constructor
  · intro h v hv
    rw [← h] at hv
    exact (mem_kCoreStep_iff.mp hv).2
  · intro h
    ext v
    exact ⟨fun hv ↦ (mem_kCoreStep_iff.mp hv).1, fun hv ↦ mem_kCoreStep_iff.mpr ⟨hv, h v hv⟩⟩

private lemma card_kCoreStep_lt_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} (hne : kCoreStep G k S ≠ S) : #(kCoreStep G k S) < #S :=
  Finset.card_lt_card ⟨kCoreStep_subset G k S, fun hsub ↦
    hne (kCoreStep_eq_self_iff.mpr fun _ hv ↦ (mem_kCoreStep_iff.mp (hsub hv)).2)⟩

private lemma iterate_kCoreStep_eq_of_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} {t₀ : ℕ} (hfix : kCoreStep G k ((kCoreStep G k)^[t₀] S) =
      (kCoreStep G k)^[t₀] S) :
    ∀ d : ℕ, (kCoreStep G k)^[t₀ + d] S = (kCoreStep G k)^[t₀] S
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_kCoreStep_eq_of_eq hfix d, hfix]

/-- The vertex finset of the `k`-core of a finite simple graph `G`, obtained by iterating
`kCoreStep G k` `Fintype.card V` times starting from `Finset.univ`. -/
@[expose]
def kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  (kCoreStep G k)^[Fintype.card V] Finset.univ

/-- Definitional expansion of `SimpleGraph.kCoreVerts`. -/
theorem kCoreVerts_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    G.kCoreVerts k = (G.kCoreStep k)^[Fintype.card V] Finset.univ := rfl

/-- `G.kCoreVerts k` is a fixed point of `G.kCoreStep k`. -/
theorem kCoreStep_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    G.kCoreStep k (G.kCoreVerts k) = G.kCoreVerts k := by
  by_contra hne
  have hchain : ∀ t ≤ Fintype.card V,
      #((G.kCoreStep k)^[t] Finset.univ) + t ≤ Fintype.card V := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : G.kCoreStep k ((G.kCoreStep k)^[t] Finset.univ) ≠
          (G.kCoreStep k)^[t] Finset.univ := fun hfix ↦ by
        have heq := iterate_kCoreStep_eq_of_eq hfix (Fintype.card V - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [kCoreVerts_def, heq, hfix])
      have hlt := card_kCoreStep_lt_of_ne hne_t
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain (Fintype.card V) le_rfl
  have hlt := card_kCoreStep_lt_of_ne hne
  rw [kCoreVerts_def] at hlt
  omega

/-- Every vertex in `G.kCoreVerts k` has at least `k` neighbors inside `G.kCoreVerts k`. -/
theorem le_card_filter_adj_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) : ∀ v ∈ G.kCoreVerts k, k ≤ #((G.kCoreVerts k).filter (G.Adj v)) :=
  kCoreStep_eq_self_iff.mp (G.kCoreStep_kCoreVerts k)

/-- Maximality of the `k`-core: every vertex finset `S` whose induced subgraph has minimum degree
at least `k` is contained in `G.kCoreVerts k`. -/
theorem subset_kCoreVerts_of_minDegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} (hmin : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v))) :
    S ⊆ G.kCoreVerts k := by
  have hit : ∀ t : ℕ, S ⊆ (G.kCoreStep k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact Finset.subset_univ S
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← kCoreStep_eq_self_iff.mpr hmin]
      exact G.kCoreStep_mono k ih
  exact hit (Fintype.card V)

/-- The `0`-core vertex finset equals `Finset.univ`. -/
@[simp]
theorem kCoreVerts_zero_eq_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.kCoreVerts 0 = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_kCoreVerts_of_minDegree fun _ _ ↦ Nat.zero_le _)

/-- The `k`-core of a finite simple graph `G`, defined as the subgraph induced on
`G.kCoreVerts k`. -/
@[expose]
def kCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (G.kCoreVerts k) :=
  G.induce (G.kCoreVerts k : Set V)

/-- Definitional expansion of `SimpleGraph.kCore`. -/
theorem kCore_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    G.kCore k = G.induce (G.kCoreVerts k : Set V) := rfl

/-- Adjacency characterization in `G.kCore k`. -/
@[simp]
theorem kCore_adj {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {u v : G.kCoreVerts k} : (G.kCore k).Adj u v ↔ G.Adj u.val v.val :=
  Iff.rfl

/-- Decidable adjacency instance for `G.kCore k`. -/
instance instDecidableRelKCoreAdj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) : DecidableRel (G.kCore k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.val v.val))

/-- The degree of a vertex `v` in `G.kCore k` equals `#((G.kCoreVerts k).filter (G.Adj v.1))`. -/
theorem degree_kCore_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    (v : G.kCoreVerts k) [Fintype ↑((G.kCore k).neighborSet v)] :
    (G.kCore k).degree v = #((G.kCoreVerts k).filter (G.Adj v.val)) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · rw [mem_neighborFinset, kCore_adj] at hw
    exact Finset.mem_filter.mpr ⟨w.property, hw⟩
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwmem, hadj⟩
    exact ⟨⟨w, hwmem⟩, (mem_neighborFinset _ _ _).mpr hadj, rfl⟩

/-- Every vertex of `G.kCore k` has degree at least `k`. -/
theorem le_degree_kCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    (v : G.kCoreVerts k) [Fintype ↑((G.kCore k).neighborSet v)] :
    k ≤ (G.kCore k).degree v := by
  rw [G.degree_kCore_eq k v]
  exact G.le_card_filter_adj_kCoreVerts k v.val v.property

/-- When `G.kCoreVerts k` is nonempty, `G.kCore k` has minimum degree at least `k`. -/
theorem le_minDegree_kCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    [DecidableRel (G.kCore k).Adj] (hne : (G.kCoreVerts k).Nonempty) :
    k ≤ (G.kCore k).minDegree := by
  have : Nonempty (G.kCoreVerts k) := hne.coe_sort
  obtain ⟨v, hv⟩ := (G.kCore k).exists_minimal_degree_vertex
  rw [hv]
  exact G.le_degree_kCore k v

end KCoreDefs

/-! ### 2. Removed-Edge Peeling Bound -/

section PeelingBound

variable {V : Type*}

private lemma card_sdiff_univ_kCoreStep (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    (Finset.univ \ G.kCoreStep k S).card =
      (Finset.univ \ S).card + (S \ G.kCoreStep k S).card := by
  have hsub : G.kCoreStep k S ⊆ S := G.kCoreStep_subset k S
  have hcompl_eq :
      Finset.univ \ G.kCoreStep k S = (Finset.univ \ S) ∪ (S \ G.kCoreStep k S) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hv ↦ if hvS : v ∈ S then Or.inr ⟨hvS, hv⟩ else Or.inl hvS,
      fun h ↦ h.elim (fun hv h' ↦ hv (hsub h')) And.right⟩
  have hdisj : Disjoint (Finset.univ \ S) (S \ G.kCoreStep k S) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  rw [hcompl_eq, Finset.card_union_of_disjoint hdisj]

private lemma card_sdiff_incidentEdgeFinset_kCoreStep_le (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    #(G.incidentEdgeFinset (Finset.univ \ G.kCoreStep k S) \
        G.incidentEdgeFinset (Finset.univ \ S)) ≤
      (k - 1) * (S \ G.kCoreStep k S).card := by
  let S' := G.kCoreStep k S
  let E₁ := G.incidentEdgeFinset (Finset.univ \ S)
  let E₂ := G.incidentEdgeFinset (Finset.univ \ S') \ E₁
  let P : Finset ((_ : V) × V) := (S \ S').sigma fun v ↦ S.filter (G.Adj v)
  -- Step 1: surject adjacent pairs `(v, w) ∈ (S \ S') × S` onto newly peeled edges `E₂`.
  have hcard_E₂_le_P : #E₂ ≤ #P := by
    refine Finset.card_le_card_of_surjOn (fun p ↦ s(p.1, p.2)) ?_
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he', he₁⟩
    rcases mem_incidentEdgeFinset.mp he' with ⟨heG, v, hvS', hve⟩
    have hvS : v ∈ S := by
      by_contra hvnot
      exact he₁ (mem_incidentEdgeFinset.mpr ⟨heG, v, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ v, hvnot⟩, hve⟩)
    have hvnotS' : v ∉ S' := (Finset.mem_sdiff.mp hvS').2
    induction e with
    | mk a b =>
      rw [mem_edgeFinset, mem_edgeSet] at heG
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · have hbS : b ∈ S := by
          by_contra hbnot
          exact he₁ (mem_incidentEdgeFinset.mpr ⟨mem_edgeFinset.mpr heG, b,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnot⟩, Sym2.mem_mk_right _ b⟩)
        exact ⟨⟨_, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hvnotS'⟩,
          Finset.mem_filter.mpr ⟨hbS, heG⟩⟩, rfl⟩
      · have haS : a ∈ S := by
          by_contra hanot
          exact he₁ (mem_incidentEdgeFinset.mpr ⟨mem_edgeFinset.mpr heG, a,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hanot⟩, Sym2.mem_mk_left a _⟩)
        exact ⟨⟨_, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hvnotS'⟩,
          Finset.mem_filter.mpr ⟨haS, heG.symm⟩⟩, Sym2.eq_swap⟩
  -- Step 2: each peeled vertex `v ∈ S \ S'` has at most `k - 1` neighbors inside `S`.
  have hP_le : #P ≤ (k - 1) * (S \ S').card := by
    rw [Finset.card_sigma]
    calc ∑ v ∈ S \ S', #(S.filter (G.Adj v))
        ≤ ∑ _ ∈ S \ S', (k - 1) := Finset.sum_le_sum fun v hv ↦ by
          have hnot : ¬ (k ≤ #(S.filter (G.Adj v))) := fun hk ↦
            (Finset.mem_sdiff.mp hv).2 (mem_kCoreStep_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hk⟩)
          omega
      _ = (k - 1) * (S \ S').card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hcard_E₂_le_P.trans hP_le

private lemma card_incidentEdgeFinset_iterate_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ t : ℕ, #(G.incidentEdgeFinset (Finset.univ \ (G.kCoreStep k)^[t] Finset.univ)) ≤
      (k - 1) * (Finset.univ \ (G.kCoreStep k)^[t] Finset.univ).card
  | 0 => by simp
  | t + 1 => by
    let S : Finset V := (G.kCoreStep k)^[t] Finset.univ
    let S' : Finset V := G.kCoreStep k S
    rw [Function.iterate_succ_apply']
    change #(G.incidentEdgeFinset (Finset.univ \ S')) ≤ (k - 1) * (Finset.univ \ S').card
    let E₁ := G.incidentEdgeFinset (Finset.univ \ S)
    let E₂ := G.incidentEdgeFinset (Finset.univ \ S') \ E₁
    have hsub_union : G.incidentEdgeFinset (Finset.univ \ S') ⊆ E₁ ∪ E₂ := fun e he ↦
      if he₁ : e ∈ E₁ then Finset.mem_union_left _ he₁
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, he₁⟩)
    calc #(G.incidentEdgeFinset (Finset.univ \ S'))
        ≤ #(E₁ ∪ E₂) := Finset.card_le_card hsub_union
      _ ≤ #E₁ + #E₂ := Finset.card_union_le _ _
      _ ≤ (k - 1) * (Finset.univ \ S).card + (k - 1) * (S \ S').card :=
          Nat.add_le_add (card_incidentEdgeFinset_iterate_le G k t)
            (card_sdiff_incidentEdgeFinset_kCoreStep_le G k S)
      _ = (k - 1) * (Finset.univ \ S').card := by
          rw [← Nat.mul_add, card_sdiff_univ_kCoreStep G k S]

/-- **Peeling edge bound for the `k`-core**: the edges of `G` with at least one endpoint outside
`G.kCoreVerts k` number at most `(k - 1) * #(Finset.univ \ G.kCoreVerts k)`. -/
theorem card_incidentEdgeFinset_compl_kCoreVerts_le_mul_sub_one (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    #(G.incidentEdgeFinset (Finset.univ \ G.kCoreVerts k)) ≤
      (k - 1) * (Finset.univ \ G.kCoreVerts k).card :=
  card_incidentEdgeFinset_iterate_le G k (Fintype.card V)

/-- Weakened peeling edge bound: `#(G.incidentEdgeFinset (Finset.univ \ G.kCoreVerts k)) ≤
k * #(Finset.univ \ G.kCoreVerts k)`. -/
theorem card_incidentEdgeFinset_compl_kCoreVerts_le (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    #(G.incidentEdgeFinset (Finset.univ \ G.kCoreVerts k)) ≤
      k * (Finset.univ \ G.kCoreVerts k).card :=
  (G.card_incidentEdgeFinset_compl_kCoreVerts_le_mul_sub_one k).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le k 1))

end PeelingBound

/-! ### 3. Greedy Path Extension -/

section PathExtension

variable {V : Type*}

private lemma exists_isPath_length_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S F : Finset V} {x : V} (hxS : x ∈ S) (hxF : x ∉ F) {L : ℕ}
    (hdeg : ∀ w ∈ S \ F, L + F.card ≤ #(S.filter (G.Adj w))) :
    ∀ j ≤ L, ∃ (y : V) (p : G.Walk x y),
      p.IsPath ∧ p.length = j ∧ ∀ z ∈ p.support, z ∈ S ∧ z ∉ F
  | 0, _ => ⟨x, Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact ⟨hxS, hxF⟩⟩
  | j + 1, hj => by
    obtain ⟨y, p, hp, hlen, hsupp⟩ :=
      exists_isPath_length_le hxS hxF hdeg j (Nat.le_of_succ_le hj)
    have hySF : y ∈ S \ F := Finset.mem_sdiff.mpr (hsupp y p.end_mem_support)
    let forb : Finset V := F ∪ p.support.toFinset.erase y
    -- Step 1: bound the forbidden vertex set `F ∪ (V(p) \ {y})` by `j + #F`.
    have hcard_forb : forb.card ≤ j + F.card := by
      have hlen_supp : p.support.length = j + 1 := by simp [Walk.length_support, hlen]
      have htofin : p.support.toFinset.card = j + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, hlen_supp]
      have herase : (p.support.toFinset.erase y).card = j := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr p.end_mem_support), htofin,
          Nat.add_sub_cancel]
      calc forb.card
          ≤ F.card + (p.support.toFinset.erase y).card := Finset.card_union_le _ _
        _ = j + F.card := by rw [herase, Nat.add_comm]
    -- Step 2: pick a neighbor `z ∈ S \ forb` and extend `p` by one edge.
    have hlt_deg : forb.card < #(S.filter (G.Adj y)) :=
      lt_of_le_of_lt hcard_forb (lt_of_lt_of_le (by omega) (hdeg y hySF))
    obtain ⟨z, hz_filt, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_deg
    rcases Finset.mem_filter.mp hz_filt with ⟨hzS, hyz⟩
    have hzF : z ∉ F := fun h ↦ hz_not (Finset.mem_union_left _ h)
    have hz_supp : z ∉ p.support := fun h ↦
      hz_not (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun heq ↦ hyz.ne heq.symm, List.mem_toFinset.mpr h⟩))
    refine ⟨z, p.concat hyz, hp.concat hz_supp hyz, by simp [hlen], fun w hw ↦ ?_⟩
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hsupp w hw
    · exact ⟨hzS, hzF⟩

/-- **Greedy path extension**: if `S F : Finset V` satisfy `x ∈ S \ F` and every vertex in
`S \ F` has at least `L + #F` neighbors in `S`, then `G` contains a simple path of length `L`
starting at `x` whose entire support lies in `S \ F`. -/
theorem exists_isPath_of_forall_card_filter_adj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S F : Finset V} {x : V} (hxS : x ∈ S) (hxF : x ∉ F) {L : ℕ}
    (hdeg : ∀ w ∈ S \ F, L + F.card ≤ #(S.filter (G.Adj w))) :
    ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ S ∧ z ∉ F :=
  exists_isPath_length_le hxS hxF hdeg L le_rfl

/-- Inside the `k`-core `G.kCoreVerts k`, any vertex `x ∈ G.kCoreVerts k \ F` begins a simple
path of length `L` inside `G.kCoreVerts k \ F` whenever `L + F.card ≤ k`. -/
theorem exists_isPath_in_kCoreVerts_avoiding [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k L : ℕ} {F : Finset V} {x : V} (hx : x ∈ G.kCoreVerts k)
    (hxF : x ∉ F) (hL : L + F.card ≤ k) :
    ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ p.length = L ∧
      ∀ z ∈ p.support, z ∈ G.kCoreVerts k ∧ z ∉ F := by
  classical
  exact exists_isPath_of_forall_card_filter_adj hx hxF fun _ hw ↦
    hL.trans (G.le_card_filter_adj_kCoreVerts k _ (Finset.mem_sdiff.mp hw).1)

end PathExtension

/-! ### 4. Concrete Witnesses on Small Graphs -/

section Witnesses

/-- Non-vacuity and sharpness witness on `pathGraph 4`: its `2`-core is empty, whereas its
`1`-core is `Finset.univ`. -/
theorem kCoreVerts_pathGraph_four_two :
    (pathGraph 4).kCoreVerts 2 = ∅ ∧ (pathGraph 4).kCoreVerts 1 = Finset.univ := by
  constructor
  · have hstep1 : (pathGraph 4).kCoreStep 2 Finset.univ = {1, 2} := by decide
    have hstep2 : (pathGraph 4).kCoreStep 2 {1, 2} = ∅ := by decide
    have hstep0 : (pathGraph 4).kCoreStep 2 ∅ = ∅ := by decide
    simp only [kCoreVerts, Fintype.card_fin]
    change (pathGraph 4).kCoreStep 2 ((pathGraph 4).kCoreStep 2
      ((pathGraph 4).kCoreStep 2 ((pathGraph 4).kCoreStep 2 Finset.univ))) = ∅
    rw [hstep1, hstep2, hstep0, hstep0]
  · refine Finset.Subset.antisymm (Finset.subset_univ _) (subset_kCoreVerts_of_minDegree ?_)
    intro v _
    match v with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide

/-- Witness on `cycleGraph 4`: every vertex has degree `2`, so its `2`-core is `Finset.univ`. -/
theorem kCoreVerts_cycleGraph_four_two :
    (cycleGraph 4).kCoreVerts 2 = Finset.univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) (subset_kCoreVerts_of_minDegree ?_)
  intro v _
  match v with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- Witness on `completeGraph (Fin 4)`: its `3`-core is `Finset.univ`. -/
theorem kCoreVerts_completeGraph_fin_four_three :
    (completeGraph (Fin 4)).kCoreVerts 3 = Finset.univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) (subset_kCoreVerts_of_minDegree ?_)
  intro v _
  match v with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- Sharpness witness on `completeGraph (Fin 4)`: its `4`-core is empty. -/
theorem kCoreVerts_completeGraph_fin_four_four :
    (completeGraph (Fin 4)).kCoreVerts 4 = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hle := (completeGraph (Fin 4)).le_card_filter_adj_kCoreVerts 4 v hv
  have hcard : #((completeGraph (Fin 4)).kCoreVerts 4 |>.filter
      ((completeGraph (Fin 4)).Adj v)) ≤ 3 := by
    have : ((completeGraph (Fin 4)).kCoreVerts 4 |>.filter
        ((completeGraph (Fin 4)).Adj v)) ⊆ Finset.univ.erase v := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hadj⟩
      exact Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ _⟩
    exact (Finset.card_le_card this).trans (by simp)
  omega

end Witnesses

end SimpleGraph
