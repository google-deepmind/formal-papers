module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching

import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import PaperLib.Combinatorics.TrianglePacking.Basic
import PaperLib.Probability.Combinatorics.ExtremalGraph.MaxCut

/-!
# Induced-Matching Theorems of Ruzsa–Szemerédi and Solymosi

This module develops extremal graph theory for induced matchings (`SimpleGraph.IsInducedMatching`)
on finite simple graphs, establishing the base pigeonhole bound, the Ruzsa–Szemerédi bipartite
and general induced-matching theorems via the triangle removal lemma and Erdős's max-cut reduction,
Solymosi's `2n`-vertex bipartite induced-matching bound, and sharpness witnesses:

1. **Subgraph monotonicity and pigeonhole edge bounds (`lem:egt_induced_matching_pigeonhole`)**:
   `SimpleGraph.isInducedMatching_bot_iff`, `SimpleGraph.IsInducedMatching.mono_subgraph`,
   `SimpleGraph.IsInducedMatching.mono_subgraph_of_subset`,
   `SimpleGraph.IsInducedMatching.two_mul_ncard_le_card`,
   `SimpleGraph.IsInducedMatching.two_mul_card_le_card`, and
   `SimpleGraph.two_mul_card_edgeFinset_le_of_cover_isInducedMatching`.
2. **Bipartite Ruzsa–Szemerédi induced-matching theorem
   (`thm:egt_bipartite_induced_matching`)**: if a finite bipartite graph `G` on `V` is covered by
   `ι`-indexed induced matchings `M i` and has at least `c * (|V| + |ι|) ^ 2` edges (`0 < c`) for
   `|V| + |ι| > N₀`, then some `M i` fails to be an induced matching, yielding
   `|E(G)| ≤ ε * (|V| + |ι|) ^ 2` whenever all `M i` are induced matchings.
3. **General Ruzsa–Szemerédi induced-matching theorem (`thm:egt_induced_matching`)**: the same
   subquadratic threshold `|E(G)| ≤ ε * (|V| + |ι|) ^ 2` holds for arbitrary (not necessarily
   bipartite) finite simple graphs via Erdős's `|E(G)| ≤ 2 |E(H)|` bipartite subgraph theorem.
4. **Solymosi's `2n`-vertex bipartite bound (`thm:egt_solymosi_double_induced_matching`)**: for
   every `c > 0`, any bipartite graph on `2n` vertices with at least `c n ^ 2` edges covered by `n`
   induced matchings satisfies `n ≤ N₀(c)`.
5. **Sharpness and small-order witnesses (`prop:egt_induced_matching_sharpness`)**: ordinary
   (non-induced) matchings in `K_{n,n}` admit `n`-matching covers of all `n ^ 2` edges, `0 < c`
   cannot be relaxed to `c = 0` (`⊥` on `2n` vertices), `2K₂` saturates the `4`-vertex bound with
   `2` induced matchings, and `K_{2,2}` admits no cover by `2` induced matchings.

## Main declarations

- `SimpleGraph.isInducedMatching_bot_iff`, `SimpleGraph.IsInducedMatching.mono_subgraph`,
  `SimpleGraph.IsInducedMatching.mono_subgraph_of_subset`,
  `SimpleGraph.IsInducedMatching.two_mul_ncard_le_card`,
  `SimpleGraph.IsInducedMatching.two_mul_card_le_card`,
  `SimpleGraph.two_mul_card_edgeFinset_le_of_cover_isInducedMatching`
- `SimpleGraph.exists_sub_not_isInducedMatching_of_isBipartite`,
  `SimpleGraph.isBipartite_union_isInducedMatching_card_edges_le`
- `SimpleGraph.exists_sub_not_isInducedMatching`,
  `SimpleGraph.union_isInducedMatching_card_edges_le`
- `SimpleGraph.bipartite_double_union_isInducedMatching_bound`
- `SimpleGraph.not_exists_bipartite_inducedMatching_bound_without_induced`,
  `SimpleGraph.not_exists_inducedMatching_bound_zero_density`,
  `SimpleGraph.isInducedMatching_partition_four`,
  `SimpleGraph.not_exists_cover_two_isInducedMatching_completeBipartite_fin_two`

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Subgraph Monotonicity and Pigeonhole Bounds -/

section Pigeonhole

/-- A set of edges `M` is an induced matching of the empty graph `⊥` if and only if `M = ∅`. -/
@[simp, grind =]
theorem isInducedMatching_bot_iff {V : Type*} {M : Set (Sym2 V)} :
    (⊥ : SimpleGraph V).IsInducedMatching M ↔ M = ∅ := by
  constructor
  · intro hM
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have hmem := hM.subset_edgeSet he
    simp at hmem
  · rintro rfl
    exact isInducedMatching_empty

/-- Intersecting an induced matching of `G` with the edge set of a spanning subgraph `H ≤ G`
yields an induced matching of `H`. -/
theorem IsInducedMatching.mono_subgraph {V : Type*} {H G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsInducedMatching M) (hHG : H ≤ G) :
    H.IsInducedMatching (M ∩ H.edgeSet) :=
  isInducedMatching_iff.mpr ⟨fun _ he ↦ he.2, fun _ he₁ _ he₂ hne _ hu _ hv ↦
    ⟨fun hEq ↦ hM.not_mem_of_ne he₁.1 he₂.1 hne hu (hEq ▸ hv),
     fun hadj ↦ hM.not_adj he₁.1 he₂.1 hne hu hv (hHG hadj)⟩⟩

/-- An induced matching of `G` whose edges all lie in a spanning subgraph `H ≤ G` is an induced
matching of `H`. -/
theorem IsInducedMatching.mono_subgraph_of_subset {V : Type*} {H G : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) (hHG : H ≤ G) (hsub : M ⊆ H.edgeSet) :
    H.IsInducedMatching M := by
  simpa [Set.inter_eq_left.mpr hsub] using hM.mono_subgraph hHG

/-- Distinct edges in an induced matching are vertex-disjoint, so any induced matching `M` on a
finite vertex type `V` satisfies `2 * M.ncard ≤ Fintype.card V`. -/
theorem IsInducedMatching.two_mul_ncard_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    2 * M.ncard ≤ Fintype.card V := by
  classical
  let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
  have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
  have hncard : M.ncard = #MF := by rw [← hMF_coe, Set.ncard_coe_finset]
  have hdisj : (MF : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    have he₁M : e₁ ∈ M := hMF_coe ▸ (Finset.mem_coe.mp he₁)
    have he₂M : e₂ ∈ M := hMF_coe ▸ (Finset.mem_coe.mp he₂)
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    rw [Sym2.mem_toFinset] at hu₁ hu₂
    exact hM.not_mem_of_ne he₁M he₂M hne hu₁ hu₂
  have hcard_two : ∀ e ∈ MF, #e.toFinset = 2 := by
    intro e he
    have heM : e ∈ M := hMF_coe ▸ (Finset.mem_coe.mp he)
    have heG : e ∈ G.edgeSet := hM.subset_edgeSet heM
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := heG
      rw [Sym2.toFinset_mk_eq, Finset.card_pair huv.ne]
  calc 2 * M.ncard
      = 2 * #MF := by rw [hncard]
    _ = ∑ _e ∈ MF, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ MF, #e.toFinset := (Finset.sum_congr rfl hcard_two).symm
    _ = #(MF.biUnion Sym2.toFinset) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(Finset.univ : Finset V) := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- Finset version of `IsInducedMatching.two_mul_ncard_le_card`: any finset induced matching `M`
on a finite vertex type `V` satisfies `2 * #M ≤ Fintype.card V`. -/
theorem IsInducedMatching.two_mul_card_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    2 * #M ≤ Fintype.card V := by
  simpa [Set.ncard_coe_finset] using hM.two_mul_ncard_le_card

private lemma card_edgeFinset_le_sum_ncard
    {V ι : Type*} [Fintype V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ι → Set (Sym2 V)} (hcov : G.edgeSet ⊆ ⋃ i, M i) :
    #G.edgeFinset ≤ ∑ i : ι, (M i).ncard := by
  classical
  let MF (i : ι) : Finset (Sym2 V) := (Set.toFinite (M i)).toFinset
  have hsub : G.edgeFinset ⊆ (Finset.univ : Finset ι).biUnion MF := by
    intro e he
    rw [mem_edgeFinset] at he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov he)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset _).mpr hi⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- **Pigeonhole edge bound for induced-matching covers**: if the edges of a finite simple graph
`G` on `V` are covered by `ι`-indexed induced matchings `M i`, then
`2 * #G.edgeFinset ≤ Fintype.card ι * Fintype.card V`. -/
theorem two_mul_card_edgeFinset_le_of_cover_isInducedMatching
    {V ι : Type*} [Fintype V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ι → Set (Sym2 V)} (hcov : G.edgeSet ⊆ ⋃ i, M i)
    (hM : ∀ i, G.IsInducedMatching (M i)) :
    2 * #G.edgeFinset ≤ Fintype.card ι * Fintype.card V := by
  calc 2 * #G.edgeFinset
      ≤ 2 * ∑ i : ι, (M i).ncard := Nat.mul_le_mul_left 2 (card_edgeFinset_le_sum_ncard G hcov)
    _ = ∑ i : ι, 2 * (M i).ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : ι, Fintype.card V :=
        Finset.sum_le_sum fun i _ ↦ (hM i).two_mul_ncard_le_card
    _ = Fintype.card ι * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Pigeonhole

/-! ### 2. Ruzsa–Szemerédi Induced-Matching Theorems -/

section InducedMatchingTheorems

private lemma sym2_eq_mk_of_mem_of_mem_of_ne {V : Type*} {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : s(u, v) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private lemma sym2_toFinset_inj_of_not_isDiag {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag)
    (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      rw [Sym2.mk_isDiag_iff] at h₁ h₂
      have ha : a ∈ ({c, d} : Finset V) := by
        have : a ∈ s(a, b).toFinset := by simp
        rwa [heq, Sym2.toFinset_mk_eq] at this
      have hb : b ∈ ({c, d} : Finset V) := by
        have : b ∈ s(a, b).toFinset := by simp
        rwa [heq, Sym2.toFinset_mk_eq] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl h₁
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h₁

private lemma isCliqueFree_three_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.CliqueFree 3 :=
  cliqueFree_of_chromaticNumber_lt (hG.chromaticNumber_le.trans_lt (by norm_cast))

private lemma exists_owner_mem_partition {V ι : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ι → Set (Sym2 V)}
    (hcov : G.edgeSet ⊆ ⋃ i, M i) (hne : G.edgeFinset.Nonempty) :
    ∃ N : ι → Finset (Sym2 V),
      (∀ i, (N i : Set (Sym2 V)) ⊆ M i) ∧
      (∀ i j, i ≠ j → Disjoint (N i) (N j)) ∧
      (∀ e, e ∈ G.edgeFinset ↔ ∃ i, e ∈ N i) := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hcov (mem_edgeFinset.mp he₀))
  let owner (e : Sym2 V) : ι :=
    if he : e ∈ G.edgeFinset then (Set.mem_iUnion.mp (hcov (mem_edgeFinset.mp he))).choose else i₀
  let N (i : ι) : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ owner e = i)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    have he_spec := (Set.mem_iUnion.mp (hcov (mem_edgeFinset.mp he.1))).choose_spec
    have howner : owner e = i := he.2
    have hchoose : (Set.mem_iUnion.mp (hcov (mem_edgeFinset.mp he.1))).choose = i := by
      dsimp only [owner] at howner
      split_ifs at howner with hmem
      · exact howner
      · exact absurd he.1 hmem
    rwa [hchoose] at he_spec
  · intro i j hij
    refine Finset.disjoint_left.mpr fun e hi hj ↦ ?_
    rw [Finset.mem_filter] at hi hj
    exact hij (hi.2.symm.trans hj.2)
  · intro e
    constructor
    · intro he
      exact ⟨owner e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    · rintro ⟨i, hi⟩
      exact (Finset.mem_filter.mp hi).1

private def auxTriangleGraph {V ι : Type*} (G : SimpleGraph V) (N : ι → Finset (Sym2 V)) :
    SimpleGraph (V ⊕ ι) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr i => ∃ e ∈ N i, u ∈ e
    | .inr i, .inl u => ∃ e ∈ N i, u ∈ e
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ match x, y, h with
    | .inl _, .inl _, h => h.symm
    | .inl _, .inr _, h => h
    | .inr _, .inl _, h => h
    | .inr _, .inr _, h => h⟩
  loopless := ⟨fun x h ↦ match x, h with
    | .inl _, h => G.loopless.irrefl _ h
    | .inr _, h => h⟩

private lemma auxTriangleGraph_tri_char {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (hGbip : G.IsBipartite) (N : ι → Finset (Sym2 V))
    (hNim : ∀ i, G.IsInducedMatching (N i : Set (Sym2 V)))
    {t : Finset (V ⊕ ι)} (ht : (auxTriangleGraph G N).IsNClique 3 t) :
    ∃ (u v : V) (i : ι), G.Adj u v ∧ s(u, v) ∈ N i ∧ t = {Sum.inl u, Sum.inl v, Sum.inr i} := by
  have hGcf : G.CliqueFree 3 := isCliqueFree_three_of_isBipartite hGbip
  have hT_edge : ∀ {u v : V} {i : ι}, G.Adj u v →
      (∃ e₁ ∈ N i, u ∈ e₁) → (∃ e₂ ∈ N i, v ∈ e₂) → s(u, v) ∈ N i := by
    intro u v i huv ⟨e₁, he₁, hu⟩ ⟨e₂, he₂, hv⟩
    have heq : e₁ = e₂ := by
      by_contra hne
      exact (hNim i).not_adj he₁ he₂ hne hu hv huv
    subst heq
    rwa [sym2_eq_mk_of_mem_of_mem_of_ne hu hv huv.ne]
  obtain ⟨a, b, c', hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
  rcases a with u | i <;> rcases b with v | j <;> rcases c' with w | k
  · have hclique : G.IsNClique 3 {u, v, w} := is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
    exact False.elim (hGcf {u, v, w} hclique)
  · exact ⟨u, v, k, hab, hT_edge hab hac hbc, rfl⟩
  · refine ⟨u, w, j, hac, hT_edge hac hab hbc.symm, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact False.elim hbc
  · refine ⟨v, w, i, hbc, hT_edge hbc hab.symm hac.symm, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact False.elim hac
  · exact False.elim hab
  · exact False.elim hab

private lemma auxTriangleGraph_card_tri {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hGbip : G.IsBipartite) (N : ι → Finset (Sym2 V))
    (hNim : ∀ i, G.IsInducedMatching (N i : Set (Sym2 V)))
    (hNdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hNcov : ∀ e, e ∈ G.edgeFinset ↔ ∃ i, e ∈ N i)
    [DecidableRel (auxTriangleGraph G N).Adj] :
    #((auxTriangleGraph G N).cliqueFinset 3) = #G.edgeFinset := by
  let triOfEdge (e : Sym2 V) (i : ι) : Finset (V ⊕ ι) :=
    insert (.inr i) (e.toFinset.image Sum.inl)
  have htriOfEdge_eq : ∀ {u v : V} {i : ι}, u ≠ v →
      triOfEdge s(u, v) i = {.inl u, .inl v, .inr i} := by
    intro u v i _
    ext x
    simp only [triOfEdge, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton]
    aesop
  refine Eq.symm (Finset.card_bij
    (fun e he ↦ triOfEdge e (hNcov e |>.mp he).choose) ?_ ?_ ?_)
  · intro e he
    have hi := (hNcov e |>.mp he).choose_spec
    set i := (hNcov e |>.mp he).choose
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      rw [htriOfEdge_eq huv.ne, mem_cliqueFinset_iff, is3Clique_triple_iff]
      exact ⟨huv, ⟨s(u, v), hi, Sym2.mem_mk_left u v⟩, ⟨s(u, v), hi, Sym2.mem_mk_right u v⟩⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hsub₁ : e₁.toFinset = e₂.toFinset := by
      ext x
      have hx : (Sum.inl x : V ⊕ ι) ∈ triOfEdge e₁ (hNcov e₁ |>.mp he₁).choose ↔
          (Sum.inl x : V ⊕ ι) ∈ triOfEdge e₂ (hNcov e₂ |>.mp he₂).choose := by
        rw [heq]
      simpa [triOfEdge, Sym2.mem_toFinset] using hx
    exact sym2_toFinset_inj_of_not_isDiag
      (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he₁))
      (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he₂)) hsub₁
  · intro t ht
    obtain ⟨u, v, i, huv, hi, rfl⟩ :=
      auxTriangleGraph_tri_char G hGbip N hNim (mem_cliqueFinset_iff.mp ht)
    have heG : s(u, v) ∈ G.edgeFinset := (hNcov s(u, v)).mpr ⟨i, hi⟩
    have hch_eq : (hNcov s(u, v) |>.mp heG).choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hNdisj _ _ hne) (hNcov s(u, v) |>.mp heG).choose_spec hi
    refine ⟨s(u, v), heG, ?_⟩
    rw [hch_eq, htriOfEdge_eq huv.ne]

private lemma auxTriangleGraph_edgeDisjoint {V ι : Type*}
    (G : SimpleGraph V) (hGbip : G.IsBipartite)
    (N : ι → Finset (Sym2 V)) (hNim : ∀ i, G.IsInducedMatching (N i : Set (Sym2 V)))
    (hNdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j)) :
    (auxTriangleGraph G N).EdgeDisjointTriangles := by
  classical
  intro s hs t ht hst
  rw [mem_cliqueSet_iff] at hs ht
  obtain ⟨u₁, v₁, i₁, _, hi₁, rfl⟩ := auxTriangleGraph_tri_char G hGbip N hNim hs
  obtain ⟨u₂, v₂, i₂, _, hi₂, rfl⟩ := auxTriangleGraph_tri_char G hGbip N hNim ht
  intro x hx y hy
  by_contra hxy
  simp only [Set.mem_inter_iff, Finset.mem_coe] at hx hy
  have mem_inl : ∀ {a b u : V} {k : ι},
      (Sum.inl u : V ⊕ ι) ∈ ({.inl a, .inl b, .inr k} : Finset (V ⊕ ι)) → u ∈ s(a, b) := by
    intro a b u k h
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false] at h
    rcases h with rfl | rfl <;> simp
  have mem_inr : ∀ {a b : V} {k j : ι},
      (Sum.inr j : V ⊕ ι) ∈ ({.inl a, .inl b, .inr k} : Finset (V ⊕ ι)) → j = k := by
    intro a b k j h
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at h
    exact h
  have h_edge_ne : s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro hEq
    have hiEq : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hNdisj i₁ i₂ hne) hi₁ (hEq ▸ hi₂)
    apply hst
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases z with w | k
    · have hw : w ∈ s(u₁, v₁) ↔ w ∈ s(u₂, v₂) := by rw [hEq]
      simpa [Sym2.mem_iff] using hw
    · simp [hiEq]
  rcases x with ux | ix <;> rcases y with uy | iy
  · have hne_u : ux ≠ uy := fun h ↦ hxy (congrArg Sum.inl h)
    exact h_edge_ne
      ((sym2_eq_mk_of_mem_of_mem_of_ne (mem_inl hx.1) (mem_inl hy.1) hne_u).symm.trans
        (sym2_eq_mk_of_mem_of_mem_of_ne (mem_inl hx.2) (mem_inl hy.2) hne_u))
  · have hjEq : i₁ = i₂ := (mem_inr hy.1).symm.trans (mem_inr hy.2)
    exact (hNim i₁).not_mem_of_ne hi₁ (hjEq ▸ hi₂) h_edge_ne (mem_inl hx.1) (mem_inl hx.2)
  · have hjEq : i₁ = i₂ := (mem_inr hx.1).symm.trans (mem_inr hx.2)
    exact (hNim i₁).not_mem_of_ne hi₁ (hjEq ▸ hi₂) h_edge_ne (mem_inl hy.1) (mem_inl hy.2)
  · exact hxy (congrArg Sum.inr ((mem_inr hx.1).trans (mem_inr hy.1).symm))

private lemma bipartite_inducedMatching_contr_aux.{u, v}
    {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hGbip : G.IsBipartite)
    {M : ι → Set (Sym2 V)} (hcov : G.edgeSet ⊆ ⋃ i, M i)
    (hM : ∀ i, G.IsInducedMatching (M i))
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hN₀ : ⌈(1 : ℝ) / δ⌉₊ < Fintype.card V + Fintype.card ι)
    (hdens : c * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ))
    (htri : ∀ {W : Type (max u v)} [Fintype W] [DecidableEq W]
      (T : SimpleGraph W) [DecidableRel T.Adj],
      (#(T.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card W : ℝ) ^ 3 →
      ∃ (T' : SimpleGraph W) (_ : DecidableRel T'.Adj),
        T' ≤ T ∧
        (#(T.edgeFinset \ T'.edgeFinset) : ℝ) ≤ (c / 2) * (Fintype.card W : ℝ) ^ 2 ∧
        T'.CliqueFree 3) : False := by
  classical
  have hn_pos_nat : 0 < Fintype.card V + Fintype.card ι := by omega
  have hn_pos : (0 : ℝ) < ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hn_pos_nat
  have hG_pos : 0 < #G.edgeFinset := by
    have : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_lt_of_le (by positivity) hdens
    exact Nat.cast_pos.mp this
  obtain ⟨N, hNsub, hNdisj, hNcov⟩ :=
    exists_owner_mem_partition G hcov (Finset.card_pos.mp hG_pos)
  have hNim : ∀ i, G.IsInducedMatching (N i : Set (Sym2 V)) :=
    fun i ↦ (hM i).mono_subset (hNsub i)
  let T : SimpleGraph (V ⊕ ι) := auxTriangleGraph G N
  have hcard_tri : #(T.cliqueFinset 3) = #G.edgeFinset :=
    auxTriangleGraph_card_tri G hGbip N hNim hNdisj hNcov
  have hedt : T.EdgeDisjointTriangles :=
    auxTriangleGraph_edgeDisjoint G hGbip N hNim hNdisj
  have hcardW : Fintype.card (V ⊕ ι) = Fintype.card V + Fintype.card ι := Fintype.card_sum
  have htri_le : (#(T.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card (V ⊕ ι) : ℝ) ^ 3 := by
    have hG_le_sq : #G.edgeFinset ≤ (Fintype.card V + Fintype.card ι) ^ 2 := by
      have h1 : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
      have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact h1.trans (h2.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2))
    have htri_le_sq : (#(T.cliqueFinset 3) : ℝ) ≤ (Fintype.card (V ⊕ ι) : ℝ) ^ 2 := by
      rw [hcard_tri, hcardW]
      exact_mod_cast hG_le_sq
    have h1_le : (1 : ℝ) ≤ δ * (Fintype.card (V ⊕ ι) : ℝ) := by
      have hceil : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hle_W : (⌈(1 : ℝ) / δ⌉₊ : ℝ) ≤ (Fintype.card (V ⊕ ι) : ℝ) := by
        rw [hcardW]; exact_mod_cast hN₀.le
      exact ((div_le_iff₀ hδ).mp (hceil.trans hle_W)).trans_eq (mul_comm _ _)
    calc (#(T.cliqueFinset 3) : ℝ)
        ≤ 1 * (Fintype.card (V ⊕ ι) : ℝ) ^ 2 := by linarith
      _ ≤ (δ * (Fintype.card (V ⊕ ι) : ℝ)) * (Fintype.card (V ⊕ ι) : ℝ) ^ 2 := by gcongr
      _ = δ * (Fintype.card (V ⊕ ι) : ℝ) ^ 3 := by ring
  obtain ⟨T', hdecT', hT'le, hT'del, hT'cf⟩ := htri T htri_le
  have hfar :
      T.FarFromTriangleFree ((#(T.cliqueFinset 3) : ℝ) / (Fintype.card (V ⊕ ι) : ℝ) ^ 2) := by
    refine hedt.farFromTriangleFree ?_
    rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (by rw [hcardW]; exact hn_pos.ne'))]
  have hdel_ge : (#(T.cliqueFinset 3) : ℝ) ≤ (#(T.edgeFinset \ T'.edgeFinset) : ℝ) := by
    have h := (SimpleGraph.farFromTriangleFree_iff.mp hfar) hT'le hT'cf
    rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (by rw [hcardW]; exact hn_pos.ne'))] at h
    have hsub : T'.edgeFinset ⊆ T.edgeFinset := SimpleGraph.edgeFinset_mono hT'le
    rwa [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hG_le_half : (#G.edgeFinset : ℝ) ≤ (c / 2) * (Fintype.card (V ⊕ ι) : ℝ) ^ 2 := by
    rw [← hcard_tri]
    exact hdel_ge.trans hT'del
  rw [hcardW] at hG_le_half
  have hpos_sq : (0 : ℝ) < ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  linarith [mul_pos (half_pos hc) hpos_sq]

/-- **Bipartite Ruzsa–Szemerédi Induced-Matching Theorem**: for every real `c > 0`, there exists
`N₀ : ℕ` such that whenever a finite bipartite simple graph `G` on `V` has its edge set covered
by `ι`-indexed sets `M i` with `|V| + |ι| > N₀` and `|E(G)| ≥ c (|V| + |ι|) ^ 2`, at least one
`M i` fails to be an induced matching of `G`. -/
theorem exists_sub_not_isInducedMatching_of_isBipartite.{u, v} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      N₀ < Fintype.card V + Fintype.card ι →
      c * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) →
      ∃ i, ¬ G.IsInducedMatching (M i) := by
  obtain ⟨δ, hδ, htri⟩ := SimpleGraph.triangle_removal_of_hypergraph_removal.{max u v} (half_pos hc)
  refine ⟨⌈(1 : ℝ) / δ⌉₊, fun {V} _ {ι} _ G _ hGbip M hcov hN₀ hdens ↦ ?_⟩
  by_contra! hM
  exact bipartite_inducedMatching_contr_aux.{u, v} G hGbip hcov hM hc hδ hN₀ hdens htri

/-- **Bipartite Ruzsa–Szemerédi Induced-Matching Bound**: for every `ε > 0`, there exists `N₀ : ℕ`
such that every finite bipartite graph `G` on `V` covered by `ι`-indexed induced matchings with
`|V| + |ι| > N₀` satisfies `|E(G)| ≤ ε (|V| + |ι|) ^ 2`. -/
theorem isBipartite_union_isInducedMatching_card_edges_le.{u, v} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, G.IsInducedMatching (M i)) →
      N₀ < Fintype.card V + Fintype.card ι →
      (#G.edgeFinset : ℝ) ≤ ε * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_sub_not_isInducedMatching_of_isBipartite.{u, v} hε
  refine ⟨N₀, fun {V} _ {ι} _ G _ hGbip M hcov hM hN ↦ ?_⟩
  by_contra! hlt
  obtain ⟨i, hi⟩ := hN₀ G hGbip M hcov hN hlt.le
  exact hi (hM i)

/-- **General Ruzsa–Szemerédi Induced-Matching Theorem**: for every real `c > 0`, there exists
`N₀ : ℕ` such that whenever an arbitrary finite simple graph `G` on `V` has its edge set covered
by `ι`-indexed sets `M i` with `|V| + |ι| > N₀` and `|E(G)| ≥ c (|V| + |ι|) ^ 2`, at least one
`M i` fails to be an induced matching of `G`. -/
theorem exists_sub_not_isInducedMatching.{u, v} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      N₀ < Fintype.card V + Fintype.card ι →
      c * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) →
      ∃ i, ¬ G.IsInducedMatching (M i) := by
  obtain ⟨N₀, hN₀⟩ := exists_sub_not_isInducedMatching_of_isBipartite.{u, v} (half_pos hc)
  refine ⟨N₀, fun {V} _ {ι} _ G _ M hcov hN hdens ↦ ?_⟩
  obtain ⟨H, hdecH, hHG, hHbip, hHedge⟩ := G.exists_isBipartite_le_and_card_edgeFinset_le_two_mul
  have hHdens :
      (c / 2) * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤ (#H.edgeFinset : ℝ) := by
    have hHedgeR : (#G.edgeFinset : ℝ) ≤ 2 * (#H.edgeFinset : ℝ) := by exact_mod_cast hHedge
    linarith
  have hHcov : H.edgeSet ⊆ ⋃ i, (M i ∩ H.edgeSet) := by
    intro e he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (edgeSet_mono hHG he))
    exact Set.mem_iUnion.mpr ⟨i, hi, he⟩
  obtain ⟨i, hi⟩ := hN₀ H hHbip (fun i ↦ M i ∩ H.edgeSet) hHcov hN hHdens
  exact ⟨i, fun hMi ↦ hi (hMi.mono_subgraph hHG)⟩

/-- **General Ruzsa–Szemerédi Induced-Matching Bound**: for every `ε > 0`, there exists `N₀ : ℕ`
such that every finite simple graph `G` on `V` covered by `ι`-indexed induced matchings with
`|V| + |ι| > N₀` satisfies `|E(G)| ≤ ε (|V| + |ι|) ^ 2`. -/
theorem union_isInducedMatching_card_edges_le.{u, v} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, G.IsInducedMatching (M i)) →
      N₀ < Fintype.card V + Fintype.card ι →
      (#G.edgeFinset : ℝ) ≤ ε * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_sub_not_isInducedMatching.{u, v} hε
  refine ⟨N₀, fun {V} _ {ι} _ G _ M hcov hM hN ↦ ?_⟩
  by_contra! hlt
  obtain ⟨i, hi⟩ := hN₀ G M hcov hN hlt.le
  exact hi (hM i)

/-- **Solymosi's `2n`-Vertex Bipartite Induced-Matching Bound**: for every real `c > 0`, there
exists `N₀ : ℕ` such that every bipartite graph on `2n` vertices with at least `c n ^ 2` edges
covered by `n` induced matchings satisfies `n ≤ N₀`. -/
theorem bipartite_double_union_isInducedMatching_bound.{u, v} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n → Fintype.card ι = n → G.IsBipartite →
      ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, G.IsInducedMatching (M i)) →
      c * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) → n ≤ N₀ := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_sub_not_isInducedMatching_of_isBipartite.{u, v} (div_pos hc (by norm_num : (0 : ℝ) < 9))
  refine ⟨N₀, fun {V} _ {ι} _ {n} G _ hV hι hGbip M hcov hM hdens ↦ ?_⟩
  by_contra! hlt
  have hN : N₀ < Fintype.card V + Fintype.card ι := by omega
  have hsum_real : ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) = 3 * (n : ℝ) := by
    rw [hV, hι]; push_cast; ring
  have hdens' : (c / 9) * ((Fintype.card V + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤
      (#G.edgeFinset : ℝ) := by
    rw [hsum_real]; linarith
  obtain ⟨i, hi⟩ := hN₀ G hGbip M hcov hN hdens'
  exact hi (hM i)

end InducedMatchingTheorems

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

private lemma card_edgeFinset_completeBipartiteGraph_fin (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    #(completeBipartiteGraph (Fin n) (Fin n)).edgeFinset = n ^ 2 := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin n)
  have hbij : #(Finset.univ : Finset (Fin n × Fin n)) = #G.edgeFinset := by
    refine Finset.card_bij (fun p _ ↦ s(.inl p.1, .inr p.2)) ?_ ?_ ?_
    · intro p _
      simp [G]
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 Sum.inl_ne_inr
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with i | i <;> rcases y with j | j
        · simp [G] at he
        · exact ⟨(i, j), Finset.mem_univ _, rfl⟩
        · exact ⟨(j, i), Finset.mem_univ _, Sym2.eq_swap⟩
        · simp [G] at he
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- **Sharpness of the inducedness hypothesis**: for every `c ≤ 1`, in `K_{n,n}` the `n ^ 2`
edges are covered by `n` vertex-disjoint (ordinary, non-induced) matchings, so no upper bound
`n ≤ N₀` holds if `G.IsInducedMatching` is weakened to pairwise vertex-disjointness of each
`M i`. -/
theorem not_exists_bipartite_inducedMatching_bound_without_induced {c : ℝ} (hc1 : c ≤ 1) :
    ¬ ∃ N₀ : ℕ, ∀ {V ι : Type} [Fintype V] [Fintype ι]
      {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n → Fintype.card ι = n → G.IsBipartite →
      ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, (∀ e ∈ M i, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M i → ∀ ⦃e₂⦄, e₂ ∈ M i → e₁ ≠ e₂ → ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂) →
      c * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) → n ≤ N₀ := by
  classical
  rintro ⟨N₀, hN₀⟩
  let n : ℕ := N₀ + 1
  let G : SimpleGraph (Fin n ⊕ Fin n) := completeBipartiteGraph (Fin n) (Fin n)
  let M (k : Fin n) : Set (Sym2 (Fin n ⊕ Fin n)) :=
    {e | ∃ i : Fin n, e = s(.inl i, .inr (i + k))}
  have hV : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  have hι : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hGbip : G.IsBipartite := IsBipartite.completeBipartiteGraph (Fin n) (Fin n)
  have hcov : G.edgeSet ⊆ ⋃ k, M k := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with i | i <;> rcases y with j | j
      · simp [G] at he
      · refine Set.mem_iUnion.mpr ⟨j - i, i, ?_⟩
        simp [add_sub_cancel]
      · refine Set.mem_iUnion.mpr ⟨i - j, j, ?_⟩
        rw [Sym2.eq_swap]; simp [add_sub_cancel]
      · simp [G] at he
  have hM : ∀ k, (∀ e ∈ M k, e ∈ G.edgeSet) ∧
      ∀ ⦃e₁⦄, e₁ ∈ M k → ∀ ⦃e₂⦄, e₂ ∈ M k → e₁ ≠ e₂ → ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂ := by
    intro k
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      simp [G]
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne u hu₁ hu₂
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hu₂ with hEq | hEq
      · exact hi_ne (Sum.inl.inj hEq)
      · exact Sum.inl_ne_inr hEq
      · exact Sum.inr_ne_inl hEq
      · exact hi_ne (add_right_cancel (Sum.inr.inj hEq))
  have hcardE : #G.edgeFinset = n ^ 2 :=
    card_edgeFinset_completeBipartiteGraph_fin n
  have hdens : c * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
    rw [hcardE]
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]
  have hle := hN₀ G hV hι hGbip M hcov hM hdens
  omega

/-- **Sharpness of `0 < c`**: taking the edgeless bipartite graph `⊥` on `2 * n` vertices with
empty induced matchings `M _ = ∅` shows that `0 < c` cannot be weakened to `c = 0` in
`bipartite_double_union_isInducedMatching_bound`. -/
theorem not_exists_inducedMatching_bound_zero_density :
    ¬ ∃ N₀ : ℕ, ∀ {V ι : Type} [Fintype V] [Fintype ι]
      {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n → Fintype.card ι = n → G.IsBipartite →
      ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, G.IsInducedMatching (M i)) →
      (0 : ℝ) * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) → n ≤ N₀ := by
  rintro ⟨N₀, hN₀⟩
  let n : ℕ := N₀ + 1
  have hle := hN₀ (⊥ : SimpleGraph (Fin (2 * n))) (Fintype.card_fin (2 * n))
    (Fintype.card_fin n) (IsBipartite.bot _) (fun _ ↦ ∅)
    (by simp) (fun _ ↦ isInducedMatching_empty) (by simp)
  omega

/-- **Small-order positive witness on `4` vertices**: `twoK2Graph` is a bipartite graph on `4`
vertices whose edge set is covered by `2` induced matchings (`M 0 = twoK2Graph.edgeSet`,
`M 1 = ∅`), saturating `2 * (M 0).ncard = Fintype.card (Fin 2 ⊕ Fin 2) = 4`. -/
theorem isInducedMatching_partition_four :
    ∃ M : Fin 2 → Set (Sym2 (Fin 2 ⊕ Fin 2)),
      twoK2Graph.IsBipartite ∧
      twoK2Graph.edgeSet ⊆ ⋃ i, M i ∧
      (∀ i, twoK2Graph.IsInducedMatching (M i)) ∧
      (M 0).ncard = 2 := by
  let M : Fin 2 → Set (Sym2 (Fin 2 ⊕ Fin 2))
    | 0 => twoK2Graph.edgeSet
    | 1 => ∅
  have hcoe : (({s(Sum.inl 0, Sum.inl 1), s(Sum.inr 0, Sum.inr 1)} :
      Finset (Sym2 (Fin 2 ⊕ Fin 2))) : Set (Sym2 (Fin 2 ⊕ Fin 2))) = twoK2Graph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
        simp [twoK2Graph_adj]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun x ↦ match x with
        | .inl i => i
        | .inr i => i) ?_⟩
    intro x y hxy
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      simp_all [twoK2Graph_adj]
  · intro e he
    exact Set.mem_iUnion.mpr ⟨0, he⟩
  · intro i
    fin_cases i
    · rw [isInducedMatching_iff]
      refine ⟨fun _ he ↦ he, fun e₁ he₁ e₂ he₂ hne x hx y hy ↦ ?_⟩
      change e₁ ∈ twoK2Graph.edgeSet at he₁
      change e₂ ∈ twoK2Graph.edgeSet at he₂
      rw [← hcoe, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
          decide
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
          decide
      · exact absurd rfl hne
    · exact isInducedMatching_empty
  · rw [show M 0 = twoK2Graph.edgeSet from rfl, ← hcoe, Set.ncard_coe_finset]
    decide

private lemma ncard_le_one_of_isInducedMatching_completeBipartite {α β : Type*}
    [Finite α] [Finite β] {M : Set (Sym2 (α ⊕ β))}
    (hM : (completeBipartiteGraph α β).IsInducedMatching M) :
    M.ncard ≤ 1 := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  let MF : Finset (Sym2 (α ⊕ β)) := (Set.toFinite M).toFinset
  have hMF_coe : (MF : Set (Sym2 (α ⊕ β))) = M := Set.Finite.coe_toFinset _
  rw [← hMF_coe, Set.ncard_coe_finset]
  by_contra! hgt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
  have he₁M : e₁ ∈ M := hMF_coe ▸ (Finset.mem_coe.mp he₁)
  have he₂M : e₂ ∈ M := hMF_coe ▸ (Finset.mem_coe.mp he₂)
  have hleft : ∃ a : α, Sum.inl a ∈ e₁ := by
    have hadj := hM.subset_edgeSet he₁M
    induction e₁ using Sym2.ind with
    | _ x y =>
      rcases x with a | a <;> rcases y with b | b
      · simp at hadj
      · exact ⟨a, Sym2.mem_mk_left _ _⟩
      · exact ⟨b, Sym2.mem_mk_right _ _⟩
      · simp at hadj
  have hright : ∃ b : β, Sum.inr b ∈ e₂ := by
    have hadj := hM.subset_edgeSet he₂M
    induction e₂ using Sym2.ind with
    | _ x y =>
      rcases x with a | a <;> rcases y with b | b
      · simp at hadj
      · exact ⟨b, Sym2.mem_mk_right _ _⟩
      · exact ⟨a, Sym2.mem_mk_left _ _⟩
      · simp at hadj
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hright
  exact hM.not_adj he₁M he₂M hne ha hb (by simp)

/-- **Small-order negative witness on `4` vertices**: `K_{2,2}` (`completeBipartiteGraph (Fin 2)
(Fin 2)`) is bipartite on `4` vertices with `4` edges, yet every induced matching in `K_{2,2}`
has at most `1` edge, so `K_{2,2}` admits no cover by `2` induced matchings. -/
theorem not_exists_cover_two_isInducedMatching_completeBipartite_fin_two :
    ¬ ∃ M : Fin 2 → Set (Sym2 (Fin 2 ⊕ Fin 2)),
      (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet ⊆ ⋃ i, M i ∧
      ∀ i, (completeBipartiteGraph (Fin 2) (Fin 2)).IsInducedMatching (M i) := by
  classical
  rintro ⟨M, hcov, hM⟩
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hle : #G.edgeFinset ≤ ∑ i : Fin 2, (M i).ncard :=
    card_edgeFinset_le_sum_ncard G hcov
  have hsum_le : ∑ i : Fin 2, (M i).ncard ≤ 2 := by
    calc ∑ i : Fin 2, (M i).ncard
        ≤ ∑ _i : Fin 2, 1 := Finset.sum_le_sum fun i _ ↦
            ncard_le_one_of_isInducedMatching_completeBipartite (hM i)
      _ = 2 := by simp
  have hcard4 : #G.edgeFinset = 4 := card_edgeFinset_completeBipartiteGraph_fin 2
  omega

end SharpnessWitnesses

end SimpleGraph
