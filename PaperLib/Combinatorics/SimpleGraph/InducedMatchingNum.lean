module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber

/-!
# Induced Matching Number Compatibility Interface (`inducedMatchingNum`)

Compatibility interface factoring `SimpleGraph.inducedMatchingNum` onto the canonical induced
matching number `SimpleGraph.inducedMatchingNumber` defined in
`PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber` (which also provides
`SimpleGraph.IsNInducedMatching` and the core theory under standard Lean axioms).

## Main declarations

- **Core compatibility carrier and finite-set characterizations**:
  `SimpleGraph.inducedMatchingNum`, `SimpleGraph.inducedMatchingNum_def`,
  `SimpleGraph.inducedMatchingNum_eq_inducedMatchingNumber`,
  `SimpleGraph.IsInducedMatching.card_le_inducedMatchingNum`,
  `SimpleGraph.exists_isNInducedMatching_inducedMatchingNum`,
  `SimpleGraph.le_inducedMatchingNum_iff`, `SimpleGraph.inducedMatchingNum_le_iff`,
  `SimpleGraph.two_mul_inducedMatchingNum_le_natCard`.
- **Evaluations, monotonicity, and isomorphism invariance**:
  `SimpleGraph.inducedMatchingNum_bot`, `SimpleGraph.inducedMatchingNum_of_subsingleton`,
  `SimpleGraph.inducedMatchingNum_of_isEmpty`, `SimpleGraph.inducedMatchingNum_eq_zero_iff`,
  `SimpleGraph.inducedMatchingNum_top_of_two_le`, `SimpleGraph.inducedMatchingNum_mono_embedding`,
  `SimpleGraph.inducedMatchingNum_induce_le`, `SimpleGraph.Iso.inducedMatchingNum_eq`.
- **Disjoint sums, neighborhood deletion bounds, and path graphs**:
  `SimpleGraph.inducedMatchingNum_sum`, `SimpleGraph.inducedMatchingNum_sum_bot`,
  `SimpleGraph.inducedMatchingNum_bot_sum`,
  `SimpleGraph.succ_inducedMatchingNum_induce_compl_union_le`,
  `SimpleGraph.succ_inducedMatchingNum_induce_compl_closedNeighbor_le`,
  `SimpleGraph.inducedMatchingNum_pathGraph`.
- **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.inducedMatchingNum_pathGraph_four`,
  `SimpleGraph.inducedMatchingNum_pathGraph_five`,
  `SimpleGraph.inducedMatchingNum_cycleGraph_four`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNum_pos`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNum_eq_zero`.

## References

* Yulong Yang, Guangjun Zhu, Yijun Cui, Shiya Duan, *The $\circ$ operation and $*$ operation of
  Cohen-Macaulay bipartite graphs*, arXiv:2309.13568 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Matching Number Compatibility API -/

section CoreAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **induced matching number** of a simple graph `G`, factored onto
`SimpleGraph.inducedMatchingNumber`. -/
@[expose] noncomputable def inducedMatchingNum (G : SimpleGraph V) : ℕ :=
  G.inducedMatchingNumber

/-- Definitional bridge between `SimpleGraph.inducedMatchingNum` and
`SimpleGraph.inducedMatchingNumber`. -/
theorem inducedMatchingNum_eq_inducedMatchingNumber (G : SimpleGraph V) :
    G.inducedMatchingNum = G.inducedMatchingNumber :=
  rfl

/-- Definitional expansion of `SimpleGraph.inducedMatchingNum`. -/
lemma inducedMatchingNum_def (G : SimpleGraph V) :
    G.inducedMatchingNum = sSup {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M} := by
  rw [inducedMatchingNum, inducedMatchingNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨M, hfin, rfl, hM⟩
    refine ⟨hfin.toFinset, ?_, (Set.ncard_eq_toFinset_card M hfin).symm⟩
    simpa [Set.Finite.coe_toFinset] using hM
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M, M.finite_toSet, Set.ncard_coe_finset M, hM⟩

/-- On a finite vertex type, every finite induced matching has cardinality at most
`G.inducedMatchingNum`. -/
theorem IsInducedMatching.card_le_inducedMatchingNum [Finite V] {M : Finset (Sym2 V)}
    (hM : G.IsInducedMatching (M : Set (Sym2 V))) : M.card ≤ G.inducedMatchingNum :=
  hM.card_le_inducedMatchingNumber

/-- Every graph on a finite vertex type admits an induced matching attaining
`G.inducedMatchingNum`. -/
theorem exists_isNInducedMatching_inducedMatchingNum [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsNInducedMatching G.inducedMatchingNum M :=
  G.exists_isNInducedMatching_inducedMatchingNumber

/-- On a finite vertex type, `n ≤ G.inducedMatchingNum` if and only if `G` admits an `n`-edge
induced matching. -/
theorem le_inducedMatchingNum_iff [Finite V] {n : ℕ} :
    n ≤ G.inducedMatchingNum ↔ ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M := by
  rw [inducedMatchingNum, le_inducedMatchingNumber_iff]
  constructor
  · rintro ⟨M, hcard, hM⟩
    classical
    let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
    have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
    exact ⟨MF, hMF_coe ▸ hM, by simpa [← hMF_coe, Set.ncard_coe_finset] using hcard⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M, Set.ncard_coe_finset M, hM⟩

/-- On a finite vertex type, `G.inducedMatchingNum ≤ n` if and only if every finite induced
matching of `G` has cardinality at most `n`. -/
theorem inducedMatchingNum_le_iff [Finite V] {n : ℕ} :
    G.inducedMatchingNum ≤ n ↔
      ∀ M : Finset (Sym2 V), G.IsInducedMatching (M : Set (Sym2 V)) → M.card ≤ n := by
  rw [inducedMatchingNum, inducedMatchingNumber_le_iff]
  constructor
  · intro h M hM
    simpa [Set.ncard_coe_finset] using h (M : Set (Sym2 V)) hM
  · intro h M hM
    classical
    let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
    have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
    have hle := h MF (hMF_coe ▸ hM)
    simpa [← hMF_coe, Set.ncard_coe_finset] using hle

/-- On a finite vertex type, `2 * G.inducedMatchingNum ≤ Nat.card V`. -/
theorem two_mul_inducedMatchingNum_le_natCard [Finite V] (G : SimpleGraph V) :
    2 * G.inducedMatchingNum ≤ Nat.card V :=
  G.two_mul_inducedMatchingNumber_le_natCard

end CoreAPI

/-! ### 2. Evaluations, Monotonicity, and Isomorphism Invariance -/

section EvaluationsAndInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The edgeless graph has induced matching number `0`. -/
@[simp]
theorem inducedMatchingNum_bot : (⊥ : SimpleGraph V).inducedMatchingNum = 0 :=
  inducedMatchingNumber_bot V

/-- Any graph on a subsingleton vertex type has induced matching number `0`. -/
theorem inducedMatchingNum_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 :=
  G.inducedMatchingNumber_of_subsingleton

/-- Any graph on an empty vertex type has induced matching number `0`. -/
theorem inducedMatchingNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 :=
  G.inducedMatchingNumber_of_isEmpty

/-- On a finite vertex type, a graph has induced matching number `0` if and only if it is
edgeless. -/
theorem inducedMatchingNum_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingNum = 0 ↔ G = ⊥ :=
  inducedMatchingNumber_eq_zero_iff

/-- Any finite complete graph on at least `2` vertices has induced matching number `1`. -/
theorem inducedMatchingNum_top_of_two_le [Finite V] (hV : 2 ≤ Nat.card V) :
    (⊤ : SimpleGraph V).inducedMatchingNum = 1 :=
  inducedMatchingNumber_top_of_two_le hV

/-- Induced embeddings are monotone with respect to `SimpleGraph.inducedMatchingNum`. -/
theorem inducedMatchingNum_mono_embedding [Finite V] [Finite W] (f : G ↪g H) :
    G.inducedMatchingNum ≤ H.inducedMatchingNum := by
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
  exact (hM.of_embedding f).card_eq ▸
    (hM.of_embedding f).isInducedMatching.card_le_inducedMatchingNumber

/-- Passing to an induced subgraph cannot increase the induced matching number. -/
theorem inducedMatchingNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).inducedMatchingNum ≤ G.inducedMatchingNum :=
  G.inducedMatchingNumber_induce_le S

/-- Graph isomorphisms preserve the induced matching number (without finiteness hypotheses). -/
theorem Iso.inducedMatchingNum_eq (e : G ≃g H) :
    G.inducedMatchingNum = H.inducedMatchingNum :=
  e.inducedMatchingNumber_eq

end EvaluationsAndInvariance

/-! ### 3. Disjoint Sums, Neighborhood Deletion Bounds, and Path Graphs -/

section SumDeletionAndPath

variable {V W : Type*}

/-- Additivity of the induced matching number over disjoint sums of finite graphs. -/
theorem inducedMatchingNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).inducedMatchingNum = G.inducedMatchingNum + H.inducedMatchingNum :=
  inducedMatchingNumber_sum G H

/-- Taking the disjoint sum with an edgeless graph on an arbitrary vertex type preserves the
induced matching number. -/
@[simp]
theorem inducedMatchingNum_sum_bot [Finite V] (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).inducedMatchingNum = G.inducedMatchingNum :=
  inducedMatchingNumber_sum_bot G W

/-- Taking the disjoint sum on the left with an edgeless graph on an arbitrary vertex type
preserves the induced matching number. -/
@[simp]
theorem inducedMatchingNum_bot_sum [Finite W] (V : Type*) (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) ⊕g H).inducedMatchingNum = H.inducedMatchingNum :=
  inducedMatchingNumber_bot_sum V H

/-- Deleting the closed union of neighborhoods `N(u) ∪ N(v)` of an edge `{u, v}` decreases the
induced matching number by at least `1`. -/
theorem succ_inducedMatchingNum_induce_compl_union_le [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).inducedMatchingNum + 1 ≤
      G.inducedMatchingNum :=
  succ_inducedMatchingNumber_induce_compl_union_le huv

/-- Leaf / closed-neighborhood deletion bound: if `u` is a leaf adjacent to `v`
(`G.neighborSet u = {v}`), then deleting `{v} ∪ N(v)` decreases the induced matching number by at
least `1`. -/
theorem succ_inducedMatchingNum_induce_compl_closedNeighbor_le [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hleaf : G.neighborSet u = {v}) :
    (G.induce (insert v (G.neighborSet v))ᶜ).inducedMatchingNum + 1 ≤
      G.inducedMatchingNum :=
  succ_inducedMatchingNumber_induce_compl_closedNeighbor_le huv hleaf

/-- Exact induced matching number of the `n`-vertex path graph:
`(pathGraph n).inducedMatchingNum = (n + 1) / 3`. -/
theorem inducedMatchingNum_pathGraph (n : ℕ) :
    (pathGraph n).inducedMatchingNum = (n + 1) / 3 :=
  inducedMatchingNumber_pathGraph n

end SumDeletionAndPath

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `4`-vertex path `P₄` has induced matching number `1`. -/
theorem inducedMatchingNum_pathGraph_four : (pathGraph 4).inducedMatchingNum = 1 :=
  inducedMatchingNumber_pathGraph_four

/-- The `5`-vertex path `P₅` has induced matching number `2`. -/
theorem inducedMatchingNum_pathGraph_five : (pathGraph 5).inducedMatchingNum = 2 :=
  inducedMatchingNumber_pathGraph_five

/-- The `4`-cycle `C₄` has induced matching number `1`. -/
theorem inducedMatchingNum_cycleGraph_four : (cycleGraph 4).inducedMatchingNum = 1 :=
  inducedMatchingNumber_cycleGraph_four

/-- Non-vacuity witness: there exists a finite graph on a nontrivial vertex type with positive
induced matching number. -/
theorem exists_nontrivial_inducedMatchingNum_pos :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), 0 < G.inducedMatchingNum :=
  exists_nontrivial_inducedMatchingNumber_pos

/-- Zero witness on a nontrivial vertex type: the edgeless graph on `Fin 2` has induced matching
number `0`. -/
theorem exists_nontrivial_inducedMatchingNum_eq_zero :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.inducedMatchingNum = 0 :=
  exists_nontrivial_inducedMatchingNumber_eq_zero

end Witnesses

end SimpleGraph
