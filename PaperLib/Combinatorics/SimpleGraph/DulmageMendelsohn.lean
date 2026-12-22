module

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# Alternating Paths, Maximum Matchings, and the Dulmage–Mendelsohn Decomposition

Develops maximum matchings, Berge's augmenting-path theorem, König's subgraph-matching duality,
and the Dulmage–Mendelsohn decomposition for finite and bipartite simple graphs:

1. **Maximum matchings & König's theorem**: `Subgraph.ncard_coe_edgeSet_eq`,
   `Subgraph.matchPartner`, `Subgraph.IsMaxMatching`, `exists_isMaxMatching`, and
   `IsBipartite.exists_isMatching_isVertexCover_card_eq`.
2. **Alternating walks & Berge's lemma**: `Subgraph.IsAlternatingWalk`,
   `Subgraph.IsAlternatingFromUnmatched`, and
   `Subgraph.IsMaxMatching.not_isAlternatingFromUnmatched_odd`.
3. **Dulmage–Mendelsohn structure & matching independence**: `IsEvenVertex`, `IsOddVertex`,
   `IsUnreachableVertex`, bipartite parity disjointness, even/odd/unreachable transitions, canonical
   minimum covers, independence across maximum matchings (`IsDMEven`, `IsDMOdd`, `IsDMUnreachable`),
   and partwise bijection and cardinality identities across a bipartition `(A, B)`.
4. **Concrete witnesses**: `pathGraph 4`, mixed `Fin 5` bipartite witness, and non-bipartite `K_3`.

## Main declarations

- `SimpleGraph.Subgraph.matchPartner`, `SimpleGraph.Subgraph.IsMaxMatching`,
  `SimpleGraph.exists_isMaxMatching`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_card_eq`.
- `SimpleGraph.Subgraph.IsAlternatingWalk`, `SimpleGraph.Subgraph.IsAlternatingFromUnmatched`,
  `SimpleGraph.Subgraph.IsMatching.exists_isMatching_ncard_add_one_of_odd_alt`,
  `SimpleGraph.Subgraph.IsMaxMatching.not_isAlternatingFromUnmatched_odd`.
- `SimpleGraph.Subgraph.IsEvenVertex`, `SimpleGraph.Subgraph.IsOddVertex`,
  `SimpleGraph.Subgraph.IsUnreachableVertex`, `SimpleGraph.IsDMEven`, `SimpleGraph.IsDMOdd`,
  `SimpleGraph.IsDMUnreachable`.
- `SimpleGraph.IsBipartite.not_isEvenVertex_and_isOddVertex`,
  `SimpleGraph.IsBipartite.isOddVertex_of_isEvenVertex_adj`,
  `SimpleGraph.IsBipartite.isEvenVertex_of_isOddVertex_adj`,
  `SimpleGraph.IsBipartite.isUnreachableVertex_of_adj`,
  `SimpleGraph.IsBipartite.isEvenVertex_iff_of_isMaxMatching`,
  `SimpleGraph.IsBipartite.isOddVertex_iff_of_isMaxMatching`,
  `SimpleGraph.IsBipartite.isUnreachableVertex_iff_of_isMaxMatching`,
  `SimpleGraph.IsBipartiteWith.ncard_unreachable_inter_left_eq_right`,
  `SimpleGraph.IsBipartiteWith.ncard_odd_inter_right_eq_even_inter_verts_left`.
- `SimpleGraph.dmWitness_pathGraph_four`, `SimpleGraph.dmWitnessGraph`,
  `SimpleGraph.dmWitness_mixed_fin5`, `SimpleGraph.dmSeparation_completeGraph_fin3`.

## References

* Yuga Kanaya, Kenjiro Takazawa, *On the Equivalence of the Graph-Structural and
  Optimization-Based Characterizations of Popular Matchings*, arXiv:2508.00349 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Matching Partners, Maximum Matchings, and König's Subgraph Theorem -/

section MaximumMatching

variable {V : Type*} {G : SimpleGraph V}

/-- The coerced edge set `M.coe.edgeSet` of a subgraph has the same cardinality as `M.edgeSet`. -/
theorem Subgraph.ncard_coe_edgeSet_eq (M : G.Subgraph) :
    M.coe.edgeSet.ncard = M.edgeSet.ncard := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : M.verts → V)) := by
    intro e₁ e₂ he
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  rw [← M.image_coe_edgeSet_coe, Set.ncard_image_of_injective _ hinj]

/-- A matching with a finite edge set has a finite vertex set. -/
theorem Subgraph.IsMatching.finite_verts_of_finite_edgeSet {M : G.Subgraph} (hM : M.IsMatching)
    (hfin : M.edgeSet.Finite) : M.verts.Finite := by
  rw [hM.verts_eq_biUnion_edgeSet]; refine hfin.biUnion fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hsub : (s(a, b) : Set V) = {a, b} := by ext x; simp
  rw [hsub]; exact (Set.finite_singleton b).insert a

/-- For a matching `M`, `M.edgeSet` is finite iff `M.verts` is finite. -/
theorem Subgraph.IsMatching.finite_edgeSet_iff_finite_verts {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.Finite ↔ M.verts.Finite := by
  refine ⟨hM.finite_verts_of_finite_edgeSet, fun hfin ↦ ?_⟩
  have _ : Finite M.verts := hfin.to_subtype
  rw [← M.image_coe_edgeSet_coe]; exact (Set.toFinite M.coe.edgeSet).image _

/-- Every matching subgraph of a finite simple graph has at most `G.matchingNumber` edges. -/
theorem Subgraph.IsMatching.ncard_edgeSet_le_matchingNumber [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) : M.edgeSet.ncard ≤ G.matchingNumber := by
  rw [← M.ncard_coe_edgeSet_eq]; exact hM.ncard_coe_edgeSet_le_matchingNumber

/-- The matching partner of `v` in `M`, returning `some w` if `M.Adj v w` and `none` otherwise. -/
noncomputable def Subgraph.matchPartner (M : G.Subgraph) (v : V) : Option V :=
  by classical exact if h : ∃ w, M.Adj v w then some h.choose else none

lemma Subgraph.matchPartner_def (M : G.Subgraph) (v : V) :
    M.matchPartner v =
      (by classical exact if h : ∃ w, M.Adj v w then some h.choose else none) := by rfl

/-- Any witness returned by `M.matchPartner v = some w` is `M`-adjacent to `v`. -/
theorem Subgraph.adj_of_matchPartner_eq_some {M : G.Subgraph} {v w : V}
    (h : M.matchPartner v = some w) : M.Adj v w := by
  classical
  rw [Subgraph.matchPartner_def] at h; split_ifs at h with hex; cases h; exact hex.choose_spec

@[simp, grind =]
theorem Subgraph.IsMatching.matchPartner_eq_some_iff {M : G.Subgraph} (hM : M.IsMatching)
    {v w : V} : M.matchPartner v = some w ↔ M.Adj v w := by
  refine ⟨Subgraph.adj_of_matchPartner_eq_some, fun hvw ↦ ?_⟩
  classical
  rw [Subgraph.matchPartner_def]; split_ifs with hex
  · exact congrArg some (hM.eq_of_adj_left hex.choose_spec hvw)
  · exact absurd ⟨w, hvw⟩ hex

@[simp, grind =]
theorem Subgraph.IsMatching.matchPartner_eq_none_iff {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} : M.matchPartner v = none ↔ v ∉ M.verts := by
  classical
  rw [Subgraph.matchPartner_def]; split_ifs with hex
  · simp only [false_iff, not_not]; exact M.edge_vert hex.choose_spec
  · simp only [true_iff]; exact fun hv ↦ let ⟨w, hw, _⟩ := hM hv; hex ⟨w, hw⟩

/-- In a matching `M`, `M.matchPartner v = some w` iff `M.matchPartner w = some v`. -/
theorem Subgraph.IsMatching.matchPartner_symm {M : G.Subgraph} (hM : M.IsMatching) {v w : V} :
    M.matchPartner v = some w ↔ M.matchPartner w = some v := by
  rw [hM.matchPartner_eq_some_iff, hM.matchPartner_eq_some_iff, M.adj_comm]

/-- A subgraph `M` of `G` is a **maximum matching** if `M` is a matching with a finite edge set
whose edge cardinality is at least that of every other finite-edge matching of `G`. -/
def Subgraph.IsMaxMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ M.edgeSet.Finite ∧
    ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.Finite → M'.edgeSet.ncard ≤ M.edgeSet.ncard

lemma Subgraph.isMaxMatching_def (M : G.Subgraph) :
    M.IsMaxMatching = (M.IsMatching ∧ M.edgeSet.Finite ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.Finite →
        M'.edgeSet.ncard ≤ M.edgeSet.ncard) := by rfl

@[grind =] theorem Subgraph.isMaxMatching_iff {M : G.Subgraph} :
    M.IsMaxMatching ↔ M.IsMatching ∧ M.edgeSet.Finite ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.Finite →
        M'.edgeSet.ncard ≤ M.edgeSet.ncard := by rw [Subgraph.isMaxMatching_def]

/-- A maximum matching is in particular a matching. -/
theorem Subgraph.IsMaxMatching.isMatching {M : G.Subgraph} (hM : M.IsMaxMatching) : M.IsMatching :=
  (Subgraph.isMaxMatching_iff.mp hM).1

/-- A maximum matching has a finite edge set. -/
theorem Subgraph.IsMaxMatching.edgeSet_finite {M : G.Subgraph} (hM : M.IsMaxMatching) :
    M.edgeSet.Finite := (Subgraph.isMaxMatching_iff.mp hM).2.1

/-- A maximum matching has a finite vertex set. -/
theorem Subgraph.IsMaxMatching.verts_finite {M : G.Subgraph} (hM : M.IsMaxMatching) :
    M.verts.Finite := hM.isMatching.finite_verts_of_finite_edgeSet hM.edgeSet_finite

/-- Every finite-edge matching has at most as many edges as any maximum matching. -/
theorem Subgraph.IsMaxMatching.ncard_edgeSet_le {M M' : G.Subgraph} (hM : M.IsMaxMatching)
    (hM' : M'.IsMatching) (hfin : M'.edgeSet.Finite) : M'.edgeSet.ncard ≤ M.edgeSet.ncard :=
  (Subgraph.isMaxMatching_iff.mp hM).2.2 M' hM' hfin

/-- Any two maximum matchings have the same edge cardinality. -/
theorem Subgraph.IsMaxMatching.ncard_edgeSet_eq {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMaxMatching)
    (h₂ : M₂.IsMaxMatching) : M₁.edgeSet.ncard = M₂.edgeSet.ncard :=
  le_antisymm (h₂.ncard_edgeSet_le h₁.isMatching h₁.edgeSet_finite)
    (h₁.ncard_edgeSet_le h₂.isMatching h₂.edgeSet_finite)

/-- On a finite graph `G`, `M.IsMaxMatching` holds iff `M` is a matching with
`M.edgeSet.ncard = G.matchingNumber`. -/
@[simp, grind =]
theorem Subgraph.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber [Finite V] {M : G.Subgraph} :
    M.IsMaxMatching ↔ M.IsMatching ∧ M.edgeSet.ncard = G.matchingNumber := by
  constructor
  · intro hM
    refine ⟨hM.isMatching, le_antisymm hM.isMatching.ncard_edgeSet_le_matchingNumber ?_⟩
    obtain ⟨M', hM', _, hcard'⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
    rw [M'.ncard_coe_edgeSet_eq] at hcard'; exact hcard' ▸ hM.ncard_edgeSet_le hM' (Set.toFinite _)
  · rintro ⟨hM, hcard⟩
    exact Subgraph.isMaxMatching_iff.mpr
      ⟨hM, Set.toFinite _, fun M' hM' _ ↦ hcard ▸ hM'.ncard_edgeSet_le_matchingNumber⟩

/-- On a finite graph, any maximum matching has edge cardinality equal to `G.matchingNumber`. -/
theorem Subgraph.IsMaxMatching.ncard_edgeSet_eq_matchingNumber [Finite V] {M : G.Subgraph}
    (hM : M.IsMaxMatching) : M.edgeSet.ncard = G.matchingNumber :=
  (Subgraph.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber.mp hM).2

/-- Every finite simple graph admits a maximum matching. -/
theorem exists_isMaxMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMaxMatching := by
  obtain ⟨M, hM, _, hcard⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
    (cliqueUnion_two_isContained_matchingNumber G)
  rw [M.ncard_coe_edgeSet_eq] at hcard
  exact ⟨M, Subgraph.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber.mpr ⟨hM, hcard⟩⟩

/-- **König's theorem in subgraph-matching and finite vertex-cover form (maximum matching).** -/
theorem IsBipartite.exists_isMaxMatching_isVertexCover_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Finset V),
      M.IsMaxMatching ∧ G.IsVertexCover (C : Set V) ∧ M.edgeSet.ncard = C.card := by
  obtain ⟨M, hM⟩ := exists_isMaxMatching G
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  have hCfin := Set.toFinite C
  refine ⟨M, hCfin.toFinset, hM, by simpa using hCcov, ?_⟩
  have hcard : (hCfin.toFinset.card : ℕ∞) = (G.matchingNumber : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hCfin.coe_toFinset, hCenc,
      hG.matchingNumber_eq_vertexCoverNum]
  rw [hM.ncard_edgeSet_eq_matchingNumber]; exact Nat.cast_injective hcard.symm

/-- **König's matching–vertex cover min-max theorem.** Every finite bipartite simple graph admits
a matching subgraph `M` and a vertex cover `C : Finset V` with `M.edgeSet.ncard = C.card`. -/
private theorem IsBipartite.exists_isMatching_isVertexCover_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Finset V),
      M.IsMatching ∧ G.IsVertexCover (C : Set V) ∧ M.edgeSet.ncard = C.card :=
  let ⟨M, C, hM, hC, h⟩ := hG.exists_isMaxMatching_isVertexCover_card_eq
  ⟨M, C, hM.isMatching, hC, h⟩

/-- Every maximum matching of a finite bipartite graph matches the cardinality of a vertex cover. -/
theorem IsBipartite.exists_isVertexCover_card_eq_of_isMaxMatching [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ M.edgeSet.ncard = C.card :=
  let ⟨_, C, hM₀, hC, h⟩ := hG.exists_isMaxMatching_isVertexCover_card_eq
  ⟨C, hC, (hM.ncard_edgeSet_eq hM₀).trans h⟩

end MaximumMatching

/-! ### 2. Alternating Walks, Paths, and Berge's Augmenting-Path Lemma -/

section AlternatingWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p` is `M`-**alternating** if consecutive edges along `p` have opposite `M`-status. -/
def Subgraph.IsAlternatingWalk (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, i + 1 < p.length →
    (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)))

lemma Subgraph.isAlternatingWalk_def (M : G.Subgraph) {u v : V} (p : G.Walk u v) :
    M.IsAlternatingWalk p = (∀ i : ℕ, i + 1 < p.length → (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔
      ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2)))) := by rfl

@[grind =] theorem Subgraph.isAlternatingWalk_iff {M : G.Subgraph} {u v : V} {p : G.Walk u v} :
    M.IsAlternatingWalk p ↔ ∀ i : ℕ, i + 1 < p.length → (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔
      ¬ M.Adj (p.getVert (i + 1)) (p.getVert (i + 2))) := by rw [Subgraph.isAlternatingWalk_def]

@[simp] theorem Subgraph.isAlternatingWalk_nil (M : G.Subgraph) (u : V) :
    M.IsAlternatingWalk (Walk.nil : G.Walk u u) := by
  rw [Subgraph.isAlternatingWalk_iff]; intro i hi; simp at hi

/-- Reversing an `M`-alternating walk yields an `M`-alternating walk. -/
theorem Subgraph.IsAlternatingWalk.reverse {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hp : M.IsAlternatingWalk p) : M.IsAlternatingWalk p.reverse := by
  rw [Subgraph.isAlternatingWalk_iff] at hp ⊢; intro i hi; rw [Walk.length_reverse] at hi
  rw [Walk.getVert_reverse, Walk.getVert_reverse, Walk.getVert_reverse]
  let j := p.length - (i + 2)
  have h0 : p.length - i = j + 2 := by omega
  have h1 : p.length - (i + 1) = j + 1 := by omega
  rw [h0, h1, M.adj_comm (p.getVert (j + 2)), M.adj_comm (p.getVert (j + 1))]
  have hj := hp j (by omega); tauto

/-- A walk `p : G.Walk u v` is `M`-**alternating from an unmatched vertex** if `u ∉ M.verts` and
even-indexed edges lie outside `M` while odd-indexed edges lie in `M`. -/
def Subgraph.IsAlternatingFromUnmatched (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  u ∉ M.verts ∧ ∀ i : ℕ, i < p.length → (Even i ↔ ¬ M.Adj (p.getVert i) (p.getVert (i + 1)))

lemma Subgraph.isAlternatingFromUnmatched_def (M : G.Subgraph) {u v : V} (p : G.Walk u v) :
    M.IsAlternatingFromUnmatched p = (u ∉ M.verts ∧
      ∀ i : ℕ, i < p.length → (Even i ↔ ¬ M.Adj (p.getVert i) (p.getVert (i + 1)))) := by rfl

@[grind =]
theorem Subgraph.isAlternatingFromUnmatched_iff {M : G.Subgraph} {u v : V} {p : G.Walk u v} :
    M.IsAlternatingFromUnmatched p ↔ u ∉ M.verts ∧
      ∀ i : ℕ, i < p.length → (Even i ↔ ¬ M.Adj (p.getVert i) (p.getVert (i + 1))) := by
  rw [Subgraph.isAlternatingFromUnmatched_def]

@[simp] theorem Subgraph.isAlternatingFromUnmatched_nil {M : G.Subgraph} {u : V} :
    M.IsAlternatingFromUnmatched (Walk.nil : G.Walk u u) ↔ u ∉ M.verts := by
  simp [Subgraph.isAlternatingFromUnmatched_iff]

/-- Starting at `u ∉ M.verts`, `M.IsAlternatingFromUnmatched p` iff `M.IsAlternatingWalk p`. -/
theorem Subgraph.isAlternatingFromUnmatched_iff_isAlternatingWalk {M : G.Subgraph} {u v : V}
    {p : G.Walk u v} : M.IsAlternatingFromUnmatched p ↔ u ∉ M.verts ∧ M.IsAlternatingWalk p := by
  rw [Subgraph.isAlternatingFromUnmatched_iff, Subgraph.isAlternatingWalk_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun i hi ↦ ?_⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun i hi ↦ ?_⟩⟩
  · have h1 := h i (by omega); have h2 := h (i + 1) hi; rw [Nat.even_add_one] at h2; tauto
  · induction i with
    | zero => simpa using fun hadj ↦ hu (M.edge_vert hadj)
    | succ k ih => have hk := ih (by omega); have hstep := h k hi; rw [Nat.even_add_one]; tauto

/-- Even-indexed steps of an unmatched alternating walk lie outside `M`. -/
theorem Subgraph.IsAlternatingFromUnmatched.not_adj_of_even {M : G.Subgraph} {u v : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) {i : ℕ} (hi : i < p.length)
    (heven : Even i) : ¬ M.Adj (p.getVert i) (p.getVert (i + 1)) :=
  ((Subgraph.isAlternatingFromUnmatched_iff.mp hp).2 i hi).mp heven

/-- Odd-indexed steps of an unmatched alternating walk lie in `M`. -/
theorem Subgraph.IsAlternatingFromUnmatched.adj_of_odd {M : G.Subgraph} {u v : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) {i : ℕ} (hi : i < p.length)
    (hodd : Odd i) : M.Adj (p.getVert i) (p.getVert (i + 1)) := by
  by_contra hnot
  exact (Nat.not_even_iff_odd.mpr hodd)
    (((Subgraph.isAlternatingFromUnmatched_iff.mp hp).2 i hi).mpr hnot)

/-- Rewriting endpoints preserves `M.IsAlternatingFromUnmatched`. -/
theorem Subgraph.IsAlternatingFromUnmatched.copy {M : G.Subgraph} {u v u' v' : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) (hu : u = u') (hv : v = v') :
    M.IsAlternatingFromUnmatched (p.copy hu hv) := by subst hu hv; exact hp

/-- Any prefix `p.take n` of an unmatched alternating walk is unmatched alternating. -/
theorem Subgraph.IsAlternatingFromUnmatched.take {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hp : M.IsAlternatingFromUnmatched p) (n : ℕ) : M.IsAlternatingFromUnmatched (p.take n) := by
  rw [Subgraph.isAlternatingFromUnmatched_iff] at hp ⊢
  refine ⟨hp.1, fun i hi ↦ ?_⟩; rw [Walk.take_length] at hi
  rw [Walk.take_getVert, min_eq_right (by omega), Walk.take_getVert, min_eq_right (by omega)]
  exact hp.2 i (lt_of_lt_of_le hi (min_le_right _ _))

/-- Truncating an unmatched alternating walk at a visited vertex preserves the property. -/
theorem Subgraph.IsAlternatingFromUnmatched.takeUntil [DecidableEq V] {M : G.Subgraph} {u v w : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) (hw : w ∈ p.support) :
    M.IsAlternatingFromUnmatched (p.takeUntil w hw) := by
  rw [Subgraph.isAlternatingFromUnmatched_iff] at hp ⊢
  refine ⟨hp.1, fun i hi ↦ ?_⟩; have hle := Walk.length_takeUntil_le_length p hw
  rw [Walk.getVert_takeUntil hw (by omega), Walk.getVert_takeUntil hw (by omega)]
  exact hp.2 i (by omega)

/-- Dropping the final step of an unmatched alternating walk preserves the property. -/
theorem Subgraph.IsAlternatingFromUnmatched.dropLast {M : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hp : M.IsAlternatingFromUnmatched p) : M.IsAlternatingFromUnmatched p.dropLast :=
  hp.take (p.length - 1)

private lemma isAlternatingFromUnmatched_concat {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {u v w : V} {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) (hvw : G.Adj v w)
    (hstep : Even p.length ↔ ¬ M.Adj v w) : M.IsAlternatingFromUnmatched (p.concat hvw) := by
  rw [Subgraph.isAlternatingFromUnmatched_iff] at hp ⊢
  refine ⟨hp.1, fun i hi ↦ ?_⟩; rw [Walk.length_concat] at hi
  rw [Walk.concat_eq_append, Walk.getVert_append, Walk.getVert_append]
  by_cases hip : i < p.length
  · by_cases hlt : i + 1 < p.length
    · simp only [hip, ↓reduceIte, hlt]; exact hp.2 i hip
    · have heq : i + 1 = p.length := by omega
      simp only [hip, ↓reduceIte, heq, lt_self_iff_false, Nat.sub_self, Walk.getVert_zero]
      simpa [heq] using hp.2 i hip
  · have heq : i = p.length := by omega
    subst heq; simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Walk.getVert_zero,
      show ¬ (p.length + 1 < p.length) by omega, Nat.add_sub_cancel_left]
    simpa [Walk.getVert_cons_succ, Walk.getVert_nil] using hstep

/-- Extending an even-length unmatched alternating walk by a non-`M` edge preserves alternation. -/
theorem Subgraph.IsAlternatingFromUnmatched.concat_of_even {M : G.Subgraph} {u v w : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) (heven : Even p.length)
    (hvw : G.Adj v w) (hnM : ¬ M.Adj v w) : M.IsAlternatingFromUnmatched (p.concat hvw) :=
  isAlternatingFromUnmatched_concat hp hvw ⟨fun _ ↦ hnM, fun _ ↦ heven⟩

/-- Extending an odd-length unmatched alternating walk by an `M`-edge preserves alternation. -/
theorem Subgraph.IsAlternatingFromUnmatched.concat_of_odd {M : G.Subgraph} {u v w : V}
    {p : G.Walk u v} (hp : M.IsAlternatingFromUnmatched p) (hodd : Odd p.length)
    (hvw : M.Adj v w) : M.IsAlternatingFromUnmatched (p.concat (M.adj_sub hvw)) :=
  isAlternatingFromUnmatched_concat hp (M.adj_sub hvw)
    (by have := Nat.not_even_iff_odd.mpr hodd; tauto)

/-- Splicing two unmatched `M`-alternating walks `p₁ : u₁ ↝ w` and `p₂ : u₂ ↝ w` of opposite
parity as `p₁.append p₂.reverse` yields an unmatched `M`-alternating walk from `u₁` to `u₂`. -/
theorem Subgraph.IsAlternatingFromUnmatched.append_reverse_of_odd_add {M : G.Subgraph}
    {u₁ u₂ w : V} {p₁ : G.Walk u₁ w} {p₂ : G.Walk u₂ w}
    (hp₁ : M.IsAlternatingFromUnmatched p₁) (hp₂ : M.IsAlternatingFromUnmatched p₂)
    (hodd : Odd (p₁.length + p₂.length)) :
    M.IsAlternatingFromUnmatched (p₁.append p₂.reverse) := by
  rw [Subgraph.isAlternatingFromUnmatched_iff] at hp₁ hp₂ ⊢
  refine ⟨hp₁.1, fun i hi ↦ ?_⟩; rw [Walk.length_append, Walk.length_reverse] at hi
  by_cases hip₁ : i < p₁.length
  · rw [Walk.getVert_append, Walk.getVert_append']
    simp only [hip₁, ↓reduceIte, show i + 1 ≤ p₁.length by omega]; exact hp₁.2 i hip₁
  · rw [Walk.getVert_append, Walk.getVert_append]
    simp only [show ¬ (i < p₁.length) by omega, ↓reduceIte,
      show ¬ (i + 1 < p₁.length) by omega, Walk.getVert_reverse]
    let j := p₁.length + p₂.length - 1 - i
    have h1 : p₂.length - (i - p₁.length) = j + 1 := by omega
    have h2 : p₂.length - (i + 1 - p₁.length) = j := by omega
    rw [h1, h2, M.adj_comm]; obtain ⟨k, _⟩ := hodd
    rw [Nat.even_add.mp ((by omega : i + j = 2 * k) ▸ even_two_mul k)]; exact hp₂.2 j (by omega)

private lemma isPath_edge_incident_cases {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) (hx : p.getVert i = x)
    (he : s(x, y) ∈ p.edgeSet) :
    (0 < i ∧ y = p.getVert (i - 1)) ∨ (i < p.length ∧ y = p.getVert (i + 1)) := by
  rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists] at he
  obtain ⟨j, hj, heq⟩ := he; rw [← hx, Sym2.eq_iff] at heq
  rcases heq with ⟨hji, hjy⟩ | ⟨hjy, hji⟩
  · have hij : j = i := hp.getVert_injOn (by simp [hj.le]) (by simp [hi]) hji
    subst hij; exact Or.inr ⟨hj, hjy.symm⟩
  · have heqij : j + 1 = i := hp.getVert_injOn (by simp; omega) (by simp [hi]) hji
    subst heqij; exact Or.inl ⟨Nat.succ_pos j, hjy.symm⟩

private lemma isPath_aug_adj_unique {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} (hv : v ∉ M.verts) {p : G.Walk u v} (hp : p.IsPath)
    (halt : M.IsAlternatingFromUnmatched p) (hodd : Odd p.length) {i : ℕ} (hi : i ≤ p.length)
    {y₁ y₂ : V} (hy₁ : (s(p.getVert i, y₁) ∈ M.edgeSet ∧ s(p.getVert i, y₁) ∉ p.edgeSet) ∨
      (s(p.getVert i, y₁) ∈ p.edgeSet ∧ s(p.getVert i, y₁) ∉ M.edgeSet))
    (hy₂ : (s(p.getVert i, y₂) ∈ M.edgeSet ∧ s(p.getVert i, y₂) ∉ p.edgeSet) ∨
      (s(p.getVert i, y₂) ∈ p.edgeSet ∧ s(p.getVert i, y₂) ∉ M.edgeSet)) : y₁ = y₂ := by
  have hstep : ∀ y, ((s(p.getVert i, y) ∈ M.edgeSet ∧ s(p.getVert i, y) ∉ p.edgeSet) ∨
      (s(p.getVert i, y) ∈ p.edgeSet ∧ s(p.getVert i, y) ∉ M.edgeSet)) →
      y = if Even i then p.getVert (i + 1) else p.getVert (i - 1) := fun y hy ↦ by
    split_ifs with hev
    · have hilt : i < p.length := by
        by_contra hge; exact (Nat.not_even_iff_odd.mpr hodd) ((by omega : i = p.length) ▸ hev)
      rcases hy with ⟨hMmem, hnp⟩ | ⟨hpMem, hnM⟩
      · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpos
        · exact absurd (M.edge_vert hMmem)
            (by simpa using (Subgraph.isAlternatingFromUnmatched_iff.mp halt).1)
        · obtain ⟨k, _⟩ := hev
          have hprev := halt.adj_of_odd (i := i - 1) (by omega) ⟨k - 1, by omega⟩
          rw [Nat.sub_add_cancel hpos] at hprev; have hMadj : M.Adj (p.getVert i) y := hMmem
          exfalso; apply hnp; rw [hM.eq_of_adj_left hMadj hprev.symm,
            Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]
          exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hpos, Sym2.eq_swap]⟩
      · rcases isPath_edge_incident_cases hp hi rfl hpMem with ⟨hpos, rfl⟩ | ⟨_, hy_eq⟩
        · obtain ⟨k, _⟩ := hev
          have hprev := halt.adj_of_odd (i := i - 1) (by omega) ⟨k - 1, by omega⟩
          rw [Nat.sub_add_cancel hpos] at hprev; exact absurd hprev.symm hnM
        · exact hy_eq
    · have hod := Nat.not_even_iff_odd.mp hev
      rcases hy with ⟨hMmem, hnp⟩ | ⟨hpMem, hnM⟩
      · rcases lt_or_eq_of_le hi with hilt | rfl
        · have hMadj : M.Adj (p.getVert i) y := hMmem
          exfalso; apply hnp; rw [hM.eq_of_adj_left hMadj (halt.adj_of_odd hilt hod),
            Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]; exact ⟨i, hilt, rfl⟩
        · rw [Walk.getVert_length] at hMmem; exact absurd (M.edge_vert hMmem) hv
      · rcases isPath_edge_incident_cases hp hi rfl hpMem with ⟨_, hy_eq⟩ | ⟨hilt, rfl⟩
        · exact hy_eq
        · exact absurd (halt.adj_of_odd hilt hod) hnM
  rw [hstep y₁ hy₁, hstep y₂ hy₂]

/-- **Berge's augmenting-path construction**: toggling the edges of `M` along an odd-length
unmatched `M`-alternating path to `v ∉ M.verts` yields a matching `M'` with
`M'.edgeSet.ncard = M.edgeSet.ncard + 1`. -/
theorem Subgraph.IsMatching.exists_isMatching_ncard_add_one_of_odd_alt
    {M : G.Subgraph} (hM : M.IsMatching) (hfin : M.edgeSet.Finite) {u v : V} (hv : v ∉ M.verts)
    {p : G.Walk u v} (hp : p.IsPath) (halt : M.IsAlternatingFromUnmatched p)
    (hodd : Odd p.length) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.Finite ∧
      M'.edgeSet.ncard = M.edgeSet.ncard + 1 := by
  let E' : Set (Sym2 V) := (M.edgeSet \ p.edgeSet) ∪ (p.edgeSet \ M.edgeSet)
  let M' : G.Subgraph :=
    { verts := {x : V | ∃ y : V, s(x, y) ∈ E'}, Adj := fun x y ↦ s(x, y) ∈ E'
      adj_sub := fun {x y} h ↦ h.elim (fun h ↦ M.adj_sub h.1) (fun h ↦ p.adj_of_mem_edges h.1)
      edge_vert := fun h ↦ ⟨_, h⟩, symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hp_fin : p.edgeSet.Finite := p.edges.finite_toSet
  have hE'_eq : M'.edgeSet = (M.edgeSet \ p.edgeSet) ∪ (p.edgeSet \ M.edgeSet) := by
    ext e; induction e using Sym2.ind; rfl
  have hM'_fin : M'.edgeSet.Finite := hE'_eq ▸ (hfin.sdiff.union hp_fin.sdiff)
  have hM'_match : M'.IsMatching := fun x ⟨y₀, hy₀⟩ ↦ ⟨y₀, hy₀, fun y hy ↦ by
    by_cases hxp : x ∈ p.support
    · obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
      subst hxi; exact isPath_aug_adj_unique hM hv hp halt hodd hi hy hy₀
    · have hnot : ∀ z : V, s(x, z) ∉ p.edgeSet := fun z hz ↦
        hxp (p.mem_support_of_mem_edges hz (Sym2.mem_mk_left x z))
      exact hM.eq_of_adj_left (hy.elim And.left (fun h ↦ absurd h.1 (hnot y)))
        (hy₀.elim And.left (fun h ↦ absurd h.1 (hnot y₀)))⟩
  obtain ⟨k, hk⟩ := hodd
  let edgeAt : Fin p.length → Sym2 V := fun i ↦ s(p.getVert i.val, p.getVert (i.val + 1))
  have hedge_inj : Function.Injective edgeAt := fun i j hij ↦ by
    have hlen : p.edges.length = p.length := Walk.length_edges p
    have hget : p.edges[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) =
        p.edges[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) := by
      rw [Walk.getElem_edges, Walk.getElem_edges]; exact hij
    exact Fin.ext (by simpa using congrArg Fin.val (List.nodup_iff_injective_getElem.mp
      hp.isTrail.edges_nodup (a₁ := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩)
      (a₂ := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen.symm⟩) hget))
  have hp_img : edgeAt '' Set.univ = p.edgeSet := by
    ext e; refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, -, rfl⟩; rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]; exact ⟨i.val,
        i.isLt, rfl⟩
    · induction e using Sym2.ind with | _ a b =>
      rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists] at h
      obtain ⟨i, hi, heq⟩ := h; exact ⟨⟨i, hi⟩, Set.mem_univ _, heq⟩
  have hp_card : p.edgeSet.ncard = 2 * k + 1 := by
    rw [← hp_img, Set.ncard_image_of_injective _ hedge_inj, Set.ncard_univ, Nat.card_fin, hk]
  let f : Fin k → Sym2 V := fun j ↦ edgeAt ⟨2 * j.val + 1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val (hedge_inj h); dsimp only at this; omega)
  have hf_img : f '' Set.univ = M.edgeSet ∩ p.edgeSet := by
    ext e; refine ⟨?_, fun ⟨hMe, hpe⟩ ↦ ?_⟩
    · rintro ⟨j, -, rfl⟩
      refine ⟨halt.adj_of_odd (i := 2 * j.val + 1) (by omega) ⟨j.val, rfl⟩, ?_⟩
      rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists]; exact ⟨2 * j.val + 1, by omega, rfl⟩
    · induction e using Sym2.ind with | _ a b =>
      rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists] at hpe; obtain ⟨i, hi, heq⟩ := hpe
      have hMadj : M.Adj (p.getVert i) (p.getVert (i + 1)) := by
        change s(p.getVert i, p.getVert (i + 1)) ∈ M.edgeSet; rw [heq]; exact hMe
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp fun hev ↦ halt.not_adj_of_even hi hev hMadj
      exact ⟨⟨j, by omega⟩, Set.mem_univ _, by simp only [f, edgeAt, ← hj]; exact heq⟩
  have hodd_card : (M.edgeSet ∩ p.edgeSet).ncard = k := by
    rw [← hf_img, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]
  have hsplit : ∀ {A B : Set (Sym2 V)}, A.Finite → A.ncard = (A \ B).ncard + (A ∩ B).ncard :=
    fun {A B} hA ↦ by
      conv_lhs => rw [(Set.sdiff_union_inter A B).symm]
      exact Set.ncard_union_eq (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
        hA.sdiff (hA.inter_of_left _)
  have hc1 : M'.edgeSet.ncard = (M.edgeSet \ p.edgeSet).ncard + (p.edgeSet \ M.edgeSet).ncard := by
    rw [hE'_eq]; exact Set.ncard_union_eq
      (disjoint_sdiff_self_right.mono_left Set.sdiff_subset) hfin.sdiff hp_fin.sdiff
  have hc2 := hsplit (B := p.edgeSet) hfin
  have hc3 := hsplit (B := M.edgeSet) hp_fin
  rw [Set.inter_comm] at hc3; exact ⟨M', hM'_match, hM'_fin, by omega⟩

/-- **Augmenting-path obstruction for maximum matchings**: if `M` is a maximum matching of `G`,
no odd-length `M`-alternating path starting at an unmatched vertex can end at `v ∉ M.verts`. -/
theorem Subgraph.IsMaxMatching.not_isAlternatingFromUnmatched_odd {M : G.Subgraph}
    (hM : M.IsMaxMatching) {u v : V} (hv : v ∉ M.verts) {p : G.Walk u v} (hp : p.IsPath)
    (halt : M.IsAlternatingFromUnmatched p) : ¬ Odd p.length := fun hodd ↦ by
  obtain ⟨M', hM'_match, hM'_fin, hcard⟩ :=
    hM.isMatching.exists_isMatching_ncard_add_one_of_odd_alt hM.edgeSet_finite hv hp halt hodd
  have hle := hM.ncard_edgeSet_le hM'_match hM'_fin; omega

/-- If `M` is a maximum matching and `p : G.Walk u v` is an odd-length unmatched `M`-alternating
path, then `v` is matched by `M`. -/
theorem Subgraph.IsMaxMatching.mem_verts_of_isAlternatingFromUnmatched_odd {M : G.Subgraph}
    (hM : M.IsMaxMatching) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (halt : M.IsAlternatingFromUnmatched p) (hodd : Odd p.length) : v ∈ M.verts := by
  by_contra hv; exact hM.not_isAlternatingFromUnmatched_odd hv hp halt hodd

end AlternatingWalks

/-! ### 3. Dulmage–Mendelsohn Classification and Bipartite Structure -/

section DulmageMendelsohn

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex `v` is **even** relative to `M` if reached by an even-length `M`-alternating path
starting at an `M`-unmatched vertex. -/
def Subgraph.IsEvenVertex (M : G.Subgraph) (v : V) : Prop :=
  ∃ u ∉ M.verts, ∃ p : G.Walk u v, p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Even p.length

/-- A vertex `v` is **odd** relative to `M` if reached by an odd-length `M`-alternating path
starting at an `M`-unmatched vertex. -/
def Subgraph.IsOddVertex (M : G.Subgraph) (v : V) : Prop :=
  ∃ u ∉ M.verts, ∃ p : G.Walk u v, p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Odd p.length

/-- A vertex `v` is **unreachable** relative to `M` if neither even nor odd relative to `M`. -/
def Subgraph.IsUnreachableVertex (M : G.Subgraph) (v : V) : Prop :=
  ¬ M.IsEvenVertex v ∧ ¬ M.IsOddVertex v

lemma Subgraph.isEvenVertex_def (M : G.Subgraph) (v : V) :
    M.IsEvenVertex v = (∃ u ∉ M.verts, ∃ p : G.Walk u v,
      p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Even p.length) := by rfl

@[grind =] theorem Subgraph.isEvenVertex_iff {M : G.Subgraph} {v : V} :
    M.IsEvenVertex v ↔ ∃ u ∉ M.verts, ∃ p : G.Walk u v,
      p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Even p.length := by rw [Subgraph.isEvenVertex_def]

lemma Subgraph.isOddVertex_def (M : G.Subgraph) (v : V) :
    M.IsOddVertex v = (∃ u ∉ M.verts, ∃ p : G.Walk u v,
      p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Odd p.length) := by rfl

@[grind =] theorem Subgraph.isOddVertex_iff {M : G.Subgraph} {v : V} :
    M.IsOddVertex v ↔ ∃ u ∉ M.verts, ∃ p : G.Walk u v,
      p.IsPath ∧ M.IsAlternatingFromUnmatched p ∧ Odd p.length := by rw [Subgraph.isOddVertex_def]

lemma Subgraph.isUnreachableVertex_def (M : G.Subgraph) (v : V) :
    M.IsUnreachableVertex v = (¬ M.IsEvenVertex v ∧ ¬ M.IsOddVertex v) := by rfl

@[simp, grind =] theorem Subgraph.isUnreachableVertex_iff {M : G.Subgraph} {v : V} :
    M.IsUnreachableVertex v ↔ ¬ M.IsEvenVertex v ∧ ¬ M.IsOddVertex v := by
  rw [Subgraph.isUnreachableVertex_def]

/-- Every `M`-unmatched vertex is even relative to `M`. -/
theorem Subgraph.IsEvenVertex.of_notMem_verts {M : G.Subgraph} {v : V} (hv : v ∉ M.verts) :
    M.IsEvenVertex v :=
  Subgraph.isEvenVertex_iff.mpr
    ⟨v, hv, Walk.nil, Walk.IsPath.nil, Subgraph.isAlternatingFromUnmatched_nil.mpr hv, Even.zero⟩

/-- Every `M`-unreachable vertex is matched by `M`. -/
theorem Subgraph.IsUnreachableVertex.mem_verts {M : G.Subgraph} {v : V}
    (hv : M.IsUnreachableVertex v) : v ∈ M.verts := by
  by_contra hnot
  exact (Subgraph.isUnreachableVertex_iff.mp hv).1 (Subgraph.IsEvenVertex.of_notMem_verts hnot)

/-- For a maximum matching `M`, every `M`-odd vertex is matched by `M`. -/
theorem Subgraph.IsMaxMatching.mem_verts_of_isOddVertex {M : G.Subgraph} (hM : M.IsMaxMatching)
    {v : V} (hv : M.IsOddVertex v) : v ∈ M.verts := by
  obtain ⟨_, _, p, hp, halt, hodd⟩ := Subgraph.isOddVertex_iff.mp hv
  exact hM.mem_verts_of_isAlternatingFromUnmatched_odd hp halt hodd

/-- For a maximum matching `M`, both odd and unreachable vertices are matched by `M`. -/
theorem Subgraph.IsMaxMatching.mem_verts_of_isOdd_or_isUnreachable {M : G.Subgraph}
    (hM : M.IsMaxMatching) {v : V} (hv : M.IsOddVertex v ∨ M.IsUnreachableVertex v) :
    v ∈ M.verts :=
  hv.elim hM.mem_verts_of_isOddVertex Subgraph.IsUnreachableVertex.mem_verts

/-- Every vertex is even, odd, or unreachable relative to `M`. -/
theorem Subgraph.isEven_or_isOdd_or_isUnreachable (M : G.Subgraph) (v : V) :
    M.IsEvenVertex v ∨ M.IsOddVertex v ∨ M.IsUnreachableVertex v := by
  rw [Subgraph.isUnreachableVertex_iff]; tauto

private lemma IsBipartiteWith.walk_parity {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {u v : V} (p : G.Walk u v) :
    (Even p.length → (u ∈ A ↔ v ∈ A) ∧ (u ∈ B ↔ v ∈ B)) ∧
      (Odd p.length → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  induction p with
  | nil => exact ⟨fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩, fun h ↦ absurd h (by simp)⟩
  | @cons x y z hxy q ih =>
    have hxy_part := hAB.mem_of_adj hxy; have hdisj := hAB.disjoint
    refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
    · have hq_odd : Odd q.length := Nat.not_even_iff_odd.mp fun h ↦ by
        rw [Walk.length_cons, Nat.even_add_one] at hev; exact hev h
      rcases ih.2 hq_odd with ⟨hyA, hzB⟩ | ⟨hyB, hzA⟩ <;>
        rcases hxy_part with ⟨hxA, hyB'⟩ | ⟨hxB, hyA'⟩
      · exact absurd hyA (Set.disjoint_right.mp hdisj hyB')
      · exact ⟨⟨fun h ↦ absurd h (Set.disjoint_right.mp hdisj hxB),
          fun h ↦ absurd h (Set.disjoint_right.mp hdisj hzB)⟩, ⟨fun _ ↦ hzB, fun _ ↦ hxB⟩⟩
      · exact ⟨⟨fun _ ↦ hzA, fun _ ↦ hxA⟩,
          ⟨fun h ↦ absurd h (Set.disjoint_left.mp hdisj hxA),
          fun h ↦ absurd h (Set.disjoint_left.mp hdisj hzA)⟩⟩
      · exact absurd hyA' (Set.disjoint_right.mp hdisj hyB)
    · rw [Walk.length_cons, Nat.odd_add_one] at hod
      rcases ih.1 (Nat.not_odd_iff_even.mp hod) with ⟨hyzA, hyzB⟩
      rcases hxy_part with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · exact Or.inl ⟨hxA, hyzB.mp hyB⟩
      · exact Or.inr ⟨hxB, hyzA.mp hyA⟩

private lemma IsBipartiteWith.opposite_parts_of_even_and_odd {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u₁ u₂ v : V}
    {p₁ : G.Walk u₁ v} (hp₁ : Even p₁.length) {p₂ : G.Walk u₂ v} (hp₂ : Odd p₂.length) :
    (u₁ ∈ A ∧ u₂ ∈ B) ∨ (u₁ ∈ B ∧ u₂ ∈ A) := by
  have h1 := (hAB.walk_parity p₁).1 hp₁
  rcases (hAB.walk_parity p₂).2 hp₂ with ⟨hu₂A, hvB⟩ | ⟨hu₂B, hvA⟩
  · exact Or.inr ⟨h1.2.mpr hvB, hu₂A⟩
  · exact Or.inl ⟨h1.1.mpr hvA, hu₂B⟩

private lemma IsBipartiteWith.odd_add_of_opposite_parts {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u₁ u₂ w : V}
    (hsep : (u₁ ∈ A ∧ u₂ ∈ B) ∨ (u₁ ∈ B ∧ u₂ ∈ A))
    (q₁ : G.Walk u₁ w) (q₂ : G.Walk u₂ w) : Odd (q₁.length + q₂.length) := by
  by_contra hnot
  have hev_sum := Nat.not_odd_iff_even.mp hnot; have hdisj := hAB.disjoint
  rcases Nat.even_or_odd q₁.length with hq₁ | hq₁ <;>
    rcases Nat.even_or_odd q₂.length with hq₂ | hq₂
  · have h1 := (hAB.walk_parity q₁).1 hq₁; have h2 := (hAB.walk_parity q₂).1 hq₂
    rcases hsep with ⟨hu₁A, hu₂B⟩ | ⟨hu₁B, hu₂A⟩
    · exact Set.disjoint_left.mp hdisj (h1.1.mp hu₁A) (h2.2.mp hu₂B)
    · exact Set.disjoint_left.mp hdisj (h2.1.mp hu₂A) (h1.2.mp hu₁B)
  · rw [Nat.even_add] at hev_sum; exact (Nat.not_even_iff_odd.mpr hq₂) (hev_sum.mp hq₁)
  · rw [Nat.even_add] at hev_sum; exact (Nat.not_even_iff_odd.mpr hq₁) (hev_sum.mpr hq₂)
  · have h1 := (hAB.walk_parity q₁).2 hq₁; have h2 := (hAB.walk_parity q₂).2 hq₂
    rcases hsep with ⟨hu₁A, hu₂B⟩ | ⟨hu₁B, hu₂A⟩
    · exact Set.disjoint_left.mp hdisj
        (h2.elim (fun h ↦ absurd hu₂B (Set.disjoint_left.mp hdisj h.1)) And.right)
        (h1.elim And.right fun h ↦ absurd hu₁A (Set.disjoint_right.mp hdisj h.1))
    · exact Set.disjoint_left.mp hdisj
        (h1.elim (fun h ↦ absurd hu₁B (Set.disjoint_left.mp hdisj h.1)) And.right)
        (h2.elim And.right fun h ↦ absurd hu₂A (Set.disjoint_right.mp hdisj h.1))

/-- **Bipartite parity disjointness**: in a bipartite graph with a maximum matching `M`, no
vertex is both `M`-even and `M`-odd. -/
theorem IsBipartiteWith.not_isEvenVertex_and_isOddVertex {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) (v : V) :
    ¬ (M.IsEvenVertex v ∧ M.IsOddVertex v) := by
  classical
  rintro ⟨hv_ev, hv_od⟩
  obtain ⟨u₁, _, p₁, hp₁, halt₁, heven₁⟩ := Subgraph.isEvenVertex_iff.mp hv_ev
  obtain ⟨u₂, hu₂, p₂, hp₂, halt₂, hodd₂⟩ := Subgraph.isOddVertex_iff.mp hv_od
  have hsep := hAB.opposite_parts_of_even_and_odd heven₁ hodd₂
  let P : ℕ → Prop := fun k ↦ k ≤ p₁.length ∧ p₁.getVert k ∈ p₂.support
  have hex : ∃ k, P k := ⟨p₁.length, le_rfl, by simp⟩
  let k := Nat.find hex; have hk_spec := Nat.find_spec hex
  let q₁ := p₁.take k; let q₂ := p₂.takeUntil (p₁.getVert k) hk_spec.2
  have hodd_sum := hAB.odd_add_of_opposite_parts hsep q₁ q₂
  have hdisj : q₁.support.dropLast.Disjoint q₂.reverse.support := by
    intro x hx₁ hx₂; rw [Walk.support_reverse, List.mem_reverse] at hx₂
    have hx₂' := Walk.support_takeUntil_subset_support p₂ hk_spec.2 hx₂
    have hq₁_len : q₁.length = k := by rw [Walk.take_length, min_eq_left hk_spec.1]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx₁
    have hj_lt : j < k := by rw [List.length_dropLast, Walk.length_support, hq₁_len] at hj; omega
    have hget_j : q₁.support.dropLast[j]'hj = p₁.getVert j := by
      rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert, Walk.take_getVert,
        min_eq_right (by omega)]
    exact Nat.find_min hex hj_lt ⟨hj_lt.le.trans hk_spec.1, hget_j ▸ hx₂'⟩
  have hsplice_path : (q₁.append q₂.reverse).IsPath :=
    (Walk.isPath_append' q₁ q₂.reverse).mpr ⟨(hp₁.take k).dropLast,
      (Walk.isPath_of_isSubwalk (p₂.isSubwalk_takeUntil hk_spec.2) hp₂).reverse, hdisj⟩
  exact hM.not_isAlternatingFromUnmatched_odd hu₂ hsplice_path
    ((halt₁.take k).append_reverse_of_odd_add (halt₂.takeUntil hk_spec.2) hodd_sum)
    (by simpa [Walk.length_append, Walk.length_reverse] using hodd_sum)

/-- **Bipartite parity disjointness**: in a bipartite graph with a maximum matching `M`, no
vertex is both `M`-even and `M`-odd. -/
theorem IsBipartite.not_isEvenVertex_and_isOddVertex (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMaxMatching) (v : V) : ¬ (M.IsEvenVertex v ∧ M.IsOddVertex v) :=
  let ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith; hAB.not_isEvenVertex_and_isOddVertex hM v

/-- In a bipartite graph with a matching `M`, every `G`-neighbor of an `M`-even vertex is `M`-odd.
-/
theorem IsBipartiteWith.isOddVertex_of_isEvenVertex_adj {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMatching) {v w : V}
    (hv : M.IsEvenVertex v) (hvw : G.Adj v w) : M.IsOddVertex w := by
  classical
  obtain ⟨u, hu, p, hp, halt, heven⟩ := Subgraph.isEvenVertex_iff.mp hv
  rw [Subgraph.isOddVertex_iff]
  by_cases hMadj : M.Adj v w
  · have hp_pos : 0 < p.length := by
      by_contra h0
      exact hu (Walk.eq_of_length_eq_zero (by omega : p.length = 0) ▸ M.edge_vert hMadj)
    obtain ⟨k, _⟩ := heven; have hpen_odd : Odd (p.length - 1) := ⟨k - 1, by omega⟩
    have hMadj_pen : M.Adj p.penultimate v := by
      have h := halt.adj_of_odd (i := p.length - 1) (by omega) hpen_odd
      rwa [Nat.sub_add_cancel hp_pos, Walk.getVert_length] at h
    have hw_eq : w = p.penultimate := hM.eq_of_adj_left hMadj hMadj_pen.symm
    refine ⟨u, hu, p.dropLast.copy rfl hw_eq.symm, by simpa using hp.dropLast,
      halt.dropLast.copy rfl hw_eq.symm, by simpa [Walk.length_dropLast] using hpen_odd⟩
  · by_cases hwp : w ∈ p.support
    · let q : G.Walk u w := p.takeUntil w hwp
      refine ⟨u, hu, q, Walk.isPath_of_isSubwalk (p.isSubwalk_takeUntil hwp) hp,
        halt.takeUntil hwp, ?_⟩
      have h1 := (hAB.walk_parity p).1 heven; by_contra hnot
      have hq_par := (hAB.walk_parity q).1 (Nat.not_odd_iff_even.mp hnot)
      rcases hAB.mem_of_adj hvw with ⟨hvA, hwB⟩ | ⟨hvB, hwA⟩
      · exact Set.disjoint_left.mp hAB.disjoint (hq_par.1.mp (h1.1.mpr hvA)) hwB
      · exact Set.disjoint_left.mp hAB.disjoint hwA (hq_par.2.mp (h1.2.mpr hvB))
    · refine ⟨u, hu, p.concat hvw, hp.concat hwp hvw, halt.concat_of_even heven hvw hMadj, ?_⟩
      obtain ⟨k, _⟩ := heven; rw [Walk.length_concat]; exact ⟨k, by omega⟩

/-- In a bipartite graph with a matching `M`, every `G`-neighbor of an `M`-even vertex is `M`-odd.
-/
theorem IsBipartite.isOddVertex_of_isEvenVertex_adj (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMatching) {v w : V} (hv : M.IsEvenVertex v) (hvw : G.Adj v w) :
    M.IsOddVertex w :=
  let ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith; hAB.isOddVertex_of_isEvenVertex_adj hM hv hvw

/-- In a bipartite graph, any `M`-neighbor of an `M`-odd vertex is `M`-even. -/
theorem IsBipartiteWith.isEvenVertex_of_isOddVertex_adj {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} {v w : V}
    (hv : M.IsOddVertex v) (hvw : M.Adj v w) : M.IsEvenVertex w := by
  classical
  obtain ⟨u, hu, p, hp, halt, hodd⟩ := Subgraph.isOddVertex_iff.mp hv
  rw [Subgraph.isEvenVertex_iff]
  by_cases hwp : w ∈ p.support
  · let q : G.Walk u w := p.takeUntil w hwp
    refine ⟨u, hu, q, Walk.isPath_of_isSubwalk (p.isSubwalk_takeUntil hwp) hp,
      halt.takeUntil hwp, ?_⟩
    have h1 := (hAB.walk_parity p).2 hodd; have hvw_part := hAB.mem_of_adj (M.adj_sub hvw)
    have hsame : (u ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ w ∈ B) := by
      rcases h1 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩ <;> rcases hvw_part with ⟨hvA', hwB⟩ | ⟨hvB', hwA⟩
      · exact absurd hvA' (Set.disjoint_right.mp hAB.disjoint hvB)
      · exact Or.inl ⟨huA, hwA⟩
      · exact Or.inr ⟨huB, hwB⟩
      · exact absurd hvA (Set.disjoint_right.mp hAB.disjoint hvB')
    by_contra hnot
    have hq_par := (hAB.walk_parity q).2 (Nat.not_even_iff_odd.mp hnot)
    rcases hsame with ⟨huA, hwA⟩ | ⟨huB, hwB⟩ <;> rcases hq_par with ⟨huA', hwB'⟩ | ⟨huB', hwA'⟩
    · exact Set.disjoint_left.mp hAB.disjoint hwA hwB'
    · exact Set.disjoint_left.mp hAB.disjoint huA huB'
    · exact Set.disjoint_left.mp hAB.disjoint huA' huB
    · exact Set.disjoint_left.mp hAB.disjoint hwA' hwB
  · refine ⟨u, hu, p.concat (M.adj_sub hvw), hp.concat hwp (M.adj_sub hvw),
      halt.concat_of_odd hodd hvw, ?_⟩
    obtain ⟨k, _⟩ := hodd; rw [Walk.length_concat]; exact ⟨k + 1, by omega⟩

/-- In a bipartite graph, any `M`-neighbor of an `M`-odd vertex is `M`-even. -/
theorem IsBipartite.isEvenVertex_of_isOddVertex_adj (hG : G.IsBipartite) {M : G.Subgraph}
    {v w : V} (hv : M.IsOddVertex v) (hvw : M.Adj v w) : M.IsEvenVertex w :=
  let ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith; hAB.isEvenVertex_of_isOddVertex_adj hv hvw

/-- In a bipartite graph with a matching `M`, the `M`-partner of an `M`-unreachable vertex is
`M`-unreachable. -/
theorem IsBipartite.isUnreachableVertex_of_adj (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMatching) {v w : V} (hv : M.IsUnreachableVertex v) (hvw : M.Adj v w) :
    M.IsUnreachableVertex w :=
  Subgraph.isUnreachableVertex_iff.mpr
    ⟨fun hw_ev ↦ (Subgraph.isUnreachableVertex_iff.mp hv).2
      (hG.isOddVertex_of_isEvenVertex_adj hM hw_ev (M.adj_sub hvw.symm)),
    fun hw_od ↦ (Subgraph.isUnreachableVertex_iff.mp hv).1
      (hG.isEvenVertex_of_isOddVertex_adj hw_od hvw.symm)⟩

/-- In a bipartite graph with a matching `M`, no `G`-neighbor of an `M`-unreachable vertex is
`M`-even. -/
theorem IsBipartite.not_isEvenVertex_of_isUnreachableVertex_adj (hG : G.IsBipartite)
    {M : G.Subgraph} (hM : M.IsMatching) {v w : V} (hv : M.IsUnreachableVertex v)
    (hvw : G.Adj v w) : ¬ M.IsEvenVertex w := fun hw_ev ↦
  (Subgraph.isUnreachableVertex_iff.mp hv).2
    (hG.isOddVertex_of_isEvenVertex_adj hM hw_ev hvw.symm)

/-- For a bipartition `(A, B)` and maximum matching `M`, `O(M) ∪ (R(M) ∩ A)` is a vertex cover of
`G`. -/
theorem IsBipartiteWith.isVertexCover_isOdd_or_isUnreachable_inter_left {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    G.IsVertexCover {v : V | M.IsOddVertex v ∨ (M.IsUnreachableVertex v ∧ v ∈ A)} := by
  intro x y hxy
  by_cases hx_ev : M.IsEvenVertex x
  · exact Or.inr (Or.inl (hAB.isOddVertex_of_isEvenVertex_adj hM.isMatching hx_ev hxy))
  · by_cases hy_ev : M.IsEvenVertex y
    · exact Or.inl (Or.inl (hAB.isOddVertex_of_isEvenVertex_adj hM.isMatching hy_ev hxy.symm))
    · by_cases hx_od : M.IsOddVertex x
      · exact Or.inl (Or.inl hx_od)
      · by_cases hy_od : M.IsOddVertex y
        · exact Or.inr (Or.inl hy_od)
        · rcases hAB.mem_of_adj hxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
          · exact Or.inl (Or.inr ⟨Subgraph.isUnreachableVertex_iff.mpr ⟨hx_ev, hx_od⟩, hxA⟩)
          · exact Or.inr (Or.inr ⟨Subgraph.isUnreachableVertex_iff.mpr ⟨hy_ev, hy_od⟩, hyA⟩)

private lemma isBipartiteWith_tight_cover_props {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {M : G.Subgraph} (hM : M.IsMaxMatching) :
    let C : Set V := {v : V | M.IsOddVertex v ∨ (M.IsUnreachableVertex v ∧ v ∈ A)}
    C.Finite ∧ C.ncard = M.edgeSet.ncard := by
  intro C
  have hCsub : C ⊆ M.verts := fun _ hv ↦ hv.elim hM.mem_verts_of_isOddVertex (·.1.mem_verts)
  have hdisj_end : ∀ ⦃v w : V⦄, M.Adj v w → (v ∈ C ∧ w ∉ C) ∨ (w ∈ C ∧ v ∉ C) := fun v w hvw ↦ by
    have hcov := hAB.isVertexCover_isOdd_or_isUnreachable_inter_left hM (M.adj_sub hvw)
    have hnot_both : ¬ (v ∈ C ∧ w ∈ C) := by
      rintro ⟨hvC, hwC⟩; rcases hvC with hv_od | ⟨hv_un, hvA⟩
      · have hw_ev := hAB.isEvenVertex_of_isOddVertex_adj hv_od hvw
        rcases hwC with hw_od | ⟨hw_un, _⟩
        · exact hAB.not_isEvenVertex_and_isOddVertex hM w ⟨hw_ev, hw_od⟩
        · exact (Subgraph.isUnreachableVertex_iff.mp hw_un).1 hw_ev
      · have hw_un := hAB.isBipartite.isUnreachableVertex_of_adj hM.isMatching hv_un hvw
        rcases hwC with hw_od | ⟨_, hwA⟩
        · exact (Subgraph.isUnreachableVertex_iff.mp hw_un).2 hw_od
        · exact Set.disjoint_left.mp hAB.disjoint hwA (hAB.mem_of_mem_adj hvA (M.adj_sub hvw))
    tauto
  classical
  let f : C → M.edgeSet := fun ⟨v, hv⟩ ↦
    ⟨(hM.isMatching.toEdge ⟨v, hCsub hv⟩ : Sym2 V), (hM.isMatching.toEdge ⟨v, hCsub hv⟩).property⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hfeq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have heq : (hM.isMatching.toEdge ⟨v₁, hCsub hv₁⟩ : Sym2 V) =
          (hM.isMatching.toEdge ⟨v₂, hCsub hv₂⟩ : Sym2 V) := congrArg Subtype.val hfeq
      have hv₁_mem := heq ▸ hM.isMatching.mem_coe_toEdge (hCsub hv₁)
      obtain ⟨w₂, hw₂, _⟩ := hM.isMatching (hCsub hv₂)
      rw [hM.isMatching.toEdge_eq_of_adj hw₂, Sym2.mem_iff] at hv₁_mem
      rcases hv₁_mem with rfl | rfl
      · rfl
      · exfalso; rcases hdisj_end hw₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by assumption)
    · induction e using Sym2.ind with | _ x y =>
      rcases hdisj_end (he : M.Adj x y) with ⟨hxC, _⟩ | ⟨hyC, _⟩
      · exact ⟨⟨x, hxC⟩, Subtype.ext (congrArg Subtype.val (hM.isMatching.toEdge_eq_of_adj he))⟩
      · exact ⟨⟨y, hyC⟩, Subtype.ext (by
          simpa [Sym2.eq_swap] using congrArg Subtype.val (hM.isMatching.toEdge_eq_of_adj he.symm))⟩
  refine ⟨hM.verts_finite.subset hCsub, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private lemma isMatching_edge_eq_of_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M.edgeSet) (he₂ : e₂ ∈ M.edgeSet)
    {z : V} (hz₁ : z ∈ e₁) (hz₂ : z ∈ e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have ha₁ : M.Adj a₁ b₁ := he₁; have ha₂ : M.Adj a₂ b₂ := he₂
  simp only [Sym2.mem_iff] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
  · rw [hM.eq_of_adj_left ha₁ ha₂]
  · rw [hM.eq_of_adj_left ha₁ ha₂.symm, Sym2.eq_swap]
  · rw [hM.eq_of_adj_left ha₁.symm ha₂, Sym2.eq_swap]
  · rw [hM.eq_of_adj_left ha₁.symm ha₂.symm]

private lemma matching_bijective_on_tight_cover {C : Set V} {M : G.Subgraph}
    (hM : M.IsMatching) (hfin : M.edgeSet.Finite) (hCfin : C.Finite)
    (hcov : G.IsVertexCover C) (hcard : C.ncard = M.edgeSet.ncard) :
    C ⊆ M.verts ∧ ∀ ⦃v w : V⦄, v ∈ C → M.Adj v w → w ∉ C := by
  classical
  have _ : Fintype C := hCfin.fintype; have _ : Fintype M.edgeSet := hfin.fintype
  let f : M.edgeSet → C := fun ⟨e, he⟩ ↦
    if h1 : e.out.1 ∈ C then ⟨e.out.1, h1⟩
    else
      have heG : G.Adj e.out.1 e.out.2 := by
        rw [← G.mem_edgeSet, Sym2.mk_fst_out_snd_out e]; exact M.edgeSet_subset he
      ⟨e.out.2, (hcov heG).resolve_left h1⟩
  have hf_mem : ∀ e : M.edgeSet, (f e : V) ∈ (e.val : Sym2 V) := fun ⟨e, _⟩ ↦ by
    dsimp only [f]; split_ifs; exacts [Sym2.out_fst_mem e, Sym2.out_snd_mem e]
  have hf_inj : Function.Injective f := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq ↦
    Subtype.ext (isMatching_edge_eq_of_mem hM he₁ he₂ (hf_mem ⟨e₁, he₁⟩)
      ((congrArg Subtype.val heq) ▸ hf_mem ⟨e₂, he₂⟩))
  have hcard_fin : Fintype.card M.edgeSet = Fintype.card C := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard]
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_fin⟩).2
  refine ⟨fun v hv ↦ ?_, fun v w hv hvw hw ↦ ?_⟩
  · obtain ⟨⟨e, he⟩, hfe⟩ := hf_surj ⟨v, hv⟩
    have hval : (f ⟨e, he⟩ : V) = v := congrArg Subtype.val hfe
    exact M.mem_verts_of_mem_edge he (hval ▸ hf_mem ⟨e, he⟩)
  · let e₀ : M.edgeSet := ⟨s(v, w), hvw⟩
    have edge_uniq : ∀ {z : V}, z ∈ C → z ∈ (s(v, w) : Sym2 V) → (f e₀ : V) ≠ z → False := by
      intro z hz hz_vw hne; obtain ⟨⟨e₁, he₁⟩, hfe₁⟩ := hf_surj ⟨z, hz⟩
      have hval₁ : (f ⟨e₁, he₁⟩ : V) = z := congrArg Subtype.val hfe₁
      have heq : (⟨e₁, he₁⟩ : M.edgeSet) = e₀ :=
        Subtype.ext (isMatching_edge_eq_of_mem hM he₁ hvw (hval₁ ▸ hf_mem ⟨e₁, he₁⟩) hz_vw)
      exact hne (by rw [← heq]; exact hval₁)
    rcases Sym2.mem_iff.mp (hf_mem e₀) with hfv | hfw
    · exact edge_uniq hw (by simp) (hfv ▸ (M.adj_sub hvw).ne)
    · exact edge_uniq hv (by simp) (hfw ▸ (M.adj_sub hvw).ne.symm)

private lemma isEven_and_isOdd_subset_of_isMaxMatching {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMaxMatching) (h₂ : M₂.IsMaxMatching) :
    (∀ v, M₂.IsEvenVertex v → M₁.IsEvenVertex v) ∧
      (∀ v, M₂.IsOddVertex v → M₁.IsOddVertex v) := by
  let C₁ : Set V := {v : V | M₁.IsOddVertex v ∨ (M₁.IsUnreachableVertex v ∧ v ∈ A)}
  let C₂ : Set V := {v : V | M₁.IsOddVertex v ∨ (M₁.IsUnreachableVertex v ∧ v ∈ B)}
  obtain ⟨hC₁fin, hC₁card⟩ := isBipartiteWith_tight_cover_props hAB h₁
  obtain ⟨hC₂fin, hC₂card⟩ := isBipartiteWith_tight_cover_props hAB.symm h₁
  obtain ⟨hC₁sub, hC₁step⟩ := matching_bijective_on_tight_cover h₂.isMatching h₂.edgeSet_finite
    hC₁fin (hAB.isVertexCover_isOdd_or_isUnreachable_inter_left h₁)
    (hC₁card.trans (h₁.ncard_edgeSet_eq h₂))
  obtain ⟨hC₂sub, hC₂step⟩ := matching_bijective_on_tight_cover h₂.isMatching h₂.edgeSet_finite
    hC₂fin (hAB.symm.isVertexCover_isOdd_or_isUnreachable_inter_left h₁)
    (hC₂card.trans (h₁.ncard_edgeSet_eq h₂))
  have hM₂_unmatched : ∀ u ∉ M₂.verts, M₁.IsEvenVertex u := fun u hu ↦ by
    by_contra hu_not
    rcases M₁.isEven_or_isOdd_or_isUnreachable u with hu_ev | hu_od | hu_un
    · exact hu_not hu_ev
    · exact hu (hC₁sub (Or.inl hu_od))
    · obtain ⟨w, hw⟩ := h₁.isMatching hu_un.mem_verts
      rcases hAB.mem_of_adj (M₁.adj_sub hw.1) with ⟨huA, _⟩ | ⟨huB, _⟩
      · exact hu (hC₁sub (Or.inr ⟨hu_un, huA⟩))
      · exact hu (hC₂sub (Or.inr ⟨hu_un, huB⟩))
  have hM₂_odd_step : ∀ ⦃v w : V⦄, M₁.IsOddVertex v → M₂.Adj v w → M₁.IsEvenVertex w := by
    intro v w hv hvw; by_contra hw_not_ev
    rcases M₁.isEven_or_isOdd_or_isUnreachable w with hw_ev | hw_od | hw_un
    · exact hw_not_ev hw_ev
    · exact hC₁step (Or.inl hv) hvw (Or.inl hw_od)
    · obtain ⟨z, hz⟩ := h₁.isMatching hw_un.mem_verts
      rcases hAB.mem_of_adj (M₁.adj_sub hz.1) with ⟨hwA, _⟩ | ⟨hwB, _⟩
      · exact hC₁step (Or.inl hv) hvw (Or.inr ⟨hw_un, hwA⟩)
      · exact hC₂step (Or.inl hv) hvw (Or.inr ⟨hw_un, hwB⟩)
  have hwalk : ∀ {u v : V} (p : G.Walk u v), M₂.IsAlternatingFromUnmatched p →
      ∀ i ≤ p.length,
        (Even i → M₁.IsEvenVertex (p.getVert i)) ∧ (Odd i → M₁.IsOddVertex (p.getVert i)) := by
    intro u v p hp i hi; induction i with
    | zero => exact ⟨fun _ ↦ by
        rw [Walk.getVert_zero]
        exact hM₂_unmatched u (Subgraph.isAlternatingFromUnmatched_iff.mp hp).1,
        fun h ↦ absurd h (by simp)⟩
    | succ k ih =>
      have hk := ih (by omega); refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · obtain ⟨m, _⟩ := hev; have hk_odd : Odd k := ⟨m - 1, by omega⟩
        exact hM₂_odd_step (hk.2 hk_odd) (hp.adj_of_odd (by omega) hk_odd)
      · obtain ⟨m, _⟩ := hodd
        exact hAB.isOddVertex_of_isEvenVertex_adj h₁.isMatching (hk.1 ⟨m, by omega⟩)
          (p.adj_getVert_succ (by omega))
  exact ⟨fun v hv ↦ by
      obtain ⟨_, _, p, _, halt, hev⟩ := Subgraph.isEvenVertex_iff.mp hv
      simpa using (hwalk p halt p.length le_rfl).1 hev,
    fun v hv ↦ by
      obtain ⟨_, _, p, _, halt, hodd⟩ := Subgraph.isOddVertex_iff.mp hv
      simpa using (hwalk p halt p.length le_rfl).2 hodd⟩

/-- **Dulmage–Mendelsohn matching independence (even vertices)**: in a bipartite graph, any two
maximum matchings induce the same set of even vertices. -/
theorem IsBipartite.isEvenVertex_iff_of_isMaxMatching (hG : G.IsBipartite) {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMaxMatching) (h₂ : M₂.IsMaxMatching) (v : V) :
    M₁.IsEvenVertex v ↔ M₂.IsEvenVertex v :=
  let ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith
  ⟨(isEven_and_isOdd_subset_of_isMaxMatching hAB h₂ h₁).1 v,
    (isEven_and_isOdd_subset_of_isMaxMatching hAB h₁ h₂).1 v⟩

/-- **Dulmage–Mendelsohn matching independence (odd vertices)**: in a bipartite graph, any two
maximum matchings induce the same set of odd vertices. -/
theorem IsBipartite.isOddVertex_iff_of_isMaxMatching (hG : G.IsBipartite) {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMaxMatching) (h₂ : M₂.IsMaxMatching) (v : V) :
    M₁.IsOddVertex v ↔ M₂.IsOddVertex v :=
  let ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith
  ⟨(isEven_and_isOdd_subset_of_isMaxMatching hAB h₂ h₁).2 v,
    (isEven_and_isOdd_subset_of_isMaxMatching hAB h₁ h₂).2 v⟩

/-- **Dulmage–Mendelsohn matching independence (unreachable vertices)**: in a bipartite graph, any
two maximum matchings induce the same set of unreachable vertices. -/
theorem IsBipartite.isUnreachableVertex_iff_of_isMaxMatching (hG : G.IsBipartite)
    {M₁ M₂ : G.Subgraph} (h₁ : M₁.IsMaxMatching) (h₂ : M₂.IsMaxMatching) (v : V) :
    M₁.IsUnreachableVertex v ↔ M₂.IsUnreachableVertex v := by
  rw [Subgraph.isUnreachableVertex_iff, Subgraph.isUnreachableVertex_iff,
    hG.isEvenVertex_iff_of_isMaxMatching h₁ h₂ v, hG.isOddVertex_iff_of_isMaxMatching h₁ h₂ v]

/-- A vertex `v` belongs to the **Dulmage–Mendelsohn even set** `G.IsDMEven` if there exists a
maximum matching `M` for which `M.IsEvenVertex v`. -/
def IsDMEven (G : SimpleGraph V) (v : V) : Prop :=
  ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsEvenVertex v

/-- A vertex `v` belongs to the **Dulmage–Mendelsohn odd set** `G.IsDMOdd` if there exists a
maximum matching `M` for which `M.IsOddVertex v`. -/
def IsDMOdd (G : SimpleGraph V) (v : V) : Prop :=
  ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsOddVertex v

/-- A vertex `v` belongs to the **Dulmage–Mendelsohn unreachable set** `G.IsDMUnreachable` if
there exists a maximum matching `M` for which `M.IsUnreachableVertex v`. -/
def IsDMUnreachable (G : SimpleGraph V) (v : V) : Prop :=
  ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsUnreachableVertex v

lemma isDMEven_def (G : SimpleGraph V) (v : V) :
    G.IsDMEven v = (∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsEvenVertex v) := by rfl

@[grind =] theorem isDMEven_iff {G : SimpleGraph V} {v : V} :
    G.IsDMEven v ↔ ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsEvenVertex v := by rw [isDMEven_def]

lemma isDMOdd_def (G : SimpleGraph V) (v : V) :
    G.IsDMOdd v = (∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsOddVertex v) := by rfl

@[grind =] theorem isDMOdd_iff {G : SimpleGraph V} {v : V} :
    G.IsDMOdd v ↔ ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsOddVertex v := by rw [isDMOdd_def]

lemma isDMUnreachable_def (G : SimpleGraph V) (v : V) :
    G.IsDMUnreachable v = (∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsUnreachableVertex v) := by rfl

@[grind =] theorem isDMUnreachable_iff {G : SimpleGraph V} {v : V} :
    G.IsDMUnreachable v ↔ ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsUnreachableVertex v := by
  rw [isDMUnreachable_def]

/-- In a bipartite graph, `IsDMEven` agrees with `M.IsEvenVertex` for every maximum matching `M`.
-/
theorem IsBipartite.isDMEven_iff_of_isMaxMatching (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMaxMatching) (v : V) : G.IsDMEven v ↔ M.IsEvenVertex v := by
  rw [isDMEven_iff]
  exact ⟨fun ⟨_, hM', hv⟩ ↦ (hG.isEvenVertex_iff_of_isMaxMatching hM' hM v).mp hv,
    fun hv ↦ ⟨M, hM, hv⟩⟩

/-- In a bipartite graph, `IsDMOdd` agrees with `M.IsOddVertex` for every maximum matching `M`. -/
theorem IsBipartite.isDMOdd_iff_of_isMaxMatching (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMaxMatching) (v : V) : G.IsDMOdd v ↔ M.IsOddVertex v := by
  rw [isDMOdd_iff]
  exact ⟨fun ⟨_, hM', hv⟩ ↦ (hG.isOddVertex_iff_of_isMaxMatching hM' hM v).mp hv,
    fun hv ↦ ⟨M, hM, hv⟩⟩

/-- In a bipartite graph, `IsDMUnreachable` agrees with `M.IsUnreachableVertex` for every maximum
matching `M`. -/
theorem IsBipartite.isDMUnreachable_iff_of_isMaxMatching (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMaxMatching) (v : V) : G.IsDMUnreachable v ↔ M.IsUnreachableVertex v := by
  rw [isDMUnreachable_iff]
  exact ⟨fun ⟨_, hM', hv⟩ ↦ (hG.isUnreachableVertex_iff_of_isMaxMatching hM' hM v).mp hv,
    fun hv ↦ ⟨M, hM, hv⟩⟩

/-- In a finite bipartite graph, `G.IsDMUnreachable v` iff `¬ G.IsDMEven v ∧ ¬ G.IsDMOdd v`. -/
theorem IsBipartite.isDMUnreachable_iff [Finite V] (hG : G.IsBipartite) (v : V) :
    G.IsDMUnreachable v ↔ ¬ G.IsDMEven v ∧ ¬ G.IsDMOdd v := by
  obtain ⟨M, hM⟩ := exists_isMaxMatching G
  rw [hG.isDMUnreachable_iff_of_isMaxMatching hM, hG.isDMEven_iff_of_isMaxMatching hM,
    hG.isDMOdd_iff_of_isMaxMatching hM, Subgraph.isUnreachableVertex_iff]

/-- Every vertex of a finite bipartite graph is DM-even, DM-odd, or DM-unreachable. -/
theorem IsBipartite.isDMEven_or_isDMOdd_or_isDMUnreachable [Finite V] (hG : G.IsBipartite)
    (v : V) : G.IsDMEven v ∨ G.IsDMOdd v ∨ G.IsDMUnreachable v := by
  obtain ⟨M, hM⟩ := exists_isMaxMatching G
  rw [hG.isDMEven_iff_of_isMaxMatching hM, hG.isDMOdd_iff_of_isMaxMatching hM,
    hG.isDMUnreachable_iff_of_isMaxMatching hM]
  exact M.isEven_or_isOdd_or_isUnreachable v

/-- In a bipartite graph, no vertex is both `IsDMEven` and `IsDMOdd`. -/
theorem IsBipartite.not_isDMEven_and_isDMOdd (hG : G.IsBipartite) (v : V) :
    ¬ (G.IsDMEven v ∧ G.IsDMOdd v) := by
  rw [isDMEven_iff, isDMOdd_iff]; rintro ⟨⟨M, hM, hv_ev⟩, ⟨_, hM', hv_od⟩⟩
  exact hG.not_isEvenVertex_and_isOddVertex hM v
    ⟨hv_ev, (hG.isOddVertex_iff_of_isMaxMatching hM' hM v).mp hv_od⟩

/-- In a bipartite graph, every `G`-neighbor of an `IsDMEven` vertex lies in `IsDMOdd`. -/
theorem IsBipartite.isDMOdd_of_isDMEven_adj (hG : G.IsBipartite) {v w : V}
    (hv : G.IsDMEven v) (hvw : G.Adj v w) : G.IsDMOdd w :=
  let ⟨M, hM, hv_ev⟩ := isDMEven_iff.mp hv
  isDMOdd_iff.mpr ⟨M, hM, hG.isOddVertex_of_isEvenVertex_adj hM.isMatching hv_ev hvw⟩

/-- In a bipartite graph, every `IsDMOdd` or `IsDMUnreachable` vertex is matched by every maximum
matching `M`. -/
theorem IsBipartite.mem_verts_of_isDMOdd_or_isDMUnreachable (hG : G.IsBipartite)
    {M : G.Subgraph} (hM : M.IsMaxMatching) {v : V}
    (hv : G.IsDMOdd v ∨ G.IsDMUnreachable v) : v ∈ M.verts :=
  hv.elim (fun h ↦ hM.mem_verts_of_isOddVertex ((hG.isDMOdd_iff_of_isMaxMatching hM v).mp h))
    fun h ↦ ((hG.isDMUnreachable_iff_of_isMaxMatching hM v).mp h).mem_verts

/-- If a matching `M` covers the part `A` of a bipartition `(A, B)`, then no vertex of `A` is
`M`-even and no vertex of `B` is `M`-odd. -/
theorem IsBipartiteWith.not_isEvenVertex_of_subset_verts {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hA : A ⊆ M.verts) :
    (∀ v ∈ A, ¬ M.IsEvenVertex v) ∧ (∀ v ∈ B, ¬ M.IsOddVertex v) := by
  refine ⟨fun v hvA hv_ev ↦ ?_, fun v hvB hv_od ↦ ?_⟩
  · obtain ⟨u, hu, p, _, _, hev⟩ := Subgraph.isEvenVertex_iff.mp hv_ev
    exact hu (hA ((hAB.walk_parity p).1 hev |>.1.mpr hvA))
  · obtain ⟨u, hu, p, _, _, hod⟩ := Subgraph.isOddVertex_iff.mp hv_od
    rcases (hAB.walk_parity p).2 hod with ⟨huA', _⟩ | ⟨_, hvA⟩
    · exact hu (hA huA')
    · exact Set.disjoint_left.mp hAB.disjoint hvA hvB

end DulmageMendelsohn

/-! ### 4. Bijection and Cardinality Identities Across a Bipartition -/

section BipartitionCardinalities

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def partnerOfMem {M : G.Subgraph} (hM : M.IsMatching) {v : V}
    (hv : v ∈ M.verts) : V := by classical exact (hM hv).choose

private lemma partnerOfMem_adj {M : G.Subgraph} (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    M.Adj v (partnerOfMem hM hv) := (hM hv).choose_spec.1

private lemma partnerOfMem_invol {M : G.Subgraph} (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts)
    (hw : partnerOfMem hM hv ∈ M.verts := M.edge_vert (partnerOfMem_adj hM hv).symm) :
    partnerOfMem hM hw = v :=
  hM.eq_of_adj_left (partnerOfMem_adj hM hw) (partnerOfMem_adj hM hv).symm

/-- For a bipartition `(A, B)` and maximum matching `M`, `M` gives a bijection between
`M`-unreachable vertices in `A` and those in `B`. -/
noncomputable def IsBipartiteWith.unreachableLeftEquivRight {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ↑({v : V | M.IsUnreachableVertex v} ∩ A) ≃ ↑({w : V | M.IsUnreachableVertex w} ∩ B) where
  toFun := fun ⟨_, hv_un, hvA⟩ ↦
    ⟨partnerOfMem hM.isMatching hv_un.mem_verts,
      hAB.isBipartite.isUnreachableVertex_of_adj hM.isMatching hv_un
        (partnerOfMem_adj hM.isMatching _),
      hAB.mem_of_mem_adj hvA (M.adj_sub (partnerOfMem_adj hM.isMatching _))⟩
  invFun := fun ⟨_, hw_un, hwB⟩ ↦
    ⟨partnerOfMem hM.isMatching hw_un.mem_verts,
      hAB.isBipartite.isUnreachableVertex_of_adj hM.isMatching hw_un
        (partnerOfMem_adj hM.isMatching _),
      hAB.mem_of_mem_adj' hwB (M.adj_sub (partnerOfMem_adj hM.isMatching _).symm)⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (partnerOfMem_invol hM.isMatching _)
  right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (partnerOfMem_invol hM.isMatching _)

/-- For a bipartition `(A, B)` and a maximum matching `M`, `|R(M) ∩ A| = |R(M) ∩ B|`. -/
theorem IsBipartiteWith.ncard_unreachable_inter_left_eq_right {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ({v : V | M.IsUnreachableVertex v} ∩ A).ncard =
      ({v : V | M.IsUnreachableVertex v} ∩ B).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (hAB.unreachableLeftEquivRight hM)

/-- For a bipartition `(A, B)` and maximum matching `M`, `M` gives a bijection between `M`-odd
vertices in `B` and `M`-matched `M`-even vertices in `A`. -/
noncomputable def IsBipartiteWith.oddRightEquivEvenMatchedLeft {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ↑({v : V | M.IsOddVertex v} ∩ B) ≃ ↑({w : V | M.IsEvenVertex w} ∩ M.verts ∩ A) where
  toFun := fun ⟨_, hv_od, hvB⟩ ↦
    let hvm := hM.mem_verts_of_isOddVertex hv_od; have hvw := partnerOfMem_adj hM.isMatching hvm
    ⟨partnerOfMem hM.isMatching hvm,
      ⟨hAB.isEvenVertex_of_isOddVertex_adj hv_od hvw, M.edge_vert hvw.symm⟩,
      hAB.mem_of_mem_adj' hvB (M.adj_sub hvw.symm)⟩
  invFun := fun ⟨_, ⟨hw_ev, hw_m⟩, hwA⟩ ↦
    have hwv := partnerOfMem_adj hM.isMatching hw_m
    ⟨partnerOfMem hM.isMatching hw_m,
      hAB.isOddVertex_of_isEvenVertex_adj hM.isMatching hw_ev (M.adj_sub hwv),
      hAB.mem_of_mem_adj hwA (M.adj_sub hwv)⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (partnerOfMem_invol hM.isMatching _)
  right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (partnerOfMem_invol hM.isMatching _)

/-- For a bipartition `(A, B)` and maximum matching `M`, `|{v ∈ B | M.IsOddVertex v}|` equals
`|{w ∈ A ∩ M.verts | M.IsEvenVertex w}|`. -/
theorem IsBipartiteWith.ncard_odd_inter_right_eq_even_inter_verts_left {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ({v : V | M.IsOddVertex v} ∩ B).ncard = ({v : V | M.IsEvenVertex v} ∩ M.verts ∩ A).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (hAB.oddRightEquivEvenMatchedLeft hM)

/-- For a bipartition `(A, B)` and maximum matching `M`, `M` gives a bijection between `M`-odd
vertices in `A` and `M`-matched `M`-even vertices in `B`. -/
noncomputable def IsBipartiteWith.oddLeftEquivEvenMatchedRight {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ↑({v : V | M.IsOddVertex v} ∩ A) ≃ ↑({w : V | M.IsEvenVertex w} ∩ M.verts ∩ B) :=
  hAB.symm.oddRightEquivEvenMatchedLeft hM

/-- For a bipartition `(A, B)` and maximum matching `M`, `|{v ∈ A | M.IsOddVertex v}|` equals
`|{w ∈ B ∩ M.verts | M.IsEvenVertex w}|`. -/
theorem IsBipartiteWith.ncard_odd_inter_left_eq_even_inter_verts_right {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ({v : V | M.IsOddVertex v} ∩ A).ncard = ({v : V | M.IsEvenVertex v} ∩ M.verts ∩ B).ncard :=
  hAB.symm.ncard_odd_inter_right_eq_even_inter_verts_left hM

/-- For a bipartition `(A, B)` and maximum matching `M`, `M.edgeSet.ncard = |O(M)| + |R(M) ∩ A|`.
-/
theorem IsBipartiteWith.ncard_edgeSet_eq_ncard_odd_add_unreachable_left {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    M.edgeSet.ncard = ({v : V | M.IsOddVertex v}).ncard +
      ({v : V | M.IsUnreachableVertex v} ∩ A).ncard := by
  obtain ⟨hCfin, hCcard⟩ := isBipartiteWith_tight_cover_props hAB hM
  have hdisj : Disjoint {v : V | M.IsOddVertex v} ({v : V | M.IsUnreachableVertex v} ∩ A) :=
    Set.disjoint_left.mpr fun _ hv_od ⟨hv_un, _⟩ ↦
      (Subgraph.isUnreachableVertex_iff.mp hv_un).2 hv_od
  rw [← hCcard]
  exact Set.ncard_union_eq hdisj (hCfin.subset fun _ ↦ Or.inl) (hCfin.subset fun _ ↦ Or.inr)

/-- For a finite bipartition `(A, B)` and maximum matching `M`,
`|E(M) ∩ A| = |O(M) ∩ B| + |A \ M.verts|`. -/
theorem IsBipartiteWith.ncard_even_inter_left_eq_odd_right_add_unmatched {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hAfin : A.Finite) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ({v : V | M.IsEvenVertex v} ∩ A).ncard =
      ({v : V | M.IsOddVertex v} ∩ B).ncard + (A \ M.verts).ncard := by
  have hsplit : {v : V | M.IsEvenVertex v} ∩ A =
      ({v : V | M.IsEvenVertex v} ∩ M.verts ∩ A) ∪ (A \ M.verts) := by
    ext v; refine ⟨fun ⟨hv_ev, hvA⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hvm : v ∈ M.verts
      · exact Or.inl ⟨⟨hv_ev, hvm⟩, hvA⟩
      · exact Or.inr ⟨hvA, hvm⟩
    · exact h.elim (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩)
        fun ⟨h1, h2⟩ ↦ ⟨Subgraph.IsEvenVertex.of_notMem_verts h2, h1⟩
  have hdisj : Disjoint ({v : V | M.IsEvenVertex v} ∩ M.verts ∩ A) (A \ M.verts) :=
    Set.disjoint_left.mpr fun _ ⟨⟨_, hvm⟩, _⟩ ⟨_, hvnm⟩ ↦ hvnm hvm
  rw [hsplit, Set.ncard_union_eq hdisj (hAfin.subset fun _ h ↦ h.2) hAfin.sdiff,
    hAB.ncard_odd_inter_right_eq_even_inter_verts_left hM]

/-- Matching-independent cardinality equality for unreachable vertices across parts of a finite
bipartite graph. -/
theorem IsBipartiteWith.ncard_isDMUnreachable_inter_left_eq_right [Finite V] {A B : Set V}
    (hAB : G.IsBipartiteWith A B) :
    ({v : V | G.IsDMUnreachable v} ∩ A).ncard = ({v : V | G.IsDMUnreachable v} ∩ B).ncard := by
  obtain ⟨M, hM⟩ := exists_isMaxMatching G
  have hL : {v : V | G.IsDMUnreachable v} = {v : V | M.IsUnreachableVertex v} :=
    Set.ext fun v ↦ hAB.isBipartite.isDMUnreachable_iff_of_isMaxMatching hM v
  rw [hL]; exact hAB.ncard_unreachable_inter_left_eq_right hM

/-- Matching-independent cardinality equality for `IsDMOdd` on `B` and matched `IsDMEven` on `A`
relative to any maximum matching `M`. -/
theorem IsBipartiteWith.ncard_isDMOdd_inter_right_eq_isDMEven_left {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMaxMatching) :
    ({v : V | G.IsDMOdd v} ∩ B).ncard = ({v : V | G.IsDMEven v} ∩ M.verts ∩ A).ncard := by
  have hO : {v : V | G.IsDMOdd v} = {v : V | M.IsOddVertex v} :=
    Set.ext fun v ↦ hAB.isBipartite.isDMOdd_iff_of_isMaxMatching hM v
  have hE : {v : V | G.IsDMEven v} = {v : V | M.IsEvenVertex v} :=
    Set.ext fun v ↦ hAB.isBipartite.isDMEven_iff_of_isMaxMatching hM v
  rw [hO, hE]; exact hAB.ncard_odd_inter_right_eq_even_inter_verts_left hM

end BipartitionCardinalities

/-! ### 5. Concrete Positive and Separation Witnesses -/

section Witnesses

private def twoEdgeSubgraph {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) : G.Subgraph where
  verts := {a, b, c, d}
  Adj x y := (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)
  adj_sub := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hab, hab.symm, hcd, hcd.symm]
  edge_vert := by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto⟩

private lemma twoEdgeSubgraph_spec {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (h13 : a ≠ c) (h14 : a ≠ d) (h23 : b ≠ c) (h24 : b ≠ d) :
    (twoEdgeSubgraph hab hcd).IsMatching ∧ (twoEdgeSubgraph hab hcd).edgeSet.ncard = 2 := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h12 := hab.ne; have h34 := hcd.ne
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨b, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ by
        rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        exacts [rfl, absurd h h12, absurd h h13, absurd h h14]⟩
    · exact ⟨a, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ by
        rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        exacts [absurd h.symm h12, rfl, absurd h h23, absurd h h24]⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ by
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        exacts [absurd h.symm h13, absurd h.symm h23, rfl, absurd h h34]⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun y hy ↦ by
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        exacts [absurd h.symm h14, absurd h.symm h24, absurd h.symm h34, rfl]⟩
  · have hset : (twoEdgeSubgraph hab hcd).edgeSet = {s(a, b), s(c, d)} := by
      ext e; induction e using Sym2.ind with | _ x y =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl rfl, Or.inl Sym2.eq_swap, Or.inr rfl, Or.inr Sym2.eq_swap]
      · rcases h with h1 | h1
        · exact show s(x, y) ∈ (twoEdgeSubgraph hab hcd).edgeSet from
            h1 ▸ (show s(a, b) ∈ (twoEdgeSubgraph hab hcd).edgeSet from Or.inl ⟨rfl, rfl⟩)
        · exact show s(x, y) ∈ (twoEdgeSubgraph hab hcd).edgeSet from h1 ▸
            (show s(c, d) ∈ (twoEdgeSubgraph hab hcd).edgeSet from
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hne : s(a, b) ≠ s(c, d) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [h13 h1, h14 h1]
    rw [hset, Set.ncard_pair hne]

/-- Bipartite Dulmage–Mendelsohn witness on `pathGraph 4`: the perfect matching `{(0, 1), (2, 3)}`
is maximum, every vertex is `IsDMUnreachable`, and both parts have unreachable cardinality `2`. -/
theorem dmWitness_pathGraph_four :
    ∃ M : (pathGraph 4).Subgraph, M.IsMaxMatching ∧
      (∀ v : Fin 4, M.IsUnreachableVertex v ∧ (pathGraph 4).IsDMUnreachable v) ∧
      ({v : Fin 4 | (pathGraph 4).IsDMUnreachable v} ∩ ({0, 2} : Set (Fin 4))).ncard = 2 ∧
      ({v : Fin 4 | (pathGraph 4).IsDMUnreachable v} ∩ ({1, 3} : Set (Fin 4))).ncard = 2 := by
  have hAB : (pathGraph 4).IsBipartiteWith ({0, 2} : Set (Fin 4)) {1, 3} :=
    ⟨Set.disjoint_left.mpr fun x ↦ by revert x; decide, fun u v huv ↦ by
      rw [pathGraph_adj] at huv; revert u v; decide⟩
  have h01 : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; decide
  have h23 : (pathGraph 4).Adj 2 3 := by rw [pathGraph_adj]; decide
  let M := twoEdgeSubgraph h01 h23
  obtain ⟨hM_m, hM_c⟩ :=
    twoEdgeSubgraph_spec h01 h23 (by decide) (by decide) (by decide) (by decide)
  have hM_max : M.IsMaxMatching := Subgraph.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber.mpr
    ⟨hM_m, hM_c.trans matchingNumber_pathGraph_four.symm⟩
  have hM_univ : M.verts = Set.univ := by ext x; fin_cases x <;> simp [M, twoEdgeSubgraph]
  have hun : ∀ v : Fin 4, M.IsUnreachableVertex v := fun v ↦ Subgraph.isUnreachableVertex_iff.mpr
    ⟨fun hv ↦ by obtain ⟨u, hu, _⟩ := Subgraph.isEvenVertex_iff.mp hv; simp [hM_univ] at hu,
     fun hv ↦ by obtain ⟨u, hu, _⟩ := Subgraph.isOddVertex_iff.mp hv; simp [hM_univ] at hu⟩
  have hDM : ∀ v : Fin 4, (pathGraph 4).IsDMUnreachable v := fun v ↦
    (hAB.isBipartite.isDMUnreachable_iff_of_isMaxMatching hM_max v).mpr (hun v)
  have hset : {v : Fin 4 | (pathGraph 4).IsDMUnreachable v} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hDM
  exact ⟨M, hM_max, fun v ↦ ⟨hun v, hDM v⟩,
    by rw [hset, Set.univ_inter]; exact Set.ncard_pair (by decide),
    by rw [hset, Set.univ_inter]; exact Set.ncard_pair (by decide)⟩

/-- Five-vertex bipartite graph with edges `{0,1}`, `{1,2}`, `{1,3}`, `{3,4}`, exhibiting all
three Dulmage–Mendelsohn classes simultaneously nonempty together with two maximum matchings. -/
def dmWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

lemma dmWitnessGraph_adj (u v : Fin 5) :
    dmWitnessGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) :=
  by rfl

/-- Mixed Dulmage–Mendelsohn witness on `dmWitnessGraph` (`Fin 5`): two distinct maximum matchings
`M₁ = {(0,1), (3,4)}` and `M₂ = {(2,1), (3,4)}` share `E = {0, 2}`, `O = {1}`, `R = {3, 4}`. -/
theorem dmWitness_mixed_fin5 :
    ∃ (M₁ M₂ : dmWitnessGraph.Subgraph),
      M₁ ≠ M₂ ∧ M₁.IsMaxMatching ∧ M₂.IsMaxMatching ∧
      dmWitnessGraph.IsDMEven 0 ∧ dmWitnessGraph.IsDMEven 2 ∧ dmWitnessGraph.IsDMOdd 1 ∧
      dmWitnessGraph.IsDMUnreachable 3 ∧ dmWitnessGraph.IsDMUnreachable 4 ∧
      dmWitnessGraph.Adj 1 3 := by
  have hAB : dmWitnessGraph.IsBipartiteWith ({0, 2, 3} : Set (Fin 5)) {1, 4} :=
    ⟨Set.disjoint_left.mpr fun x ↦ by revert x; decide,
      fun u v ↦ by simp only [dmWitnessGraph_adj]; revert u v; decide⟩
  have hcov : dmWitnessGraph.IsVertexCover ({1, 3} : Set (Fin 5)) :=
    fun u v ↦ by simp only [dmWitnessGraph_adj]; revert u v; decide
  have hmax_bound : ∀ M : dmWitnessGraph.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ 2 := by
    intro M hM
    have hcov_le := (matchingNumber_le_vertexCoverNum dmWitnessGraph).trans hcov.vertexCoverNum_le
    rw [Set.encard_pair (by decide : (1 : Fin 5) ≠ 3)] at hcov_le
    exact hM.ncard_edgeSet_le_matchingNumber.trans (Nat.cast_le.mp hcov_le)
  have h01 : dmWitnessGraph.Adj 0 1 := by rw [dmWitnessGraph_adj]; decide
  have h12 : dmWitnessGraph.Adj 1 2 := by rw [dmWitnessGraph_adj]; decide
  have h34 : dmWitnessGraph.Adj 3 4 := by rw [dmWitnessGraph_adj]; decide
  let M₁ := twoEdgeSubgraph h01 h34; let M₂ := twoEdgeSubgraph h12 h34
  obtain ⟨hM₁_m, hM₁_c⟩ :=
    twoEdgeSubgraph_spec h01 h34 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hM₂_m, hM₂_c⟩ :=
    twoEdgeSubgraph_spec h12 h34 (by decide) (by decide) (by decide) (by decide)
  have hM₁_max : M₁.IsMaxMatching :=
    Subgraph.isMaxMatching_iff.mpr ⟨hM₁_m, Set.toFinite _, fun M' hM' _ ↦ hM₁_c ▸ hmax_bound M' hM'⟩
  have hM₂_max : M₂.IsMaxMatching :=
    Subgraph.isMaxMatching_iff.mpr ⟨hM₂_m, Set.toFinite _, fun M' hM' _ ↦ hM₂_c ▸ hmax_bound M' hM'⟩
  have hne : M₁ ≠ M₂ := fun h ↦
    (by simp [M₂, twoEdgeSubgraph] : (0 : Fin 5) ∉ M₂.verts)
      (h ▸ (by simp [M₁, twoEdgeSubgraph] : (0 : Fin 5) ∈ M₁.verts))
  have h2_ev : M₁.IsEvenVertex 2 :=
    Subgraph.IsEvenVertex.of_notMem_verts (by simp [M₁, twoEdgeSubgraph])
  have h1_od : M₁.IsOddVertex 1 :=
    hAB.isOddVertex_of_isEvenVertex_adj hM₁_m h2_ev (by rw [dmWitnessGraph_adj]; decide)
  have h0_ev : M₁.IsEvenVertex 0 :=
    hAB.isEvenVertex_of_isOddVertex_adj h1_od (by simp [M₁, twoEdgeSubgraph])
  have hM₁_un : ∀ x : Fin 5, x ∉ M₁.verts → x = 2 := by
    intro x; simp only [M₁, twoEdgeSubgraph]; revert x; decide
  have hM₁_1 : ∀ x : Fin 5, M₁.Adj 1 x → x = 0 := by
    intro x; simp only [M₁, twoEdgeSubgraph]; revert x; decide
  have hG_02 : ∀ x y : Fin 5, (x = 0 ∨ x = 2) → dmWitnessGraph.Adj x y → y = 1 :=
    fun x y ↦ by simp only [dmWitnessGraph_adj]; revert x y; decide
  have hwalk_trap : ∀ {u z : Fin 5} (p : dmWitnessGraph.Walk u z),
      M₁.IsAlternatingFromUnmatched p → ∀ i ≤ p.length,
        (Even i → p.getVert i = 0 ∨ p.getVert i = 2) ∧ (Odd i → p.getVert i = 1) := by
    intro u z p hp i hi; induction i with
    | zero => exact ⟨fun _ ↦ Or.inr (by
        rw [Walk.getVert_zero]; exact hM₁_un u (Subgraph.isAlternatingFromUnmatched_iff.mp hp).1),
        fun h ↦ absurd h (by simp)⟩
    | succ k ih =>
      have hk := ih (by omega); refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · obtain ⟨m, _⟩ := hev; have hk_odd : Odd k := ⟨m - 1, by omega⟩
        have hMadj := hp.adj_of_odd (by omega) hk_odd; rw [hk.2 hk_odd] at hMadj
        exact Or.inl (hM₁_1 _ hMadj)
      · obtain ⟨m, _⟩ := hodd; exact hG_02 _ _ (hk.1 ⟨m, by omega⟩) (p.adj_getVert_succ (by omega))
  have hnot_34 : ∀ z : Fin 5, (z = 3 ∨ z = 4) → M₁.IsUnreachableVertex z := fun z hz ↦
    Subgraph.isUnreachableVertex_iff.mpr
      ⟨fun hv ↦ by
        obtain ⟨_, _, p, _, halt, hev⟩ := Subgraph.isEvenVertex_iff.mp hv
        have h := (hwalk_trap p halt p.length le_rfl).1 hev; rw [Walk.getVert_length] at h; omega,
      fun hv ↦ by
        obtain ⟨_, _, p, _, halt, hodd⟩ := Subgraph.isOddVertex_iff.mp hv
        have h := (hwalk_trap p halt p.length le_rfl).2 hodd; rw [Walk.getVert_length] at h; omega⟩
  exact ⟨M₁, M₂, hne, hM₁_max, hM₂_max,
    (hAB.isBipartite.isDMEven_iff_of_isMaxMatching hM₁_max 0).mpr h0_ev,
    (hAB.isBipartite.isDMEven_iff_of_isMaxMatching hM₁_max 2).mpr h2_ev,
    (hAB.isBipartite.isDMOdd_iff_of_isMaxMatching hM₁_max 1).mpr h1_od,
    (hAB.isBipartite.isDMUnreachable_iff_of_isMaxMatching hM₁_max 3).mpr (hnot_34 3 (Or.inl rfl)),
    (hAB.isBipartite.isDMUnreachable_iff_of_isMaxMatching hM₁_max 4).mpr (hnot_34 4 (Or.inr rfl)),
    by rw [dmWitnessGraph_adj]; decide⟩

/-- Separation witness on non-bipartite `K_3`: vertex `0` is both `M`-even and `M`-odd. -/
theorem dmSeparation_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    ∃ M : G.Subgraph, M.IsMaxMatching ∧ M.IsEvenVertex 0 ∧ M.IsOddVertex 0 ∧ ¬ G.IsBipartite := by
  let G : SimpleGraph (Fin 3) := ⊤; let h01 : G.Adj 0 1 := by decide
  let M : G.Subgraph := G.subgraphOfAdj h01
  have hM_max : M.IsMaxMatching :=
    Subgraph.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber.mpr
      ⟨Subgraph.IsMatching.subgraphOfAdj h01,
        by rw [edgeSet_subgraphOfAdj, Set.ncard_singleton, matchingNumber_completeGraph_fin3]⟩
  have h2_not : (2 : Fin 3) ∉ M.verts := by simp [M]
  let p_odd : G.Walk 2 0 := Walk.cons (by decide : G.Adj 2 0) Walk.nil
  let p_ev : G.Walk 2 0 :=
    Walk.cons (by decide : G.Adj 2 1) (Walk.cons (by decide : G.Adj 1 0) Walk.nil)
  refine ⟨M, hM_max,
    Subgraph.isEvenVertex_iff.mpr ⟨2, h2_not, p_ev, by simp [p_ev, Walk.isPath_def],
      Subgraph.isAlternatingFromUnmatched_iff.mpr ⟨h2_not, fun i hi ↦ ?_⟩, ⟨1, rfl⟩⟩,
    Subgraph.isOddVertex_iff.mpr ⟨2, h2_not, p_odd, by simp [p_odd, Walk.isPath_def],
      Subgraph.isAlternatingFromUnmatched_iff.mpr ⟨h2_not, fun i hi ↦ ?_⟩, ⟨0, rfl⟩⟩,
    matchingNumber_lt_vertexCoverNum_completeGraph_fin3.2.2⟩
  · have hi_lt : i < 2 := by simpa [p_ev] using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [p_ev, M]
  · have hi0 : i = 0 := by simp [p_odd] at hi; omega
    subst hi0; simp [p_odd, M]

end Witnesses

end SimpleGraph
