module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin

/-!
# Edge-Friendly Labelings, Induced Partial Vertex Labelings, and Balanced Graphs

Binary edge labelings `C : G.EdgeLabeling (ZMod 2)` on Mathlib's `SimpleGraph.EdgeLabeling`:
label-class edge counts and neighborhood partitions, edge-friendly labelings, induced majority
partial vertex labelings `inducedLabel`, edge-balanced / strongly edge-balanced labelings and
graphs, and `[Nontrivial]` witnesses.

## Main declarations

- `EdgeLabeling.edgeCount`, `EdgeLabeling.edgeCount_eq_card_filter_edgeSet`,
  `EdgeLabeling.sum_edgeCount_eq_card_edgeFinset`,
  `EdgeLabeling.sum_degree_labelGraph_eq_two_mul_edgeCount`,
  `EdgeLabeling.degree_labelGraph_zero_add_one`, `EdgeLabeling.edgeCount_zero_add_one`,
  `EdgeLabeling.labelGraph_compRight_add_one`, `EdgeLabeling.edgeCount_pullback_iso`,
  `EdgeLabeling.degree_labelGraph_pullback_iso`
- `EdgeLabeling.IsEdgeFriendly`, `EdgeLabeling.isEdgeFriendly_iff_eq_of_even`,
  `EdgeLabeling.exists_edgeCount_eq_of_le`, `EdgeLabeling.exists_isEdgeFriendly_with_counts`,
  `EdgeLabeling.exists_isEdgeFriendly`, `EdgeLabeling.inducedLabel`,
  `EdgeLabeling.IsVertexUnlabeled`, `EdgeLabeling.IsVertexLabeled`,
  `EdgeLabeling.unlabeledCount`, `EdgeLabeling.vertexLabelCount`,
  `EdgeLabeling.vertexLabelCount_zero_add_one_add_unlabeledCount`
- `EdgeLabeling.IsEdgeBalanced`, `EdgeLabeling.IsStronglyEdgeBalanced`, `IsEdgeBalanced`,
  `IsStronglyEdgeBalanced`, `Iso.isEdgeBalanced_iff`, `Iso.isStronglyEdgeBalanced_iff`,
  `not_isStronglyEdgeBalanced_of_odd_card_edgeFinset`,
  `not_isEdgeBalanced_starGraph_of_even_card`
- `pathGraph3AltLabeling`, `isStronglyEdgeBalanced_pathGraph_three`,
  `not_isEdgeFriendly_top_fin_four_const_zero`, `not_isStronglyEdgeBalanced_top_fin_two`,
  `not_isEdgeBalanced_starGraph_fin_four`
-/

@[expose] public section

open Finset

namespace SimpleGraph

private lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_zero_add_one : (0 : ZMod 2) + 1 = 1 := by decide

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod_two_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod_two_add_one_ne (c : ZMod 2) : c + 1 ≠ c := by
  rcases zmod_two_cases c with rfl | rfl <;> decide

private lemma zmod_two_add_one_add_one (c : ZMod 2) : c + 1 + 1 = c := by
  rcases zmod_two_cases c with rfl | rfl <;> decide

private lemma zmod_two_eq_or_add_one (x c : ZMod 2) : x = c ∨ x = c + 1 := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases c with rfl | rfl <;> decide

private lemma zmod_two_add_one_eq_iff (a b : ZMod 2) : a + 1 = b ↔ a = b + 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

private lemma sum_zmod_two (f : ZMod 2 → ℕ) (c : ZMod 2) : ∑ k : ZMod 2, f k = f c + f (c + 1) := by
  have hsum : ∑ k : ZMod 2, f k = f 0 + f 1 := Fin.sum_univ_two f
  rcases zmod_two_cases c with rfl | rfl
  · simpa [zmod_two_zero_add_one] using hsum
  · rw [hsum, zmod_two_one_add_one, add_comm]

private lemma card_filter_equiv {V V' : Type*} [Fintype V] [Fintype V'] (e : V ≃ V')
    (p : V → Prop) (q : V' → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ v, p v ↔ q (e v)) :
    #(Finset.univ.filter p) = #(Finset.univ.filter q) := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, (hpq v).mp hv.2⟩
  · intro w hw; rw [Finset.mem_filter] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    exact (hpq (e.symm w)).mpr (by simpa using hw.2)

namespace EdgeLabeling

/-! ### 1. Label-Class Edge Counts and Neighborhood Partitions -/

section EdgeCount

variable {V V' K : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Flipping binary edge colors swaps the two label graphs. -/
@[simp] theorem labelGraph_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) (k : ZMod 2) :
    (C.compRight (· + 1)).labelGraph k = C.labelGraph (k + 1) := by
  ext x y; simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply]
  exact ⟨fun ⟨h, hk⟩ ↦ ⟨h, (zmod_two_add_one_eq_iff _ _).mp hk⟩,
    fun ⟨h, hk⟩ ↦ ⟨h, (zmod_two_add_one_eq_iff _ _).mpr hk⟩⟩

private def labelGraphPullbackIso (φ : G ≃g G') (C : G'.EdgeLabeling K) (k : K) :
    (C.pullback φ.toHom).labelGraph k ≃g C.labelGraph k where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, EdgeLabeling.labelGraph_adj, EdgeLabeling.pullback_apply,
      Hom.mapEdgeSet, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, Sym2.map_mk]
    exact ⟨fun ⟨hadj, hk⟩ ↦ ⟨φ.map_adj_iff.mp hadj, hk⟩,
      fun ⟨hadj, hk⟩ ↦ ⟨φ.map_adj_iff.mpr hadj, hk⟩⟩

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

private lemma degree_labelGraph_congr (C : G.EdgeLabeling (ZMod 2)) {k₁ k₂ : ZMod 2}
    (h : k₁ = k₂) (v : V) : (C.labelGraph k₁).degree v = (C.labelGraph k₂).degree v := by
  subst h; rfl

private lemma neighborFinset_labelGraph_congr (C : G.EdgeLabeling (ZMod 2)) {k₁ k₂ : ZMod 2}
    (h : k₁ = k₂) (v : V) :
    (C.labelGraph k₁).neighborFinset v = (C.labelGraph k₂).neighborFinset v := by subst h; rfl

/-- Number of edges of `G` receiving label `k` under `C : G.EdgeLabeling K`. -/
def edgeCount [DecidableEq K] (C : G.EdgeLabeling K) (k : K) : ℕ := #(C.labelGraph k).edgeFinset

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.edgeCount`. -/
theorem edgeCount_def [DecidableEq K] (C : G.EdgeLabeling K) (k : K) :
    C.edgeCount k = #(C.labelGraph k).edgeFinset := rfl

/-- `C.edgeCount k` equals `Fintype.card (C.labelGraph k).edgeSet`. -/
theorem edgeCount_eq_card_labelGraph [DecidableEq K] (C : G.EdgeLabeling K) (k : K) :
    C.edgeCount k = Fintype.card (C.labelGraph k).edgeSet := by
  rw [edgeCount_def, SimpleGraph.edgeFinset_card]

/-- `C.edgeCount k` equals the cardinality of `{e : G.edgeSet | C e = k}`. -/
theorem edgeCount_eq_card_filter_edgeSet [DecidableEq K] (C : G.EdgeLabeling K) (k : K)
    [DecidablePred fun e : G.edgeSet ↦ C e = k] : C.edgeCount k = #{e : G.edgeSet | C e = k} := by
  refine Finset.card_bij
    (fun e he ↦ ⟨e, SimpleGraph.edgeSet_mono C.labelGraph_le (SimpleGraph.mem_edgeFinset.mp he)⟩)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨e, he⟩ hmem ↦ ?_)
  · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with | _ x y => exact ((C.labelGraph_adj x y).mp he).2
  · rw [Finset.mem_filter] at hmem
    refine ⟨e, SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
    induction e using Sym2.inductionOn with | _ x y => exact (C.labelGraph_adj x y).mpr ⟨he, hmem.2⟩

/-- Distinct labels induce edge-disjoint monochromatic label graphs. -/
theorem labelGraph_edgeFinset_disjoint [DecidableEq K] (C : G.EdgeLabeling K) {k₁ k₂ : K}
    (hk : k₁ ≠ k₂) : Disjoint (C.labelGraph k₁).edgeFinset (C.labelGraph k₂).edgeFinset :=
  SimpleGraph.disjoint_edgeFinset.mpr (C.pairwise_disjoint_labelGraph hk)

/-- Summing `C.edgeCount k` over a finite label type recovers `#G.edgeFinset`. -/
theorem sum_edgeCount_eq_card_edgeFinset [Fintype K] [DecidableEq K] (C : G.EdgeLabeling K) :
    ∑ k : K, C.edgeCount k = #G.edgeFinset := by
  classical
  simp_rw [edgeCount_def]
  rw [← Finset.card_biUnion (fun _ _ _ _ hk ↦ C.labelGraph_edgeFinset_disjoint hk)]
  congr 1; ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
  refine ⟨fun ⟨_, hk⟩ ↦ SimpleGraph.edgeSet_mono C.labelGraph_le hk, fun he ↦ ⟨C ⟨e, he⟩, ?_⟩⟩
  induction e using Sym2.inductionOn with | _ x y => exact (C.labelGraph_adj x y).mpr ⟨he, rfl⟩

/-- Handshaking formula for each monochromatic label graph `C.labelGraph k`. -/
theorem sum_degree_labelGraph_eq_two_mul_edgeCount [DecidableEq K]
    (C : G.EdgeLabeling K) (k : K) : ∑ v : V, (C.labelGraph k).degree v = 2 * C.edgeCount k := by
  rw [edgeCount_def, (C.labelGraph k).sum_degrees_eq_twice_card_edges]

/-- Every vertex's degree in `C.labelGraph k` is at most `C.edgeCount k`. -/
theorem degree_labelGraph_le_edgeCount [DecidableEq K] (C : G.EdgeLabeling K) (k : K) (v : V) :
    (C.labelGraph k).degree v ≤ C.edgeCount k := by
  rw [edgeCount_def]; exact (C.labelGraph k).degree_le_card_edgeFinset v

/-- `u` is a `k`-neighbor of `v` iff `G.Adj v u` and `{v, u}` has label `k`. -/
theorem mem_neighborFinset_labelGraph [DecidableEq K] (C : G.EdgeLabeling K) (k : K) (u v : V) :
    u ∈ (C.labelGraph k).neighborFinset v ↔ ∃ h : G.Adj v u, C.get v u h = k := by
  simp only [SimpleGraph.mem_neighborFinset, EdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]

/-- No vertex lies in its own `k`-labeled neighborhood. -/
theorem notMem_neighborFinset_labelGraph_self [DecidableEq K] (C : G.EdgeLabeling K)
    (k : K) (v : V) : v ∉ (C.labelGraph k).neighborFinset v :=
  (C.labelGraph k).notMem_neighborFinset_self v

/-- Neighborhoods of `v` in `C.labelGraph k₁` and `C.labelGraph k₂` are disjoint for `k₁ ≠ k₂`. -/
theorem disjoint_neighborFinset_labelGraph [DecidableEq K] (C : G.EdgeLabeling K)
    {k₁ k₂ : K} (hk : k₁ ≠ k₂) (v : V) :
    Disjoint ((C.labelGraph k₁).neighborFinset v) ((C.labelGraph k₂).neighborFinset v) :=
  SimpleGraph.disjoint_neighborFinset_of_disjoint _ _ v (C.pairwise_disjoint_labelGraph hk)

/-- The `c`- and `(c + 1)`-neighborhoods of `v` partition `G.neighborFinset v`. -/
theorem neighborFinset_labelGraph_union_compl [DecidableEq V]
    (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) (v : V) :
    (C.labelGraph c).neighborFinset v ∪ (C.labelGraph (c + 1)).neighborFinset v =
      G.neighborFinset v := by
  ext u
  rw [Finset.mem_union, mem_neighborFinset_labelGraph, mem_neighborFinset_labelGraph,
    SimpleGraph.mem_neighborFinset]
  refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  rcases zmod_two_eq_or_add_one (C.get v u h) c with hc | hc
  · exact Or.inl ⟨h, hc⟩
  · exact Or.inr ⟨h, hc⟩

/-- The `0`- and `1`-neighborhoods of `v` cover `G.neighborFinset v`. -/
theorem neighborFinset_labelGraph_zero_union_one [DecidableEq V]
    (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    (C.labelGraph 0).neighborFinset v ∪ (C.labelGraph 1).neighborFinset v =
      G.neighborFinset v := by
  rw [← neighborFinset_labelGraph_congr C zmod_two_zero_add_one v]
  exact C.neighborFinset_labelGraph_union_compl 0 v

/-- Complementary label-graph degrees at `v` sum to `G.degree v`. -/
theorem degree_labelGraph_add_compl (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) (v : V) :
    (C.labelGraph c).degree v + (C.labelGraph (c + 1)).degree v = G.degree v := by
  classical
  simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_union_of_disjoint
      (C.disjoint_neighborFinset_labelGraph (zmod_two_add_one_ne c).symm v),
    C.neighborFinset_labelGraph_union_compl c v]

/-- `(C.labelGraph 0).degree v + (C.labelGraph 1).degree v = G.degree v`. -/
theorem degree_labelGraph_zero_add_one (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v = G.degree v := by
  rw [← degree_labelGraph_congr C zmod_two_zero_add_one v]; exact C.degree_labelGraph_add_compl 0 v

/-- Complementary binary edge counts sum to `#G.edgeFinset`. -/
theorem edgeCount_add_compl (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) :
    C.edgeCount c + C.edgeCount (c + 1) = #G.edgeFinset := by
  rw [← sum_zmod_two C.edgeCount c, C.sum_edgeCount_eq_card_edgeFinset]

/-- Binary edge counts `C.edgeCount 0 + C.edgeCount 1` sum to `#G.edgeFinset`. -/
theorem edgeCount_zero_add_one (C : G.EdgeLabeling (ZMod 2)) :
    C.edgeCount 0 + C.edgeCount 1 = #G.edgeFinset := by
  simpa [zmod_two_zero_add_one] using C.edgeCount_add_compl 0

/-- Flipping binary edge colors swaps `edgeCount k` with `edgeCount (k + 1)`. -/
theorem edgeCount_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) (k : ZMod 2) :
    (C.compRight (· + 1)).edgeCount k = C.edgeCount (k + 1) := by
  rw [edgeCount_def, edgeCount_def]; congr 1; ext e
  simp [SimpleGraph.mem_edgeFinset, labelGraph_compRight_add_one]

/-- Flipping binary edge colors swaps label-graph degrees `(C.labelGraph k).degree v`. -/
theorem degree_labelGraph_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) (k : ZMod 2) (v : V) :
    ((C.compRight (· + 1)).labelGraph k).degree v = (C.labelGraph (k + 1)).degree v := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u
  simp [SimpleGraph.mem_neighborFinset, labelGraph_compRight_add_one]

/-- Pulling an edge labeling back along a graph isomorphism preserves `edgeCount k`. -/
theorem edgeCount_pullback_iso [Fintype V'] [DecidableRel G'.Adj] [DecidableEq K]
    (C : G'.EdgeLabeling K) (φ : G ≃g G') (k : K) :
    (C.pullback φ.toHom).edgeCount k = C.edgeCount k := by
  rw [edgeCount_def, edgeCount_def]; exact (labelGraphPullbackIso φ C k).card_edgeFinset_eq

/-- Pulling an edge labeling back along a graph isomorphism preserves label-graph degrees. -/
theorem degree_labelGraph_pullback_iso [Fintype V'] [DecidableRel G'.Adj] [DecidableEq K]
    (C : G'.EdgeLabeling K) (φ : G ≃g G') (k : K) (v : V) :
    ((C.pullback φ.toHom).labelGraph k).degree v = (C.labelGraph k).degree (φ v) :=
  ((labelGraphPullbackIso φ C k).degree_eq v).symm

end Fintype

end EdgeCount

/-! ### 2. Edge-Friendly Binary Edge Labelings -/

section EdgeFriendly

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype V] [DecidableRel G.Adj]

/-- A binary edge labeling `C` is *edge-friendly* if `|(C.edgeCount 0 : ℤ) - C.edgeCount 1| ≤ 1`. -/
def IsEdgeFriendly (C : G.EdgeLabeling (ZMod 2)) : Prop :=
  Int.natAbs ((C.edgeCount 0 : ℤ) - C.edgeCount 1) ≤ 1

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsEdgeFriendly`. -/
theorem isEdgeFriendly_def (C : G.EdgeLabeling (ZMod 2)) :
    C.IsEdgeFriendly ↔ Int.natAbs ((C.edgeCount 0 : ℤ) - C.edgeCount 1) ≤ 1 := Iff.rfl

/-- Natural-number characterization of `SimpleGraph.EdgeLabeling.IsEdgeFriendly`. -/
@[simp, grind =] theorem isEdgeFriendly_iff (C : G.EdgeLabeling (ZMod 2)) :
    C.IsEdgeFriendly ↔ C.edgeCount 0 ≤ C.edgeCount 1 + 1 ∧ C.edgeCount 1 ≤ C.edgeCount 0 + 1 := by
  dsimp [IsEdgeFriendly]; omega

/-- Signed absolute-difference characterization of `SimpleGraph.EdgeLabeling.IsEdgeFriendly`. -/
theorem isEdgeFriendly_iff_diff_le_one (C : G.EdgeLabeling (ZMod 2)) :
    C.IsEdgeFriendly ↔ |(C.edgeCount 0 : ℤ) - C.edgeCount 1| ≤ 1 := by
  rw [isEdgeFriendly_iff, abs_le]; omega

/-- On a graph of even size, `C` is edge-friendly iff `C.edgeCount 0 = C.edgeCount 1`. -/
theorem isEdgeFriendly_iff_eq_of_even {C : G.EdgeLabeling (ZMod 2)} (heven : Even #G.edgeFinset) :
    C.IsEdgeFriendly ↔ C.edgeCount 0 = C.edgeCount 1 := by
  have hsum := C.edgeCount_zero_add_one; rcases heven with ⟨m, hm⟩; rw [isEdgeFriendly_iff]; omega

/-- Color-flip preserves edge-friendliness. -/
theorem IsEdgeFriendly.compRight_add_one {C : G.EdgeLabeling (ZMod 2)} (hC : C.IsEdgeFriendly) :
    (C.compRight (· + 1)).IsEdgeFriendly := by
  rw [isEdgeFriendly_iff, edgeCount_compRight_add_one, edgeCount_compRight_add_one,
    zmod_two_zero_add_one, zmod_two_one_add_one]
  simpa [and_comm] using (isEdgeFriendly_iff C).mp hC

/-- Graph isomorphisms preserve and reflect edge-friendliness under pullback. -/
theorem pullback_iso_isEdgeFriendly_iff [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') :
    (C.pullback φ.toHom).IsEdgeFriendly ↔ C.IsEdgeFriendly := by
  simp [isEdgeFriendly_iff, edgeCount_pullback_iso]

end EdgeFriendly

section Existence

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For every `k ≤ #G.edgeFinset`, some binary edge labeling has `k` edges labeled `0`. -/
theorem exists_edgeCount_eq_of_le (k : ℕ) (hk : k ≤ #G.edgeFinset) :
    ∃ C : G.EdgeLabeling (ZMod 2), C.edgeCount 0 = k := by
  classical
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hk
  let C : G.EdgeLabeling (ZMod 2) := fun e ↦ if e.val ∈ s then 0 else 1
  refine ⟨C, ?_⟩
  have hedge : (C.labelGraph 0).edgeFinset = s := by
    ext e; rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hm ↦ ⟨SimpleGraph.mem_edgeFinset.mp (hs hm), ?_⟩⟩
      · change (if s(x, y) ∈ s then (0 : ZMod 2) else 1) = 0 at hv
        split_ifs at hv with hm
        · exact hm
        · exact absurd hv zmod_two_zero_ne_one.symm
      · change (if s(x, y) ∈ s then (0 : ZMod 2) else 1) = 0; simp [hm]
  rw [edgeCount_def, hedge, hscard]

/-- For `a + b = #G.edgeFinset` with `|a - b| ≤ 1`, an edge-friendly labeling realizes `(a, b)`. -/
theorem exists_isEdgeFriendly_of_counts {a b : ℕ} (hab : a + b = #G.edgeFinset)
    (hdiff : a ≤ b + 1 ∧ b ≤ a + 1) :
    ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeFriendly ∧ C.edgeCount 0 = a ∧ C.edgeCount 1 = b := by
  obtain ⟨C, hC0⟩ := exists_edgeCount_eq_of_le G a (by omega)
  have hsum := C.edgeCount_zero_add_one
  exact ⟨C, (isEdgeFriendly_iff C).mpr (by omega), hC0, by omega⟩

/-- Every finite simple graph admits an edge-friendly labeling with counts `#G.edgeFinset / 2`
and `(#G.edgeFinset + 1) / 2`. -/
theorem exists_isEdgeFriendly_with_counts :
    ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeFriendly ∧
      C.edgeCount 0 = #G.edgeFinset / 2 ∧ C.edgeCount 1 = (#G.edgeFinset + 1) / 2 :=
  exists_isEdgeFriendly_of_counts G (by omega) (by omega)

/-- Every finite simple graph admits an edge-friendly binary edge labeling. -/
theorem exists_isEdgeFriendly : ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeFriendly :=
  let ⟨C, hC, _⟩ := exists_isEdgeFriendly_with_counts G; ⟨C, hC⟩

end Existence

/-! ### 3. Induced Partial Vertex Labeling and Unlabeled Vertices -/

section InducedVertexLabeling

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype V] [DecidableRel G.Adj]

/-- Majority-color partial vertex labeling `V → Option (ZMod 2)` induced by `C`. -/
def inducedLabel (C : G.EdgeLabeling (ZMod 2)) (v : V) : Option (ZMod 2) :=
  if (C.labelGraph 1).degree v < (C.labelGraph 0).degree v then some 0
  else if (C.labelGraph 0).degree v < (C.labelGraph 1).degree v then some 1 else none

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.inducedLabel`. -/
theorem inducedLabel_def (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.inducedLabel v = if (C.labelGraph 1).degree v < (C.labelGraph 0).degree v then some 0
      else if (C.labelGraph 0).degree v < (C.labelGraph 1).degree v then some 1 else none := rfl

/-- `C.inducedLabel v = some 0` iff `(C.labelGraph 1).degree v < (C.labelGraph 0).degree v`. -/
@[simp] theorem inducedLabel_eq_some_zero_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.inducedLabel v = some 0 ↔ (C.labelGraph 1).degree v < (C.labelGraph 0).degree v := by
  dsimp [inducedLabel]; split_ifs with h1 <;> simp [h1, zmod_two_zero_ne_one.symm]

/-- `C.inducedLabel v = some 1` iff `(C.labelGraph 0).degree v < (C.labelGraph 1).degree v`. -/
@[simp] theorem inducedLabel_eq_some_one_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.inducedLabel v = some 1 ↔ (C.labelGraph 0).degree v < (C.labelGraph 1).degree v := by
  dsimp [inducedLabel]; split_ifs with h1 h2 <;> simp <;> omega

/-- `C.inducedLabel v = some c` iff `C`'s `c`-degree strictly exceeds its `(c + 1)`-degree. -/
theorem inducedLabel_eq_some_iff (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) (v : V) :
    C.inducedLabel v = some c ↔ (C.labelGraph (c + 1)).degree v < (C.labelGraph c).degree v := by
  rcases zmod_two_cases c with rfl | rfl
  · rw [degree_labelGraph_congr C zmod_two_zero_add_one v]; exact C.inducedLabel_eq_some_zero_iff v
  · rw [degree_labelGraph_congr C zmod_two_one_add_one v]; exact C.inducedLabel_eq_some_one_iff v

/-- `C.inducedLabel v = none` iff `(C.labelGraph 0).degree v = (C.labelGraph 1).degree v`. -/
@[simp] theorem inducedLabel_eq_none_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.inducedLabel v = none ↔ (C.labelGraph 0).degree v = (C.labelGraph 1).degree v := by
  dsimp [inducedLabel]; split_ifs with h1 h2 <;> simp <;> omega

/-- Flipping binary edge colors maps the induced vertex label via `Option.map (· + 1)`. -/
theorem inducedLabel_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    (C.compRight (· + 1)).inducedLabel v = (C.inducedLabel v).map (· + 1) := by
  cases h : C.inducedLabel v with
  | none =>
    rw [inducedLabel_eq_none_iff] at h
    rw [Option.map_none, inducedLabel_eq_none_iff, degree_labelGraph_compRight_add_one,
      degree_labelGraph_compRight_add_one, degree_labelGraph_congr C zmod_two_zero_add_one v,
      degree_labelGraph_congr C zmod_two_one_add_one v, h]
  | some c =>
    rw [inducedLabel_eq_some_iff] at h
    rw [Option.map_some, inducedLabel_eq_some_iff, degree_labelGraph_compRight_add_one,
      degree_labelGraph_compRight_add_one,
      degree_labelGraph_congr C (zmod_two_add_one_add_one (c + 1)) v,
      degree_labelGraph_congr C (zmod_two_add_one_add_one c) v]; exact h

/-- Predicate asserting that vertex `v` is unlabeled under `C.inducedLabel`. -/
def IsVertexUnlabeled (C : G.EdgeLabeling (ZMod 2)) (v : V) : Prop := C.inducedLabel v = none

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsVertexUnlabeled`. -/
theorem isVertexUnlabeled_def (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.IsVertexUnlabeled v ↔ C.inducedLabel v = none := Iff.rfl

/-- `C.IsVertexUnlabeled v` iff `(C.labelGraph 0).degree v = (C.labelGraph 1).degree v`. -/
@[simp, grind =] theorem isVertexUnlabeled_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.IsVertexUnlabeled v ↔ (C.labelGraph 0).degree v = (C.labelGraph 1).degree v :=
  C.inducedLabel_eq_none_iff v

/-- Every unlabeled vertex has even degree in `G`. -/
theorem IsVertexUnlabeled.even_degree {C : G.EdgeLabeling (ZMod 2)} {v : V}
    (hv : C.IsVertexUnlabeled v) : Even (G.degree v) := by
  rw [isVertexUnlabeled_iff] at hv; have hsum := C.degree_labelGraph_zero_add_one v
  exact ⟨(C.labelGraph 0).degree v, by omega⟩

/-- At an unlabeled vertex `v`, `G.degree v` equals twice its degree in either label graph. -/
theorem IsVertexUnlabeled.degree_eq_two_mul_labelGraph {C : G.EdgeLabeling (ZMod 2)} {v : V}
    (hv : C.IsVertexUnlabeled v) (c : ZMod 2) : G.degree v = 2 * (C.labelGraph c).degree v := by
  rw [isVertexUnlabeled_iff] at hv; have hsum := C.degree_labelGraph_zero_add_one v
  rcases zmod_two_cases c with rfl | rfl <;> omega

/-- Color-flip preserves vertex unlabeledness. -/
theorem isVertexUnlabeled_compRight_add_one_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    (C.compRight (· + 1)).IsVertexUnlabeled v ↔ C.IsVertexUnlabeled v := by
  rw [isVertexUnlabeled_def, isVertexUnlabeled_def, inducedLabel_compRight_add_one,
    Option.map_eq_none_iff]

/-- Predicate asserting that vertex `v` receives a defined label under `C.inducedLabel`. -/
def IsVertexLabeled (C : G.EdgeLabeling (ZMod 2)) (v : V) : Prop := (C.inducedLabel v).isSome

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsVertexLabeled`. -/
theorem isVertexLabeled_def (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.IsVertexLabeled v ↔ (C.inducedLabel v).isSome := Iff.rfl

/-- `C.IsVertexLabeled v` iff `(C.labelGraph 0).degree v ≠ (C.labelGraph 1).degree v`. -/
@[simp, grind =] theorem isVertexLabeled_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    C.IsVertexLabeled v ↔ (C.labelGraph 0).degree v ≠ (C.labelGraph 1).degree v := by
  rw [isVertexLabeled_def, Option.isSome_iff_ne_none, ne_eq, inducedLabel_eq_none_iff]

/-- A vertex is not unlabeled iff it is labeled. -/
theorem not_isVertexUnlabeled_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    ¬ C.IsVertexUnlabeled v ↔ C.IsVertexLabeled v := by simp

/-- A vertex is not labeled iff it is unlabeled. -/
theorem not_isVertexLabeled_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    ¬ C.IsVertexLabeled v ↔ C.IsVertexUnlabeled v := by simp

/-- Every vertex of odd degree in `G` is labeled under every binary edge labeling. -/
theorem isVertexLabeled_of_odd_degree (C : G.EdgeLabeling (ZMod 2)) {v : V}
    (hv : Odd (G.degree v)) : C.IsVertexLabeled v := by
  rw [← not_isVertexUnlabeled_iff]; exact fun h ↦ (Nat.not_even_iff_odd.mpr hv) h.even_degree

/-- Color-flip preserves vertex labeledness. -/
theorem isVertexLabeled_compRight_add_one_iff (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    (C.compRight (· + 1)).IsVertexLabeled v ↔ C.IsVertexLabeled v := by
  rw [← not_isVertexUnlabeled_iff, ← not_isVertexUnlabeled_iff,
    isVertexUnlabeled_compRight_add_one_iff]

/-- Finset of vertices left unlabeled by `C.inducedLabel`. -/
def unlabeledFinset (C : G.EdgeLabeling (ZMod 2)) : Finset V :=
  Finset.univ.filter fun v ↦ C.inducedLabel v = none

/-- `v ∈ C.unlabeledFinset` iff `C.IsVertexUnlabeled v`. -/
@[simp] theorem mem_unlabeledFinset (C : G.EdgeLabeling (ZMod 2)) (v : V) :
    v ∈ C.unlabeledFinset ↔ C.IsVertexUnlabeled v := by simp [unlabeledFinset, IsVertexUnlabeled]

/-- Number of vertices left unlabeled by `C.inducedLabel`. -/
def unlabeledCount (C : G.EdgeLabeling (ZMod 2)) : ℕ := #C.unlabeledFinset

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.unlabeledCount`. -/
theorem unlabeledCount_def (C : G.EdgeLabeling (ZMod 2)) :
    C.unlabeledCount = #C.unlabeledFinset := rfl

/-- `C.unlabeledCount = 0` iff `C.unlabeledFinset = ∅`. -/
@[simp] theorem unlabeledCount_eq_zero_iff (C : G.EdgeLabeling (ZMod 2)) :
    C.unlabeledCount = 0 ↔ C.unlabeledFinset = ∅ := by rw [unlabeledCount_def, Finset.card_eq_zero]

/-- Finset of vertices receiving induced label `some c`. -/
def vertexLabelFinset (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) : Finset V :=
  Finset.univ.filter fun v ↦ C.inducedLabel v = some c

/-- `v ∈ C.vertexLabelFinset c` iff `C.inducedLabel v = some c`. -/
@[simp] theorem mem_vertexLabelFinset (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) (v : V) :
    v ∈ C.vertexLabelFinset c ↔ C.inducedLabel v = some c := by simp [vertexLabelFinset]

/-- Number of vertices receiving induced label `some c`. -/
def vertexLabelCount (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) : ℕ := #(C.vertexLabelFinset c)

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.vertexLabelCount`. -/
theorem vertexLabelCount_def (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) :
    C.vertexLabelCount c = #(C.vertexLabelFinset c) := rfl

/-- The counts of `0`-labeled, `1`-labeled, and unlabeled vertices sum to `Fintype.card V`. -/
theorem vertexLabelCount_zero_add_one_add_unlabeledCount (C : G.EdgeLabeling (ZMod 2)) :
    C.vertexLabelCount 0 + C.vertexLabelCount 1 + C.unlabeledCount = Fintype.card V := by
  rw [vertexLabelCount_def, vertexLabelCount_def, unlabeledCount_def,
    vertexLabelFinset, vertexLabelFinset, unlabeledFinset]
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases h : C.inducedLabel v with
  | none => simp
  | some c => rcases zmod_two_cases c with rfl | rfl <;> simp [zmod_two_zero_ne_one.symm]

/-- Color-flip preserves the count of unlabeled vertices. -/
theorem unlabeledCount_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) :
    (C.compRight (· + 1)).unlabeledCount = C.unlabeledCount := by
  rw [unlabeledCount_def, unlabeledCount_def]; congr 1; ext v
  simp only [mem_unlabeledFinset, isVertexUnlabeled_compRight_add_one_iff]

/-- Color-flip swaps `vertexLabelCount c` with `vertexLabelCount (c + 1)`. -/
theorem vertexLabelCount_compRight_add_one (C : G.EdgeLabeling (ZMod 2)) (c : ZMod 2) :
    (C.compRight (· + 1)).vertexLabelCount c = C.vertexLabelCount (c + 1) := by
  rw [vertexLabelCount_def, vertexLabelCount_def]; congr 1; ext v
  simp only [mem_vertexLabelFinset, inducedLabel_compRight_add_one]
  cases h : C.inducedLabel v with
  | none => simp
  | some d => simp only [Option.map_some, Option.some.injEq]; exact zmod_two_add_one_eq_iff d c

/-- If every vertex is labeled, the number of unlabeled vertices is `0`. -/
theorem unlabeledCount_eq_zero_of_forall_isVertexLabeled {C : G.EdgeLabeling (ZMod 2)}
    (h : ∀ v : V, C.IsVertexLabeled v) : C.unlabeledCount = 0 := by
  rw [unlabeledCount_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  exact fun v hv ↦ (not_isVertexUnlabeled_iff C v).mpr (h v) ((mem_unlabeledFinset C v).mp hv)

/-- If every vertex is unlabeled, every `vertexLabelCount c` is `0`. -/
theorem vertexLabelCount_eq_zero_of_forall_isVertexUnlabeled {C : G.EdgeLabeling (ZMod 2)}
    (h : ∀ v : V, C.IsVertexUnlabeled v) (c : ZMod 2) : C.vertexLabelCount c = 0 := by
  rw [vertexLabelCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv; rw [mem_vertexLabelFinset] at hv
  have hnone := (isVertexUnlabeled_def C v).mp (h v); rw [hv] at hnone; cases hnone

/-- Graph isomorphisms commute with `inducedLabel` under pullback. -/
theorem inducedLabel_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') (v : V) :
    (C.pullback φ.toHom).inducedLabel v = C.inducedLabel (φ v) := by
  simp only [inducedLabel_def, degree_labelGraph_pullback_iso]

/-- Graph isomorphisms preserve and reflect `IsVertexUnlabeled` under pullback. -/
theorem isVertexUnlabeled_pullback_iso_iff [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') (v : V) :
    (C.pullback φ.toHom).IsVertexUnlabeled v ↔ C.IsVertexUnlabeled (φ v) := by
  rw [isVertexUnlabeled_def, isVertexUnlabeled_def, inducedLabel_pullback_iso]

/-- Graph isomorphisms preserve `unlabeledCount` under pullback. -/
theorem unlabeledCount_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') :
    (C.pullback φ.toHom).unlabeledCount = C.unlabeledCount := by
  rw [unlabeledCount_def, unlabeledCount_def]
  exact card_filter_equiv φ.toEquiv _ _ fun v ↦ by simp [inducedLabel_pullback_iso]

/-- Graph isomorphisms preserve `vertexLabelCount c` under pullback. -/
theorem vertexLabelCount_pullback_iso [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') (c : ZMod 2) :
    (C.pullback φ.toHom).vertexLabelCount c = C.vertexLabelCount c := by
  rw [vertexLabelCount_def, vertexLabelCount_def]
  exact card_filter_equiv φ.toEquiv _ _ fun v ↦ by simp [inducedLabel_pullback_iso]

end InducedVertexLabeling

/-! ### 4. Edge-Balanced and Strongly Edge-Balanced Labelings and Graphs -/

section LabelingBalance

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} [Fintype V] [DecidableRel G.Adj]

/-- `C` is *edge-balanced* if `C.IsEdgeFriendly` and
`Int.natAbs ((C.vertexLabelCount 0 : ℤ) - C.vertexLabelCount 1) ≤ 1`. -/
def IsEdgeBalanced (C : G.EdgeLabeling (ZMod 2)) : Prop :=
  C.IsEdgeFriendly ∧ Int.natAbs ((C.vertexLabelCount 0 : ℤ) - C.vertexLabelCount 1) ≤ 1

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsEdgeBalanced`. -/
theorem isEdgeBalanced_def (C : G.EdgeLabeling (ZMod 2)) : C.IsEdgeBalanced ↔
    C.IsEdgeFriendly ∧ Int.natAbs ((C.vertexLabelCount 0 : ℤ) - C.vertexLabelCount 1) ≤ 1 := Iff.rfl

/-- Natural-number characterization of `SimpleGraph.EdgeLabeling.IsEdgeBalanced`. -/
@[simp, grind =] theorem isEdgeBalanced_iff (C : G.EdgeLabeling (ZMod 2)) :
    C.IsEdgeBalanced ↔ C.IsEdgeFriendly ∧
      C.vertexLabelCount 0 ≤ C.vertexLabelCount 1 + 1 ∧
      C.vertexLabelCount 1 ≤ C.vertexLabelCount 0 + 1 := by
  dsimp [IsEdgeBalanced]; refine ⟨fun ⟨hf, _⟩ ↦ ⟨hf, by omega⟩, fun ⟨hf, _, _⟩ ↦ ⟨hf, by omega⟩⟩

/-- Every edge-balanced labeling is edge-friendly. -/
theorem IsEdgeBalanced.isEdgeFriendly {C : G.EdgeLabeling (ZMod 2)} (hC : C.IsEdgeBalanced) :
    C.IsEdgeFriendly := hC.1

/-- Color-flip preserves `EdgeLabeling.IsEdgeBalanced`. -/
theorem IsEdgeBalanced.compRight_add_one {C : G.EdgeLabeling (ZMod 2)} (hC : C.IsEdgeBalanced) :
    (C.compRight (· + 1)).IsEdgeBalanced := by
  rcases (isEdgeBalanced_iff C).mp hC with ⟨hf, h0, h1⟩
  rw [isEdgeBalanced_iff, vertexLabelCount_compRight_add_one, vertexLabelCount_compRight_add_one,
    zmod_two_zero_add_one, zmod_two_one_add_one]
  exact ⟨hf.compRight_add_one, h1, h0⟩

/-- Graph isomorphisms preserve and reflect `EdgeLabeling.IsEdgeBalanced` under pullback. -/
theorem pullback_iso_isEdgeBalanced_iff [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') :
    (C.pullback φ.toHom).IsEdgeBalanced ↔ C.IsEdgeBalanced := by
  simp only [isEdgeBalanced_iff, pullback_iso_isEdgeFriendly_iff, vertexLabelCount_pullback_iso]

/-- `C` is *strongly edge-balanced* if `C.edgeCount 0 = C.edgeCount 1` and
`C.vertexLabelCount 0 = C.vertexLabelCount 1`. -/
def IsStronglyEdgeBalanced (C : G.EdgeLabeling (ZMod 2)) : Prop :=
  C.edgeCount 0 = C.edgeCount 1 ∧ C.vertexLabelCount 0 = C.vertexLabelCount 1

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsStronglyEdgeBalanced`. -/
theorem isStronglyEdgeBalanced_def (C : G.EdgeLabeling (ZMod 2)) : C.IsStronglyEdgeBalanced ↔
    C.edgeCount 0 = C.edgeCount 1 ∧ C.vertexLabelCount 0 = C.vertexLabelCount 1 := Iff.rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.IsStronglyEdgeBalanced`. -/
@[simp, grind =] theorem isStronglyEdgeBalanced_iff (C : G.EdgeLabeling (ZMod 2)) :
    C.IsStronglyEdgeBalanced ↔
      C.edgeCount 0 = C.edgeCount 1 ∧ C.vertexLabelCount 0 = C.vertexLabelCount 1 := Iff.rfl

/-- Every strongly edge-balanced labeling is edge-friendly. -/
theorem IsStronglyEdgeBalanced.isEdgeFriendly {C : G.EdgeLabeling (ZMod 2)}
    (hC : C.IsStronglyEdgeBalanced) : C.IsEdgeFriendly := by rw [isEdgeFriendly_iff, hC.1]; omega

/-- Every strongly edge-balanced labeling is edge-balanced. -/
theorem IsStronglyEdgeBalanced.isEdgeBalanced {C : G.EdgeLabeling (ZMod 2)}
    (hC : C.IsStronglyEdgeBalanced) : C.IsEdgeBalanced := by
  rw [isEdgeBalanced_iff, hC.2]; exact ⟨hC.isEdgeFriendly, Nat.le_succ _, Nat.le_succ _⟩

/-- Color-flip preserves `EdgeLabeling.IsStronglyEdgeBalanced`. -/
theorem IsStronglyEdgeBalanced.compRight_add_one {C : G.EdgeLabeling (ZMod 2)}
    (hC : C.IsStronglyEdgeBalanced) : (C.compRight (· + 1)).IsStronglyEdgeBalanced := by
  rw [isStronglyEdgeBalanced_iff, edgeCount_compRight_add_one, edgeCount_compRight_add_one,
    vertexLabelCount_compRight_add_one, vertexLabelCount_compRight_add_one,
    zmod_two_zero_add_one, zmod_two_one_add_one]
  exact ⟨hC.1.symm, hC.2.symm⟩

/-- Graph isomorphisms preserve and reflect `EdgeLabeling.IsStronglyEdgeBalanced`. -/
theorem pullback_iso_isStronglyEdgeBalanced_iff [Fintype V'] [DecidableRel G'.Adj]
    (C : G'.EdgeLabeling (ZMod 2)) (φ : G ≃g G') :
    (C.pullback φ.toHom).IsStronglyEdgeBalanced ↔ C.IsStronglyEdgeBalanced := by
  simp [isStronglyEdgeBalanced_iff, edgeCount_pullback_iso, vertexLabelCount_pullback_iso]

end LabelingBalance

section StarGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma starGraph_leaf_labelGraph_degree {r v : V} (hv : v ≠ r)
    (C : (starGraph r).EdgeLabeling (ZMod 2)) (k : ZMod 2) :
    (C.labelGraph k).degree v =
      if C.get r v (starGraph_center_adj hv.symm) = k then 1 else 0 := by
  have hsum : (C.labelGraph k).degree v + (C.labelGraph (k + 1)).degree v = 1 :=
    (C.degree_labelGraph_add_compl k v).trans (degree_starGraph_of_ne_center hv)
  have hr_mem : ∀ c : ZMod 2,
      r ∈ (C.labelGraph c).neighborFinset v ↔ C.get r v (starGraph_center_adj hv.symm) = c :=
    fun c ↦ by
      rw [mem_neighborFinset_labelGraph]
      exact ⟨fun ⟨_, hc⟩ ↦ by rw [← hc, EdgeLabeling.get_comm],
        fun hc ↦ ⟨starGraph_center_adj' hv.symm, by rw [EdgeLabeling.get_comm]; exact hc⟩⟩
  split_ifs with hget
  · have hpos : 0 < (C.labelGraph k).degree v := Finset.card_pos.mpr ⟨r, (hr_mem k).mpr hget⟩; omega
  · have hget' := (zmod_two_eq_or_add_one _ k).resolve_left hget
    have hpos : 0 < (C.labelGraph (k + 1)).degree v :=
      Finset.card_pos.mpr ⟨r, (hr_mem (k + 1)).mpr hget'⟩; omega

private lemma card_eq_sum_ite_univ (s : Finset V) : #s = ∑ v : V, if v ∈ s then 1 else 0 := by
  simp [Finset.sum_ite_mem]

private lemma degree_labelGraph_starGraph_center_eq_sum_erase (r : V)
    (C : (starGraph r).EdgeLabeling (ZMod 2)) (k : ZMod 2) :
    (C.labelGraph k).degree r =
      ∑ v ∈ Finset.univ.erase r, if v ∈ (C.labelGraph k).neighborFinset r then 1 else 0 := by
  rw [← (C.labelGraph k).card_neighborFinset_eq_degree, card_eq_sum_ite_univ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  simp [C.notMem_neighborFinset_labelGraph_self k r]

/-- On `starGraph r`, `C.edgeCount k` equals `(C.labelGraph k).degree r`. -/
theorem edgeCount_starGraph (r : V) (C : (starGraph r).EdgeLabeling (ZMod 2)) (k : ZMod 2) :
    C.edgeCount k = (C.labelGraph k).degree r := by
  have hsum := C.sum_degree_labelGraph_eq_two_mul_edgeCount k
  have hsplit : ∑ v : V, (C.labelGraph k).degree v =
      (C.labelGraph k).degree r + ∑ v ∈ Finset.univ.erase r, (C.labelGraph k).degree v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ (C.labelGraph k).degree v) (Finset.mem_univ r)).symm
  have hleaves : ∑ v ∈ Finset.univ.erase r, (C.labelGraph k).degree v =
      (C.labelGraph k).degree r := by
    rw [degree_labelGraph_starGraph_center_eq_sum_erase]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : v ≠ r := (Finset.mem_erase.mp hv).1
    rw [starGraph_leaf_labelGraph_degree hne C k]
    exact if_congr ⟨fun hc ↦ (mem_neighborFinset_labelGraph C k v r).mpr
        ⟨starGraph_center_adj hne.symm, hc⟩,
      fun hm ↦ ((mem_neighborFinset_labelGraph C k v r).mp hm).2⟩ rfl rfl
  omega

/-- On `starGraph r`, `C.vertexLabelCount c` equals `C.edgeCount c` plus `1` iff the center `r`
receives induced label `some c`. -/
theorem vertexLabelCount_starGraph (r : V) (C : (starGraph r).EdgeLabeling (ZMod 2))
    (c : ZMod 2) :
    C.vertexLabelCount c = C.edgeCount c + if C.inducedLabel r = some c then 1 else 0 := by
  have hleaf : ∀ v ∈ Finset.univ.erase r,
      v ∈ C.vertexLabelFinset c ↔ v ∈ (C.labelGraph c).neighborFinset r := fun v hv ↦ by
    have hne : v ≠ r := (Finset.mem_erase.mp hv).1
    rw [mem_vertexLabelFinset, inducedLabel_eq_some_iff, mem_neighborFinset_labelGraph,
      starGraph_leaf_labelGraph_degree hne C c, starGraph_leaf_labelGraph_degree hne C (c + 1)]
    refine ⟨fun hlt ↦ ?_, fun ⟨_, hc⟩ ↦ by simp [hc]⟩
    by_cases hc : C.get r v (starGraph_center_adj hne.symm) = c
    · exact ⟨starGraph_center_adj hne.symm, hc⟩
    · have hcc := (zmod_two_eq_or_add_one _ c).resolve_left hc; simp [hcc] at hlt
  rw [vertexLabelCount_def, card_eq_sum_ite_univ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), edgeCount_starGraph,
    degree_labelGraph_starGraph_center_eq_sum_erase, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun v hv ↦ if_congr (hleaf v hv) rfl rfl
  · simp [mem_vertexLabelFinset]

end StarGraph

end EdgeLabeling

/-! ### Graph-Level Edge-Balance and Strong Edge-Balance -/

section GraphBalance

variable {V W : Type*}

/-- A finite simple graph `G` is *edge-balanced* if it admits an edge-balanced binary labeling. -/
def IsEdgeBalanced [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeBalanced

/-- Definitional expansion of `SimpleGraph.IsEdgeBalanced`. -/
theorem isEdgeBalanced_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeBalanced ↔ ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeBalanced := Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeBalanced`. -/
@[simp, grind =] theorem isEdgeBalanced_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeBalanced ↔ ∃ C : G.EdgeLabeling (ZMod 2), C.IsEdgeBalanced := Iff.rfl

/-- A finite simple graph `G` is *strongly edge-balanced* if it admits a strongly edge-balanced
binary edge labeling. -/
def IsStronglyEdgeBalanced [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C : G.EdgeLabeling (ZMod 2), C.IsStronglyEdgeBalanced

/-- Definitional expansion of `SimpleGraph.IsStronglyEdgeBalanced`. -/
theorem isStronglyEdgeBalanced_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsStronglyEdgeBalanced ↔ ∃ C : G.EdgeLabeling (ZMod 2), C.IsStronglyEdgeBalanced := Iff.rfl

/-- Characterization of `SimpleGraph.IsStronglyEdgeBalanced`. -/
@[simp, grind =] theorem isStronglyEdgeBalanced_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsStronglyEdgeBalanced ↔ ∃ C : G.EdgeLabeling (ZMod 2), C.IsStronglyEdgeBalanced := Iff.rfl

/-- Every strongly edge-balanced finite simple graph is edge-balanced. -/
theorem IsStronglyEdgeBalanced.isEdgeBalanced [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsStronglyEdgeBalanced) : G.IsEdgeBalanced := let ⟨C, hC⟩ := hG; ⟨C, hC.isEdgeBalanced⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsEdgeBalanced`. -/
theorem Iso.isEdgeBalanced_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') :
    G.IsEdgeBalanced ↔ G'.IsEdgeBalanced :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.symm.toHom,
      (EdgeLabeling.pullback_iso_isEdgeBalanced_iff C φ.symm).mpr hC⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.toHom,
      (EdgeLabeling.pullback_iso_isEdgeBalanced_iff C φ).mpr hC⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsStronglyEdgeBalanced`. -/
theorem Iso.isStronglyEdgeBalanced_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') :
    G.IsStronglyEdgeBalanced ↔ G'.IsStronglyEdgeBalanced :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.symm.toHom,
      (EdgeLabeling.pullback_iso_isStronglyEdgeBalanced_iff C φ.symm).mpr hC⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.toHom,
      (EdgeLabeling.pullback_iso_isStronglyEdgeBalanced_iff C φ).mpr hC⟩⟩

/-- No finite simple graph with an odd number of edges is strongly edge-balanced. -/
theorem not_isStronglyEdgeBalanced_of_odd_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hodd : Odd #G.edgeFinset) : ¬ G.IsStronglyEdgeBalanced := by
  rintro ⟨C, hC⟩; have hsum := C.edgeCount_zero_add_one; have heq := hC.1
  rcases hodd with ⟨k, hk⟩; omega

/-- No even-order star graph `starGraph r` (`Even (Fintype.card V)`) is edge-balanced. -/
theorem not_isEdgeBalanced_starGraph_of_even_card [Fintype V] [DecidableEq V] (r : V)
    (heven : Even (Fintype.card V)) : ¬ (starGraph r).IsEdgeBalanced := by
  rintro ⟨C, hC⟩
  have hedge : #(starGraph r).edgeFinset = Fintype.card V - 1 := by
    have ht := (isTree_starGraph r).card_edgeFinset; omega
  have hsum := C.edgeCount_zero_add_one.trans hedge
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases heven with ⟨m, hm⟩
  have hf := (EdgeLabeling.isEdgeFriendly_iff C).mp hC.isEdgeFriendly
  have hbal := (EdgeLabeling.isEdgeBalanced_iff C).mp hC
  have hv0 := EdgeLabeling.vertexLabelCount_starGraph r C 0
  have hv1 := EdgeLabeling.vertexLabelCount_starGraph r C 1
  have hdeg0 := EdgeLabeling.edgeCount_starGraph r C 0
  have hdeg1 := EdgeLabeling.edgeCount_starGraph r C 1
  rcases Nat.lt_trichotomy (C.edgeCount 0) (C.edgeCount 1) with hlt | heq | hgt
  · rw [(EdgeLabeling.inducedLabel_eq_some_one_iff C r).mpr (by omega)] at hv0 hv1
    simp [zmod_two_zero_ne_one.symm] at hv0 hv1; omega
  · omega
  · rw [(EdgeLabeling.inducedLabel_eq_some_zero_iff C r).mpr (by omega)] at hv0 hv1
    simp at hv0 hv1; omega

end GraphBalance

/-! ### 5. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Alternating binary edge labeling on `pathGraph 3`: `0` on `{0, 1}` and `1` on `{1, 2}`. -/
def pathGraph3AltLabeling : (pathGraph 3).EdgeLabeling (ZMod 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if min u v = 0 then 0 else 1) (fun u v _ ↦ by simp [min_comm])

/-- Value of `pathGraph3AltLabeling` on an edge `(u, v)`. -/
@[simp] theorem pathGraph3AltLabeling_get {u v : Fin 3} (h : (pathGraph 3).Adj u v) :
    pathGraph3AltLabeling.get u v h = if min u v = 0 then 0 else 1 := rfl

/-- `pathGraph3AltLabeling` is strongly edge-balanced, leaving `1` unlabeled and `0, 2` labeled. -/
theorem pathGraph3AltLabeling_isStronglyEdgeBalanced :
    Nontrivial (Fin 3) ∧ pathGraph3AltLabeling.IsStronglyEdgeBalanced ∧
      pathGraph3AltLabeling.IsEdgeBalanced ∧ pathGraph3AltLabeling.IsEdgeFriendly ∧
      pathGraph3AltLabeling.IsVertexUnlabeled 1 ∧ pathGraph3AltLabeling.IsVertexLabeled 0 ∧
      pathGraph3AltLabeling.IsVertexLabeled 2 := by
  have he0 : pathGraph3AltLabeling.edgeCount 0 = 1 := by rw [EdgeLabeling.edgeCount_def]; decide
  have he1 : pathGraph3AltLabeling.edgeCount 1 = 1 := by rw [EdgeLabeling.edgeCount_def]; decide
  have hv0 : pathGraph3AltLabeling.vertexLabelCount 0 = 1 := by
    rw [EdgeLabeling.vertexLabelCount_def, EdgeLabeling.vertexLabelFinset]; decide
  have hv1 : pathGraph3AltLabeling.vertexLabelCount 1 = 1 := by
    rw [EdgeLabeling.vertexLabelCount_def, EdgeLabeling.vertexLabelFinset]; decide
  have hstrong : pathGraph3AltLabeling.IsStronglyEdgeBalanced :=
    ⟨he0.trans he1.symm, hv0.trans hv1.symm⟩
  refine ⟨inferInstance, hstrong, hstrong.isEdgeBalanced, hstrong.isEdgeFriendly, ?_⟩
  simp only [EdgeLabeling.isVertexUnlabeled_iff, EdgeLabeling.isVertexLabeled_iff]; decide

/-- Positive `[Nontrivial]` graph witness: `pathGraph 3` is strongly edge-balanced. -/
theorem isStronglyEdgeBalanced_pathGraph_three :
    Nontrivial (Fin 3) ∧ (pathGraph 3).IsStronglyEdgeBalanced :=
  ⟨inferInstance, ⟨pathGraph3AltLabeling, pathGraph3AltLabeling_isStronglyEdgeBalanced.2.1⟩⟩

/-- Positive `[Nontrivial]` graph witness: `pathGraph 3` is edge-balanced. -/
theorem isEdgeBalanced_pathGraph_three : Nontrivial (Fin 3) ∧ (pathGraph 3).IsEdgeBalanced :=
  ⟨inferInstance, isStronglyEdgeBalanced_pathGraph_three.2.isEdgeBalanced⟩

/-- Negative `[Nontrivial]` witness: constant-`0` on `(⊤ : SimpleGraph (Fin 4))` fails all
three balance predicates. -/
theorem not_isEdgeFriendly_top_fin_four_const_zero :
    Nontrivial (Fin 4) ∧ ∃ C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (ZMod 2),
      ¬ C.IsEdgeFriendly ∧ ¬ C.IsEdgeBalanced ∧ ¬ C.IsStronglyEdgeBalanced := by
  let C : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (ZMod 2) := fun _ ↦ 0
  have he0 : C.edgeCount 0 = 6 := by rw [EdgeLabeling.edgeCount_def]; decide
  have he1 : C.edgeCount 1 = 0 := by rw [EdgeLabeling.edgeCount_def]; decide
  have hnotf : ¬ C.IsEdgeFriendly := by rw [EdgeLabeling.isEdgeFriendly_iff, he0, he1]; omega
  refine ⟨inferInstance, C, hnotf, fun h ↦ hnotf h.isEdgeFriendly, fun h ↦ hnotf h.isEdgeFriendly⟩

/-- Negative `[Nontrivial]` graph witness: `(⊤ : SimpleGraph (Fin 2))` is not strongly
edge-balanced. -/
theorem not_isStronglyEdgeBalanced_top_fin_two :
    Nontrivial (Fin 2) ∧ ¬ (⊤ : SimpleGraph (Fin 2)).IsStronglyEdgeBalanced :=
  ⟨inferInstance, not_isStronglyEdgeBalanced_of_odd_card_edgeFinset (by decide)⟩

/-- Negative `[Nontrivial]` graph witness: `starGraph (0 : Fin 4)` is not edge-balanced. -/
theorem not_isEdgeBalanced_starGraph_fin_four :
    Nontrivial (Fin 4) ∧ ¬ (starGraph (0 : Fin 4)).IsEdgeBalanced :=
  ⟨inferInstance, not_isEdgeBalanced_starGraph_of_even_card 0 (by decide)⟩

/-- Active `[Nontrivial]` separation witness: `starGraph (0 : Fin 4)` admits an edge-friendly
labeling that is not edge-balanced. -/
theorem exists_isEdgeFriendly_not_isEdgeBalanced_starGraph_fin_four :
    Nontrivial (Fin 4) ∧ ∃ C : (starGraph (0 : Fin 4)).EdgeLabeling (ZMod 2),
      C.IsEdgeFriendly ∧ ¬ C.IsEdgeBalanced := by
  let C : (starGraph (0 : Fin 4)).EdgeLabeling (ZMod 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u = 3 ∨ v = 3 then 1 else 0) (fun u v _ ↦ by simp [or_comm])
  have he0 : C.edgeCount 0 = 2 := by rw [EdgeLabeling.edgeCount_def]; decide
  have he1 : C.edgeCount 1 = 1 := by rw [EdgeLabeling.edgeCount_def]; decide
  have hfriend : C.IsEdgeFriendly := by rw [EdgeLabeling.isEdgeFriendly_iff, he0, he1]; omega
  exact ⟨inferInstance, C, hfriend, fun hC ↦ not_isEdgeBalanced_starGraph_fin_four.2 ⟨C, hC⟩⟩

end Witnesses

end SimpleGraph
