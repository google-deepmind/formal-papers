module

public import PaperLib.Combinatorics.RandomHypergraph.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Positivity

/-!
# Weighted Uniform Hypergraph Matching Polynomials and Barvinok's Zero-Free Bound

This module extends `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`) with the
finite matching set `matchings`, vertex deletion `deleteVertices`, weighted matching evaluations
`matchingEval`, univariate matching polynomials `matchingPoly`, the vertex-deletion recurrence,
Barvinok's complex zero-free region and logarithmic-derivative ratio bound (A. Barvinok,
*Combinatorics and Complexity of Partition Functions*), zero-free disk
corollaries for `matchingPoly`, and concrete benchmark and sharpness witnesses on `Fin 2`, `Fin 3`,
and `Fin d`.

## Main declarations

- `TauCeti.UniformHypergraph.instDecidableIsMatching`, `TauCeti.UniformHypergraph.matchings`,
  `TauCeti.UniformHypergraph.mem_matchings_iff`,
  `TauCeti.UniformHypergraph.isMatching_iff_pairwise`: decidability, `Finset` enumeration, and
  pairwise-disjoint characterization of hypergraph matchings (extending
  `TauCeti.UniformHypergraph.IsMatching`).
- `TauCeti.UniformHypergraph.deleteVertices`, `TauCeti.UniformHypergraph.edges_deleteVertices`,
  `TauCeti.UniformHypergraph.mem_deleteVertices_edges_iff`,
  `TauCeti.UniformHypergraph.deleteVertices_eq_induce_compl`,
  `TauCeti.UniformHypergraph.incEdges_deleteVertices_subset`: vertex deletion `H - S` on
  `UniformHypergraph d V` and its edge/incident-edge algebra.
- `TauCeti.UniformHypergraph.matchingEval`, `TauCeti.UniformHypergraph.matchingPoly`,
  `TauCeti.UniformHypergraph.eval_matchingPoly`, `TauCeti.UniformHypergraph.coeff_matchingPoly`,
  `TauCeti.UniformHypergraph.sum_matchings_eq_deleteVertices_add_sum_incEdges`,
  `TauCeti.UniformHypergraph.matchingEval_eq_deleteVertices_add_sum_incEdges`,
  `TauCeti.UniformHypergraph.matchingPoly_eq_deleteVertices_add_X_mul_sum_incEdges`,
  `TauCeti.UniformHypergraph.Iso.matchingPoly_eq`: weighted matching evaluations, univariate
  matching polynomials, vertex-deletion recurrences, degree bounds, and isomorphism invariance.
- `TauCeti.UniformHypergraph.matchingEval_ne_zero_and_norm_one_sub_div_le`,
  `TauCeti.UniformHypergraph.matchingEval_ne_zero`,
  `TauCeti.UniformHypergraph.norm_one_sub_matchingEval_deleteVertices_le`,
  `TauCeti.UniformHypergraph.matchingEval_ne_zero_of_finite`,
  `TauCeti.UniformHypergraph.norm_one_sub_matchingEval_deleteVertices_le_of_finite`,
  `TauCeti.UniformHypergraph.eval_matchingPoly_ne_zero`,
  `TauCeti.UniformHypergraph.eval_matchingPoly_ne_zero_of_finite`,
  `TauCeti.UniformHypergraph.eval_matchingPoly_one_ne_zero`: Barvinok's zero-free theorem,
  inductive vertex-deletion ratio bound `‖1 - P(H - v; w) / P(H; w)‖ ≤ 1 / (d - 1)`, and
  complex zero-free disk corollaries for `matchingPoly`.
- `TauCeti.UniformHypergraph.matchingPoly_complete_two_fin_two`,
  `TauCeti.UniformHypergraph.matchingPoly_complete_two_fin_three`,
  `TauCeti.UniformHypergraph.complete_matchingEval_neg_one_eq_zero`: concrete witnesses on
  `Fin 2` and `Fin 3` and general `d ≥ 2` threshold sharpness.

## References

* Alexander Barvinok, *Approximating permanents and hafnians*, arXiv:1601.07518 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Matchings finset and decidability -/

section MatchingsFinset

variable {d : ℕ} {U V : Type*}

/-- Characterization of `H.IsMatching M` using `Set.Pairwise Disjoint`. -/
lemma isMatching_iff_pairwise {H : UniformHypergraph d V} {M : Finset (Finset V)} :
    H.IsMatching M ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).Pairwise Disjoint :=
  isMatching_iff

/-- Explicit `Finset`-element characterization of `H.IsMatching M`. -/
lemma isMatching_iff_forall {H : UniformHypergraph d V} {M : Finset (Finset V)} :
    H.IsMatching M ↔
      M ⊆ H.edges ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
  rw [isMatching_iff_pairwise, Set.Pairwise]
  simp only [mem_coe]

/-- A singleton edge set `{e}` is a matching of `H` if and only if `e ∈ H.edges`. -/
@[scoped simp] lemma isMatching_singleton_iff {H : UniformHypergraph d V}
    {e : Finset V} : H.IsMatching {e} ↔ e ∈ H.edges := by
  simp [isMatching_iff_pairwise]

/-- Characterization of when `insert e M` is a matching of `H`. -/
lemma isMatching_insert_iff [DecidableEq V] {H : UniformHypergraph d V} {e : Finset V}
    {M : Finset (Finset V)} :
    H.IsMatching (insert e M) ↔
      e ∈ H.edges ∧ H.IsMatching M ∧ ∀ e' ∈ M, e ≠ e' → Disjoint e e' := by
  rw [isMatching_iff_pairwise, isMatching_iff_pairwise, coe_insert, insert_subset_iff,
    Set.pairwise_insert_of_symm]
  simp only [mem_coe]
  tauto

/-- Characterization of `H.IsMatching (insert e M)` when `e ∉ M`. -/
lemma isMatching_insert_of_notMem [DecidableEq V] {H : UniformHypergraph d V} {e : Finset V}
    {M : Finset (Finset V)} (heM : e ∉ M) :
    H.IsMatching (insert e M) ↔ e ∈ H.edges ∧ H.IsMatching M ∧ ∀ e' ∈ M, Disjoint e e' := by
  rw [isMatching_insert_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun e' he' ↦ ?_
  have hne : e ≠ e' := fun h ↦ heM (h ▸ he')
  simp [hne]

/-- Decidability of `H.IsMatching` under `[DecidableEq V]`. -/
scoped instance instDecidableIsMatching [DecidableEq V] (H : UniformHypergraph d V) :
    DecidablePred H.IsMatching :=
  fun _ ↦ decidable_of_iff' _ isMatching_iff_forall

/-- The finite set of all matchings of a `d`-uniform hypergraph `H`. -/
def matchings [DecidableEq V] (H : UniformHypergraph d V) : Finset (Finset (Finset V)) :=
  H.edges.powerset.filter H.IsMatching

/-- Definitional unfolding of `H.matchings`. -/
lemma matchings_def [DecidableEq V] (H : UniformHypergraph d V) :
    H.matchings = H.edges.powerset.filter H.IsMatching := by rfl

/-- Membership characterization of `H.matchings`. -/
@[simp, grind =] lemma mem_matchings_iff [DecidableEq V] {H : UniformHypergraph d V}
    {M : Finset (Finset V)} : M ∈ H.matchings ↔ H.IsMatching M := by
  rw [matchings_def, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isMatching_iff.mp h).1, h⟩⟩

/-- The empty matching belongs to `H.matchings`. -/
lemma empty_mem_matchings [DecidableEq V] (H : UniformHypergraph d V) :
    ∅ ∈ H.matchings :=
  mem_matchings_iff.mpr (isMatching_empty H)

/-- When `H` has no hyperedges, its only matching is `∅`. -/
lemma matchings_of_edges_eq_empty [DecidableEq V] {H : UniformHypergraph d V}
    (hH : H.edges = ∅) : H.matchings = {∅} := by
  ext M
  simp only [mem_matchings_iff, mem_singleton, isMatching_iff_pairwise, hH, subset_empty]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, coe_empty]; exact Set.pairwise_empty _⟩⟩

/-- The empty `d`-uniform hypergraph has unique matching `∅`. -/
@[simp] lemma matchings_empty [DecidableEq V] : (empty d V).matchings = {∅} :=
  matchings_of_edges_eq_empty edges_empty

/-- Inclusion of hyperedge sets induces inclusion of matching finsets. -/
lemma matchings_mono [DecidableEq V] {H₁ H₂ : UniformHypergraph d V}
    (h : H₁.edges ⊆ H₂.edges) : H₁.matchings ⊆ H₂.matchings := fun _ hM ↦
  mem_matchings_iff.mpr ((mem_matchings_iff.mp hM).mono h)

/-- A single-edge hypergraph `{e}` has exactly two matchings: `∅` and `{e}`. -/
lemma matchings_of_edges_eq_singleton [DecidableEq V] {H : UniformHypergraph d V}
    {e : Finset V} (hH : H.edges = {e}) : H.matchings = {∅, {e}} := by
  ext M
  rw [mem_matchings_iff, isMatching_iff_pairwise, hH, subset_singleton_iff, mem_insert,
    mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, by simp⟩
  · rw [coe_singleton]; exact ⟨Or.inr rfl, Set.pairwise_singleton _ _⟩

/-- Pushing forward `F` along `φ : U ≃ V` pushes `F.matchings` forward via `Finset.map`. -/
lemma matchings_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (F : UniformHypergraph d U) :
    (F.mapEquiv φ).matchings =
      F.matchings.map
        (Finset.mapEmbedding (Finset.mapEmbedding φ.toEmbedding).toEmbedding).toEmbedding := by
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  let embInv : Finset V ↪ Finset U := (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  ext M'
  rw [mem_matchings_iff, mem_map]
  refine ⟨fun hM' ↦ ?_, ?_⟩
  · have hsub : M'.map embInv ⊆ F.edges := fun e he ↦ by
      rcases mem_map.mp he with ⟨e', he', rfl⟩
      exact mem_mapEquiv_edges_iff.mp ((isMatching_iff.mp hM').1 he')
    have hback : (M'.map embInv).map emb = M' := by
      ext e'
      simp only [mem_map]
      refine ⟨?_, fun he' ↦ ⟨embInv e', ⟨e', he', rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
        have hEq : emb (embInv e₀) = e₀ := by ext v; simp [emb, embInv]
        rwa [hEq]
      · ext v; simp [emb, embInv]
    have hM : F.IsMatching (M'.map embInv) :=
      (isMatching_map_mapEquiv_iff φ F (M'.map embInv)).mp (hback.symm ▸ hM')
    exact ⟨M'.map embInv, mem_matchings_iff.mpr hM, hback⟩
  · rintro ⟨M, hM, rfl⟩
    exact (isMatching_map_mapEquiv_iff φ F M).mpr (mem_matchings_iff.mp hM)

end MatchingsFinset

/-! ### 2. Vertex deletion on `UniformHypergraph` -/

section DeleteVertices

variable {d : ℕ} {U V : Type*}

/-- Vertex deletion `H.deleteVertices S` (`H - S`) removes all hyperedges meeting `S`, keeping the
ambient vertex type `V` unchanged so subhypergraphs require no type coercions. -/
def deleteVertices [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) :
    UniformHypergraph d V where
  edges := H.edges.filter (Disjoint · S)
  edge_card e he := by exact H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `H.deleteVertices S`. -/
lemma deleteVertices_def [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) :
    H.deleteVertices S =
      ⟨H.edges.filter (Disjoint · S), fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := rfl

/-- The hyperedge finset of `H.deleteVertices S` is `H.edges.filter (Disjoint · S)`. -/
@[simp] lemma edges_deleteVertices [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) :
    (H.deleteVertices S).edges = H.edges.filter (Disjoint · S) := rfl

/-- Membership characterization of `(H.deleteVertices S).edges`. -/
@[grind =] lemma mem_deleteVertices_edges_iff [DecidableEq V] {H : UniformHypergraph d V}
    {S e : Finset V} : e ∈ (H.deleteVertices S).edges ↔ e ∈ H.edges ∧ Disjoint e S := by
  rw [edges_deleteVertices, mem_filter]

/-- Deleting the empty vertex set leaves `H` unchanged. -/
@[simp] lemma deleteVertices_empty [DecidableEq V] (H : UniformHypergraph d V) :
    H.deleteVertices ∅ = H := by ext e; simp

/-- Iterated vertex deletion is union of deleted vertex sets:
`(H.deleteVertices S).deleteVertices T = H.deleteVertices (S ∪ T)`. -/
@[simp, grind =] lemma deleteVertices_deleteVertices [DecidableEq V] (H : UniformHypergraph d V)
    (S T : Finset V) :
    (H.deleteVertices S).deleteVertices T = H.deleteVertices (S ∪ T) := by
  ext e; simp only [mem_deleteVertices_edges_iff, disjoint_union_right, and_assoc]

/-- Vertex deletions commute:
`(H.deleteVertices S).deleteVertices T = (H.deleteVertices T).deleteVertices S`. -/
lemma deleteVertices_comm [DecidableEq V] (H : UniformHypergraph d V) (S T : Finset V) :
    (H.deleteVertices S).deleteVertices T = (H.deleteVertices T).deleteVertices S := by
  rw [deleteVertices_deleteVertices, union_comm, deleteVertices_deleteVertices]

/-- Every hyperedge of `H.deleteVertices S` is a hyperedge of `H`. -/
lemma deleteVertices_edges_subset [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) :
    (H.deleteVertices S).edges ⊆ H.edges := by
  rw [edges_deleteVertices]; exact filter_subset _ _

/-- On a finite vertex type, `H.deleteVertices S` coincides with `H.induce Sᶜ`. -/
lemma deleteVertices_eq_induce_compl [DecidableEq V] [Fintype V] (H : UniformHypergraph d V)
    (S : Finset V) : H.deleteVertices S = H.induce Sᶜ := by
  ext e; simp only [mem_deleteVertices_edges_iff, mem_induce_edges_iff,
    subset_compl_iff_disjoint_right]

/-- Deleting `T` from `H.induce S` agrees with inducing on `S \ T`. -/
lemma induce_deleteVertices [DecidableEq V] (H : UniformHypergraph d V) (S T : Finset V) :
    (H.induce S).deleteVertices T = H.induce (S \ T) := by
  ext e; simp only [mem_deleteVertices_edges_iff, mem_induce_edges_iff, subset_sdiff, and_assoc]

/-- Inducing `H.deleteVertices T` on `S` agrees with inducing on `S \ T`. -/
lemma deleteVertices_induce [DecidableEq V] (H : UniformHypergraph d V) (S T : Finset V) :
    (H.deleteVertices T).induce S = H.induce (S \ T) := by
  ext e; simp only [mem_induce_edges_iff, mem_deleteVertices_edges_iff, subset_sdiff]; tauto

/-- If all hyperedges of `H` lie in `S`, then all hyperedges of `H.deleteVertices T` lie in
`S \ T`. -/
lemma edges_deleteVertices_subset_sdiff [DecidableEq V] {H : UniformHypergraph d V} {S T : Finset V}
    (hS : ∀ e ∈ H.edges, e ⊆ S) : ∀ e ∈ (H.deleteVertices T).edges, e ⊆ S \ T := fun e he ↦ by
  rcases mem_deleteVertices_edges_iff.mp he with ⟨heH, hdisj⟩
  exact subset_sdiff.mpr ⟨hS e heH, hdisj⟩

/-- If all hyperedges of `H` lie in `S`, then all hyperedges of `H.deleteVertices {v}` lie in
`S.erase v`. -/
lemma edges_deleteVertices_singleton_subset_erase [DecidableEq V] {H : UniformHypergraph d V}
    {S : Finset V} {v : V} (hS : ∀ e ∈ H.edges, e ⊆ S) :
    ∀ e ∈ (H.deleteVertices {v}).edges, e ⊆ S.erase v := fun e he ↦ by
  rw [← sdiff_singleton_eq_erase]; exact edges_deleteVertices_subset_sdiff hS e he

/-- Every hyperedge of `H.deleteVertices S` incident to `v` is also incident to `v` in `H`. -/
lemma incEdges_deleteVertices_subset [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V)
    (v : V) : (H.deleteVertices S).incEdges v ⊆ H.incEdges v := fun _ he ↦ by
  rcases mem_incEdges_iff.mp he with ⟨heD, hv⟩
  exact mem_incEdges_iff.mpr ⟨H.deleteVertices_edges_subset S heD, hv⟩

/-- Characterization of `(H.deleteVertices S).incEdges v`. -/
lemma incEdges_deleteVertices [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) (v : V) :
    (H.deleteVertices S).incEdges v = (H.incEdges v).filter (Disjoint · S) := by
  ext e; simp only [mem_incEdges_iff, mem_deleteVertices_edges_iff, mem_filter]; tauto

/-- Vertex deletion cannot increase vertex degrees. -/
lemma degree_deleteVertices_le [DecidableEq V] (H : UniformHypergraph d V) (S : Finset V) (v : V) :
    (H.deleteVertices S).degree v ≤ H.degree v := by
  rw [degree_def, degree_def]; exact card_le_card (H.incEdges_deleteVertices_subset S v)

/-- A matching `M` belongs to `(H.deleteVertices S).matchings` iff `M ∈ H.matchings` and every
hyperedge in `M` is disjoint from `S`. -/
lemma mem_matchings_deleteVertices_iff [DecidableEq V] {H : UniformHypergraph d V}
    {S : Finset V} {M : Finset (Finset V)} :
    M ∈ (H.deleteVertices S).matchings ↔ M ∈ H.matchings ∧ ∀ e ∈ M, Disjoint e S := by
  simp only [mem_matchings_iff, isMatching_iff_pairwise, edges_deleteVertices, subset_iff,
    mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun e he ↦ (h1 he).1, h2⟩, fun e he ↦ (h1 he).2⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun e he ↦ ⟨h1 he, h3 e he⟩, h2⟩⟩

/-- Pushing `F` forward along `φ : U ≃ V` commutes with vertex deletion. -/
lemma deleteVertices_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (F : UniformHypergraph d U) (S : Finset U) :
    (F.mapEquiv φ).deleteVertices (S.map φ.toEmbedding) = (F.deleteVertices S).mapEquiv φ := by
  ext e; simp only [mem_deleteVertices_edges_iff, mem_mapEquiv_edges_iff]
  refine and_congr_right fun _ ↦ ?_; rw [disjoint_left, disjoint_left]
  refine ⟨fun h u hu huS ↦ ?_, fun h v hv hvS ↦ ?_⟩
  · rcases mem_map.mp hu with ⟨v, hv, rfl⟩
    exact h hv (mem_map.mpr ⟨φ.symm v, huS, φ.apply_symm_apply v⟩)
  · rcases mem_map.mp hvS with ⟨u, huS, rfl⟩
    exact h (mem_map.mpr ⟨φ u, hv, φ.symm_apply_apply u⟩) huS

/-- If every hyperedge of `H` is contained in `S` and `#S < d`, then `H` has no hyperedges. -/
lemma edges_eq_empty_of_subset_card_lt {H : UniformHypergraph d V} {S : Finset V}
    (hS : ∀ e ∈ H.edges, e ⊆ S) (hcard : #S < d) : H.edges = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro e he
  have hle : d ≤ #S := H.edge_card e he ▸ card_le_card (hS e he); omega

end DeleteVertices

/-! ### 3. Weighted matching evaluation, matching polynomial, and recurrences -/

section MatchingPoly

variable {d : ℕ} {U V : Type*}

/-- The weighted matching evaluation `P(H; w) = ∑ M ∈ H.matchings, ∏ e ∈ M, w e` over any
commutative semiring `R`. -/
def matchingEval [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) : R :=
  ∑ M ∈ H.matchings, ∏ e ∈ M, w e

/-- Definitional unfolding of `H.matchingEval w`. -/
lemma matchingEval_def [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    H.matchingEval w = ∑ M ∈ H.matchings, ∏ e ∈ M, w e := rfl

/-- Any hypergraph with no edges has matching evaluation `1`. -/
lemma matchingEval_of_edges_eq_empty [DecidableEq V] {R : Type*} [CommSemiring R]
    {H : UniformHypergraph d V} (w : Finset V → R) (hH : H.edges = ∅) :
    H.matchingEval w = 1 := by
  rw [matchingEval_def, matchings_of_edges_eq_empty hH, sum_singleton, prod_empty]

/-- The empty `d`-uniform hypergraph has matching evaluation `1`. -/
@[simp] lemma matchingEval_empty [DecidableEq V] {R : Type*} [CommSemiring R]
    (w : Finset V → R) : (empty d V).matchingEval w = 1 :=
  matchingEval_of_edges_eq_empty w edges_empty

/-- If every hyperedge of `H` lies in `S` and `#S < d`, then `H.matchingEval w = 1`. -/
lemma matchingEval_of_subset_card_lt [DecidableEq V] {R : Type*} [CommSemiring R]
    {H : UniformHypergraph d V} {S : Finset V} (w : Finset V → R)
    (hS : ∀ e ∈ H.edges, e ⊆ S) (hcard : #S < d) : H.matchingEval w = 1 :=
  matchingEval_of_edges_eq_empty w (edges_eq_empty_of_subset_card_lt hS hcard)

/-- A single-edge hypergraph `{e}` has matching evaluation `1 + w e`. -/
lemma matchingEval_of_edges_eq_singleton [DecidableEq V] {R : Type*} [CommSemiring R]
    {H : UniformHypergraph d V} {e : Finset V} (w : Finset V → R) (hH : H.edges = {e}) :
    H.matchingEval w = 1 + w e := by
  rw [matchingEval_def, matchings_of_edges_eq_singleton hH,
    sum_pair (singleton_nonempty e).ne_empty.symm, prod_empty, prod_singleton]

/-- Ring homomorphisms commute with `matchingEval`. -/
lemma map_matchingEval [DecidableEq V] {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (H : UniformHypergraph d V) (w : Finset V → R) :
    f (H.matchingEval w) = H.matchingEval (fun e ↦ f (w e)) := by
  simp only [matchingEval_def, map_sum, map_prod]

/-- Pushing `F` forward along `φ : U ≃ V` transforms `matchingEval` by pulling back `w`. -/
lemma matchingEval_mapEquiv [DecidableEq U] [DecidableEq V] {R : Type*} [CommSemiring R]
    (φ : U ≃ V) (F : UniformHypergraph d U) (w : Finset V → R) :
    (F.mapEquiv φ).matchingEval w = F.matchingEval (fun e ↦ w (e.map φ.toEmbedding)) := by
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  rw [matchingEval_def, matchingEval_def, matchings_mapEquiv, sum_map]
  exact sum_congr rfl fun M _ ↦ prod_map M emb w

/-- Isomorphic hypergraphs have equal constant-weight matching evaluations. -/
theorem Iso.matchingEval_eq [DecidableEq U] [DecidableEq V] {R : Type*} [CommSemiring R]
    {F : UniformHypergraph d U} {H : UniformHypergraph d V} (φ : F.Iso H) (c : R) :
    F.matchingEval (fun _ ↦ c) = H.matchingEval (fun _ ↦ c) := by
  rw [← φ.mapEquiv_eq, matchingEval_mapEquiv]

/-- The univariate weighted matching polynomial
`M(H; w)(X) = ∑ M ∈ H.matchings, (∏ e ∈ M, w e) * X ^ #M` over any commutative semiring `R`. -/
noncomputable def matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) : Polynomial R :=
  ∑ M ∈ H.matchings, Polynomial.monomial #M (∏ e ∈ M, w e)

/-- Definitional unfolding of `H.matchingPoly w`. -/
lemma matchingPoly_def [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    H.matchingPoly w = ∑ M ∈ H.matchings, Polynomial.monomial #M (∏ e ∈ M, w e) := rfl

/-- Any hypergraph with no edges has matching polynomial `1`. -/
lemma matchingPoly_of_edges_eq_empty [DecidableEq V] {R : Type*} [CommSemiring R]
    {H : UniformHypergraph d V} (w : Finset V → R) (hH : H.edges = ∅) : H.matchingPoly w = 1 := by
  rw [matchingPoly_def, matchings_of_edges_eq_empty hH, sum_singleton, card_empty, prod_empty,
    Polynomial.monomial_zero_left, map_one]

/-- The empty `d`-uniform hypergraph has matching polynomial `1`. -/
@[simp] lemma matchingPoly_empty [DecidableEq V] {R : Type*} [CommSemiring R]
    (w : Finset V → R) : (empty d V).matchingPoly w = 1 :=
  matchingPoly_of_edges_eq_empty w edges_empty

/-- Evaluating `H.matchingPoly w` at `z : R` scales every edge weight by `z`. -/
lemma eval_matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) (z : R) :
    (H.matchingPoly w).eval z = H.matchingEval (fun e ↦ z * w e) := by
  rw [matchingPoly_def, Polynomial.eval_finsetSum, matchingEval_def]
  refine sum_congr rfl fun M _ ↦ ?_
  rw [Polynomial.eval_monomial, prod_mul_distrib, prod_const, mul_comm]

/-- Evaluating `H.matchingPoly w` at `1` recovers `H.matchingEval w`. -/
@[simp] lemma eval_one_matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).eval 1 = H.matchingEval w := by
  rw [eval_matchingPoly]; simp only [one_mul]

/-- The `k`-th coefficient of `H.matchingPoly w` sums `∏ e ∈ M, w e` over all `k`-edge matchings
`M` of `H`. -/
lemma coeff_matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) (k : ℕ) :
    (H.matchingPoly w).coeff k = ∑ M ∈ H.matchings with #M = k, ∏ e ∈ M, w e := by
  rw [matchingPoly_def, Polynomial.finsetSum_coeff, sum_filter]
  exact sum_congr rfl fun _ _ ↦ Polynomial.coeff_monomial_apply.trans (if_congr eq_comm rfl rfl)

/-- The constant term of `H.matchingPoly w` is `1`. -/
@[simp] lemma coeff_zero_matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).coeff 0 = 1 := by
  rw [coeff_matchingPoly]
  have hfilt : (H.matchings.filter (fun M ↦ #M = 0)) = {∅} := by
    ext M
    simp only [mem_filter, mem_singleton, card_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ H.empty_mem_matchings, h⟩⟩
  rw [hfilt, sum_singleton, prod_empty]

/-- Evaluating `H.matchingPoly w` at `0` gives `1`. -/
@[simp] lemma eval_zero_matchingPoly [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).eval 0 = 1 := by
  rw [matchingPoly_def, Polynomial.eval_finsetSum, sum_eq_single ∅]
  · simp
  · intro M _ hM
    rw [Polynomial.eval_monomial, zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hM)),
      mul_zero]
  · intro h
    exact absurd H.empty_mem_matchings h

/-- Over any nontrivial commutative semiring, `H.matchingPoly w` is nonzero. -/
lemma matchingPoly_ne_zero [DecidableEq V] {R : Type*} [CommSemiring R] [Nontrivial R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    H.matchingPoly w ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun p : Polynomial R ↦ p.coeff 0) h
  rw [coeff_zero_matchingPoly, Polynomial.coeff_zero] at h0
  exact one_ne_zero h0

/-- The degree of `H.matchingPoly w` is at most `#H.edges`. -/
lemma degree_matchingPoly_le_card_edges [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).degree ≤ #H.edges := by
  rw [matchingPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun M hM ↦ ?_)
  refine (Polynomial.degree_monomial_le _ _).trans ?_
  exact WithBot.coe_le_coe.mpr (card_le_card (isMatching_iff.mp (mem_matchings_iff.mp hM)).1)

/-- The natural degree of `H.matchingPoly w` is at most `#H.edges`. -/
lemma natDegree_matchingPoly_le_card_edges [DecidableEq V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).natDegree ≤ #H.edges := by
  rcases eq_or_ne (H.matchingPoly w) 0 with h0 | hne
  · simp [h0]
  · exact Polynomial.natDegree_le_of_degree_le (H.degree_matchingPoly_le_card_edges w)

/-- On a finite vertex type, `(H.matchingPoly w).natDegree * d ≤ Fintype.card V`. -/
lemma natDegree_matchingPoly_mul_le_card [DecidableEq V] [Fintype V] {R : Type*} [CommSemiring R]
    (H : UniformHypergraph d V) (w : Finset V → R) :
    (H.matchingPoly w).natDegree * d ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hdeg : (H.matchingPoly w).degree ≤ (Fintype.card V / d : ℕ) := by
      rw [matchingPoly_def]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun M hM ↦ ?_)
      refine (Polynomial.degree_monomial_le _ _).trans ?_
      exact WithBot.coe_le_coe.mpr
        ((Nat.le_div_iff_mul_le hd).mpr (mem_matchings_iff.mp hM).card_mul_le)
    exact (Nat.le_div_iff_mul_le hd).mp (Polynomial.natDegree_le_of_degree_le hdeg)

/-- Pushing `F` forward along `φ : U ≃ V` transforms `matchingPoly` by pulling back `w`. -/
lemma matchingPoly_mapEquiv [DecidableEq U] [DecidableEq V] {R : Type*} [CommSemiring R]
    (φ : U ≃ V) (F : UniformHypergraph d U) (w : Finset V → R) :
    (F.mapEquiv φ).matchingPoly w = F.matchingPoly (fun e ↦ w (e.map φ.toEmbedding)) := by
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  rw [matchingPoly_def, matchingPoly_def, matchings_mapEquiv, sum_map]
  refine sum_congr rfl fun M _ ↦ ?_
  change Polynomial.monomial #(M.map emb) (∏ e ∈ M.map emb, w e) =
    Polynomial.monomial #M (∏ e ∈ M, w (emb e))
  rw [card_map, prod_map]

/-- Isomorphic hypergraphs have equal constant-weight matching polynomials. -/
theorem Iso.matchingPoly_eq [DecidableEq U] [DecidableEq V] {R : Type*} [CommSemiring R]
    {F : UniformHypergraph d U} {H : UniformHypergraph d V} (φ : F.Iso H) (c : R) :
    F.matchingPoly (fun _ ↦ c) = H.matchingPoly (fun _ ↦ c) := by
  rw [← φ.mapEquiv_eq, matchingPoly_mapEquiv]

/-- **Matching partition identity at a vertex `v`**: summing any function `f` over `H.matchings`
splits into matchings avoiding `v` (matchings of `H.deleteVertices {v}`) and, for each hyperedge
`e ∈ H.incEdges v`, matchings of `H.deleteVertices e` extended by inserting `e`. -/
theorem sum_matchings_eq_deleteVertices_add_sum_incEdges [DecidableEq V] {A : Type*}
    [AddCommMonoid A] (H : UniformHypergraph d V) (v : V) (f : Finset (Finset V) → A) :
    ∑ M ∈ H.matchings, f M =
      ∑ M ∈ (H.deleteVertices {v}).matchings, f M +
        ∑ e ∈ H.incEdges v, ∑ M ∈ (H.deleteVertices e).matchings, f (insert e M) := by
  have hsplit : ∑ M ∈ H.matchings, f M =
      (∑ M ∈ H.matchings.filter (fun M ↦ ∀ e ∈ M, v ∉ e), f M) +
        (∑ M ∈ H.matchings.filter (fun M ↦ ¬ ∀ e ∈ M, v ∉ e), f M) :=
    (sum_filter_add_sum_filter_not H.matchings (fun M ↦ ∀ e ∈ M, v ∉ e) f).symm
  have havoid : H.matchings.filter (fun M ↦ ∀ e ∈ M, v ∉ e) = (H.deleteVertices {v}).matchings := by
    ext M
    simp only [mem_filter, mem_matchings_deleteVertices_iff, disjoint_singleton_right]
  have hhit : H.matchings.filter (fun M ↦ ¬ ∀ e ∈ M, v ∉ e) =
      (H.incEdges v).biUnion (fun e ↦ (H.deleteVertices e).matchings.image (insert e)) := by
    ext M
    simp only [mem_filter, mem_biUnion, mem_image, mem_incEdges_iff,
      mem_matchings_deleteVertices_iff]
    constructor
    · rintro ⟨hMH, hnot⟩
      push Not at hnot
      rcases hnot with ⟨e, heM, hve⟩
      have hM_iso := isMatching_iff.mp (mem_matchings_iff.mp hMH)
      have heH : e ∈ H.edges := hM_iso.1 heM
      refine ⟨e, ⟨heH, hve⟩, M.erase e, ⟨mem_matchings_iff.mpr
        ((mem_matchings_iff.mp hMH).subset (erase_subset _ _)), fun e' he' ↦ ?_⟩,
        insert_erase heM⟩
      rcases mem_erase.mp he' with ⟨hne, he'M⟩
      exact hM_iso.2 he'M heM hne
    · rintro ⟨e, ⟨heH, hve⟩, M', ⟨hM'H, hdisj⟩, rfl⟩
      have heM' : e ∉ M' := fun heM' ↦
        disjoint_left.mp (hdisj e heM') hve hve
      have hM : H.IsMatching (insert e M') :=
        (isMatching_insert_of_notMem heM').mpr ⟨heH, mem_matchings_iff.mp hM'H,
          fun e' he' ↦ (hdisj e' he').symm⟩
      refine ⟨mem_matchings_iff.mpr hM, fun hall ↦ hall e (mem_insert_self e M') hve⟩
  have hpw : ((H.incEdges v : Set (Finset V))).PairwiseDisjoint
      (fun e ↦ (H.deleteVertices e).matchings.image (insert e)) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, disjoint_left]
    intro M hM₁ hM₂
    rcases mem_image.mp hM₁ with ⟨M₁, hM₁', rfl⟩
    rcases mem_image.mp hM₂ with ⟨M₂, hM₂', hEq⟩
    have he₂in : e₂ ∈ insert e₁ M₁ := hEq ▸ mem_insert_self e₂ M₂
    rcases mem_insert.mp he₂in with h21 | he₂M₁
    · exact hne h21.symm
    · have hdisj := (mem_matchings_deleteVertices_iff.mp hM₁').2 e₂ he₂M₁
      exact disjoint_left.mp hdisj (mem_incEdges_iff.mp (mem_coe.mp he₂)).2
        (mem_incEdges_iff.mp (mem_coe.mp he₁)).2
  have hinj : ∀ e ∈ H.incEdges v,
      Set.InjOn (insert e) ((H.deleteVertices e).matchings : Set (Finset (Finset V))) := by
    intro e he M₁ hM₁ M₂ hM₂ hEq
    have hve := (mem_incEdges_iff.mp he).2
    have he₁ : e ∉ M₁ := fun h ↦
      disjoint_left.mp ((mem_matchings_deleteVertices_iff.mp (mem_coe.mp hM₁)).2 e h) hve hve
    have he₂ : e ∉ M₂ := fun h ↦
      disjoint_left.mp ((mem_matchings_deleteVertices_iff.mp (mem_coe.mp hM₂)).2 e h) hve hve
    rw [← erase_insert he₁, hEq, erase_insert he₂]
  rw [hsplit, havoid, hhit, sum_biUnion hpw]
  congr 1
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_image (hinj e he)]

/-- **Vertex-deletion recurrence for `matchingEval`**:
`H.matchingEval w = (H.deleteVertices {v}).matchingEval w + ∑ e ∈ H.incEdges v, w e *
(H.deleteVertices e).matchingEval w`. -/
theorem matchingEval_eq_deleteVertices_add_sum_incEdges [DecidableEq V] {R : Type*}
    [CommSemiring R] (H : UniformHypergraph d V) (w : Finset V → R) (v : V) :
    H.matchingEval w = (H.deleteVertices {v}).matchingEval w +
      ∑ e ∈ H.incEdges v, w e * (H.deleteVertices e).matchingEval w := by
  rw [matchingEval_def, sum_matchings_eq_deleteVertices_add_sum_incEdges H v]
  congr 1
  refine sum_congr rfl fun e he ↦ ?_
  rw [matchingEval_def, mul_sum]
  refine sum_congr rfl fun M hM ↦ ?_
  have hve := (mem_incEdges_iff.mp he).2
  have heM : e ∉ M := fun h ↦
    disjoint_left.mp ((mem_matchings_deleteVertices_iff.mp hM).2 e h) hve hve
  rw [prod_insert heM]

/-- **Vertex-deletion recurrence for `matchingPoly`**:
`H.matchingPoly w = (H.deleteVertices {v}).matchingPoly w + X * ∑ e ∈ H.incEdges v, C (w e) *
(H.deleteVertices e).matchingPoly w`. -/
theorem matchingPoly_eq_deleteVertices_add_X_mul_sum_incEdges [DecidableEq V] {R : Type*}
    [CommSemiring R] (H : UniformHypergraph d V) (w : Finset V → R) (v : V) :
    H.matchingPoly w = (H.deleteVertices {v}).matchingPoly w +
      Polynomial.X * ∑ e ∈ H.incEdges v,
        Polynomial.C (w e) * (H.deleteVertices e).matchingPoly w := by
  rw [matchingPoly_def, sum_matchings_eq_deleteVertices_add_sum_incEdges H v]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [matchingPoly_def, mul_sum, mul_sum]
  refine sum_congr rfl fun M hM ↦ ?_
  have hve := (mem_incEdges_iff.mp he).2
  have heM : e ∉ M := fun h ↦
    disjoint_left.mp ((mem_matchings_deleteVertices_iff.mp hM).2 e h) hve hve
  rw [card_insert_of_notMem heM, prod_insert heM, ← mul_assoc, mul_comm Polynomial.X, mul_assoc,
    Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]

end MatchingPoly

/-! ### 4. Barvinok's Zero-Free Bound -/

section BarvinokBound

private lemma barvinok_norm_inv_bound {d : ℕ} (hd : 2 ≤ d) {z : ℂ}
    (hz : ‖z - 1‖ ≤ 1 / (d : ℝ)) : z ≠ 0 ∧ ‖1 - z⁻¹‖ ≤ 1 / ((d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : 1 - ‖z - 1‖ ≤ ‖z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖z + (1 - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖1 - z‖ := norm_add_le _ _
        _ = ‖z‖ + ‖z - 1‖ := by rw [norm_sub_rev]
    rw [norm_one] at htri; linarith
  have hz_ge : ((d : ℝ) - 1) / (d : ℝ) ≤ ‖z‖ := by
    have hsub : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
    linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (div_pos hd1_pos hd_pos) hz_ge)
  refine ⟨hz_ne, ?_⟩
  have hid : 1 - z⁻¹ = (z - 1) / z := by field_simp
  rw [hid, norm_div]
  calc ‖z - 1‖ / ‖z‖
      ≤ (1 / (d : ℝ)) / (((d : ℝ) - 1) / (d : ℝ)) :=
        div_le_div₀ (by positivity) hz (div_pos hd1_pos hd_pos) hz_ge
    _ = 1 / ((d : ℝ) - 1) := by field_simp

private lemma barvinok_alpha_mul_pow_eq {d : ℕ} (hd : 2 ≤ d) :
    (((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) =
      1 / (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hpow : (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [div_pow, hpow]; field_simp

private lemma barvinok_list_ratio_bound {d : ℕ} {V : Type*} [DecidableEq V]
    (hd : 2 ≤ d) (w : Finset V → ℂ) (S_v : Finset V) (H_v : UniformHypergraph d V)
    (hIH : ∀ (T : Finset V) (K : UniformHypergraph d V), #T ≤ #S_v →
      (∀ e ∈ K.edges, e ⊆ T) →
      (∀ u ∈ T, ∑ f ∈ K.incEdges u, ‖w f‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) →
      K.matchingEval w ≠ 0 ∧
        ∀ u ∈ T, ‖1 - (K.deleteVertices {u}).matchingEval w / K.matchingEval w‖ ≤
          1 / ((d : ℝ) - 1))
    (hHv_sub : ∀ e ∈ H_v.edges, e ⊆ S_v)
    (hHv_w : ∀ u ∈ S_v, ∑ f ∈ H_v.incEdges u, ‖w f‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d)
    (hHv_ne : H_v.matchingEval w ≠ 0) :
    ∀ l : List V, l.Nodup → (∀ x ∈ l, x ∈ S_v) →
      ‖(H_v.deleteVertices l.toFinset).matchingEval w / H_v.matchingEval w‖ ≤
        ((d : ℝ) / ((d : ℝ) - 1)) ^ l.length := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  intro l hnodup hlS
  induction l with
  | nil => simp [hHv_ne]
  | cons a rest ih =>
    have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnodup).1
    have ih_rest := ih hnodup.of_cons fun x hx ↦ hlS x (List.mem_cons_of_mem a hx)
    let K_rest := H_v.deleteVertices rest.toFinset
    let T_rest := S_v \ rest.toFinset
    have hK_w : ∀ u ∈ T_rest,
        ∑ f ∈ K_rest.incEdges u, ‖w f‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d := fun u hu ↦
      (sum_le_sum_of_subset_of_nonneg (H_v.incEdges_deleteVertices_subset _ u)
        fun _ _ _ ↦ norm_nonneg _).trans (hHv_w u (mem_sdiff.mp hu).1)
    obtain ⟨hK_ne, hK_ratio⟩ := hIH T_rest K_rest (card_le_card sdiff_subset)
      (edges_deleteVertices_subset_sdiff hHv_sub) hK_w
    have ha_T : a ∈ T_rest :=
      mem_sdiff.mpr ⟨hlS a List.mem_cons_self, by simpa using ha_not_rest⟩
    have hstep := hK_ratio a ha_T
    have hstep_norm : ‖(K_rest.deleteVertices {a}).matchingEval w / K_rest.matchingEval w‖ ≤
        (d : ℝ) / ((d : ℝ) - 1) := by
      let r := (K_rest.deleteVertices {a}).matchingEval w / K_rest.matchingEval w
      have htri : ‖r‖ ≤ 1 + ‖1 - r‖ := by
        calc ‖r‖ = ‖1 - (1 - r)‖ := by ring_nf
          _ ≤ ‖(1 : ℂ)‖ + ‖1 - r‖ := norm_sub_le _ _
          _ = 1 + ‖1 - r‖ := by rw [norm_one]
      have h1add : 1 + 1 / ((d : ℝ) - 1) = (d : ℝ) / ((d : ℝ) - 1) := by field_simp; ring
      exact htri.trans (by linarith)
    have hdel_eq : H_v.deleteVertices (a :: rest).toFinset = K_rest.deleteVertices {a} := by
      dsimp only [K_rest]; rw [deleteVertices_deleteVertices, List.toFinset_cons, insert_eq,
        union_comm]
    have hmul_eq : (K_rest.deleteVertices {a}).matchingEval w / H_v.matchingEval w =
        ((K_rest.deleteVertices {a}).matchingEval w / K_rest.matchingEval w) *
          (K_rest.matchingEval w / H_v.matchingEval w) := by field_simp [hK_ne, hHv_ne]
    rw [hdel_eq, hmul_eq, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul hstep_norm ih_rest (norm_nonneg _) (div_pos hd_pos hd1_pos).le

/-- **Barvinok's inductive zero-free and ratio theorem**:
for `2 ≤ d`, any `d`-uniform hypergraph `H` whose hyperedges lie in a finite active vertex set
`S : Finset V`, and complex edge weights `w : Finset V → ℂ` satisfying
`∑ e ∈ H.incEdges v, ‖w e‖ ≤ (d - 1)^(d - 1) / d^d` at every `v ∈ S`:
1. `H.matchingEval w ≠ 0`; and
2. for every `v ∈ S`,
   `‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤ 1 / (d - 1)`. -/
theorem matchingEval_ne_zero_and_norm_one_sub_div_le {V : Type*} [DecidableEq V]
    {d : ℕ} (hd : 2 ≤ d) (w : Finset V → ℂ) :
    ∀ (n : ℕ) (S : Finset V) (H : UniformHypergraph d V), #S = n →
      (∀ e ∈ H.edges, e ⊆ S) →
      (∀ v ∈ S, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) →
      H.matchingEval w ≠ 0 ∧
        ∀ v ∈ S, ‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤
          1 / ((d : ℝ) - 1) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro S H hn hS hw
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · have hH : H.edges = ∅ := edges_eq_empty_of_subset_card_lt hS (by simp; omega)
      refine ⟨?_, fun _ hv ↦ absurd hv (notMem_empty _)⟩
      rw [matchingEval_of_edges_eq_empty w hH]; exact one_ne_zero
    · have hstep : ∀ v ∈ S,
          H.matchingEval w ≠ 0 ∧
            ‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤
              1 / ((d : ℝ) - 1) := by
        intro v hv
        let S_v := S.erase v
        let H_v := H.deleteVertices {v}
        have hSv_lt : #S_v < n := by rw [← hn]; exact card_erase_lt_of_mem hv
        have hHv_sub : ∀ e ∈ H_v.edges, e ⊆ S_v :=
          edges_deleteVertices_singleton_subset_erase hS
        have hHv_w : ∀ u ∈ S_v,
            ∑ f ∈ H_v.incEdges u, ‖w f‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d := fun u hu ↦
          (sum_le_sum_of_subset_of_nonneg (H.incEdges_deleteVertices_subset _ u)
            fun _ _ _ ↦ norm_nonneg _).trans (hw u (mem_of_mem_erase hu))
        have hIH_Sv : ∀ (T : Finset V) (K : UniformHypergraph d V), #T ≤ #S_v →
            (∀ e ∈ K.edges, e ⊆ T) →
            (∀ u ∈ T, ∑ f ∈ K.incEdges u, ‖w f‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) →
            K.matchingEval w ≠ 0 ∧
              ∀ u ∈ T, ‖1 - (K.deleteVertices {u}).matchingEval w / K.matchingEval w‖ ≤
                1 / ((d : ℝ) - 1) :=
          fun T K hT ↦ ih #T (lt_of_le_of_lt hT hSv_lt) T K rfl
        have hHv_ne : H_v.matchingEval w ≠ 0 := (hIH_Sv S_v H_v le_rfl hHv_sub hHv_w).1
        have hlist := barvinok_list_ratio_bound hd w S_v H_v hIH_Sv hHv_sub hHv_w hHv_ne
        have hrec := H.matchingEval_eq_deleteVertices_add_sum_incEdges w v
        let z : ℂ := H.matchingEval w / H_v.matchingEval w
        have hz_sub : z - 1 = ∑ e ∈ H.incEdges v,
            w e * ((H.deleteVertices e).matchingEval w / H_v.matchingEval w) := by
          dsimp only [z]
          rw [hrec, add_div, div_self hHv_ne, add_sub_cancel_left, div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun e _ ↦ by ring
        have hedge_bound : ∀ e ∈ H.incEdges v,
            ‖(H.deleteVertices e).matchingEval w / H_v.matchingEval w‖ ≤
              ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) := by
          intro e he
          rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
          let e' := e.erase v
          have he'_sub : e' ⊆ S_v := erase_subset_erase v (hS e heH)
          have he'_card : #e' = d - 1 := by rw [card_erase_of_mem hve, H.edge_card e heH]
          have hdel_eq : H.deleteVertices e = H_v.deleteVertices e'.toList.toFinset := by
            dsimp only [H_v]
            rw [deleteVertices_deleteVertices, Finset.toList_toFinset, singleton_union,
              insert_erase hve]
          have hlen : e'.toList.length = d - 1 := by rw [length_toList, he'_card]
          rw [hdel_eq, ← hlen]
          exact hlist e'.toList (nodup_toList e') (fun x hx ↦ he'_sub (mem_toList.mp hx))
        have hz_bound : ‖z - 1‖ ≤ 1 / (d : ℝ) := by
          rw [hz_sub]
          calc ‖∑ e ∈ H.incEdges v,
                  w e * ((H.deleteVertices e).matchingEval w / H_v.matchingEval w)‖
              ≤ ∑ e ∈ H.incEdges v,
                  ‖w e * ((H.deleteVertices e).matchingEval w / H_v.matchingEval w)‖ :=
                norm_sum_le _ _
            _ = ∑ e ∈ H.incEdges v,
                  ‖w e‖ * ‖(H.deleteVertices e).matchingEval w / H_v.matchingEval w‖ := by
                simp_rw [norm_mul]
            _ ≤ ∑ e ∈ H.incEdges v, ‖w e‖ * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) :=
                sum_le_sum fun e he ↦
                  mul_le_mul_of_nonneg_left (hedge_bound e he) (norm_nonneg _)
            _ = (∑ e ∈ H.incEdges v, ‖w e‖) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) :=
                (sum_mul _ _ _).symm
            _ ≤ (((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) *
                  ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) := by
                refine mul_le_mul_of_nonneg_right (hw v hv) ?_
                have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
            _ = 1 / (d : ℝ) := barvinok_alpha_mul_pow_eq hd
        obtain ⟨hz_ne, hz_inv⟩ := barvinok_norm_inv_bound hd hz_bound
        have hH_ne : H.matchingEval w ≠ 0 := fun h0 ↦ by
          apply hz_ne
          dsimp only [z]
          rw [h0, zero_div]
        have hinv_eq : z⁻¹ = H_v.matchingEval w / H.matchingEval w := by
          dsimp only [z]
          rw [inv_div]
        rw [hinv_eq] at hz_inv
        exact ⟨hH_ne, hz_inv⟩
      exact ⟨(hstep v₀ hv₀).1, fun v hv ↦ (hstep v hv).2⟩

/-- **Barvinok's non-vanishing theorem**:
for `2 ≤ d`, if every hyperedge of `H` lies in `S` and `∑ e ∈ H.incEdges v, ‖w e‖ ≤
(d - 1)^(d - 1) / d^d` for all `v ∈ S`, then `H.matchingEval w ≠ 0`. -/
theorem matchingEval_ne_zero {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (H : UniformHypergraph d V) (S : Finset V) (hS : ∀ e ∈ H.edges, e ⊆ S)
    (w : Finset V → ℂ)
    (hw : ∀ v ∈ S, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    H.matchingEval w ≠ 0 :=
  (matchingEval_ne_zero_and_norm_one_sub_div_le hd w #S S H rfl hS hw).1

/-- **Barvinok's vertex-deletion ratio bound**:
under the hypotheses of `matchingEval_ne_zero`, for every `v ∈ S`,
`‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤ 1 / (d - 1)`. -/
theorem norm_one_sub_matchingEval_deleteVertices_le {V : Type*} [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H : UniformHypergraph d V) (S : Finset V) (hS : ∀ e ∈ H.edges, e ⊆ S)
    (w : Finset V → ℂ)
    (hw : ∀ v ∈ S, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d)
    {v : V} (hv : v ∈ S) :
    ‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤ 1 / ((d : ℝ) - 1) :=
  (matchingEval_ne_zero_and_norm_one_sub_div_le hd w #S S H rfl hS hw).2 v hv

/-- Finite-type specialization of `matchingEval_ne_zero` (`S = Finset.univ`). -/
theorem matchingEval_ne_zero_of_finite {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H : UniformHypergraph d V) (w : Finset V → ℂ)
    (hw : ∀ v : V, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    H.matchingEval w ≠ 0 := by
  have := Fintype.ofFinite V
  exact matchingEval_ne_zero hd H univ (fun e _ ↦ subset_univ e) w (fun v _ ↦ hw v)

/-- Finite-type specialization of `norm_one_sub_matchingEval_deleteVertices_le` (`S = Finset.univ`).
-/
theorem norm_one_sub_matchingEval_deleteVertices_le_of_finite {V : Type*} [Finite V]
    [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) (H : UniformHypergraph d V) (w : Finset V → ℂ)
    (hw : ∀ v : V, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d)
    (v : V) :
    ‖1 - (H.deleteVertices {v}).matchingEval w / H.matchingEval w‖ ≤ 1 / ((d : ℝ) - 1) := by
  have := Fintype.ofFinite V
  exact norm_one_sub_matchingEval_deleteVertices_le hd H univ (fun e _ ↦ subset_univ e) w
    (fun u _ ↦ hw u) (mem_univ v)

/-- **Zero-free disk for weighted hypergraph matching polynomials**:
if `‖z‖ * ∑ e ∈ H.incEdges v, ‖w e‖ ≤ (d - 1)^(d - 1) / d^d` for every `v ∈ S`, then
`(H.matchingPoly w).eval z ≠ 0`. -/
theorem eval_matchingPoly_ne_zero {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (H : UniformHypergraph d V) (S : Finset V) (hS : ∀ e ∈ H.edges, e ⊆ S)
    (w : Finset V → ℂ) {z : ℂ}
    (hz : ∀ v ∈ S,
      ‖z‖ * ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    (H.matchingPoly w).eval z ≠ 0 := by
  rw [eval_matchingPoly]
  refine matchingEval_ne_zero hd H S hS (fun e ↦ z * w e) fun v hv ↦ ?_
  calc ∑ e ∈ H.incEdges v, ‖z * w e‖
      = ‖z‖ * ∑ e ∈ H.incEdges v, ‖w e‖ := by simp_rw [norm_mul, mul_sum]
    _ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d := hz v hv

/-- Finite-type specialization of `eval_matchingPoly_ne_zero`. -/
theorem eval_matchingPoly_ne_zero_of_finite {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H : UniformHypergraph d V) (w : Finset V → ℂ) {z : ℂ}
    (hz : ∀ v : V,
      ‖z‖ * ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    (H.matchingPoly w).eval z ≠ 0 := by
  have := Fintype.ofFinite V
  exact eval_matchingPoly_ne_zero hd H univ (fun e _ ↦ subset_univ e) w (fun v _ ↦ hz v)

/-- **Unweighted maximum-degree zero-free disk for `matchingPoly`**:
for `2 ≤ d` on a nonempty finite vertex type `V`, `(H.matchingPoly (fun _ ↦ (1 : ℂ))).eval z ≠ 0`
whenever `‖z‖ * H.maxDegree ≤ (d - 1)^(d - 1) / d^d`. -/
theorem eval_matchingPoly_one_ne_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 2 ≤ d) (H : UniformHypergraph d V) {z : ℂ}
    (hz : ‖z‖ * (H.maxDegree : ℝ) ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    (H.matchingPoly (fun _ ↦ (1 : ℂ))).eval z ≠ 0 := by
  refine eval_matchingPoly_ne_zero_of_finite hd H (fun _ ↦ (1 : ℂ)) fun v ↦ ?_
  have hsum : ∑ _e ∈ H.incEdges v, ‖(1 : ℂ)‖ = (H.degree v : ℝ) := by
    rw [norm_one, sum_const, nsmul_eq_mul, mul_one, degree_def]
  rw [hsum]
  calc ‖z‖ * (H.degree v : ℝ)
      ≤ ‖z‖ * (H.maxDegree : ℝ) := by
        gcongr
        exact_mod_cast H.degree_le_maxDegree v
    _ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d := hz

end BarvinokBound

/-! ### 5. Concrete witnesses and threshold sharpness -/

section Witnesses

private lemma edges_complete_diag (d : ℕ) : (complete d (Fin d)).edges = {univ} := by
  ext e; rw [mem_edges_complete, mem_singleton]
  exact ⟨fun h ↦ eq_of_subset_of_card_le (subset_univ e) (by simp [h]), fun h ↦ h ▸ by simp⟩

/-- On `Fin 2`, `complete 2 (Fin 2)` has unique edge `univ` and unweighted matching polynomial
`1 + Polynomial.X`. -/
theorem matchingPoly_complete_two_fin_two :
    (complete 2 (Fin 2)).matchingPoly (fun _ ↦ (1 : ℂ)) = 1 + Polynomial.X := by
  rw [matchingPoly_def, matchings_of_edges_eq_singleton (edges_complete_diag 2),
    sum_pair (singleton_nonempty _).ne_empty.symm, card_empty, prod_empty,
    Polynomial.monomial_zero_left, map_one, card_singleton, prod_singleton,
    Polynomial.monomial_one_right_eq_X_pow, pow_one]

/-- Positive Barvinok witness on `complete 2 (Fin 2)` at weight `-1 / 4` (exactly on the `1 / 4`
threshold): evaluation is `3 / 4 ≠ 0` and the deletion ratio is `‖1 - 1 / (3 / 4)‖ = 1 / 3 ≤ 1`.
-/
theorem matchingEval_complete_two_fin_two_quarter_ne_zero :
    (complete 2 (Fin 2)).matchingEval (fun _ ↦ (-1 / 4 : ℂ)) = 3 / 4 ∧
      (complete 2 (Fin 2)).matchingEval (fun _ ↦ (-1 / 4 : ℂ)) ≠ 0 ∧
      ‖1 - ((complete 2 (Fin 2)).deleteVertices {0}).matchingEval (fun _ ↦ (-1 / 4 : ℂ)) /
        (complete 2 (Fin 2)).matchingEval (fun _ ↦ (-1 / 4 : ℂ))‖ ≤ 1 / ((2 : ℝ) - 1) := by
  have heval : (complete 2 (Fin 2)).matchingEval (fun _ ↦ (-1 / 4 : ℂ)) = 3 / 4 := by
    rw [matchingEval_of_edges_eq_singleton _ (edges_complete_diag 2)]; norm_num
  have hdel : ((complete 2 (Fin 2)).deleteVertices {0}).edges = ∅ := by
    ext e
    simp only [mem_deleteVertices_edges_iff, edges_complete_diag 2, mem_singleton, notMem_empty,
      iff_false, not_and]
    rintro rfl; exact fun hd ↦ disjoint_left.mp hd (mem_univ 0) (mem_singleton_self 0)
  have hdeleval : ((complete 2 (Fin 2)).deleteVertices {0}).matchingEval (fun _ ↦ (-1 / 4 : ℂ)) =
      1 := matchingEval_of_edges_eq_empty _ hdel
  refine ⟨heval, ?_, ?_⟩
  · rw [heval]; norm_num
  · rw [heval, hdeleval]; norm_num

/-- On `Fin 3`, the triangle `complete 2 (Fin 3)` has unweighted matching polynomial
`1 + 3 * Polynomial.X`. -/
theorem matchingPoly_complete_two_fin_three :
    (complete 2 (Fin 3)).matchingPoly (fun _ ↦ (1 : ℂ)) = 1 + 3 * Polynomial.X := by
  have hed : (complete 2 (Fin 3)).edges = {{0, 1}, {0, 2}, {1, 2}} := by
    ext e; rw [mem_edges_complete]; revert e; decide
  have hnd : ∀ e₁ ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
      ∀ e₂ ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
      e₁ ≠ e₂ → ¬ Disjoint e₁ e₂ := by decide
  have hm : (complete 2 (Fin 3)).matchings = {∅, {{0, 1}}, {{0, 2}}, {{1, 2}}} := by
    ext M; rw [mem_matchings_iff, isMatching_iff_forall, hed]; simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsub, hpw⟩
      have hcard : #M ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
        by_contra hne
        exact hnd e₁ (by simpa using hsub he₁) e₂ (by simpa using hsub he₂) hne
          (hpw e₁ he₁ e₂ he₂ hne)
      rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨e, he⟩
      rcases Finset.eq_empty_or_nonempty M with rfl | ⟨e₀, he₀⟩
      · exact Or.inl rfl
      · have hM : M = {e₀} := by
          ext x
          exact ⟨fun hx ↦ mem_singleton.mpr (by rw [mem_singleton.mp (he hx),
            mem_singleton.mp (he he₀)]), fun hx ↦ (mem_singleton.mp hx).symm ▸ he₀⟩
        rcases show e₀ = {0, 1} ∨ e₀ = {0, 2} ∨ e₀ = {1, 2} by simpa using hsub he₀ with
          rfl | rfl | rfl
        · exact Or.inr (Or.inl hM)
        · exact Or.inr (Or.inr (Or.inl hM))
        · exact Or.inr (Or.inr (Or.inr hM))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨empty_subset _, by simp⟩
      · exact ⟨singleton_subset_iff.mpr (by simp), by simp⟩
      · exact ⟨singleton_subset_iff.mpr (by simp), by simp⟩
      · exact ⟨singleton_subset_iff.mpr (by simp), by simp⟩
  rw [matchingPoly_def, hm]
  have h1 : (∅ : Finset (Finset (Fin 3))) ∉
      ({{{0, 1}}, {{0, 2}}, {{1, 2}}} : Finset (Finset (Finset (Fin 3)))) := by decide
  have h2 : ({{0, 1}} : Finset (Finset (Fin 3))) ∉
      ({{{0, 2}}, {{1, 2}}} : Finset (Finset (Finset (Fin 3)))) := by decide
  have h3 : ({{0, 2}} : Finset (Finset (Fin 3))) ∉
      ({{{1, 2}}} : Finset (Finset (Finset (Fin 3)))) := by decide
  rw [sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]
  simp only [card_empty, prod_empty, card_singleton, prod_singleton,
    Polynomial.monomial_one_right_eq_X_pow, pow_one]
  ring

/-- Barvinok-regime witness on the triangle `complete 2 (Fin 3)` at `w ≡ -1 / 8` (where every
vertex has degree `2` and incident weight sum `2 * (1 / 8) = 1 / 4`): evaluation is `5 / 8 ≠ 0`,
whereas at `w ≡ -1 / 3` (exceeding `1 / 4` at every vertex) the evaluation vanishes. -/
theorem matchingEval_complete_two_fin_three_witnesses :
    (complete 2 (Fin 3)).matchingEval (fun _ ↦ (-1 / 8 : ℂ)) = 5 / 8 ∧
      (complete 2 (Fin 3)).matchingEval (fun _ ↦ (-1 / 3 : ℂ)) = 0 := by
  have heval : ∀ c : ℂ, (complete 2 (Fin 3)).matchingEval (fun _ ↦ c) = 1 + 3 * c := fun c ↦ by
    have h1 := congrArg (Polynomial.eval c) matchingPoly_complete_two_fin_three
    rw [eval_matchingPoly] at h1
    simp only [mul_one, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] at h1
    exact h1
  constructor <;> [rw [heval]; rw [heval]] <;> norm_num

/-- **Threshold sharpness for every `d ≥ 1`**: on the single-edge `d`-uniform hypergraph
`complete d (Fin d)` with constant edge weight `-1` (exceeding `(d - 1)^(d - 1) / d^d` when
`2 ≤ d`), the matching evaluation vanishes (`1 + (-1) = 0`). -/
theorem complete_matchingEval_neg_one_eq_zero (d : ℕ) :
    (complete d (Fin d)).matchingEval (fun _ ↦ (-1 : ℂ)) = 0 := by
  rw [matchingEval_of_edges_eq_singleton _ (edges_complete_diag d)]; norm_num

end Witnesses

end TauCeti.UniformHypergraph
