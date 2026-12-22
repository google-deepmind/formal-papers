module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Edge Covers and Edge Cover Polynomials of Simple Graphs

Reusable theory of edge covers, edge cover counts, and edge cover polynomials on canonical
Mathlib `SimpleGraph` carriers, together with the Akbari–Oboudi (2013) inclusion–exclusion formula
for the edge cover polynomial of complete bipartite graphs $K_{n,m}$.

## Main declarations

- **Edge covers**: `PaperLib.SimpleGraph.IsEdgeCover`, `PaperLib.SimpleGraph.isEdgeCover_def`,
  `PaperLib.SimpleGraph.isEdgeCover_iff`, `PaperLib.SimpleGraph.IsEdgeCover.mono`,
  `PaperLib.SimpleGraph.IsEdgeCover.of_le`, `PaperLib.SimpleGraph.isEdgeCover_empty_iff`,
  `PaperLib.SimpleGraph.isEdgeCover_edgeSet_iff`,
  `PaperLib.SimpleGraph.Iso.isEdgeCover_image_iff`,
  `PaperLib.SimpleGraph.decidableIsEdgeCoverCoe`,
  `PaperLib.SimpleGraph.exists_isEdgeCover_nontrivial`,
  `PaperLib.SimpleGraph.exists_not_isEdgeCover_nontrivial`.
- **Edge cover finsets, counts, and polynomial**: `PaperLib.SimpleGraph.edgeCoverFinsets`,
  `PaperLib.SimpleGraph.mem_edgeCoverFinsets`, `PaperLib.SimpleGraph.edgeCoversOfCard`,
  `PaperLib.SimpleGraph.mem_edgeCoversOfCard`, `PaperLib.SimpleGraph.edgeCoverCount`,
  `PaperLib.SimpleGraph.edgeCoverCount_def`,
  `PaperLib.SimpleGraph.edgeCoverCount_eq_zero_of_card_edgeFinset_lt`,
  `PaperLib.SimpleGraph.edgeCoverCount_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.edgeCoverCount_zero_of_nonempty`,
  `PaperLib.SimpleGraph.edgeCoverCount_eq_zero_of_isolated`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial`, `PaperLib.SimpleGraph.edgeCoverPolynomial_def`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_eq_sum_range`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_eq_sum_range_card_edgeFinset`,
  `PaperLib.SimpleGraph.coeff_edgeCoverPolynomial`,
  `PaperLib.SimpleGraph.eval_one_edgeCoverPolynomial`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_of_isEmpty`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_eq_zero_of_isolated`,
  `PaperLib.SimpleGraph.Iso.edgeCoverFinsetsEquiv`,
  `PaperLib.SimpleGraph.Iso.edgeCoversOfCardEquiv`,
  `PaperLib.SimpleGraph.Iso.edgeCoverCount_eq`, `PaperLib.SimpleGraph.Iso.edgeCoverPolynomial_eq`.
- **Complete bipartite graphs**: `PaperLib.SimpleGraph.completeBipartiteSwapIso`,
  `PaperLib.SimpleGraph.completeBipartiteEdgeMap`,
  `PaperLib.SimpleGraph.completeBipartiteEdgeFinsetEquiv`,
  `PaperLib.SimpleGraph.completeBipartiteEdgeCoverEquiv`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeBipartite`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_completeBipartiteGraph_comm`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_completeBipartiteGraph_one_two`,
  `PaperLib.SimpleGraph.edgeCoverPolynomial_completeBipartiteGraph_two_two`.

## References

* S. Akbari and M. R. Oboudi, *On the edge cover polynomial of a graph*, European Journal of
  Combinatorics 34 (2013), no. 2, 297–321, `doi:10.1016/j.ejc.2012.05.005`.
* P. Csikvári and M. R. Oboudi, *On the roots of edge cover polynomials of graphs*, European
  Journal of Combinatorics 32 (2011), no. 8, 1407–1416, `doi:10.1016/j.ejc.2011.06.009`.
* L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  `doi:10.1090/chel/367`.
* Stephan Mertens, *Domination Polynomial of the Rook Graph*, arXiv:2401.00716 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Edge Covers -/

section EdgeCover

variable {V W : Type*}

/-- A set of unordered vertex pairs `F : Set (Sym2 V)` is an **edge cover** of `G` if every pair
in `F` is an edge of `G` and every vertex `v : V` is incident to at least one edge `e ∈ F`. -/
@[expose] def IsEdgeCover (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ F, v ∈ e

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgeCover`. -/
lemma isEdgeCover_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsEdgeCover G F = (F ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ F, v ∈ e) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsEdgeCover`. -/
@[grind =]
lemma isEdgeCover_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsEdgeCover G F ↔ F ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ F, v ∈ e := Iff.rfl

/-- Adding edges of `G` preserves being an edge cover. -/
lemma IsEdgeCover.mono {G : SimpleGraph V} {F F' : Set (Sym2 V)} (hF : IsEdgeCover G F)
    (hFF' : F ⊆ F') (hF' : F' ⊆ G.edgeSet) : IsEdgeCover G F' :=
  ⟨hF', fun v ↦ let ⟨e, he, hv⟩ := hF.2 v; ⟨e, hFF' he, hv⟩⟩

/-- An edge cover of a spanning subgraph `G ≤ H` is an edge cover of `H`. -/
lemma IsEdgeCover.of_le {G H : SimpleGraph V} {F : Set (Sym2 V)} (hF : IsEdgeCover G F)
    (hGH : G ≤ H) : IsEdgeCover H F :=
  ⟨hF.1.trans (edgeSet_mono hGH), hF.2⟩

/-- The empty edge set is an edge cover of `G` if and only if `V` is empty. -/
lemma isEdgeCover_empty_iff (G : SimpleGraph V) : IsEdgeCover G ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ let ⟨_, he, _⟩ := h.2 v; he⟩, fun _ ↦ ⟨Set.empty_subset _, ?_⟩⟩
  intro v; exact isEmptyElim v

/-- The full edge set `G.edgeSet` is an edge cover of `G` iff `G` has no isolated vertex. -/
lemma isEdgeCover_edgeSet_iff (G : SimpleGraph V) :
    IsEdgeCover G G.edgeSet ↔ ∀ v : V, ∃ w : V, G.Adj v w := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨Set.Subset.rfl, fun v ↦ ?_⟩⟩
  · obtain ⟨e, he, hv⟩ := h.2 v
    induction e with | mk a b =>
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, he⟩
    · exact ⟨a, G.adj_symm he⟩
  · obtain ⟨w, hvw⟩ := h v
    exact ⟨s(v, w), hvw, by simp⟩

private lemma isEdgeCover_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set (Sym2 V)} (hF : IsEdgeCover G F) : IsEdgeCover H (Sym2.map e '' F) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.map_mem_edgeSet_iff.mpr (hF.1 hx), fun w ↦ ?_⟩
  obtain ⟨x, hx, hxw⟩ := hF.2 (e.symm w)
  refine ⟨Sym2.map e x, ⟨x, hx, rfl⟩, ?_⟩
  rw [Sym2.mem_map]
  exact ⟨e.symm w, hxw, e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve and reflect edge covers. -/
lemma Iso.isEdgeCover_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (Sym2 V)) : IsEdgeCover H (Sym2.map e '' F) ↔ IsEdgeCover G F := by
  refine ⟨fun h ↦ ?_, isEdgeCover_image_imp e⟩
  have heq : Sym2.map e.symm '' (Sym2.map e '' F) = F := by
    rw [Set.image_image]; ext x; simp [Sym2.map_map, e.symm_apply_apply]
  simpa [heq] using isEdgeCover_image_imp e.symm h

/-- Decidability of `PaperLib.SimpleGraph.IsEdgeCover` for finite decidable graphs. -/
instance decidableIsEdgeCoverCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Decidable (IsEdgeCover G (F : Set (Sym2 V))) :=
  decidable_of_iff'
    ((∀ e ∈ F, e ∈ G.edgeSet) ∧ ∀ v : V, ∃ e ∈ F, v ∈ e)
    (by simp [IsEdgeCover, Set.subset_def])

/-- Positive witness for `PaperLib.SimpleGraph.IsEdgeCover`: on a nontrivial vertex type, the full
edge set of the complete graph is a nonempty edge cover. -/
theorem exists_isEdgeCover_nontrivial [Nontrivial V] :
    ∃ F : Set (Sym2 V), F.Nonempty ∧ IsEdgeCover (⊤ : SimpleGraph V) F := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨(⊤ : SimpleGraph V).edgeSet, ⟨s(u, v), huv⟩,
    (isEdgeCover_edgeSet_iff _).mpr fun x ↦ ?_⟩
  by_cases hxu : x = u
  · exact ⟨v, by simpa [hxu] using huv⟩
  · exact ⟨u, hxu⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsEdgeCover`: the empty set never edge-covers a
nontrivial graph. -/
theorem exists_not_isEdgeCover_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ F : Set (Sym2 V), ¬ IsEdgeCover G F :=
  ⟨∅, by simp [isEdgeCover_iff]⟩

end EdgeCover

/-! ### 2. Edge Cover Finsets, Counts, and Polynomial -/

section EdgeCoverPolynomial

variable {V W : Type*}

private lemma sum_X_pow_card_eq_sum_range_bound {α : Type*} (ℱ : Finset (Finset α)) (N : ℕ)
    (hN : ∀ S ∈ ℱ, S.card ≤ N) :
    ∑ S ∈ ℱ, (Polynomial.X : Polynomial ℤ) ^ S.card =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((ℱ.filter fun S ↦ S.card = k).card : ℤ) * Polynomial.X ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun S hS ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hN S hS))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- The finset of all edge covers (as edge finsets) of a finite simple graph `G`. -/
noncomputable def edgeCoverFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact Finset.univ.filter fun F : Finset (Sym2 V) ↦ IsEdgeCover G (F : Set (Sym2 V))

@[simp, grind =]
lemma mem_edgeCoverFinsets [Fintype V] (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    F ∈ edgeCoverFinsets G ↔ IsEdgeCover G (F : Set (Sym2 V)) := by
  classical simp [edgeCoverFinsets]

/-- The family $\mathcal{E}(G, k)$ of edge covers of cardinality `k` in `G`. -/
noncomputable def edgeCoversOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical exact (edgeCoverFinsets G).filter fun F ↦ F.card = k

@[simp, grind =]
lemma mem_edgeCoversOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) :
    F ∈ edgeCoversOfCard G k ↔ IsEdgeCover G (F : Set (Sym2 V)) ∧ F.card = k := by
  classical simp [edgeCoversOfCard]

/-- The number $e(G, k) = |\mathcal{E}(G, k)|$ of edge covers of cardinality `k` in `G`. -/
noncomputable def edgeCoverCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (edgeCoversOfCard G k).card

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCoverCount`. -/
lemma edgeCoverCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    edgeCoverCount G k = (edgeCoversOfCard G k).card := by
  unfold edgeCoverCount; rfl

/-- No edge cover can have more edges than the graph itself. -/
lemma edgeCoverCount_eq_zero_of_card_edgeFinset_lt [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {k : ℕ} (hk : G.edgeFinset.card < k) : edgeCoverCount G k = 0 := by
  rw [edgeCoverCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨hcov, hcard⟩ := (mem_edgeCoversOfCard G k F).mp hF
  have hsub : F ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hcov.1 he)
  exact Nat.not_lt_of_ge (Finset.card_le_card hsub) (hcard ▸ hk)

/-- An empty graph has a unique edge cover (the empty set of size `0`). -/
@[simp]
lemma edgeCoverCount_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    edgeCoverCount G 0 = 1 := by
  rw [edgeCoverCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun F ↦ ?_⟩
  simp only [mem_edgeCoversOfCard, Finset.mem_singleton, Finset.card_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h, isEdgeCover_iff], h⟩⟩

/-- A graph with at least one vertex has no edge cover of size `0`. -/
lemma edgeCoverCount_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    edgeCoverCount G 0 = 0 := by
  rw [edgeCoverCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨hcov, hcard⟩ := (mem_edgeCoversOfCard G 0 F).mp hF
  rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, isEdgeCover_empty_iff] at hcov
  exact not_isEmpty_of_nonempty V hcov

/-- A graph with an isolated vertex has no edge covers of any cardinality. -/
lemma edgeCoverCount_eq_zero_of_isolated [Fintype V] (G : SimpleGraph V)
    (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) (k : ℕ) : edgeCoverCount G k = 0 := by
  obtain ⟨v, hv⟩ := hiso
  rw [edgeCoverCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨⟨hsub, hcov⟩, _⟩ := (mem_edgeCoversOfCard G k F).mp hF
  obtain ⟨e, heF, hve⟩ := hcov v
  have hedge := hsub heF
  induction e with | mk a b =>
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl
  · exact hv b hedge
  · exact hv a (G.adj_symm hedge)

/-- The **edge cover polynomial** $E(G, x) = \sum_{F \in \mathcal{E}(G)} x^{|F|}$ of a finite
simple graph `G`. -/
noncomputable def edgeCoverPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ F ∈ edgeCoverFinsets G, Polynomial.X ^ F.card

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCoverPolynomial`. -/
lemma edgeCoverPolynomial_def [Fintype V] (G : SimpleGraph V) :
    edgeCoverPolynomial G = ∑ F ∈ edgeCoverFinsets G, Polynomial.X ^ F.card := by
  unfold edgeCoverPolynomial; rfl

/-- Expanding the edge cover polynomial by cardinalities `0 .. |Sym2 V|`. -/
theorem edgeCoverPolynomial_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    edgeCoverPolynomial G = ∑ k ∈ Finset.range (Fintype.card (Sym2 V) + 1),
      Polynomial.C (edgeCoverCount G k : ℤ) * Polynomial.X ^ k := by
  rw [edgeCoverPolynomial_def,
    sum_X_pow_card_eq_sum_range_bound (edgeCoverFinsets G) (Fintype.card (Sym2 V))
      fun F _ ↦ F.card_le_univ]
  rfl

/-- Expanding the edge cover polynomial over cardinalities `0 .. |E(G)|`. -/
theorem edgeCoverPolynomial_eq_sum_range_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    edgeCoverPolynomial G = ∑ k ∈ Finset.range (G.edgeFinset.card + 1),
      Polynomial.C (edgeCoverCount G k : ℤ) * Polynomial.X ^ k := by
  rw [edgeCoverPolynomial_def,
    sum_X_pow_card_eq_sum_range_bound (edgeCoverFinsets G) G.edgeFinset.card fun F hF ↦ ?_]
  · rfl
  · have hcov := (mem_edgeCoverFinsets G F).mp hF
    exact Finset.card_le_card fun e he ↦ mem_edgeFinset.mpr (hcov.1 he)

/-- The `k`-th coefficient of the edge cover polynomial is `edgeCoverCount G k`. -/
@[simp]
lemma coeff_edgeCoverPolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (edgeCoverPolynomial G).coeff k = (edgeCoverCount G k : ℤ) := by
  classical
  rw [edgeCoverPolynomial_eq_sum_range_card_edgeFinset, Polynomial.finsetSum_coeff]
  by_cases hk : k < G.edgeFinset.card + 1
  · simp [Finset.mem_range.mpr hk]
  · rw [edgeCoverCount_eq_zero_of_card_edgeFinset_lt G (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun hjk ↦ absurd (hjk ▸ Finset.mem_range.mp hj) (by omega)

/-- Evaluating the edge cover polynomial at `1` counts all edge covers of `G`. -/
theorem eval_one_edgeCoverPolynomial [Fintype V] (G : SimpleGraph V) :
    (edgeCoverPolynomial G).eval 1 = ((edgeCoverFinsets G).card : ℤ) := by
  rw [edgeCoverPolynomial_def, Polynomial.eval_finsetSum]; simp

/-- The edge cover polynomial of an empty graph is `1`. -/
@[simp]
lemma edgeCoverPolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    edgeCoverPolynomial G = 1 := by
  have heq : edgeCoverFinsets G = {∅} := by
    ext F
    simp only [mem_edgeCoverFinsets, Finset.mem_singleton]
    refine ⟨fun _ ↦ Finset.eq_empty_of_isEmpty F, fun h ↦ ?_⟩
    simp [h, isEdgeCover_iff]
  simp [edgeCoverPolynomial_def, heq]

/-- The edge cover polynomial of a graph with an isolated vertex is `0`. -/
theorem edgeCoverPolynomial_eq_zero_of_isolated [Fintype V] (G : SimpleGraph V)
    (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) : edgeCoverPolynomial G = 0 := by
  ext k; simp [edgeCoverCount_eq_zero_of_isolated G hiso k]

/-- Graph isomorphism induces an equivalence of edge cover finsets. -/
def Iso.edgeCoverFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : edgeCoverFinsets G ≃ edgeCoverFinsets H where
  toFun F := ⟨F.val.map e.toEquiv.toEmbedding.sym2Map, by
    simpa [Finset.coe_map] using (Iso.isEdgeCover_image_iff e (F.val : Set (Sym2 V))).mpr
      ((mem_edgeCoverFinsets G F.val).mp F.property)⟩
  invFun K := ⟨K.val.map e.symm.toEquiv.toEmbedding.sym2Map, by
    simpa [Finset.coe_map] using (Iso.isEdgeCover_image_iff e.symm (K.val : Set (Sym2 W))).mpr
      ((mem_edgeCoverFinsets H K.val).mp K.property)⟩
  left_inv F := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  right_inv K := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp [Sym2.map_map]

/-- Graph isomorphism induces an equivalence of cardinality-`k` edge cover finsets. -/
def Iso.edgeCoversOfCardEquiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : edgeCoversOfCard G k ≃ edgeCoversOfCard H k where
  toFun F := ⟨F.val.map e.toEquiv.toEmbedding.sym2Map, by
    have hF := (mem_edgeCoversOfCard G k F.val).mp F.property
    simpa [Finset.coe_map, hF.2] using
      (Iso.isEdgeCover_image_iff e (F.val : Set (Sym2 V))).mpr hF.1⟩
  invFun K := ⟨K.val.map e.symm.toEquiv.toEmbedding.sym2Map, by
    have hK := (mem_edgeCoversOfCard H k K.val).mp K.property
    simpa [Finset.coe_map, hK.2] using
      (Iso.isEdgeCover_image_iff e.symm (K.val : Set (Sym2 W))).mpr hK.1⟩
  left_inv F := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  right_inv K := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp [Sym2.map_map]

/-- Graph isomorphism preserves edge cover counts. -/
lemma Iso.edgeCoverCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : edgeCoverCount G k = edgeCoverCount H k := by
  rw [edgeCoverCount_def, edgeCoverCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (Iso.edgeCoversOfCardEquiv e k)

/-- Graph isomorphism preserves the edge cover polynomial. -/
theorem Iso.edgeCoverPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : edgeCoverPolynomial G = edgeCoverPolynomial H := by
  ext k; simp [Iso.edgeCoverCount_eq e k]

end EdgeCoverPolynomial

/-! ### 3. Edge Cover Polynomial of Complete Bipartite Graphs -/

section CompleteBipartite

/-- Canonical isomorphism swapping the two bipartition parts of a complete bipartite graph. -/
@[expose] def completeBipartiteSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

@[simp, grind =]
lemma completeBipartiteSwapIso_apply (α β : Type*) (u : α ⊕ β) :
    completeBipartiteSwapIso α β u = Equiv.sumComm α β u := rfl

@[simp, grind =]
lemma completeBipartiteSwapIso_symm_apply (α β : Type*) (v : β ⊕ α) :
    (completeBipartiteSwapIso α β).symm v = Equiv.sumComm β α v := rfl

/-- The canonical injection sending a cell `(i, j) : α × β` to the bipartite edge
`s(Sum.inl i, Sum.inr j) : Sym2 (α ⊕ β)`. -/
@[expose] def completeBipartiteEdgeMap (α β : Type*) : (α × β) ↪ Sym2 (α ⊕ β) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1

@[simp, grind =]
lemma completeBipartiteEdgeMap_apply (α β : Type*) (p : α × β) :
    completeBipartiteEdgeMap α β p = s(Sum.inl p.1, Sum.inr p.2) := rfl

/-- Bijection between subsets of `α × β` and edge subsets of `completeBipartiteGraph α β`. -/
noncomputable def completeBipartiteEdgeFinsetEquiv (α β : Type*) [Fintype α] [Fintype β] :
    Finset (α × β) ≃
      {F : Finset (Sym2 (α ⊕ β)) //
        (F : Set (Sym2 (α ⊕ β))) ⊆ (completeBipartiteGraph α β).edgeSet}
    where
  toFun S := ⟨S.map (completeBipartiteEdgeMap α β), by
    intro e he
    rw [Finset.mem_coe, Finset.mem_map] at he
    obtain ⟨⟨a, b⟩, _, rfl⟩ := he
    simp⟩
  invFun F := by
    classical exact Finset.univ.filter fun p : α × β ↦ completeBipartiteEdgeMap α β p ∈ F.val
  left_inv S := by
    classical
    ext p
    simp [Finset.mem_map]
  right_inv F := by
    classical
    apply Subtype.ext
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
    · have hedge := F.property he
      induction e with | mk u v =>
      cases u with
      | inl a =>
        cases v with
        | inl a' => simp at hedge
        | inr b => exact ⟨(a, b), he, rfl⟩
      | inr b =>
        cases v with
        | inl a => exact ⟨(a, b), by simpa [Sym2.eq_swap] using he, Sym2.eq_swap⟩
        | inr b' => simp at hedge

@[simp]
lemma completeBipartiteEdgeFinsetEquiv_apply_val (α β : Type*) [Fintype α] [Fintype β]
    (S : Finset (α × β)) :
    (completeBipartiteEdgeFinsetEquiv α β S).val = S.map (completeBipartiteEdgeMap α β) := by
  unfold completeBipartiteEdgeFinsetEquiv; rfl

lemma completeBipartiteEdgeFinsetEquiv_card (α β : Type*) [Fintype α] [Fintype β]
    (S : Finset (α × β)) : (completeBipartiteEdgeFinsetEquiv α β S).val.card = S.card :=
  Finset.card_map _

/-- A subset `S : Finset (α × β)` maps to an edge cover of `completeBipartiteGraph α β` iff every
element of `α` and every element of `β` appears in `S`. -/
lemma isEdgeCover_completeBipartiteEdgeMap_iff {α β : Type*} (S : Finset (α × β)) :
    IsEdgeCover (completeBipartiteGraph α β)
        ((S.map (completeBipartiteEdgeMap α β) : Finset (Sym2 (α ⊕ β))) : Set (Sym2 (α ⊕ β))) ↔
      (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ S) := by
  refine ⟨fun ⟨_, hcov⟩ ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩, fun ⟨hrow, hcol⟩ ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · obtain ⟨e, he, ha⟩ := hcov (Sum.inl a)
    rw [Finset.mem_coe, Finset.mem_map] at he
    obtain ⟨⟨a', b'⟩, hp, rfl⟩ := he
    simp only [completeBipartiteEdgeMap_apply, Sym2.mem_iff, Sum.inl.injEq,
      reduceCtorEq, or_false] at ha
    exact ⟨b', ha ▸ hp⟩
  · obtain ⟨e, he, hb⟩ := hcov (Sum.inr b)
    rw [Finset.mem_coe, Finset.mem_map] at he
    obtain ⟨⟨a', b'⟩, hp, rfl⟩ := he
    simp only [completeBipartiteEdgeMap_apply, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq,
      false_or] at hb
    exact ⟨a', hb ▸ hp⟩
  · intro e he
    rw [Finset.mem_coe, Finset.mem_map] at he
    obtain ⟨⟨a, b⟩, _, rfl⟩ := he
    simp
  · cases v with
    | inl a =>
      obtain ⟨b, hab⟩ := hrow a
      exact ⟨s(Sum.inl a, Sum.inr b),
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(a, b), hab, rfl⟩), by simp⟩
    | inr b =>
      obtain ⟨a, hab⟩ := hcol b
      exact ⟨s(Sum.inl a, Sum.inr b),
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(a, b), hab, rfl⟩), by simp⟩

/-- Cardinality-preserving bijection between full-row/full-column subsets of `α × β` and edge covers
of `completeBipartiteGraph α β`. -/
noncomputable def completeBipartiteEdgeCoverEquiv (α β : Type*) [Fintype α] [Fintype β] :
    {S : Finset (α × β) // (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ S)} ≃
      edgeCoverFinsets (completeBipartiteGraph α β) where
  toFun S := ⟨S.val.map (completeBipartiteEdgeMap α β),
    (mem_edgeCoverFinsets (completeBipartiteGraph α β) _).mpr
      ((isEdgeCover_completeBipartiteEdgeMap_iff S.val).mpr S.property)⟩
  invFun F :=
    let S := (completeBipartiteEdgeFinsetEquiv α β).symm
      ⟨F.val, ((mem_edgeCoverFinsets (completeBipartiteGraph α β) F.val).mp F.property).1⟩
    ⟨S, (isEdgeCover_completeBipartiteEdgeMap_iff S).mp <| by
      have hval : S.map (completeBipartiteEdgeMap α β) = F.val :=
        congrArg Subtype.val ((completeBipartiteEdgeFinsetEquiv α β).apply_symm_apply _)
      rw [hval]
      exact (mem_edgeCoverFinsets (completeBipartiteGraph α β) F.val).mp F.property⟩
  left_inv S := Subtype.ext <| by
    change (completeBipartiteEdgeFinsetEquiv α β).symm
        (completeBipartiteEdgeFinsetEquiv α β S.val) = S.val
    exact (completeBipartiteEdgeFinsetEquiv α β).symm_apply_apply S.val
  right_inv F := Subtype.ext <| by
    change ((completeBipartiteEdgeFinsetEquiv α β)
      ((completeBipartiteEdgeFinsetEquiv α β).symm
        ⟨F.val, ((mem_edgeCoverFinsets (completeBipartiteGraph α β) F.val).mp F.property).1⟩)).val =
          F.val
    exact congrArg Subtype.val ((completeBipartiteEdgeFinsetEquiv α β).apply_symm_apply _)

@[simp]
lemma completeBipartiteEdgeCoverEquiv_apply_val (α β : Type*) [Fintype α] [Fintype β]
    (S : {S : Finset (α × β) //
      (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ S)}) :
    (completeBipartiteEdgeCoverEquiv α β S).val = S.val.map (completeBipartiteEdgeMap α β) := by
  unfold completeBipartiteEdgeCoverEquiv; rfl

lemma completeBipartiteEdgeCoverEquiv_card (α β : Type*) [Fintype α] [Fintype β]
    (S : {S : Finset (α × β) //
      (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ S)}) :
    (completeBipartiteEdgeCoverEquiv α β S).val.card = S.val.card := by
  rw [completeBipartiteEdgeCoverEquiv_apply_val, Finset.card_map]

/-- The number of edges of `completeBipartiteGraph (Fin n) (Fin m)` is `n * m`. -/
theorem card_edgeFinset_completeBipartite (n m : ℕ)
    [Fintype (completeBipartiteGraph (Fin n) (Fin m)).edgeSet] :
    (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset.card = n * m := by
  have heq : (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset =
      Finset.univ.map (completeBipartiteEdgeMap (Fin n) (Fin m)) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun hedge ↦ ?_, by rintro ⟨⟨a, b⟩, rfl⟩; simp⟩
    induction e with | mk u v =>
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp at hedge
      | inr b => exact ⟨(a, b), rfl⟩
    | inr b =>
      cases v with
      | inl a => exact ⟨(a, b), Sym2.eq_swap⟩
      | inr _ => simp at hedge
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Symmetry of the edge cover polynomial of complete bipartite graphs:
$E(K_{n,m}, x) = E(K_{m,n}, x)$. -/
theorem edgeCoverPolynomial_completeBipartiteGraph_comm (n m : ℕ) :
    edgeCoverPolynomial (completeBipartiteGraph (Fin n) (Fin m)) =
      edgeCoverPolynomial (completeBipartiteGraph (Fin m) (Fin n)) :=
  Iso.edgeCoverPolynomial_eq (completeBipartiteSwapIso (Fin n) (Fin m))

private lemma sum_X_pow_card_powerset {β : Type*} (T : Finset β) :
    ∑ U ∈ T.powerset, (Polynomial.X : Polynomial ℤ) ^ U.card = (1 + Polynomial.X) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro U₁ hU₁ U₂ hU₂ heq
        have h1 : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
        have h2 : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
        have := congrArg (fun t ↦ t.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      have hcard : ∀ U ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ (insert a U).card =
          Polynomial.X * Polynomial.X ^ U.card := fun U hU ↦ by
        rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hU h), pow_succ']
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, ih, Finset.card_insert_of_notMem ha,
        pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro U hU hU'
      rw [Finset.mem_image] at hU'
      obtain ⟨V, _, rfl⟩ := hU'
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

private lemma sum_X_pow_card_nonempty_powerset {β : Type*} (T : Finset β) :
    ∑ U ∈ T.powerset.filter Finset.Nonempty, (Polynomial.X : Polynomial ℤ) ^ U.card =
      (1 + Polynomial.X) ^ T.card - 1 := by
  classical
  have hpart : T.powerset = insert ∅ (T.powerset.filter Finset.Nonempty) := by
    ext U
    simp only [Finset.mem_insert, Finset.mem_filter, ← Finset.ne_empty_iff_nonempty]
    by_cases hU : U = ∅ <;> simp [hU]
  have hnotmem : (∅ : Finset β) ∉ T.powerset.filter Finset.Nonempty := by simp
  have htot := sum_X_pow_card_powerset T
  rw [hpart, Finset.sum_insert hnotmem, Finset.card_empty, pow_zero] at htot
  exact eq_sub_of_add_eq' htot

private lemma sum_rowCovering_in_cols {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Finset β) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (α × β) ↦
        (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
      (Polynomial.X : Polynomial ℤ) ^ S.card =
      ((1 + Polynomial.X) ^ T.card - 1) ^ Fintype.card α := by
  let ℱ : Finset (Finset β) := T.powerset.filter Finset.Nonempty
  let toRow : (α → Finset β) → Finset (α × β) :=
    fun f ↦ Finset.univ.biUnion fun a : α ↦
      (f a).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let dom : Finset (α → Finset β) := Fintype.piFinset fun _ : α ↦ ℱ
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (α × β) ↦
        (∀ a : α, ∃ b : β, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
      (Polynomial.X : Polynomial ℤ) ^ S.card =
      ∑ f ∈ dom, ∏ a : α, (Polynomial.X : Polynomial ℤ) ^ (f a).card := by
    refine Finset.sum_nbij' (fun S a ↦ (S.filter fun p ↦ p.1 = a).image Prod.snd) toRow
      ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨_, hrow, hcol⟩ := Finset.mem_filter.mp hS
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact hcol (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mp hp).1)
      · obtain ⟨b, hab⟩ := hrow a
        exact ⟨b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hab, rfl⟩, rfl⟩⟩
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun a ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨_, hne⟩ := Finset.mem_filter.mp (hf a)
        obtain ⟨b, hb⟩ := hne
        exact ⟨b, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩
      · obtain ⟨⟨a, b'⟩, hp, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨a', _, hmap⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨b'', hb'', heq⟩ := Finset.mem_map.mp hmap
        have : b'' = b' := (Prod.mk.inj heq).2
        subst this
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp (hf a')).1 hb''
    · intro S _
      ext ⟨a, b⟩
      simp only [toRow, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun hab ↦ ⟨a, b, ⟨(a, b), ⟨hab, rfl⟩, rfl⟩, rfl⟩⟩
      rintro ⟨a', b', ⟨⟨a'', b''⟩, ⟨hp, rfl⟩, rfl⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hp
    · intro f _
      funext a
      ext b
      simp only [toRow, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_map]
      refine ⟨?_, fun hb ↦ ⟨(a, b), ⟨⟨a, b, hb, rfl⟩, rfl⟩, rfl⟩⟩
      rintro ⟨⟨a₁, b₁⟩, ⟨⟨a₂, b₂, hb₂, heq⟩, rfl⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hb₂
    · intro S _
      have hcard : S.card = ∑ a : α, ((S.filter fun p ↦ p.1 = a).image Prod.snd).card := by
        have hdisj : S = Finset.univ.biUnion fun a : α ↦ S.filter fun p ↦ p.1 = a := by
          ext ⟨a, b⟩; simp
        conv_lhs => rw [hdisj]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          symm
          exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦
            Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
        · intro a₁ _ a₂ _ hne
          change Disjoint (S.filter fun p ↦ p.1 = a₁) (S.filter fun p ↦ p.1 = a₂)
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      rw [hcard, Finset.prod_pow_eq_pow_sum]
  rw [hbij]
  have hprod' : ∏ _a : α, ∑ U ∈ ℱ, (Polynomial.X : Polynomial ℤ) ^ U.card =
      ∑ f ∈ dom, ∏ a : α, (Polynomial.X : Polynomial ℤ) ^ (f a).card :=
    Finset.prod_univ_sum (t := fun _ : α ↦ ℱ)
      (f := fun (_a : α) (U : Finset β) ↦ (Polynomial.X : Polynomial ℤ) ^ U.card)
  rw [← hprod', Finset.prod_const, Finset.card_univ, sum_X_pow_card_nonempty_powerset]

private lemma sum_neg_one_pow_sub_card_of_subset {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset β) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset β ↦ C ⊆ T),
      ((-1 : Polynomial ℤ) ^ (Fintype.card β - T.card)) =
      if C = Finset.univ then 1 else 0 := by
  let D : Finset β := Finset.univ \ C
  have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset β ↦ C ⊆ T),
      ((-1 : Polynomial ℤ) ^ (Fintype.card β - T.card)) =
      ∑ U ∈ D.powerset, (-1 : Polynomial ℤ) ^ U.card := by
    refine Finset.sum_nbij' (fun T ↦ Finset.univ \ T) (fun U ↦ Finset.univ \ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hCT : C ⊆ T := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powerset]
      intro b hb
      rw [Finset.mem_sdiff] at hb ⊢
      exact ⟨hb.1, fun hC ↦ hb.2 (hCT hC)⟩
    · intro U hU
      have hUD : U ⊆ D := Finset.mem_powerset.mp hU
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ b, fun hbU ↦ (Finset.mem_sdiff.mp (hUD hbU)).2 hb⟩
    · intro T _
      ext b; simp
    · intro U _
      ext b; simp
    · intro T _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  rw [hbij]
  have hpow : ∑ U ∈ D.powerset, (-1 : Polynomial ℤ) ^ U.card =
      (1 + (-1 : Polynomial ℤ)) ^ D.card := by
    have hX := sum_X_pow_card_powerset D
    have hcomp := congrArg (Polynomial.eval (-1 : ℤ)) hX
    rw [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X] at hcomp
    have hmap : ∑ U ∈ D.powerset, (-1 : Polynomial ℤ) ^ U.card =
        Polynomial.C (∑ U ∈ D.powerset, (-1 : ℤ) ^ U.card) := by
      simp [map_sum]
    rw [hmap]
    have hcomp' : ∑ U ∈ D.powerset, (-1 : ℤ) ^ U.card = (1 + (-1 : ℤ)) ^ D.card := by
      simpa using hcomp
    rw [hcomp', map_pow, map_add, map_one, map_neg, map_one]
  rw [hpow, add_neg_cancel]
  by_cases hC : C = Finset.univ
  · have hD : D = ∅ := by simp [D, hC]
    simp [hC, hD]
  · have hD : D.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hDe
      apply hC
      ext b
      simp only [Finset.mem_univ, iff_true]
      by_contra hb
      have : b ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
      simp [hDe] at this
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC, zero_pow (Finset.card_pos.mpr hD).ne']

/-- **Akbari–Oboudi (2013)**: The edge cover polynomial of the complete bipartite graph
$K_{n,m}$ is given by
$$E(K_{n,m}, x) = \sum_{k=0}^{m} (-1)^{m-k} \binom{m}{k} \bigl((1 + x)^k - 1\bigr)^n.$$ -/
theorem edgeCoverPolynomial_completeBipartiteGraph (n m : ℕ) :
    edgeCoverPolynomial (completeBipartiteGraph (Fin n) (Fin m)) =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : Polynomial ℤ) ^ (m - k) * Polynomial.C ((m.choose k : ℕ) : ℤ)) *
          ((1 + Polynomial.X) ^ k - 1) ^ n := by
  let rowCov : Finset (Finset (Fin n × Fin m)) :=
    Finset.univ.filter fun S : Finset (Fin n × Fin m) ↦ ∀ a : Fin n, ∃ b : Fin m, (a, b) ∈ S
  have hlhs : edgeCoverPolynomial (completeBipartiteGraph (Fin n) (Fin m)) =
      ∑ S ∈ rowCov.filter (fun S ↦ S.image Prod.snd = Finset.univ),
        (Polynomial.X : Polynomial ℤ) ^ S.card := by
    rw [edgeCoverPolynomial_def, ← Finset.sum_coe_sort]
    symm
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      ((Equiv.subtypeEquivRight fun S : Finset (Fin n × Fin m) ↦ by
        simp only [rowCov, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff,
          Finset.mem_image, Prod.exists, exists_eq_right, iff_true]).trans
        (completeBipartiteEdgeCoverEquiv (Fin n) (Fin m)))
      _ _ fun S ↦ by simp
  have hie : ∑ T : Finset (Fin m),
      (-1 : Polynomial ℤ) ^ (m - T.card) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin m) ↦
          (∀ a : Fin n, ∃ b : Fin m, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
          (Polynomial.X : Polynomial ℤ) ^ S.card =
      ∑ S ∈ rowCov.filter (fun S ↦ S.image Prod.snd = Finset.univ),
        (Polynomial.X : Polynomial ℤ) ^ S.card := by
    have hswap : ∑ T : Finset (Fin m),
        (-1 : Polynomial ℤ) ^ (m - T.card) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin m) ↦
            (∀ a : Fin n, ∃ b : Fin m, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
            (Polynomial.X : Polynomial ℤ) ^ S.card =
        ∑ S ∈ rowCov, (Polynomial.X : Polynomial ℤ) ^ S.card *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ S.image Prod.snd ⊆ T),
            (-1 : Polynomial ℤ) ^ (m - T.card) := by
      simp_rw [Finset.mul_sum]
      calc
        ∑ T : Finset (Fin m),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin m) ↦
              (∀ a : Fin n, ∃ b : Fin m, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
              (-1 : Polynomial ℤ) ^ (m - T.card) * (Polynomial.X : Polynomial ℤ) ^ S.card
          = ∑ T : Finset (Fin m), ∑ S ∈ rowCov,
              if S.image Prod.snd ⊆ T then
                (-1 : Polynomial ℤ) ^ (m - T.card) * (Polynomial.X : Polynomial ℤ) ^ S.card
              else 0 := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp [rowCov]
        _ = ∑ S ∈ rowCov, ∑ T : Finset (Fin m),
              if S.image Prod.snd ⊆ T then
                (Polynomial.X : Polynomial ℤ) ^ S.card * (-1 : Polynomial ℤ) ^ (m - T.card)
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ S ∈ rowCov,
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ S.image Prod.snd ⊆ T),
                (Polynomial.X : Polynomial ℤ) ^ S.card * (-1 : Polynomial ℤ) ^ (m - T.card) := by
            refine Finset.sum_congr rfl fun S _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap]
    have hinner : ∀ S ∈ rowCov,
        (Polynomial.X : Polynomial ℤ) ^ S.card *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ S.image Prod.snd ⊆ T),
            (-1 : Polynomial ℤ) ^ (m - T.card) =
          if S.image Prod.snd = Finset.univ then (Polynomial.X : Polynomial ℤ) ^ S.card else 0 := by
      intro S _
      have hcard := sum_neg_one_pow_sub_card_of_subset (S.image Prod.snd)
      rw [Fintype.card_fin] at hcard
      rw [hcard]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  rw [hlhs, ← hie]
  have hrow : ∀ T : Finset (Fin m),
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin m) ↦
        (∀ a : Fin n, ∃ b : Fin m, (a, b) ∈ S) ∧ S.image Prod.snd ⊆ T),
        (Polynomial.X : Polynomial ℤ) ^ S.card =
        ((1 + Polynomial.X) ^ T.card - 1) ^ n := fun T ↦ by
    have h := sum_rowCovering_in_cols (α := Fin n) T
    rw [Fintype.card_fin] at h
    convert h using 2
    ext S
    simp
  simp_rw [hrow]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin m) ↦ T.card)
    (t := Finset.range (m + 1)) fun T _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k),
      (-1 : Polynomial ℤ) ^ (m - T.card) * ((1 + Polynomial.X) ^ T.card - 1) ^ n =
      (-1 : Polynomial ℤ) ^ (m - k) * ((1 + Polynomial.X) ^ k - 1) ^ n := fun T hT ↦ by
    rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hchoose : (Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k)).card = m.choose k := by
    have : Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
      ext T; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hchoose, ← Polynomial.C_eq_natCast]
  ring

/-- Benchmark evaluation: $E(K_{1,2}, x) = x^2$. -/
theorem edgeCoverPolynomial_completeBipartiteGraph_one_two :
    edgeCoverPolynomial (completeBipartiteGraph (Fin 1) (Fin 2)) = Polynomial.X ^ 2 := by
  rw [edgeCoverPolynomial_completeBipartiteGraph]
  simp [Finset.sum_range_succ]
  ring

/-- Benchmark evaluation: $E(K_{2,2}, x) = x^4 + 4 x^3 + 2 x^2$. -/
theorem edgeCoverPolynomial_completeBipartiteGraph_two_two :
    edgeCoverPolynomial (completeBipartiteGraph (Fin 2) (Fin 2)) =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 := by
  rw [edgeCoverPolynomial_completeBipartiteGraph]
  simp [Finset.sum_range_succ]
  ring

end CompleteBipartite

end PaperLib.SimpleGraph
