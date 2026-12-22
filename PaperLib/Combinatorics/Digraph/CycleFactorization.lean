module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Digraph Arc Decompositions, $H$-Factorizations, and Directed Cycle Factorizations

This module develops arc decompositions, spanning $H$-factors and $H$-factorizations, directed
$m$-cycle factorizations, two-cycle $(C_m, C_n)$-factorizations, and the Burgess–Šajna even-cycle
factorization of symmetric complete bipartite digraphs for directed graphs (`Digraph V`) on
arbitrary and finite vertex types:

1. **Wreath product (`lexProd`), disjoint copies, and bidirected graph identities**:
   associativity and congruence isomorphisms for `Digraph.lexProd` and `Digraph.disjointCopies`,
   unit and empty-base identifications `(⊥ : Digraph ι).lexProd D = disjointCopies ι D` and
   `(⊥ : Digraph U).lexProd ⊥ = ⊥`, compatibility with `SimpleGraph.toDigraph`, and the identity
   `((⊤ : SimpleGraph (Fin y)).toDigraph).lexProd (⊥ : Digraph (Fin x)) =
   (SimpleGraph.completeEquipartiteGraph y x).toDigraph`.
2. **Arc decompositions (`Digraph.IsArcDecomposition`)**:
   indexed pairwise arc-disjoint decompositions `⨆ i, H i = D`, unique arc ownership, index
   reindexings, transport along digraph isomorphisms, dependent `Sigma` refinement, stability under
   `lexProd · ⊥`, and the canonical binary decomposition of `(⊤ : SimpleGraph (X × Y)).toDigraph`
   into fiberwise cliques `disjointCopies X (⊤ : SimpleGraph Y).toDigraph` and cross-fiber blow-up
   `((⊤ : SimpleGraph X).toDigraph).lexProd (⊥ : Digraph Y)`.
3. **Spanning factors (`Digraph.IsHFactor`) and factorizations (`Digraph.HasHFactorization`)**:
   spanning subdigraphs partitioned into vertex-disjoint induced copies of `H`, isomorphism
   invariance, divisibility of vertex cardinalities, preservation of regular outdegrees and
   indegrees, lifting of pattern arc decompositions (`IsHFactor.lift_isArcDecomposition`), and
   bridges between set-based factorizations and finite indexed arc decompositions.
4. **Directed cycle factors (`Digraph.IsDirectedCycleFactor`) and permutation bridge**:
   characterization of spanning directed $m$-cycle factors on finite nonempty vertex types via
   fixed-period directed $1$-factors `σ : Equiv.Perm V`, regularity count for uniform cycle
   factorizations (`Digraph.HasDirectedCycleFactorization`), and divisibility/degree necessary
   conditions for two-cycle factorizations (`Digraph.HasTwoDirectedCycleFactorization`).
5. **Constructive Burgess–Šajna bipartite cycle factorization**:
   explicit decomposition of `(SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph` into
   `m * x / 2` arc-disjoint spanning directed $m$-cycle factors for every even `m ≥ 2` and `x ≥ 1`.

## Main declarations

- `Digraph.Iso.lexProdAssoc`, `Digraph.Iso.lexProdCongr`, `Digraph.Iso.disjointCopiesCongr`,
  `Digraph.botLexProdIsoDisjointCopies`, `Digraph.botLexProdBotIsoBot`,
  `Digraph.toDigraph_lexProd_bot`, `Digraph.topToDigraphLexProdBotIsoCompleteEquipartite`
- `Digraph.IsArcDecomposition`, `Digraph.IsArcDecomposition.sigma`,
  `Digraph.IsArcDecomposition.lexProd_bot`, `Digraph.isArcDecomposition_complete_prod`
- `Digraph.IsHFactor`, `Digraph.IsHFactor.lift_isArcDecomposition`, `Digraph.HasHFactorization`
- `Digraph.IsDirectedCycleFactor`, `Digraph.isDirectedCycleFactor_iff_exists_perm`,
  `Digraph.HasDirectedCycleFactorization`, `Digraph.HasTwoDirectedCycleFactorization`
- `Digraph.burgess_sajna_completeEquipartite_two_decomposition`,
  `Digraph.burgess_sajna_completeEquipartite_two_directedCycleFactorization`

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Wreath Product, Disjoint Copies, and Bidirected Graph Identities -/

section LexProdIdentities
variable {U U' V V' W ι ι' : Type*}

/-- Associativity isomorphism `((G.lexProd H).lexProd J).Iso (G.lexProd (H.lexProd J))` for the
digraph lexicographic (wreath) product. -/
def Iso.lexProdAssoc (G : Digraph U) (H : Digraph V) (J : Digraph W) :
    ((G.lexProd H).lexProd J).Iso (G.lexProd (H.lexProd J)) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' := by
    rintro ⟨⟨u₁, v₁⟩, w₁⟩ ⟨⟨u₂, v₂⟩, w₂⟩
    simp only [Equiv.prodAssoc_apply, lexProd_adj, Prod.mk.injEq]
    tauto

@[simp] theorem Iso.lexProdAssoc_apply (G : Digraph U) (H : Digraph V) (J : Digraph W)
    (p : (U × V) × W) : Iso.lexProdAssoc G H J p = (p.1.1, (p.1.2, p.2)) := by rfl

@[simp] theorem Iso.lexProdAssoc_symm_apply (G : Digraph U) (H : Digraph V) (J : Digraph W)
    (p : U × (V × W)) : (Iso.lexProdAssoc G H J).symm p = ((p.1, p.2.1), p.2.2) := by rfl

/-- Congruence of `Digraph.lexProd` along digraph isomorphisms in both factors. -/
def Iso.lexProdCongr {G : Digraph U} {G' : Digraph U'} {H : Digraph V} {H' : Digraph V'}
    (e₁ : G.Iso G') (e₂ : H.Iso H') : (G.lexProd H).Iso (G'.lexProd H') where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp [lexProd_adj, e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff]

@[simp] theorem Iso.lexProdCongr_apply {G : Digraph U} {G' : Digraph U'} {H : Digraph V}
    {H' : Digraph V'} (e₁ : G.Iso G') (e₂ : H.Iso H') (p : U × V) :
    Iso.lexProdCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := by rfl

@[simp] theorem Iso.lexProdCongr_symm_apply {G : Digraph U} {G' : Digraph U'} {H : Digraph V}
    {H' : Digraph V'} (e₁ : G.Iso G') (e₂ : H.Iso H') (p : U' × V') :
    (Iso.lexProdCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := by rfl

/-- Congruence of `Digraph.disjointCopies` along an index equivalence and a digraph isomorphism. -/
def Iso.disjointCopiesCongr {G : Digraph V} {G' : Digraph V'} (e₁ : ι ≃ ι') (e₂ : G.Iso G') :
    (disjointCopies ι G).Iso (disjointCopies ι' G') where
  toEquiv := e₁.prodCongr e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    simp [disjointCopies_adj, e₁.injective.eq_iff, e₂.map_rel_iff]

@[simp] theorem Iso.disjointCopiesCongr_apply {G : Digraph V} {G' : Digraph V'} (e₁ : ι ≃ ι')
    (e₂ : G.Iso G') (p : ι × V) :
    Iso.disjointCopiesCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := by rfl

@[simp] theorem Iso.disjointCopiesCongr_symm_apply {G : Digraph V} {G' : Digraph V'} (e₁ : ι ≃ ι')
    (e₂ : G.Iso G') (p : ι' × V') :
    (Iso.disjointCopiesCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := by rfl

/-- The lexicographic product `(⊥ : Digraph ι).lexProd D` coincides with `disjointCopies ι D`. -/
@[simp] theorem bot_lexProd_eq_disjointCopies (ι : Type*) (D : Digraph V) :
    (⊥ : Digraph ι).lexProd D = disjointCopies ι D := by
  ext p q; simp [lexProd_adj, disjointCopies_adj]

/-- Canonical isomorphism between `(⊥ : Digraph ι).lexProd D` and `disjointCopies ι D`. -/
def botLexProdIsoDisjointCopies (ι : Type*) (D : Digraph V) :
    ((⊥ : Digraph ι).lexProd D).Iso (disjointCopies ι D) where
  toEquiv := Equiv.refl (ι × V)
  map_rel_iff' := by simp [disjointCopies_adj]

/-- Disjoint copies of the empty digraph form the empty digraph on the product type. -/
@[simp] theorem disjointCopies_bot (U W : Type*) :
    disjointCopies U (⊥ : Digraph W) = (⊥ : Digraph (U × W)) := by
  ext p q; simp [disjointCopies_adj]

/-- The lexicographic product of two empty digraphs is the empty digraph on the product type. -/
theorem bot_lexProd_bot (U W : Type*) :
    (⊥ : Digraph U).lexProd (⊥ : Digraph W) = (⊥ : Digraph (U × W)) := by
  simp

/-- Canonical isomorphism between `(⊥ : Digraph U).lexProd (⊥ : Digraph W)` and
`(⊥ : Digraph (U × W))`. -/
def botLexProdBotIsoBot (U W : Type*) :
    ((⊥ : Digraph U).lexProd (⊥ : Digraph W)).Iso (⊥ : Digraph (U × W)) where
  toEquiv := Equiv.refl (U × W)
  map_rel_iff' := by simp

/-- Taking the bidirected digraph commutes with lexicographic blow-up by an edgeless graph. -/
@[simp] theorem toDigraph_lexProd_bot (G : SimpleGraph U) (W : Type*) :
    (G.lexProd (⊥ : SimpleGraph W)).toDigraph = G.toDigraph.lexProd (⊥ : Digraph W) := by
  ext p q; simp [SimpleGraph.lexProd_adj, lexProd_adj]

/-- Blowing up `(⊤ : SimpleGraph (Fin y)).toDigraph` by `(⊥ : Digraph (Fin x))` equals the
bidirected complete equipartite digraph `(SimpleGraph.completeEquipartiteGraph y x).toDigraph`. -/
@[simp] theorem top_toDigraph_lexProd_bot_eq_completeEquipartite (y x : ℕ) :
    ((⊤ : SimpleGraph (Fin y)).toDigraph).lexProd (⊥ : Digraph (Fin x)) =
      (SimpleGraph.completeEquipartiteGraph y x).toDigraph := by
  ext p q; simp [lexProd_adj]

/-- Canonical isomorphism from `((⊤ : SimpleGraph (Fin y)).toDigraph).lexProd (⊥ : Digraph (Fin x))`
to `(SimpleGraph.completeEquipartiteGraph y x).toDigraph`. -/
def topToDigraphLexProdBotIsoCompleteEquipartite (y x : ℕ) :
    (((⊤ : SimpleGraph (Fin y)).toDigraph).lexProd (⊥ : Digraph (Fin x))).Iso
      (SimpleGraph.completeEquipartiteGraph y x).toDigraph where
  toEquiv := Equiv.refl (Fin y × Fin x)
  map_rel_iff' := by simp

end LexProdIdentities

/-! ### Section 2: Arc Decompositions -/

section ArcDecomposition
variable {V V' W ι ι' : Type*}

/-- An indexed family `H : ι → Digraph V` is an **arc decomposition** of `D : Digraph V` if its
members are pairwise arc-disjoint and their supremum equals `D`. -/
def IsArcDecomposition (D : Digraph V) (H : ι → Digraph V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = D

/-- Definitional unfolding of `Digraph.IsArcDecomposition`. -/
lemma isArcDecomposition_def (D : Digraph V) (H : ι → Digraph V) :
    D.IsArcDecomposition H = (Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = D) := by rfl

@[simp, grind =] theorem isArcDecomposition_iff {D : Digraph V} {H : ι → Digraph V} :
    D.IsArcDecomposition H ↔ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = D := by rfl

/-- Pairwise disjointness of the parts in an arc decomposition. -/
theorem IsArcDecomposition.pairwise_disjoint {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) : Pairwise (fun i j ↦ Disjoint (H i) (H j)) := h.1

/-- Supremum identity `⨆ i, H i = D` for an arc decomposition. -/
theorem IsArcDecomposition.iSup_eq {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) : ⨆ i, H i = D := h.2

/-- Every part of an arc decomposition of `D` is a spanning subdigraph of `D`. -/
theorem IsArcDecomposition.le {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) (i : ι) : H i ≤ D :=
  h.2 ▸ le_iSup H i

/-- An arc belongs to `D` if and only if it belongs to some piece `H i` of the decomposition. -/
theorem IsArcDecomposition.adj_iff {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) {u v : V} : D.Adj u v ↔ ∃ i, (H i).Adj u v := by
  rw [← h.2, iSup_adj]

/-- Distinct pieces of an arc decomposition share no common directed arc. -/
theorem IsArcDecomposition.adj_unique {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) {i j : ι} {u v : V} (hi : (H i).Adj u v) (hj : (H j).Adj u v) :
    i = j := by
  by_contra hne
  have hbot : (H i ⊓ H j).Adj u v := ⟨hi, hj⟩
  rw [(h.1 hne).eq_bot] at hbot
  exact hbot

/-- Characterization of `IsArcDecomposition` directly in terms of unique arc ownership. -/
private theorem isArcDecomposition_iff_forall_adj {D : Digraph V} {H : ι → Digraph V} :
    D.IsArcDecomposition H ↔
      (∀ i j, i ≠ j → ∀ u v, ¬ ((H i).Adj u v ∧ (H j).Adj u v)) ∧
        ∀ u v, D.Adj u v ↔ ∃ i, (H i).Adj u v := by
  rw [isArcDecomposition_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h i j hij u v ⟨hi, hj⟩ ↦ ?_, fun h i j hij ↦ ?_⟩
    · have hbot : (H i ⊓ H j).Adj u v := ⟨hi, hj⟩
      rw [(h hij).eq_bot] at hbot; exact hbot
    · dsimp only
      rw [disjoint_iff]; ext u v; simp only [inf_adj, bot_adj, iff_false]
      exact h i j hij u v
  · refine ⟨fun h u v ↦ by rw [← h, iSup_adj], fun h ↦ ?_⟩
    ext u v; rw [iSup_adj, h u v]

/-- Reindexing an arc decomposition along an equivalence `e : ι' ≃ ι` preserves
`IsArcDecomposition`. -/
theorem IsArcDecomposition.comp_equiv {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) (e : ι' ≃ ι) : D.IsArcDecomposition (H ∘ e) := by
  rw [isArcDecomposition_iff_forall_adj] at h ⊢
  refine ⟨fun i j hij u v hab ↦ h.1 (e i) (e j) (e.injective.ne hij) u v hab, fun u v ↦ ?_⟩
  rw [h.2 u v]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨i', hi'⟩ ↦ ⟨e i', hi'⟩⟩

/-- Pushing an arc decomposition forward along a digraph isomorphism `e : D.Iso D'`. -/
theorem IsArcDecomposition.congr {D : Digraph V} {D' : Digraph V'} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) (e : D.Iso D') :
    D'.IsArcDecomposition (fun i ↦ (H i).mapEquiv e.toEquiv) := by
  rw [isArcDecomposition_iff_forall_adj] at h ⊢
  refine ⟨fun i j hij u v ⟨hi, hj⟩ ↦ h.1 i j hij (e.symm u) (e.symm v) ⟨hi, hj⟩, fun u v ↦ ?_⟩
  simp only [mapEquiv_adj]
  change D'.Adj u v ↔ ∃ i, (H i).Adj (e.symm u) (e.symm v)
  rw [← h.2 (e.symm u) (e.symm v)]
  exact ⟨fun huv ↦ e.symm.map_rel_iff.mpr huv, fun huv ↦ e.symm.map_rel_iff.mp huv⟩

/-- **Refinement of arc decompositions**: if `H` is an arc decomposition of `D` and for each `i`,
`G i` is an arc decomposition of `H i`, then `fun p : Σ i, κ i ↦ G p.1 p.2` is an arc decomposition
of `D`. -/
theorem IsArcDecomposition.sigma {D : Digraph V} {H : ι → Digraph V} {κ : ι → Type*}
    {G : ∀ i, κ i → Digraph V} (hH : D.IsArcDecomposition H)
    (hG : ∀ i, (H i).IsArcDecomposition (G i)) :
    D.IsArcDecomposition (fun p : Σ i, κ i ↦ G p.1 p.2) := by
  rw [isArcDecomposition_iff_forall_adj]
  refine ⟨fun p q hpq u v ⟨hp, hq⟩ ↦ hpq ?_, fun u v ↦ ?_⟩
  · have hij : p.1 = q.1 := hH.adj_unique ((hG p.1).le p.2 hp) ((hG q.1).le q.2 hq)
    cases p with | mk i ki => cases q with | mk j kj =>
      subst hij
      exact congrArg (Sigma.mk i) ((hG i).adj_unique hp hq)
  · rw [hH.adj_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ let ⟨k, hk⟩ := (hG i).adj_iff.mp hi; ⟨⟨i, k⟩, hk⟩,
      fun ⟨⟨i, k⟩, hk⟩ ↦ ⟨i, (hG i).le k hk⟩⟩

/-- Blowing up every piece of an arc decomposition of `D` by `(⊥ : Digraph W)` yields an arc
decomposition of `D.lexProd (⊥ : Digraph W)`. -/
theorem IsArcDecomposition.lexProd_bot {D : Digraph V} {H : ι → Digraph V}
    (h : D.IsArcDecomposition H) (W : Type*) :
    (D.lexProd (⊥ : Digraph W)).IsArcDecomposition (fun i ↦ (H i).lexProd (⊥ : Digraph W)) := by
  rw [isArcDecomposition_iff_forall_adj] at h ⊢
  refine ⟨fun i j hij p q ⟨hi, hj⟩ ↦ ?_, fun p q ↦ ?_⟩
  · simp only [lexProd_adj, bot_adj, and_false, or_false] at hi hj
    exact h.1 i j hij p.1 q.1 ⟨hi, hj⟩
  · simp only [lexProd_adj, bot_adj, and_false, or_false, h.2 p.1 q.1]

/-- Canonical binary arc decomposition of the bidirected complete digraph on `X × Y` into fiberwise
complete digraphs `disjointCopies X ((⊤ : SimpleGraph Y).toDigraph)` and the cross-fiber blow-up
`((⊤ : SimpleGraph X).toDigraph).lexProd (⊥ : Digraph Y)`. -/
theorem isArcDecomposition_complete_prod (X Y : Type*) :
    ((⊤ : SimpleGraph (X × Y)).toDigraph).IsArcDecomposition
      (Bool.rec (disjointCopies X ((⊤ : SimpleGraph Y).toDigraph))
        (((⊤ : SimpleGraph X).toDigraph).lexProd (⊥ : Digraph Y))) := by
  rw [isArcDecomposition_iff_forall_adj]
  refine ⟨fun b₁ b₂ hb ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨h₁, h₂⟩ ↦ ?_, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · exact hb rfl
    · simp only [disjointCopies_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, lexProd_adj,
        bot_adj, and_false, or_false] at h₁ h₂
      exact h₂ h₁.1
    · simp only [disjointCopies_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, lexProd_adj,
        bot_adj, and_false, or_false] at h₁ h₂
      exact h₁ h₂.1
    · exact hb rfl
  · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_eq, Prod.mk.injEq,
      Bool.exists_bool, disjointCopies_adj, lexProd_adj, bot_adj, and_false, or_false]
    by_cases hx : x₁ = x₂ <;> simp [hx]

/-- On a finite vertex type and finite index type, vertex outdegree is additive across an arc
decomposition. -/
theorem IsArcDecomposition.outDegree_eq_sum [Fintype V] [Fintype ι] {D : Digraph V}
    {H : ι → Digraph V} (h : D.IsArcDecomposition H) (v : V) :
    D.outDegree v = ∑ i, (H i).outDegree v := by
  classical
  simp_rw [outDegree_eq_card_filter]
  have hunion : (Finset.univ.filter fun w : V ↦ D.Adj v w) =
      Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter fun w : V ↦ (H i).Adj v w) := by
    ext w
    simp [h.adj_iff]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i : ι ↦ Finset.univ.filter fun w : V ↦ (H i).Adj v w) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_filter]
    intro w _ hi hj
    exact hij (h.adj_unique hi hj)
  rw [hunion, Finset.card_biUnion hdisj]

end ArcDecomposition

/-! ### Section 3: Spanning Factors and Factorizations -/

section Factors
variable {U V V' W W' ι : Type*}

/-- A digraph `F : Digraph V` is an **$H$-factor** of `D : Digraph V` (for a pattern digraph
`H : Digraph W`) if `F ≤ D` and `V` admits a nonempty pairwise-disjoint partition `P` such that
every arc of `F` lies inside a single block of `P` and every block `S ∈ P` induces in `F` a
digraph isomorphic to `H`. -/
def IsHFactor (D : Digraph V) (H : Digraph W) (F : Digraph V) : Prop :=
  F ≤ D ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
    (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
    ∀ S ∈ P, Nonempty ((F.induce S).Iso H)

/-- Definitional unfolding of `Digraph.IsHFactor`. -/
lemma isHFactor_def (D : Digraph V) (H : Digraph W) (F : Digraph V) :
    D.IsHFactor H F =
      (F ≤ D ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
        (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
        ∀ S ∈ P, Nonempty ((F.induce S).Iso H)) := by rfl

@[simp, grind =] theorem isHFactor_iff {D : Digraph V} {H : Digraph W} {F : Digraph V} :
    D.IsHFactor H F ↔
      F ≤ D ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
        (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
        ∀ S ∈ P, Nonempty ((F.induce S).Iso H) := by rfl

/-- Every `H`-factor of `D` is a spanning subdigraph of `D`. -/
theorem IsHFactor.le {D F : Digraph V} {H : Digraph W} (h : D.IsHFactor H F) : F ≤ D := h.1

/-- `IsHFactor` is upward closed in the host digraph `D`. -/
theorem IsHFactor.mono {D₁ D₂ F : Digraph V} {H : Digraph W} (hle : D₁ ≤ D₂)
    (h : D₁.IsHFactor H F) : D₂.IsHFactor H F :=
  ⟨h.1.trans hle, h.2⟩

/-- Pushing an `H`-factor forward along a host digraph isomorphism `e : D.Iso D'`. -/
theorem IsHFactor.congr {D F : Digraph V} {D' : Digraph V'} {H : Digraph W}
    (h : D.IsHFactor H F) (e : D.Iso D') :
    D'.IsHFactor H (F.mapEquiv e.toEquiv) := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  refine ⟨?_, (fun S ↦ e '' S) '' P, hPne.image _, ?_, ?_, ?_, ?_⟩
  · intro u' v' huv'
    rw [mapEquiv_adj] at huv'
    exact (e.symm.map_rel_iff (a := u') (b := v')).mp (hFD huv')
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
    have hS12 : S₁ ≠ S₂ := fun hEq ↦ hne (congrArg _ hEq)
    exact Set.disjoint_image_of_injective e.injective (hPdisj hS₁ hS₂ hS12)
  · ext v'
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
    have hv : e.symm v' ∈ ⋃₀ P := hPuniv ▸ Set.mem_univ _
    obtain ⟨S, hS, hvS⟩ := Set.mem_sUnion.mp hv
    exact ⟨S, hS, e.symm v', hvS, e.apply_symm_apply v'⟩
  · intro u' v' huv'
    rw [mapEquiv_adj] at huv'
    obtain ⟨S, hS, huS, hvS⟩ := hFarc huv'
    exact ⟨e '' S, ⟨S, hS, rfl⟩, ⟨e.symm u', huS, e.apply_symm_apply u'⟩,
      ⟨e.symm v', hvS, e.apply_symm_apply v'⟩⟩
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨φ⟩ := hPiso S hS
    have himg : (isoMapEquiv F e.toEquiv) '' S = e '' S := rfl
    exact ⟨((isoMapEquiv F e.toEquiv).induce himg).symm.trans φ⟩

/-- Replacing the pattern `H` along a digraph isomorphism `e : H.Iso H'` preserves `IsHFactor`. -/
theorem IsHFactor.congr_pattern {D F : Digraph V} {H : Digraph W} {H' : Digraph W'}
    (h : D.IsHFactor H F) (e : H.Iso H') : D.IsHFactor H' F := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  exact ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, fun S hS ↦ let ⟨φ⟩ := hPiso S hS; ⟨φ.trans e⟩⟩

/-- Every digraph `D` is a `D`-factor of itself. -/
theorem isHFactor_self (D : Digraph V) : D.IsHFactor D D := by
  refine ⟨le_rfl, {Set.univ}, Set.singleton_nonempty _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun _ _ _ ↦ ⟨Set.univ, rfl, trivial, trivial⟩, ?_⟩
  rintro S rfl
  exact ⟨⟨Equiv.Set.univ V, by simp [induce_adj]⟩⟩

/-- Taking `ι`-many disjoint copies preserves `IsHFactor` when `ι` is nonempty. -/
theorem IsHFactor.disjointCopies {D F : Digraph V} {H : Digraph W} (h : D.IsHFactor H F)
    (ι : Type*) [Nonempty ι] : (Digraph.disjointCopies ι D).IsHFactor H
      (Digraph.disjointCopies ι F) := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  let Q : Set (Set (ι × V)) := { B | ∃ (i : ι) (S : Set V), S ∈ P ∧ B = ({i} : Set ι) ×ˢ S }
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨S₀, hS₀⟩ := hPne
  refine ⟨fun _ _ ⟨hij, hadj⟩ ↦ ⟨hij, hFD hadj⟩, Q, ⟨({i₀} : Set ι) ×ˢ S₀, i₀, S₀, hS₀, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, S₁, hS₁, rfl⟩ _ ⟨i₂, S₂, hS₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨k, v⟩ ⟨hk₁, hv₁⟩ ⟨hk₂, hv₂⟩
    have hi : i₁ = i₂ := hk₁.symm.trans hk₂
    subst hi
    have hS12 : S₁ ≠ S₂ := fun hEq ↦ hne (by rw [hEq])
    exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hS12) hv₁ hv₂
  · ext ⟨i, v⟩
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨S, hS, hvS⟩ := Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
    exact ⟨({i} : Set ι) ×ˢ S, ⟨i, S, hS, rfl⟩, rfl, hvS⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hij, huv⟩
    subst hij
    obtain ⟨S, hS, huS, hvS⟩ := hFarc huv
    exact ⟨({i} : Set ι) ×ˢ S, ⟨i, S, hS, rfl⟩, ⟨rfl, huS⟩, ⟨rfl, hvS⟩⟩
  · rintro _ ⟨i, S, hS, rfl⟩
    obtain ⟨φ⟩ := hPiso S hS
    have eSub : (Digraph.disjointCopies ι F).induce (({i} : Set ι) ×ˢ S) |>.Iso (F.induce S) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.val.2, x.property.2⟩
            invFun := fun y ↦ ⟨(i, y.val), ⟨rfl, y.property⟩⟩
            left_inv := fun ⟨⟨j, v⟩, ⟨hj, _⟩⟩ ↦
              Subtype.ext (Prod.ext (Set.mem_singleton_iff.mp hj).symm rfl)
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          rintro ⟨⟨j₁, v₁⟩, ⟨hj₁, _⟩⟩ ⟨⟨j₂, v₂⟩, ⟨hj₂, _⟩⟩
          have h1 : j₁ = i := Set.mem_singleton_iff.mp hj₁
          have h2 : j₂ = i := Set.mem_singleton_iff.mp hj₂
          simp [induce_adj, disjointCopies_adj, h1, h2] }
    exact ⟨eSub.trans φ⟩

/-- For nonempty `ι`, `disjointCopies ι H` is an `H`-factor of itself. -/
theorem isHFactor_disjointCopies (ι : Type*) [Nonempty ι] (H : Digraph V) :
    (disjointCopies ι H).IsHFactor H (disjointCopies ι H) :=
  (isHFactor_self H).disjointCopies ι

/-- Blowing up by `(⊥ : Digraph U)` sends an `H`-factor `F` of `D` to an
`(H.lexProd (⊥ : Digraph U))`-factor `F.lexProd (⊥ : Digraph U)` of `D.lexProd (⊥ : Digraph U)`. -/
theorem IsHFactor.lexProd_bot {D F : Digraph V} {H : Digraph W} (h : D.IsHFactor H F)
    (U : Type*) :
    (D.lexProd (⊥ : Digraph U)).IsHFactor (H.lexProd (⊥ : Digraph U))
      (F.lexProd (⊥ : Digraph U)) := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  refine ⟨fun p q hpq ↦ ?_, (fun S : Set V ↦ S ×ˢ (Set.univ : Set U)) '' P, hPne.image _,
    ?_, ?_, ?_, ?_⟩
  · simp only [lexProd_adj, bot_adj, and_false, or_false] at hpq ⊢
    exact hFD hpq
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
    have hS12 : S₁ ≠ S₂ := fun hEq ↦ hne (by rw [hEq])
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨v, _⟩ ⟨hv₁, -⟩ ⟨hv₂, -⟩
    exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hS12) hv₁ hv₂
  · ext ⟨v, u⟩
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_prod,
      Set.mem_univ, and_true, iff_true]
    exact Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
  · rintro ⟨v₁, u₁⟩ ⟨v₂, u₂⟩ hadj
    simp only [lexProd_adj, bot_adj, and_false, or_false] at hadj
    obtain ⟨S, hS, hv₁, hv₂⟩ := hFarc hadj
    exact ⟨S ×ˢ Set.univ, ⟨S, hS, rfl⟩, ⟨hv₁, trivial⟩, ⟨hv₂, trivial⟩⟩
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨φ⟩ := hPiso S hS
    let eSub : ((F.lexProd (⊥ : Digraph U)).induce (S ×ˢ (Set.univ : Set U))).Iso
        ((F.induce S).lexProd (⊥ : Digraph U)) :=
      { toEquiv :=
          { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, x.val.2)
            invFun := fun y ↦ ⟨(y.1.val, y.2), ⟨y.1.property, trivial⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          rintro ⟨⟨v₁, u₁⟩, ⟨hv₁, -⟩⟩ ⟨⟨v₂, u₂⟩, ⟨hv₂, -⟩⟩
          simp [induce_adj, lexProd_adj] }
    exact ⟨eSub.trans (Iso.lexProdCongr φ (RelIso.refl _))⟩

/-- Arc reversal preserves `IsHFactor` by reversing host, pattern, and factor simultaneously. -/
theorem IsHFactor.reverse {D F : Digraph V} {H : Digraph W} (h : D.IsHFactor H F) :
    D.reverse.IsHFactor H.reverse F.reverse := by
  rcases h with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  refine ⟨reverse_mono hFD, P, hPne, hPdisj, hPuniv,
    fun u v huv ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨S, hS, hv, hu⟩ := hFarc huv
    exact ⟨S, hS, hu, hv⟩
  · obtain ⟨φ⟩ := hPiso S hS
    exact ⟨by simpa [reverse_induce] using φ.reverse⟩

/-- On finite vertex types, if `D` contains an `H`-factor, then `Fintype.card W` divides
`Fintype.card V`. -/
theorem IsHFactor.card_dvd [Fintype V] [Fintype W] {D F : Digraph V} {H : Digraph W}
    (h : D.IsHFactor H F) : Fintype.card W ∣ Fintype.card V := by
  classical
  rcases h with ⟨-, P, -, hPdisj, hPuniv, -, hPiso⟩
  let Pf : Finset (Set V) := P.toFinite.toFinset
  have hdisj : (Pf : Set (Set V)).PairwiseDisjoint (fun S : Set V ↦ S.toFinite.toFinset) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Set.Finite.mem_toFinset] at hv₁ hv₂
    exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hne) hv₁ hv₂
  have huniv : Pf.biUnion (fun S : Set V ↦ S.toFinite.toFinset) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_univ, iff_true, Pf]
    exact Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
  have hblock : ∀ S ∈ Pf, #(S.toFinite.toFinset) = Fintype.card W := by
    intro S hS
    have hSP : S ∈ P := (Set.Finite.mem_toFinset _).mp hS
    obtain ⟨φ⟩ := hPiso S hSP
    have hcardS : #(S.toFinite.toFinset) = Fintype.card S := by simp
    exact hcardS.trans (Fintype.card_congr φ.toEquiv)
  refine ⟨#Pf, ?_⟩
  calc
    Fintype.card V = #(Finset.univ : Finset V) := Fintype.card_eq_nat_card.trans (by simp)
    _ = #(Pf.biUnion fun S : Set V ↦ S.toFinite.toFinset) := by rw [huniv]
    _ = ∑ S ∈ Pf, #(S.toFinite.toFinset) := Finset.card_biUnion hdisj
    _ = ∑ _S ∈ Pf, Fintype.card W := Finset.sum_congr rfl hblock
    _ = Fintype.card W * #Pf := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- If `H` is regular of outdegree `d`, then every `H`-factor `F` on a finite vertex type is
regular of outdegree `d`. -/
theorem IsHFactor.outDegree_eq [Fintype V] [Fintype W] {D F : Digraph V} {H : Digraph W} {d : ℕ}
    (h : D.IsHFactor H F) (hdeg : ∀ w, H.outDegree w = d) (v : V) :
    F.outDegree v = d := by
  classical
  rcases h with ⟨-, P, -, hPdisj, hPuniv, hFarc, hPiso⟩
  obtain ⟨S, hS, hvS⟩ := Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
  obtain ⟨φ⟩ := hPiso S hS
  have hout : F.outNeighborSet v = Subtype.val '' ((F.induce S).outNeighborSet ⟨v, hvS⟩) := by
    ext u
    simp only [mem_outNeighborSet_iff, Set.mem_image, Subtype.exists, induce_adj, exists_and_left,
      exists_prop, exists_eq_right_right]
    refine ⟨fun huv ↦ ⟨huv, ?_⟩, fun h ↦ h.1⟩
    obtain ⟨S', hS', hvS', huS'⟩ := hFarc huv
    have hSS' : S = S' := by
      by_contra hne
      exact Set.disjoint_left.mp (hPdisj hS hS' hne) hvS hvS'
    exact hSS' ▸ huS'
  rw [outDegree_def, hout, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← outDegree_def, ← φ.outDegree_eq ⟨v, hvS⟩, hdeg]

/-- If `H` is regular of indegree `d`, then every `H`-factor `F` on a finite vertex type is
regular of indegree `d`. -/
theorem IsHFactor.inDegree_eq [Fintype V] [Fintype W] {D F : Digraph V} {H : Digraph W} {d : ℕ}
    (h : D.IsHFactor H F) (hdeg : ∀ w, H.inDegree w = d) (v : V) :
    F.inDegree v = d := by
  rw [← outDegree_reverse]
  exact h.reverse.outDegree_eq (fun w ↦ by rw [outDegree_reverse, hdeg]) v

/-- **Lifting arc decompositions along an $H$-factor**: if `F` is an `H`-factor of `D` and `H`
admits an arc decomposition `G : ι → Digraph W` in which every `G i` is a `K`-factor of `H`, then
`F` admits an arc decomposition `G' : ι → Digraph V` in which every `G' i` is a `K`-factor of
`D`. -/
theorem IsHFactor.lift_isArcDecomposition {D F : Digraph V} {H : Digraph W} {K : Digraph U}
    {G : ι → Digraph W} (hF : D.IsHFactor H F) (hG : H.IsArcDecomposition G)
    (hK : ∀ i, H.IsHFactor K (G i)) :
    ∃ G' : ι → Digraph V, F.IsArcDecomposition G' ∧ ∀ i, D.IsHFactor K (G' i) := by
  classical
  rcases hF with ⟨hFD, P, hPne, hPdisj, hPuniv, hFarc, hPiso⟩
  let φ : ∀ S : Set V, S ∈ P → (F.induce S).Iso H := fun S hS ↦ Classical.choice (hPiso S hS)
  have hS_eq : ∀ {S₁ S₂ : Set V}, S₁ ∈ P → S₂ ∈ P → ∀ {v : V}, v ∈ S₁ → v ∈ S₂ → S₁ = S₂ := by
    intro S₁ S₂ hS₁ hS₂ v hv₁ hv₂
    by_contra hne
    exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hne) hv₁ hv₂
  let G' : ι → Digraph V := fun i ↦
    { Adj := fun u v ↦ ∃ (S : Set V) (hS : S ∈ P) (hu : u ∈ S) (hv : v ∈ S),
        (G i).Adj (φ S hS ⟨u, hu⟩) (φ S hS ⟨v, hv⟩) }
  have hG'_le_F : ∀ i, G' i ≤ F := by
    rintro i u v ⟨S, hS, hu, hv, hadj⟩
    exact induce_adj.mp ((φ S hS).map_rel_iff.mp (hG.le i hadj))
  refine ⟨G', ?_, fun i ↦ ?_⟩
  · rw [isArcDecomposition_iff_forall_adj]
    refine ⟨fun i j hij u v ⟨⟨S₁, hS₁, hu₁, hv₁, hi⟩, ⟨S₂, hS₂, hu₂, hv₂, hj⟩⟩ ↦ ?_,
      fun u v ↦ ⟨fun huv ↦ ?_, fun ⟨i, hi⟩ ↦ hG'_le_F i hi⟩⟩
    · have hEq : S₁ = S₂ := hS_eq hS₁ hS₂ hu₁ hu₂
      subst hEq
      exact hij (hG.adj_unique hi hj)
    · obtain ⟨S, hS, hu, hv⟩ := hFarc huv
      have hHuv : H.Adj (φ S hS ⟨u, hu⟩) (φ S hS ⟨v, hv⟩) :=
        (φ S hS).map_rel_iff.mpr (induce_adj.mpr huv)
      obtain ⟨i, hi⟩ := hG.adj_iff.mp hHuv
      exact ⟨i, S, hS, hu, hv, hi⟩
  · rcases hK i with ⟨-, Q, hQne, hQdisj, hQuniv, hGarc, hQiso⟩
    let liftBlock : ∀ S : Set V, S ∈ P → Set W → Set V :=
      fun S hS T ↦ Subtype.val '' ((φ S hS) ⁻¹' T)
    let Pi : Set (Set V) :=
      { B | ∃ (S : Set V) (hS : S ∈ P) (T : Set W), T ∈ Q ∧ B = liftBlock S hS T }
    obtain ⟨S₀, hS₀⟩ := hPne
    obtain ⟨T₀, hT₀⟩ := hQne
    refine ⟨(hG'_le_F i).trans hFD, Pi, ⟨liftBlock S₀ hS₀ T₀, S₀, hS₀, T₀, hT₀, rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨S₁, hS₁, T₁, hT₁, rfl⟩ _ ⟨S₂, hS₂, T₂, hT₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro v ⟨⟨v₁, hv₁S⟩, hv₁T, rfl⟩ ⟨⟨v₂, hv₂S⟩, hv₂T, hvEq⟩
      dsimp only at hvEq
      have hSS : S₁ = S₂ := hS_eq hS₁ hS₂ hv₁S (hvEq ▸ hv₂S)
      subst hSS
      have hvsub : (⟨v₂, hv₂S⟩ : S₁) = ⟨v₁, hv₁S⟩ := Subtype.ext hvEq
      rw [hvsub] at hv₂T
      have hTT : T₁ = T₂ := by
        by_contra hTne
        exact Set.disjoint_left.mp (hQdisj hT₁ hT₂ hTne) hv₁T hv₂T
      subst hTT
      exact hne rfl
    · ext v
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      obtain ⟨S, hS, hvS⟩ := Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
      obtain ⟨T, hT, hwT⟩ := Set.mem_sUnion.mp (hQuniv ▸ Set.mem_univ (φ S hS ⟨v, hvS⟩))
      exact ⟨liftBlock S hS T, ⟨S, hS, T, hT, rfl⟩, ⟨v, hvS⟩, hwT, rfl⟩
    · rintro u v ⟨S, hS, hu, hv, hadj⟩
      obtain ⟨T, hT, huT, hvT⟩ := hGarc hadj
      exact ⟨liftBlock S hS T, ⟨S, hS, T, hT, rfl⟩, ⟨⟨u, hu⟩, huT, rfl⟩, ⟨⟨v, hv⟩, hvT, rfl⟩⟩
    · rintro _ ⟨S, hS, T, hT, rfl⟩
      obtain ⟨ψ⟩ := hQiso T hT
      have hsub : liftBlock S hS T ⊆ S := by
        rintro _ ⟨x, -, rfl⟩; exact x.property
      have hmemT : ∀ x : liftBlock S hS T, φ S hS ⟨x.val, hsub x.property⟩ ∈ T := by
        rintro ⟨v, ⟨⟨v', hv'S⟩, hv'T, rfl⟩⟩
        exact hv'T
      let eBT : ((G' i).induce (liftBlock S hS T)).Iso ((G i).induce T) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨φ S hS ⟨x.val, hsub x.property⟩, hmemT x⟩
              invFun := fun y ↦
                ⟨((φ S hS).symm y.val).val, ⟨(φ S hS).symm y.val, by simp [y.property], rfl⟩⟩
              left_inv := fun x ↦ Subtype.ext (by
                dsimp only
                exact congrArg Subtype.val ((φ S hS).symm_apply_apply ⟨x.val, hsub x.property⟩))
              right_inv := fun y ↦ Subtype.ext ((φ S hS).apply_symm_apply y.val) }
          map_rel_iff' := by
            intro x₁ x₂
            simp only [Equiv.coe_fn_mk, induce_adj]
            refine ⟨fun h ↦ ⟨S, hS, hsub x₁.property, hsub x₂.property, h⟩, ?_⟩
            rintro ⟨S', hS', hu', hv', hadj⟩
            have hEq : S' = S := hS_eq hS' hS hu' (hsub x₁.property)
            subst hEq
            exact hadj }
      exact ⟨eBT.trans ψ⟩

/-- A digraph `D : Digraph V` admits an **$H$-factorization** if there exists a nonempty set `S` of
pairwise arc-disjoint `H`-factors of `D` whose supremum equals `D`. -/
def HasHFactorization (D : Digraph V) (H : Digraph W) : Prop :=
  ∃ S : Set (Digraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = D ∧
    ∀ F ∈ S, D.IsHFactor H F

/-- Definitional unfolding of `Digraph.HasHFactorization`. -/
lemma hasHFactorization_def (D : Digraph V) (H : Digraph W) :
    D.HasHFactorization H =
      (∃ S : Set (Digraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = D ∧
        ∀ F ∈ S, D.IsHFactor H F) := by rfl

@[simp, grind =] theorem hasHFactorization_iff {D : Digraph V} {H : Digraph W} :
    D.HasHFactorization H ↔
      ∃ S : Set (Digraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = D ∧
        ∀ F ∈ S, D.IsHFactor H F := by rfl

/-- Any nonempty indexed arc decomposition into `H`-factors yields a `HasHFactorization`. -/
theorem HasHFactorization.of_isArcDecomposition {D : Digraph V} {H : Digraph W}
    [Nonempty ι] {F : ι → Digraph V} (hdecomp : D.IsArcDecomposition F)
    (hfac : ∀ i, D.IsHFactor H (F i)) : D.HasHFactorization H := by
  refine ⟨Set.range F, Set.range_nonempty F, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdecomp.pairwise_disjoint fun hEq ↦ hne (congrArg F hEq)
  · rw [sSup_range, hdecomp.iSup_eq]
  · rintro _ ⟨i, rfl⟩
    exact hfac i

private theorem HasHFactorization.subtype_isArcDecomposition {D : Digraph V}
    {S : Set (Digraph V)} (hdisj : S.PairwiseDisjoint id) (hsup : sSup S = D) :
    D.IsArcDecomposition (fun x : S ↦ x.val) := by
  refine ⟨fun x y hxy ↦ hdisj x.property y.property (Subtype.coe_ne_coe.mpr hxy), ?_⟩
  ext u v
  simp [← hsup, sSup_adj]

private theorem IsArcDecomposition.disjointCopies {κ : Type*} {D : Digraph V} {G : κ → Digraph V}
    (h : D.IsArcDecomposition G) (ι : Type*) :
    (Digraph.disjointCopies ι D).IsArcDecomposition (fun k ↦ Digraph.disjointCopies ι (G k)) := by
  rw [isArcDecomposition_iff_forall_adj] at h ⊢
  refine ⟨fun k₁ k₂ hk p q ⟨h1, h2⟩ ↦ h.1 k₁ k₂ hk p.2 q.2 ⟨h1.2, h2.2⟩, fun p q ↦ ?_⟩
  simp only [disjointCopies_adj, h.2 p.2 q.2]
  exact ⟨fun ⟨hpq, k, hk⟩ ↦ ⟨k, hpq, hk⟩, fun ⟨k, hpq, hk⟩ ↦ ⟨hpq, k, hk⟩⟩

/-- Pushing a `HasHFactorization` forward along a host digraph isomorphism `e : D.Iso D'`. -/
private theorem HasHFactorization.congr_host {D : Digraph V} {D' : Digraph V'} {H : Digraph W}
    (h : D.HasHFactorization H) (e : D.Iso D') : D'.HasHFactorization H := by
  rcases h with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  have : Nonempty S := hSne.to_subtype
  exact .of_isArcDecomposition
    ((HasHFactorization.subtype_isArcDecomposition hSdisj hSsup).congr e)
    fun x ↦ (hSfac x.val x.property).congr e

/-- Isomorphic host digraphs admit the same `H`-factorizations. -/
theorem Iso.hasHFactorization_iff {D : Digraph V} {D' : Digraph V'} {H : Digraph W}
    (e : D.Iso D') : D.HasHFactorization H ↔ D'.HasHFactorization H :=
  ⟨fun h ↦ h.congr_host e, fun h ↦ h.congr_host e.symm⟩

/-- Replacing the pattern `H` along a digraph isomorphism `e : H.Iso H'` preserves
`HasHFactorization`. -/
theorem HasHFactorization.congr_pattern {D : Digraph V} {H : Digraph W} {H' : Digraph W'}
    (h : D.HasHFactorization H) (e : H.Iso H') : D.HasHFactorization H' := by
  rcases h with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  exact ⟨S, hSne, hSdisj, hSsup, fun F hF ↦ (hSfac F hF).congr_pattern e⟩

/-- Taking `ι`-many disjoint copies preserves `HasHFactorization` when `ι` is nonempty. -/
theorem HasHFactorization.disjointCopies {D : Digraph V} {H : Digraph W}
    (h : D.HasHFactorization H) (ι : Type*) [Nonempty ι] :
    (Digraph.disjointCopies ι D).HasHFactorization H := by
  rcases h with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  have : Nonempty S := hSne.to_subtype
  exact .of_isArcDecomposition
    ((HasHFactorization.subtype_isArcDecomposition hSdisj hSsup).disjointCopies ι)
    fun x ↦ (hSfac x.val x.property).disjointCopies ι

/-- Blowing up by `(⊥ : Digraph U)` sends an `H`-factorization of `D` to an
`(H.lexProd (⊥ : Digraph U))`-factorization of `D.lexProd (⊥ : Digraph U)`. -/
theorem HasHFactorization.lexProd_bot {D : Digraph V} {H : Digraph W}
    (h : D.HasHFactorization H) (U : Type*) :
    (D.lexProd (⊥ : Digraph U)).HasHFactorization (H.lexProd (⊥ : Digraph U)) := by
  rcases h with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  have : Nonempty S := hSne.to_subtype
  exact .of_isArcDecomposition
    ((HasHFactorization.subtype_isArcDecomposition hSdisj hSsup).lexProd_bot U)
    fun x ↦ (hSfac x.val x.property).lexProd_bot U

/-- On a finite vertex type, every `HasHFactorization` can be presented as a nonempty finite
indexed arc decomposition `Fin r → Digraph V` (`0 < r`). -/
theorem HasHFactorization.exists_isArcDecomposition [Finite V] {D : Digraph V} {H : Digraph W}
    (h : D.HasHFactorization H) :
    ∃ (r : ℕ) (F : Fin r → Digraph V),
      0 < r ∧ D.IsArcDecomposition F ∧ ∀ i, D.IsHFactor H (F i) := by
  classical
  rcases h with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  have hfinD : Finite (Digraph V) :=
    Finite.of_injective (fun G : Digraph V ↦ G.Adj) fun G₁ G₂ hEq ↦ Digraph.ext hEq
  let Sf : Finset (Digraph V) := S.toFinite.toFinset
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := hSne
    exact ⟨F₀, (Set.Finite.mem_toFinset _).mpr hF₀⟩
  let r : ℕ := #Sf
  have hr : 0 < r := Finset.card_pos.mpr hSf_ne
  let e : Fin r ≃ Sf := (Finset.equivFin Sf).symm
  let F : Fin r → Digraph V := fun i ↦ (e i).val
  refine ⟨r, F, hr, ⟨?_, ?_⟩, fun i ↦ hSfac (F i) ((Set.Finite.mem_toFinset _).mp (e i).property)⟩
  · intro i j hij
    have hFi : F i ∈ S := (Set.Finite.mem_toFinset _).mp (e i).property
    have hFj : F j ∈ S := (Set.Finite.mem_toFinset _).mp (e j).property
    have hFne : F i ≠ F j := fun hEq ↦ hij (e.injective (Subtype.ext hEq))
    exact hSdisj hFi hFj hFne
  · ext u v
    rw [iSup_adj, ← hSsup, sSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨F i, (Set.Finite.mem_toFinset _).mp (e i).property, hi⟩, ?_⟩
    rintro ⟨G, hGS, hGuv⟩
    have hGSf : G ∈ Sf := (Set.Finite.mem_toFinset _).mpr hGS
    exact ⟨e.symm ⟨G, hGSf⟩, by simpa [F] using hGuv⟩

end Factors

/-! ### Section 4: Directed Cycle Factors and Permutation Bridge -/

section DirectedCycleFactors
variable {V V' : Type*}

private lemma val_zmodFinEquiv {m : ℕ} [NeZero m] (i : Fin m) :
    (ZMod.finEquiv m i).val = i.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

private lemma val_zmodFinEquiv_symm {m : ℕ} [NeZero m] (t : ZMod m) :
    ((ZMod.finEquiv m).symm t).val = t.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

private def finSuccPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) where
  toFun i := (ZMod.finEquiv m).symm (ZMod.finEquiv m i + 1)
  invFun j := (ZMod.finEquiv m).symm (ZMod.finEquiv m j - 1)
  left_inv i := by simp
  right_inv j := by simp

private lemma directedCycle_adj_iff_finSuccPerm {m : ℕ} [NeZero m] (i j : Fin m) :
    (directedCycle m).Adj i j ↔ j = finSuccPerm m i := by
  rw [directedCycle_adj, Fin.ext_iff]
  change (i.val + 1) % m = j.val ↔ j.val = ((ZMod.finEquiv m).symm (ZMod.finEquiv m i + 1)).val
  rw [val_zmodFinEquiv_symm, ZMod.val_add, val_zmodFinEquiv, ZMod.val_one_eq_one_mod,
    Nat.add_mod_mod, eq_comm]

private lemma finSuccPerm_iterate {m : ℕ} [NeZero m] (k : ℕ) (i : Fin m) :
    ((finSuccPerm m)^[k]) i = (ZMod.finEquiv m).symm (ZMod.finEquiv m i + (k : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [finSuccPerm, Nat.cast_succ, add_assoc]

private lemma finSuccPerm_isPeriodicPt_iff {m : ℕ} [NeZero m] (k : ℕ) (i : Fin m) :
    Function.IsPeriodicPt (finSuccPerm m) k i ↔ m ∣ k := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, finSuccPerm_iterate]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hEq : ZMod.finEquiv m i + (k : ZMod m) = ZMod.finEquiv m i := by
      simpa using congrArg (ZMod.finEquiv m) h
    have hk0 : (k : ZMod m) = 0 := by simpa using hEq
    exact (ZMod.natCast_eq_zero_iff k m).mp hk0
  · simp [(ZMod.natCast_eq_zero_iff k m).mpr h]

private lemma outDegree_directedCycle {m : ℕ} [NeZero m] (i : Fin m) :
    (directedCycle m).outDegree i = 1 := by
  have hset : (directedCycle m).outNeighborSet i = {finSuccPerm m i} := by
    ext j
    rw [mem_outNeighborSet_iff, directedCycle_adj_iff_finSuccPerm, Set.mem_singleton_iff]
  rw [outDegree_def, hset, Set.ncard_singleton]

private lemma inDegree_directedCycle {m : ℕ} [NeZero m] (j : Fin m) :
    (directedCycle m).inDegree j = 1 := by
  have hset : (directedCycle m).inNeighborSet j = {(finSuccPerm m).symm j} := by
    ext i
    rw [mem_inNeighborSet_iff, directedCycle_adj_iff_finSuccPerm, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩
  rw [inDegree_def, hset, Set.ncard_singleton]

/-- A digraph `F : Digraph V` is a **directed $m$-cycle factor** of `D : Digraph V` if `2 ≤ m`
and `F` is a `(directedCycle m)`-factor of `D`. -/
def IsDirectedCycleFactor (D : Digraph V) (m : ℕ) (F : Digraph V) : Prop :=
  2 ≤ m ∧ D.IsHFactor (directedCycle m) F

/-- Definitional unfolding of `Digraph.IsDirectedCycleFactor`. -/
lemma isDirectedCycleFactor_def (D : Digraph V) (m : ℕ) (F : Digraph V) :
    D.IsDirectedCycleFactor m F = (2 ≤ m ∧ D.IsHFactor (directedCycle m) F) := by rfl

@[simp, grind =] theorem isDirectedCycleFactor_iff {D : Digraph V} {m : ℕ} {F : Digraph V} :
    D.IsDirectedCycleFactor m F ↔ 2 ≤ m ∧ D.IsHFactor (directedCycle m) F := by rfl

/-- Every directed `m`-cycle factor satisfies `2 ≤ m`. -/
theorem IsDirectedCycleFactor.two_le {D F : Digraph V} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) : 2 ≤ m := h.1

/-- Extract the underlying `IsHFactor (directedCycle m)` from `IsDirectedCycleFactor`. -/
theorem IsDirectedCycleFactor.isHFactor {D F : Digraph V} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) : D.IsHFactor (directedCycle m) F := h.2

/-- `IsDirectedCycleFactor` is upward closed in the host digraph `D`. -/
theorem IsDirectedCycleFactor.mono {D₁ D₂ F : Digraph V} {m : ℕ} (hle : D₁ ≤ D₂)
    (h : D₁.IsDirectedCycleFactor m F) : D₂.IsDirectedCycleFactor m F :=
  ⟨h.1, h.2.mono hle⟩

/-- Pushing a directed `m`-cycle factor forward along a host isomorphism `e : D.Iso D'`. -/
theorem IsDirectedCycleFactor.congr {D F : Digraph V} {D' : Digraph V'} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) (e : D.Iso D') :
    D'.IsDirectedCycleFactor m (F.mapEquiv e.toEquiv) :=
  ⟨h.1, h.2.congr e⟩

/-- On a finite vertex type, if `D` contains a directed `m`-cycle factor, then `m` divides
`Fintype.card V`. -/
theorem IsDirectedCycleFactor.dvd_card [Fintype V] {D F : Digraph V} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) : m ∣ Fintype.card V := by
  simpa [Fintype.card_fin] using h.2.card_dvd

/-- Every vertex in a directed `m`-cycle factor on a finite vertex type has outdegree `1`. -/
theorem IsDirectedCycleFactor.outDegree_eq_one [Fintype V] {D F : Digraph V} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) (v : V) : F.outDegree v = 1 := by
  have hm := h.1
  have : NeZero m := ⟨by omega⟩
  exact h.2.outDegree_eq outDegree_directedCycle v

/-- Every vertex in a directed `m`-cycle factor on a finite vertex type has indegree `1`. -/
theorem IsDirectedCycleFactor.inDegree_eq_one [Fintype V] {D F : Digraph V} {m : ℕ}
    (h : D.IsDirectedCycleFactor m F) (v : V) : F.inDegree v = 1 := by
  have hm := h.1
  have : NeZero m := ⟨by omega⟩
  exact h.2.inDegree_eq inDegree_directedCycle v

/-- **Permutation characterization of directed $m$-cycle factors**: on a nonempty vertex type `V`,
for `2 ≤ m`, a digraph `F` is a directed `m`-cycle factor of `D` if and only if there exists a
directed `1`-factor `σ : Equiv.Perm V` of `D` whose every vertex has minimal period `m` and whose
functional graph is `F`. -/
theorem isDirectedCycleFactor_iff_exists_perm [Nonempty V] {D F : Digraph V} {m : ℕ}
    (hm : 2 ≤ m) :
    D.IsDirectedCycleFactor m F ↔
      ∃ σ : Equiv.Perm V, D.IsOneFactor σ ∧ (∀ v : V, Function.minimalPeriod σ v = m) ∧
        F = ⟨fun u v ↦ v = σ u⟩ := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨-, hFD, P, -, hPdisj, hPuniv, hFarc, hPiso⟩
    classical
    let φ : ∀ S : Set V, S ∈ P → (F.induce S).Iso (directedCycle m) :=
      fun S hS ↦ Classical.choice (hPiso S hS)
    have hS_eq : ∀ {S₁ S₂ : Set V}, S₁ ∈ P → S₂ ∈ P → ∀ {v : V}, v ∈ S₁ → v ∈ S₂ → S₁ = S₂ := by
      intro S₁ S₂ hS₁ hS₂ v hv₁ hv₂
      by_contra hne
      exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hne) hv₁ hv₂
    have hexS : ∀ v : V, ∃ S ∈ P, v ∈ S := fun v ↦ Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ v)
    let Sof : V → Set V := fun v ↦ (hexS v).choose
    have hSof : ∀ v : V, Sof v ∈ P := fun v ↦ (hexS v).choose_spec.1
    have hvSof : ∀ v : V, v ∈ Sof v := fun v ↦ (hexS v).choose_spec.2
    let τ : ∀ S : Set V, S ∈ P → Equiv.Perm S := fun S hS ↦
      { toFun := fun x ↦ (φ S hS).symm (finSuccPerm m (φ S hS x))
        invFun := fun y ↦ (φ S hS).symm ((finSuccPerm m).symm (φ S hS y))
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp }
    let σ : Equiv.Perm V :=
      { toFun := fun v ↦ (τ (Sof v) (hSof v) ⟨v, hvSof v⟩).val
        invFun := fun v ↦ ((τ (Sof v) (hSof v)).symm ⟨v, hvSof v⟩).val
        left_inv := fun v ↦ by
          dsimp only
          set w : V := (τ (Sof v) (hSof v) ⟨v, hvSof v⟩).val
          have hw : w ∈ Sof v := (τ (Sof v) (hSof v) ⟨v, hvSof v⟩).property
          have hEq : Sof w = Sof v := hS_eq (hSof w) (hSof v) (hvSof w) hw
          have hcast : ∀ (S : Set V) (hS : S ∈ P) (h : Sof w = S) (hw' : w ∈ S),
              ((τ (Sof w) (hSof w)).symm ⟨w, hvSof w⟩).val = ((τ S hS).symm ⟨w, hw'⟩).val := by
            rintro _ hS rfl hw'; rfl
          rw [hcast (Sof v) (hSof v) hEq hw]
          exact congrArg Subtype.val ((τ (Sof v) (hSof v)).symm_apply_apply ⟨v, hvSof v⟩)
        right_inv := fun v ↦ by
          dsimp only
          set w : V := ((τ (Sof v) (hSof v)).symm ⟨v, hvSof v⟩).val
          have hw : w ∈ Sof v := ((τ (Sof v) (hSof v)).symm ⟨v, hvSof v⟩).property
          have hEq : Sof w = Sof v := hS_eq (hSof w) (hSof v) (hvSof w) hw
          have hcast : ∀ (S : Set V) (hS : S ∈ P) (h : Sof w = S) (hw' : w ∈ S),
              (τ (Sof w) (hSof w) ⟨w, hvSof w⟩).val = (τ S hS ⟨w, hw'⟩).val := by
            rintro _ hS rfl hw'; rfl
          rw [hcast (Sof v) (hSof v) hEq hw]
          exact congrArg Subtype.val ((τ (Sof v) (hSof v)).apply_symm_apply ⟨v, hvSof v⟩) }
    have hσ_apply : ∀ (S : Set V) (hS : S ∈ P) (x : S), σ x.val = (τ S hS x).val := by
      intro S hS x
      have hEq : Sof x.val = S := hS_eq (hSof x.val) hS (hvSof x.val) x.property
      have hcast : ∀ (S' : Set V) (hS' : S' ∈ P) (h : Sof x.val = S') (hx' : x.val ∈ S'),
          (τ (Sof x.val) (hSof x.val) ⟨x.val, hvSof x.val⟩).val = (τ S' hS' ⟨x.val, hx'⟩).val := by
        rintro _ _ rfl _; rfl
      exact hcast S hS hEq x.property
    have hσ_iter : ∀ (S : Set V) (hS : S ∈ P) (k : ℕ) (x : S),
        (σ^[k]) x.val = (((τ S hS)^[k]) x).val := by
      intro S hS k x
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hσ_apply S hS]
    have hτ_iter : ∀ (S : Set V) (hS : S ∈ P) (k : ℕ) (x : S),
        (((τ S hS)^[k]) x) = (φ S hS).symm (((finSuccPerm m)^[k]) (φ S hS x)) := by
      intro S hS k x
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [τ]
    have hF_eq : F = ⟨fun u v ↦ v = σ u⟩ := by
      ext u v
      refine ⟨fun huv ↦ ?_, fun hEq ↦ ?_⟩
      · obtain ⟨S, hS, huS, hvS⟩ := hFarc huv
        have hadjC : (directedCycle m).Adj (φ S hS ⟨u, huS⟩) (φ S hS ⟨v, hvS⟩) :=
          (φ S hS).map_rel_iff.mpr (induce_adj.mpr huv)
        rw [directedCycle_adj_iff_finSuccPerm] at hadjC
        have hvτ : (⟨v, hvS⟩ : S) = τ S hS ⟨u, huS⟩ := by
          dsimp only [τ, Equiv.coe_fn_mk]
          rw [← hadjC, RelIso.symm_apply_apply]
        change v = σ u
        rw [hσ_apply S hS ⟨u, huS⟩]
        exact congrArg Subtype.val hvτ
      · subst hEq
        have hadjC : (directedCycle m).Adj (φ (Sof u) (hSof u) ⟨u, hvSof u⟩)
            (finSuccPerm m (φ (Sof u) (hSof u) ⟨u, hvSof u⟩)) :=
          (directedCycle_adj_iff_finSuccPerm _ _).mpr rfl
        have hadjS : (F.induce (Sof u)).Adj ⟨u, hvSof u⟩ (τ (Sof u) (hSof u) ⟨u, hvSof u⟩) := by
          apply (φ (Sof u) (hSof u)).map_rel_iff.mp
          simpa [τ] using hadjC
        simpa [σ] using induce_adj.mp hadjS
    refine ⟨σ, fun v ↦ hFD (by rw [hF_eq]), fun v ↦ ?_, hF_eq⟩
    have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt σ k v ↔
        Function.IsPeriodicPt (finSuccPerm m) k (φ (Sof v) (hSof v) ⟨v, hvSof v⟩) := by
      intro k
      simp only [Function.IsPeriodicPt, Function.IsFixedPt]
      rw [hσ_iter (Sof v) (hSof v) k ⟨v, hvSof v⟩, hτ_iter (Sof v) (hSof v) k ⟨v, hvSof v⟩]
      exact ⟨fun h ↦ by
          have hsub : (φ (Sof v) (hSof v)).symm
              (((finSuccPerm m)^[k]) (φ (Sof v) (hSof v) ⟨v, hvSof v⟩)) = ⟨v, hvSof v⟩ :=
            Subtype.ext h
          simpa using congrArg (φ (Sof v) (hSof v)) hsub,
        fun h ↦ by rw [h, RelIso.symm_apply_apply]⟩
    have hper_m : Function.IsPeriodicPt σ m v :=
      (hper_iff m).mpr ((finSuccPerm_isPeriodicPt_iff m _).mpr dvd_rfl)
    have hdvd1 : Function.minimalPeriod σ v ∣ m := hper_m.minimalPeriod_dvd
    have hdvd2 : m ∣ Function.minimalPeriod σ v :=
      (finSuccPerm_isPeriodicPt_iff _ _).mp
        ((hper_iff (Function.minimalPeriod σ v)).mp (Function.isPeriodicPt_minimalPeriod σ v))
    exact Nat.dvd_antisymm hdvd1 hdvd2
  · rintro ⟨σ, hσD, hper, rfl⟩
    have hiter_m : ∀ v : V, (σ^[m]) v = v := fun v ↦ by
      rw [← hper v]; exact Function.iterate_minimalPeriod
    have hiter_mod : ∀ (k : ℕ) (v : V), (σ^[k]) v = (σ^[k % m]) v := fun k v ↦ by
      have h := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := v) (n := k)
      rw [hper v] at h
      exact h.symm
    let orb : V → Set V := fun v ↦ Set.range (fun i : Fin m ↦ (σ^[i.val]) v)
    have hmem_orb_iter : ∀ (v : V) (k : ℕ), (σ^[k]) v ∈ orb v := fun v k ↦
      ⟨⟨k % m, Nat.mod_lt k (by omega)⟩, (hiter_mod k v).symm⟩
    have horb_eq_of_mem : ∀ {u v w : V}, w ∈ orb u → w ∈ orb v → orb u = orb v := by
      rintro u v _ ⟨i, rfl⟩ ⟨j, hj⟩
      dsimp only at hj
      have hu_eq : u = (σ^[m - i.val + j.val]) v := by
        calc
          u = (σ^[m]) u := (hiter_m u).symm
          _ = (σ^[m - i.val + i.val]) u := by congr 1; omega
          _ = (σ^[m - i.val]) ((σ^[i.val]) u) := Function.iterate_add_apply σ _ _ u
          _ = (σ^[m - i.val]) ((σ^[j.val]) v) := by rw [hj]
          _ = (σ^[m - i.val + j.val]) v := (Function.iterate_add_apply σ _ _ v).symm
      have hv_eq : v = (σ^[m - j.val + i.val]) u := by
        calc
          v = (σ^[m]) v := (hiter_m v).symm
          _ = (σ^[m - j.val + j.val]) v := by congr 1; omega
          _ = (σ^[m - j.val]) ((σ^[j.val]) v) := Function.iterate_add_apply σ _ _ v
          _ = (σ^[m - j.val]) ((σ^[i.val]) u) := by rw [← hj]
          _ = (σ^[m - j.val + i.val]) u := (Function.iterate_add_apply σ _ _ u).symm
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        dsimp only
        rw [hu_eq, ← Function.iterate_add_apply]
        exact hmem_orb_iter v _
      · rintro ⟨r, rfl⟩
        dsimp only
        rw [hv_eq, ← Function.iterate_add_apply]
        exact hmem_orb_iter u _
    refine ⟨hm, fun u v huv ↦ huv ▸ hσD u, Set.range orb, Set.range_nonempty orb, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hwu hwv
      exact hne (horb_eq_of_mem hwu hwv)
    · ext v
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      exact ⟨v, ⟨0, by omega⟩, rfl⟩
    · intro u w huw
      subst huw
      exact ⟨orb u, ⟨u, rfl⟩, hmem_orb_iter u 0, hmem_orb_iter u 1⟩
    · rintro _ ⟨v, rfl⟩
      let ψ : Fin m → orb v := fun i ↦ ⟨(σ^[i.val]) v, ⟨i, rfl⟩⟩
      have hψ_inj : Function.Injective ψ := by
        intro i j hij
        have hEq : (σ^[i.val]) v = (σ^[j.val]) v := congrArg Subtype.val hij
        have hi : i.val < Function.minimalPeriod σ v := by rw [hper v]; exact i.isLt
        have hj : j.val < Function.minimalPeriod σ v := by rw [hper v]; exact j.isLt
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi hj hEq)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨w, ⟨i, rfl⟩⟩; exact ⟨i, rfl⟩
      let e : Fin m ≃ orb v := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
      have hiso : (directedCycle m).Iso ((⟨fun u w ↦ w = σ u⟩ : Digraph V).induce (orb v)) :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j
            simp only [induce_adj, directedCycle_adj]
            change (σ^[j.val]) v = σ ((σ^[i.val]) v) ↔ (i.val + 1) % m = j.val
            rw [← Function.iterate_succ_apply' σ i.val v, hiter_mod (i.val + 1) v]
            refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
            have hj : j.val < Function.minimalPeriod σ v := by rw [hper v]; exact j.isLt
            have hmod : (i.val + 1) % m < Function.minimalPeriod σ v := by
              rw [hper v]; exact Nat.mod_lt _ (by omega)
            exact (Function.iterate_injOn_Iio_minimalPeriod hj hmod hEq).symm }
      exact ⟨hiso.symm⟩

/-- A digraph `D : Digraph V` admits a **directed $m$-cycle factorization** if `2 ≤ m` and `D`
admits a `(directedCycle m)`-factorization. -/
def HasDirectedCycleFactorization (D : Digraph V) (m : ℕ) : Prop :=
  2 ≤ m ∧ D.HasHFactorization (directedCycle m)

/-- Definitional unfolding of `Digraph.HasDirectedCycleFactorization`. -/
lemma hasDirectedCycleFactorization_def (D : Digraph V) (m : ℕ) :
    D.HasDirectedCycleFactorization m = (2 ≤ m ∧ D.HasHFactorization (directedCycle m)) := by rfl

@[simp, grind =] theorem hasDirectedCycleFactorization_iff {D : Digraph V} {m : ℕ} :
    D.HasDirectedCycleFactorization m ↔ 2 ≤ m ∧ D.HasHFactorization (directedCycle m) := by rfl

/-- Isomorphic digraphs admit the same directed `m`-cycle factorizations. -/
theorem Iso.hasDirectedCycleFactorization_iff {D : Digraph V} {D' : Digraph V'} {m : ℕ}
    (e : D.Iso D') :
    D.HasDirectedCycleFactorization m ↔ D'.HasDirectedCycleFactorization m := by
  rw [Digraph.hasDirectedCycleFactorization_iff, Digraph.hasDirectedCycleFactorization_iff,
    e.hasHFactorization_iff]

/-- Any nonempty indexed arc decomposition into directed `m`-cycle factors yields a
`HasDirectedCycleFactorization`. -/
theorem HasDirectedCycleFactorization.of_isArcDecomposition {ι : Type*} [Nonempty ι]
    {D : Digraph V} {m : ℕ} {F : ι → Digraph V} (hdecomp : D.IsArcDecomposition F)
    (hfac : ∀ i, D.IsDirectedCycleFactor m (F i)) :
    D.HasDirectedCycleFactorization m := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨(hfac i₀).two_le,
    HasHFactorization.of_isArcDecomposition hdecomp fun i ↦ (hfac i).isHFactor⟩

/-- On a finite nonempty vertex type where every vertex of `D` has outdegree `d`, any directed
`m`-cycle factorization of `D` has `0 < d` and can be indexed by `Fin d`. -/
theorem HasDirectedCycleFactorization.exists_fin_of_outDegree [Fintype V] [Nonempty V]
    {D : Digraph V} {m d : ℕ} (hdeg : ∀ v, D.outDegree v = d)
    (h : D.HasDirectedCycleFactorization m) :
    0 < d ∧ ∃ F : Fin d → Digraph V, D.IsArcDecomposition F ∧
      ∀ i, D.IsDirectedCycleFactor m (F i) := by
  obtain ⟨r, F₀, hr, hdecomp, hfac₀⟩ := h.2.exists_isArcDecomposition
  have hfac : ∀ i : Fin r, D.IsDirectedCycleFactor m (F₀ i) := fun i ↦ ⟨h.1, hfac₀ i⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hrd : r = d := by
    have hsum := hdecomp.outDegree_eq_sum v₀
    rw [hdeg v₀] at hsum
    have h1 : ∑ i : Fin r, (F₀ i).outDegree v₀ = r := by
      simp [fun i ↦ (hfac i).outDegree_eq_one v₀]
    omega
  subst hrd
  exact ⟨hr, F₀, hdecomp, hfac⟩

/-- A digraph `D : Digraph V` admits a **two-cycle $(C_m, C_n)$-factorization** with `r` factors of
length `m` and `s` factors of length `n` if `2 ≤ m`, `2 ≤ n`, and `D` decomposes into `r`
arc-disjoint directed `m`-cycle factors and `s` arc-disjoint directed `n`-cycle factors. -/
def HasTwoDirectedCycleFactorization (D : Digraph V) (m r n s : ℕ) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧ ∃ (Fm : Fin r → Digraph V) (Fn : Fin s → Digraph V),
    D.IsArcDecomposition (Sum.elim Fm Fn) ∧
    (∀ i, D.IsDirectedCycleFactor m (Fm i)) ∧
    (∀ j, D.IsDirectedCycleFactor n (Fn j))

/-- Definitional unfolding of `Digraph.HasTwoDirectedCycleFactorization`. -/
lemma hasTwoDirectedCycleFactorization_def (D : Digraph V) (m r n s : ℕ) :
    D.HasTwoDirectedCycleFactorization m r n s =
      (2 ≤ m ∧ 2 ≤ n ∧ ∃ (Fm : Fin r → Digraph V) (Fn : Fin s → Digraph V),
        D.IsArcDecomposition (Sum.elim Fm Fn) ∧
        (∀ i, D.IsDirectedCycleFactor m (Fm i)) ∧
        (∀ j, D.IsDirectedCycleFactor n (Fn j))) := by rfl

@[simp, grind =] theorem hasTwoDirectedCycleFactorization_iff {D : Digraph V} {m r n s : ℕ} :
    D.HasTwoDirectedCycleFactorization m r n s ↔
      2 ≤ m ∧ 2 ≤ n ∧ ∃ (Fm : Fin r → Digraph V) (Fn : Fin s → Digraph V),
        D.IsArcDecomposition (Sum.elim Fm Fn) ∧
        (∀ i, D.IsDirectedCycleFactor m (Fm i)) ∧
        (∀ j, D.IsDirectedCycleFactor n (Fn j)) := by rfl

private theorem HasTwoDirectedCycleFactorization.congr_host {D : Digraph V} {D' : Digraph V'}
    {m r n s : ℕ} (h : D.HasTwoDirectedCycleFactorization m r n s) (e : D.Iso D') :
    D'.HasTwoDirectedCycleFactorization m r n s := by
  rcases h with ⟨hm, hn, Fm, Fn, hdecomp, hFm, hFn⟩
  refine ⟨hm, hn, fun i ↦ (Fm i).mapEquiv e.toEquiv, fun j ↦ (Fn j).mapEquiv e.toEquiv, ?_,
    fun i ↦ (hFm i).congr e, fun j ↦ (hFn j).congr e⟩
  have hEq : (Sum.elim (fun i ↦ (Fm i).mapEquiv e.toEquiv) (fun j ↦ (Fn j).mapEquiv e.toEquiv)) =
      fun x ↦ (Sum.elim Fm Fn x).mapEquiv e.toEquiv := by
    funext x; cases x <;> rfl
  rw [hEq]
  exact hdecomp.congr e

/-- Isomorphic digraphs admit the same two-cycle factorizations. -/
theorem Iso.hasTwoDirectedCycleFactorization_iff {D : Digraph V} {D' : Digraph V'} {m r n s : ℕ}
    (e : D.Iso D') :
    D.HasTwoDirectedCycleFactorization m r n s ↔ D'.HasTwoDirectedCycleFactorization m r n s :=
  ⟨fun h ↦ h.congr_host e, fun h ↦ h.congr_host e.symm⟩

/-- Swapping the two cycle lengths and multiplicities preserves
`HasTwoDirectedCycleFactorization`. -/
theorem HasTwoDirectedCycleFactorization.symm {D : Digraph V} {m r n s : ℕ}
    (h : D.HasTwoDirectedCycleFactorization m r n s) :
    D.HasTwoDirectedCycleFactorization n s m r := by
  rcases h with ⟨hm, hn, Fm, Fn, hdecomp, hFm, hFn⟩
  refine ⟨hn, hm, Fn, Fm, ?_, hFn, hFm⟩
  have hEq : Sum.elim Fn Fm = Sum.elim Fm Fn ∘ Equiv.sumComm (Fin s) (Fin r) := by
    funext x; cases x <;> rfl
  rw [hEq]
  exact hdecomp.comp_equiv (Equiv.sumComm (Fin s) (Fin r))

/-- **Necessary conditions for two-cycle factorizations**: on a finite nonempty vertex type where
every vertex of `D` has outdegree `d`, if `D` admits a `(C_m, C_n)`-factorization with `r` factors
of length `m` and `s` factors of length `n`, then `m ∣ |V|` whenever `0 < r`, `n ∣ |V|` whenever
`0 < s`, and `r + s = d`. -/
theorem HasTwoDirectedCycleFactorization.necessary [Fintype V] [Nonempty V] {D : Digraph V}
    {m r n s d : ℕ} (hdeg : ∀ v, D.outDegree v = d)
    (h : D.HasTwoDirectedCycleFactorization m r n s) :
    (0 < r → m ∣ Fintype.card V) ∧ (0 < s → n ∣ Fintype.card V) ∧ r + s = d := by
  rcases h with ⟨-, -, Fm, Fn, hdecomp, hFm, hFn⟩
  refine ⟨fun hr ↦ (hFm ⟨0, hr⟩).dvd_card, fun hs ↦ (hFn ⟨0, hs⟩).dvd_card, ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum := hdecomp.outDegree_eq_sum v₀
  rw [hdeg v₀, Fintype.sum_sum_type] at hsum
  dsimp only [Sum.elim] at hsum
  have h1 : ∑ i : Fin r, (Fm i).outDegree v₀ = r := by
    simp [fun i ↦ (hFm i).outDegree_eq_one v₀]
  have h2 : ∑ j : Fin s, (Fn j).outDegree v₀ = s := by
    simp [fun j ↦ (hFn j).outDegree_eq_one v₀]
  omega

end DirectedCycleFactors

/-! ### Section 5: Constructive Burgess–Šajna Bipartite Cycle Factorization -/

section BurgessSajna

private def burgessSajnaPerm {x k : ℕ} (d : ZMod x) (s : ZMod k) :
    Equiv.Perm (Fin 2 × ZMod x × ZMod k) where
  toFun p := if p.1 = 0 then (1, p.2.1 + d, p.2.2 + s) else (0, p.2.1 - d, p.2.2 - s + 1)
  invFun p := if p.1 = 0 then (1, p.2.1 + d, p.2.2 + s - 1) else (0, p.2.1 - d, p.2.2 - s)
  left_inv := by
    rintro ⟨b, u, i⟩
    fin_cases b <;> exact Prod.ext rfl (Prod.ext (by dsimp; ring) (by dsimp; ring))
  right_inv := by
    rintro ⟨b, u, i⟩
    fin_cases b <;> exact Prod.ext rfl (Prod.ext (by dsimp; ring) (by dsimp; ring))

private lemma burgessSajnaPerm_two_step {x k : ℕ} (d : ZMod x) (s : ZMod k)
    (p : Fin 2 × ZMod x × ZMod k) :
    burgessSajnaPerm d s (burgessSajnaPerm d s p) = (p.1, p.2.1, p.2.2 + 1) := by
  rcases p with ⟨b, u, i⟩
  fin_cases b <;>
    exact Prod.ext rfl (Prod.ext (by dsimp [burgessSajnaPerm]; ring)
      (by dsimp [burgessSajnaPerm]; ring))

private lemma burgessSajnaPerm_iterate_two_mul {x k : ℕ} (d : ZMod x) (s : ZMod k) (t : ℕ)
    (p : Fin 2 × ZMod x × ZMod k) :
    ((burgessSajnaPerm d s)^[2 * t]) p = (p.1, p.2.1, p.2.2 + (t : ZMod k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 + 2 * t by omega, Function.iterate_add_apply, ih]
    change burgessSajnaPerm d s (burgessSajnaPerm d s (p.1, p.2.1, p.2.2 + (t : ZMod k))) = _
    rw [burgessSajnaPerm_two_step]
    simp [Nat.cast_succ, add_assoc]

private lemma burgessSajnaPerm_fst_ne {x k : ℕ} (d : ZMod x) (s : ZMod k)
    (p : Fin 2 × ZMod x × ZMod k) :
    (burgessSajnaPerm d s p).1 ≠ p.1 := by
  rcases p with ⟨b, u, i⟩
  fin_cases b <;> simp [burgessSajnaPerm]

private lemma burgessSajnaPerm_isPeriodicPt_iff {x k : ℕ} (d : ZMod x) (s : ZMod k)
    (n : ℕ) (p : Fin 2 × ZMod x × ZMod k) :
    Function.IsPeriodicPt (burgessSajnaPerm d s) n p ↔ 2 * k ∣ n := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [burgessSajnaPerm_iterate_two_mul]
    refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hi : p.2.2 + (t : ZMod k) = p.2.2 := congrArg (fun z ↦ z.2.2) h
      have ht0 : (t : ZMod k) = 0 := by simpa using hi
      obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff t k).mp ht0
      exact ⟨q, by ring⟩
    · have ht : k ∣ t := ⟨q, Nat.mul_left_cancel (by decide : 0 < 2) (by linear_combination hq)⟩
      rw [(ZMod.natCast_eq_zero_iff t k).mpr ht, add_zero]
  · refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hodd : ((burgessSajnaPerm d s)^[2 * t + 1]) p =
          burgessSajnaPerm d s (((burgessSajnaPerm d s)^[2 * t]) p) :=
        Function.iterate_succ_apply' (burgessSajnaPerm d s) (2 * t) p
      rw [hodd, burgessSajnaPerm_iterate_two_mul] at h
      have hfst : (burgessSajnaPerm d s (p.1, p.2.1, p.2.2 + (t : ZMod k))).1 = p.1 :=
        congrArg Prod.fst h
      exact (burgessSajnaPerm_fst_ne d s (p.1, p.2.1, p.2.2 + (t : ZMod k)) hfst).elim
    · have hmod := congrArg (· % 2) hq
      simp [Nat.mul_assoc] at hmod

private lemma minimalPeriod_burgessSajnaPerm {x k : ℕ} (d : ZMod x) (s : ZMod k)
    (p : Fin 2 × ZMod x × ZMod k) :
    Function.minimalPeriod (burgessSajnaPerm d s) p = 2 * k := by
  have hper_2k : Function.IsPeriodicPt (burgessSajnaPerm d s) (2 * k) p :=
    (burgessSajnaPerm_isPeriodicPt_iff d s (2 * k) p).mpr dvd_rfl
  have hdvd1 : Function.minimalPeriod (burgessSajnaPerm d s) p ∣ 2 * k := hper_2k.minimalPeriod_dvd
  have hdvd2 : 2 * k ∣ Function.minimalPeriod (burgessSajnaPerm d s) p :=
    (burgessSajnaPerm_isPeriodicPt_iff d s _ p).mp
      (Function.isPeriodicPt_minimalPeriod (burgessSajnaPerm d s) p)
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- **Burgess–Šajna bipartite directed cycle decomposition**: for every even `m ≥ 2` and every
`x ≥ 1`, the symmetric complete bipartite digraph
`(SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph` admits an explicit arc
decomposition into `m * x / 2` spanning directed `m`-cycle factors. -/
theorem burgess_sajna_completeEquipartite_two_decomposition {m x : ℕ} (hm : 2 ≤ m)
    (heven : Even m) (hx : 1 ≤ x) :
    ∃ F : Fin (m * x / 2) → Digraph (Fin 2 × Fin (m * x / 2)),
      ((SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph).IsArcDecomposition F ∧
      ∀ i, ((SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph).IsDirectedCycleFactor
        m (F i) := by
  obtain ⟨k, hk_add⟩ := heven
  have hm_eq : m = 2 * k := by omega
  have hmx : m * x / 2 = x * k := by
    rw [hm_eq, show 2 * k * x = 2 * (x * k) by ring]
    exact Nat.mul_div_right (x * k) (by decide : 0 < 2)
  have : NeZero k := ⟨by omega⟩
  have : NeZero x := ⟨by omega⟩
  let D₀ : Digraph (Fin 2 × ZMod x × ZMod k) := { Adj := fun p q ↦ p.1 ≠ q.1 }
  let G₀ : ZMod x × ZMod k → Digraph (Fin 2 × ZMod x × ZMod k) :=
    fun param ↦ { Adj := fun p q ↦ q = burgessSajnaPerm param.1 param.2 p }
  have hdecomp₀ : D₀.IsArcDecomposition G₀ := by
    rw [isArcDecomposition_iff_forall_adj]
    refine ⟨fun a₁ a₂ hne p q ⟨h1, h2⟩ ↦ hne ?_, fun p q ↦ ?_⟩
    · have hEq : burgessSajnaPerm a₁.1 a₁.2 p = burgessSajnaPerm a₂.1 a₂.2 p := h1.symm.trans h2
      rcases p with ⟨b, u, i⟩
      rcases a₁ with ⟨d₁, s₁⟩
      rcases a₂ with ⟨d₂, s₂⟩
      fin_cases b
      · dsimp [burgessSajnaPerm] at hEq
        have hu : u + d₁ = u + d₂ := congrArg (fun z ↦ z.2.1) hEq
        have hi : i + s₁ = i + s₂ := congrArg (fun z ↦ z.2.2) hEq
        exact Prod.ext (add_left_cancel hu) (add_left_cancel hi)
      · dsimp [burgessSajnaPerm] at hEq
        have hu : u - d₁ = u - d₂ := congrArg (fun z ↦ z.2.1) hEq
        have hi : i - s₁ + 1 = i - s₂ + 1 := congrArg (fun z ↦ z.2.2) hEq
        exact Prod.ext (by linear_combination -hu) (by linear_combination -hi)
    · refine ⟨fun hpq ↦ ?_, fun ⟨param, hq⟩ ↦ hq ▸ (burgessSajnaPerm_fst_ne param.1 param.2 p).symm⟩
      rcases p with ⟨b₁, u₁, i₁⟩
      rcases q with ⟨b₂, u₂, i₂⟩
      fin_cases b₁ <;> fin_cases b₂
      · exact (hpq rfl).elim
      · refine ⟨(u₂ - u₁, i₂ - i₁), ?_⟩
        exact Prod.ext rfl (Prod.ext (by dsimp [G₀, burgessSajnaPerm]; ring)
          (by dsimp [G₀, burgessSajnaPerm]; ring))
      · refine ⟨(u₁ - u₂, i₁ - i₂ + 1), ?_⟩
        exact Prod.ext rfl (Prod.ext (by dsimp [G₀, burgessSajnaPerm]; ring)
          (by dsimp [G₀, burgessSajnaPerm]; ring))
      · exact (hpq rfl).elim
  have hfac₀ : ∀ param : ZMod x × ZMod k, D₀.IsDirectedCycleFactor m (G₀ param) := by
    intro param
    rw [isDirectedCycleFactor_iff_exists_perm hm]
    refine ⟨burgessSajnaPerm param.1 param.2,
      fun p ↦ (burgessSajnaPerm_fst_ne param.1 param.2 p).symm, fun p ↦ ?_, rfl⟩
    rw [hm_eq]
    exact minimalPeriod_burgessSajnaPerm param.1 param.2 p
  let ePart : ZMod x × ZMod k ≃ Fin (m * x / 2) :=
    ((((ZMod.finEquiv x).symm.toEquiv).prodCongr ((ZMod.finEquiv k).symm.toEquiv)).trans
      finProdFinEquiv).trans (finCongr hmx.symm)
  let φV : D₀.Iso ((SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph) :=
    { toEquiv := (Equiv.refl (Fin 2)).prodCongr ePart
      map_rel_iff' := fun {p q} ↦ by simp [D₀] }
  refine ⟨fun i ↦ (G₀ (ePart.symm i)).mapEquiv φV.toEquiv,
    (hdecomp₀.congr φV).comp_equiv ePart.symm, fun i ↦ (hfac₀ (ePart.symm i)).congr φV⟩

/-- **Burgess–Šajna bipartite directed cycle factorization**: for every even `m ≥ 2` and every
`x ≥ 1`, `(SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph` admits a directed
`m`-cycle factorization. -/
theorem burgess_sajna_completeEquipartite_two_directedCycleFactorization {m x : ℕ} (hm : 2 ≤ m)
    (heven : Even m) (hx : 1 ≤ x) :
    ((SimpleGraph.completeEquipartiteGraph 2 (m * x / 2)).toDigraph).HasDirectedCycleFactorization
      m := by
  obtain ⟨F, hdecomp, hfac⟩ := burgess_sajna_completeEquipartite_two_decomposition hm heven hx
  have h2 : 2 ≤ m * x := by nlinarith
  have hpos : 0 < m * x / 2 := Nat.div_pos h2 (by decide)
  have : Nonempty (Fin (m * x / 2)) := ⟨⟨0, hpos⟩⟩
  exact HasDirectedCycleFactorization.of_isArcDecomposition hdecomp hfac

/-- **Parity sharpness of Burgess–Šajna**: for every odd `m` and every part size `t`, the
symmetric complete bipartite digraph `(SimpleGraph.completeEquipartiteGraph 2 t).toDigraph` does
not admit a directed `m`-cycle factorization. -/
theorem not_hasDirectedCycleFactorization_completeEquipartite_two_of_odd {m t : ℕ}
    (hodd : Odd m) :
    ¬ ((SimpleGraph.completeEquipartiteGraph 2 t).toDigraph).HasDirectedCycleFactorization m := by
  rintro ⟨hm, S, ⟨F, hFS⟩, -, -, hSfac⟩
  have hfac : ((SimpleGraph.completeEquipartiteGraph 2 t).toDigraph).IsDirectedCycleFactor m F :=
    ⟨hm, hSfac F hFS⟩
  by_cases ht : t = 0
  · subst ht
    rcases hfac.2 with ⟨-, P, ⟨B, hBP⟩, -, -, -, hPiso⟩
    obtain ⟨φ⟩ := hPiso B hBP
    exact (⟨fun x : B ↦ Fin.elim0 x.val.2⟩ : IsEmpty B).false (φ.symm ⟨0, by omega⟩)
  · have : Nonempty (Fin 2 × Fin t) := ⟨(0, ⟨0, Nat.pos_of_ne_zero ht⟩)⟩
    obtain ⟨σ, hσ, hper, -⟩ := (isDirectedCycleFactor_iff_exists_perm hm).mp hfac
    have hstep : ∀ w : Fin 2 × Fin t, (σ w).1.val = (w.1.val + 1) % 2 := fun w ↦ by
      have hadj : w.1 ≠ (σ w).1 := by
        simpa [SimpleGraph.toDigraph_adj, SimpleGraph.completeEquipartiteGraph_adj] using hσ w
      generalize hw : w.1 = a at hadj ⊢
      generalize hσw : (σ w).1 = b at hadj ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    have hflip : ∀ k : ℕ, ∀ v : Fin 2 × Fin t, ((σ^[k]) v).1.val = (v.1.val + k) % 2 := by
      intro k
      induction k with
      | zero => intro v; have := v.1.isLt; simp; omega
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply', hstep, ih v]
        omega
    let v₀ : Fin 2 × Fin t := (0, ⟨0, Nat.pos_of_ne_zero ht⟩)
    have hfix : (σ^[m]) v₀ = v₀ := by rw [← hper v₀]; exact Function.iterate_minimalPeriod
    have hval : ((σ^[m]) v₀).1.val = 0 := congrArg (fun p ↦ p.1.val) hfix
    rw [hflip m v₀] at hval
    obtain ⟨q, rfl⟩ := hodd
    simp only [v₀, Fin.val_zero] at hval
    omega

/-- Concrete positive and negative witnesses on `Fin 3`: `(⊤ : SimpleGraph (Fin 3)).toDigraph`
admits a `(C_3, C_3)`-factorization with `1` factor of each type, whereas it admits no
`(C_2, C_3)`-factorization with `1` factor of each type. -/
theorem hasTwoDirectedCycleFactorization_top_fin3_and_not :
    ((⊤ : SimpleGraph (Fin 3)).toDigraph).HasTwoDirectedCycleFactorization 3 1 3 1 ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)).toDigraph).HasTwoDirectedCycleFactorization 2 1 3 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · refine ⟨by decide, by decide, fun _ ↦ directedCycle 3, fun _ ↦ (directedCycle 3).reverse,
      ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [isArcDecomposition_iff_forall_adj]
      refine ⟨fun x y hxy u v ⟨hx, hy⟩ ↦ ?_, fun u v ↦ ?_⟩
      · cases x with
        | inl i => cases y with
          | inl j => exact hxy (congrArg Sum.inl (Subsingleton.elim i j))
          | inr j =>
            dsimp only [Sum.elim] at hx hy
            rw [reverse_adj, directedCycle_adj] at hy; rw [directedCycle_adj] at hx
            fin_cases u <;> fin_cases v <;> simp_all
        | inr i => cases y with
          | inl j =>
            dsimp only [Sum.elim] at hx hy
            rw [reverse_adj, directedCycle_adj] at hx; rw [directedCycle_adj] at hy
            fin_cases u <;> fin_cases v <;> simp_all
          | inr j => exact hxy (congrArg Sum.inr (Subsingleton.elim i j))
      · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, Sum.exists, Fin.exists_fin_one,
          Sum.elim_inl, directedCycle_adj, Sum.elim_inr, reverse_adj]
        fin_cases u <;> fin_cases v <;> decide
    · refine ⟨by decide, (isHFactor_self (directedCycle 3)).mono fun u v huv ↦ ?_⟩
      exact (isLoopless_directedCycle (by decide)).ne_of_adj huv
    · have hiso : (directedCycle 3).reverse.Iso (directedCycle 3) :=
        { toEquiv := { toFun := (- ·), invFun := (- ·), left_inv := neg_neg, right_inv := neg_neg }
          map_rel_iff' := by
            intro i j
            simp only [Equiv.coe_fn_mk, directedCycle_adj, reverse_adj]
            fin_cases i <;> fin_cases j <;> decide }
      refine ⟨by decide, ((isHFactor_self (directedCycle 3)).reverse.congr_pattern hiso).mono ?_⟩
      intro u v huv
      exact ((isLoopless_directedCycle (by decide)).ne_of_adj huv).symm
  · let : DecidableRel ((⊤ : SimpleGraph (Fin 3)).toDigraph).Adj :=
      fun a b ↦ inferInstanceAs (Decidable (a ≠ b))
    have hdeg : ∀ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).toDigraph).outDegree v = 2 := fun v ↦ by
      rw [outDegree_eq_card_filter]; fin_cases v <;> decide
    have hdvd : 2 ∣ 3 := by simpa using (h.necessary hdeg).1 (by decide)
    omega

end BurgessSajna

end Digraph
