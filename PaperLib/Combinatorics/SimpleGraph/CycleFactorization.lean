module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graph Edge Decompositions, $H$-Factors, and Cycle Factorizations

This module develops edge decompositions, spanning $H$-factors and $H$-factorizations, uniform
$m$-cycle factorizations, and two-cycle-length Hamilton--Waterloo factorizations of simple graphs
(`SimpleGraph V`) on canonical carriers, together with lexicographic blowup bridges, complete
factor peeling from complete graphs, and Kotzig's $K_2$-factor decomposition of
$K_x[\overline{K}_2]$.

## Main declarations

- **Disjoint copies and lexicographic product bridges**: `SimpleGraph.disjointCopies`,
  `SimpleGraph.Iso.disjointCopiesCongr`, `SimpleGraph.botLexProdIsoDisjointCopies`,
  `SimpleGraph.topLexProdBotIsoCompleteEquipartiteGraph`,
  `SimpleGraph.botLexProdBotIsoBot`.
- **Edge decompositions**: `SimpleGraph.IsEdgeDecomposition`,
  `SimpleGraph.IsEdgeDecomposition.lexProd_bot`, `SimpleGraph.isEdgeDecomposition_top_prod`.
- **Spanning $H$-factors and factor peeling**: `SimpleGraph.IsHFactor`,
  `SimpleGraph.isHFactor_self`, `SimpleGraph.isHFactor_disjointCopies`,
  `SimpleGraph.IsHFactor.lexProd_bot`, `SimpleGraph.IsHFactor.card_dvd`,
  `SimpleGraph.IsHFactor.ncard_neighborSet_eq`, `SimpleGraph.peel_top_factor_lexProd_bot`,
  `SimpleGraph.kotzig_lexProd_bot_two_decomposition`.
- **$H$-factorizations**: `SimpleGraph.HasHFactorization`,
  `SimpleGraph.Iso.hasHFactorization_iff`, `SimpleGraph.HasHFactorization.lexProd_bot`,
  `SimpleGraph.HasHFactorization.of_isEdgeDecomposition`,
  `SimpleGraph.HasHFactorization.exists_isEdgeDecomposition`.
- **Uniform and two-length cycle factorizations**: `SimpleGraph.IsCycleFactor`,
  `SimpleGraph.HasCycleFactorization`,
  `SimpleGraph.HasCycleFactorization.exists_of_ncard_neighborSet`,
  `SimpleGraph.HasTwoCycleFactorization`, `SimpleGraph.HasTwoCycleFactorization.symm`.

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Disjoint Copies and Lexicographic Product Bridges -/

section DisjointCopies

variable {ι ι' V V' W : Type*}

/-- The vertex-disjoint union `ι × V` of `ι`-indexed copies of a simple graph `G : SimpleGraph V`:
two pairs `p, q : ι × V` are adjacent if and only if they lie in the same copy (`p.1 = q.1`) and
their second coordinates are adjacent in `G`. -/
def disjointCopies (ι : Type*) {V : Type*} (G : SimpleGraph V) : SimpleGraph (ι × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, G.adj_symm h2⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ G.loopless.irrefl _ h2⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.disjointCopies`. -/
theorem disjointCopies_def (ι : Type*) {V : Type*} (G : SimpleGraph V) (p q : ι × V) :
    (disjointCopies ι G).Adj p q = (p.1 = q.1 ∧ G.Adj p.2 q.2) := by
  rfl

@[simp, grind =]
theorem disjointCopies_adj {G : SimpleGraph V} {p q : ι × V} :
    (disjointCopies ι G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := by
  rfl

/-- Decidability of adjacency in `SimpleGraph.disjointCopies`. -/
instance instDecidableRelDisjointCopiesAdj (ι : Type*) {V : Type*} (G : SimpleGraph V)
    [DecidableEq ι] [DecidableRel G.Adj] : DecidableRel (disjointCopies ι G).Adj :=
  fun p q ↦ decidable_of_iff' (p.1 = q.1 ∧ G.Adj p.2 q.2) disjointCopies_adj

/-- Congruence isomorphism between `disjointCopies ι G` and `disjointCopies ι' G'` induced by an
index equivalence `ι ≃ ι'` and a graph isomorphism `G ≃g G'`. -/
def Iso.disjointCopiesCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e₁ : ι ≃ ι') (e₂ : G ≃g G') : disjointCopies ι G ≃g disjointCopies ι' G' where
  toEquiv := e₁.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by simp [e₁.injective.eq_iff, e₂.map_adj_iff]

@[simp]
theorem Iso.disjointCopiesCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e₁ : ι ≃ ι') (e₂ : G ≃g G') (p : ι × V) :
    Iso.disjointCopiesCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := by
  rfl

@[simp]
theorem Iso.disjointCopiesCongr_symm {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e₁ : ι ≃ ι') (e₂ : G ≃g G') :
    (Iso.disjointCopiesCongr e₁ e₂).symm = Iso.disjointCopiesCongr e₁.symm e₂.symm := by
  ext ⟨i, v⟩ <;> rfl

/-- Disjoint copies of the edgeless graph `⊥` form the edgeless graph `⊥`. -/
@[simp]
theorem disjointCopies_bot (ι V : Type*) :
    disjointCopies ι (⊥ : SimpleGraph V) = (⊥ : SimpleGraph (ι × V)) := by
  ext p q
  simp

/-- The lexicographic product `(⊥ : SimpleGraph ι).lexProd G` over an edgeless base coincides with
`disjointCopies ι G`. -/
@[simp]
theorem bot_lexProd_eq_disjointCopies (ι : Type*) (G : SimpleGraph V) :
    (⊥ : SimpleGraph ι).lexProd G = disjointCopies ι G := by
  ext p q
  simp

/-- Canonical graph isomorphism `((⊥ : SimpleGraph ι).lexProd G) ≃g disjointCopies ι G`. -/
def botLexProdIsoDisjointCopies (ι : Type*) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph ι).lexProd G) ≃g disjointCopies ι G where
  toEquiv := Equiv.refl (ι × V)
  map_rel_iff' := by simp

/-- The lexicographic blowup `(⊤ : SimpleGraph (Fin y)).lexProd (⊥ : SimpleGraph (Fin x))`
coincides with `completeEquipartiteGraph y x` (`y` parts of size `x`). -/
theorem top_lexProd_bot_eq_completeEquipartiteGraph (y x : ℕ) :
    (⊤ : SimpleGraph (Fin y)).lexProd (⊥ : SimpleGraph (Fin x)) =
      completeEquipartiteGraph y x := by
  ext p q
  simp

/-- Canonical graph isomorphism between
`(⊤ : SimpleGraph (Fin y)).lexProd (⊥ : SimpleGraph (Fin x))` and `completeEquipartiteGraph y x`. -/
def topLexProdBotIsoCompleteEquipartiteGraph (y x : ℕ) :
    ((⊤ : SimpleGraph (Fin y)).lexProd (⊥ : SimpleGraph (Fin x))) ≃g
      completeEquipartiteGraph y x where
  toEquiv := Equiv.refl (Fin y × Fin x)
  map_rel_iff' := by simp

/-- The lexicographic product of two edgeless graphs is edgeless. -/
theorem bot_lexProd_bot_eq_bot (V W : Type*) :
    (⊥ : SimpleGraph V).lexProd (⊥ : SimpleGraph W) = (⊥ : SimpleGraph (V × W)) := by
  simp

/-- Canonical graph isomorphism `((⊥ : SimpleGraph V).lexProd (⊥ : SimpleGraph W)) ≃g ⊥`. -/
def botLexProdBotIsoBot (V W : Type*) :
    ((⊥ : SimpleGraph V).lexProd (⊥ : SimpleGraph W)) ≃g (⊥ : SimpleGraph (V × W)) where
  toEquiv := Equiv.refl (V × W)
  map_rel_iff' := by simp

end DisjointCopies

/-! ### 2. Edge Decompositions -/

section EdgeDecomposition

variable {V V' W ι ι' : Type*}

/-- An indexed family `H : ι → SimpleGraph V` is an **edge decomposition** of `G : SimpleGraph V`
if the graphs `H i` are pairwise edge-disjoint (`Disjoint (H i) (H j)` for `i ≠ j`) and their
supremum `⨆ i, H i` equals `G`. -/
def IsEdgeDecomposition (G : SimpleGraph V) (H : ι → SimpleGraph V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G

/-- Definitional expansion of `SimpleGraph.IsEdgeDecomposition`. -/
theorem isEdgeDecomposition_def (G : SimpleGraph V) (H : ι → SimpleGraph V) :
    G.IsEdgeDecomposition H = (Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G) := by
  rfl

@[simp, grind =]
theorem isEdgeDecomposition_iff {G : SimpleGraph V} {H : ι → SimpleGraph V} :
    G.IsEdgeDecomposition H ↔ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G := by
  rfl

/-- Pairwise disjointness of the parts of an edge decomposition. -/
theorem IsEdgeDecomposition.pairwise_disjoint {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) : Pairwise (fun i j ↦ Disjoint (H i) (H j)) :=
  h.1

/-- Supremum identity `⨆ i, H i = G` for an edge decomposition. -/
theorem IsEdgeDecomposition.iSup_eq {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) : ⨆ i, H i = G :=
  h.2

/-- Every part `H i` of an edge decomposition of `G` is a spanning subgraph of `G`. -/
theorem IsEdgeDecomposition.le {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) (i : ι) : H i ≤ G :=
  h.iSup_eq ▸ le_iSup H i

/-- Two vertices are adjacent in `G` if and only if they are adjacent in some part `H i` of an
edge decomposition of `G`. -/
theorem IsEdgeDecomposition.adj_iff {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) {u v : V} : G.Adj u v ↔ ∃ i, (H i).Adj u v := by
  rw [← h.iSup_eq, iSup_adj]

/-- At most one part `H i` of an edge decomposition contains any given edge `{u, v}`. -/
theorem IsEdgeDecomposition.adj_unique {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) {i j : ι} {u v : V}
    (hi : (H i).Adj u v) (hj : (H j).Adj u v) : i = j := by
  by_contra hij
  have hbot : (H i ⊓ H j) ≤ ⊥ := disjoint_iff_inf_le.mp (h.pairwise_disjoint hij)
  exact hbot ⟨hi, hj⟩

/-- Reindexing an edge decomposition along an equivalence `ι' ≃ ι` yields an edge decomposition. -/
theorem IsEdgeDecomposition.comp_equiv {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) (e : ι' ≃ ι) : G.IsEdgeDecomposition (H ∘ e) :=
  ⟨fun _ _ hij ↦ h.pairwise_disjoint (e.injective.ne hij),
    (e.iSup_comp (g := H)).trans h.iSup_eq⟩

private lemma map_equiv_adj {G : SimpleGraph V} (e : V ≃ V') {x y : V'} :
    (G.map e.toEmbedding).Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
  constructor
  · rintro ⟨_, u, v, huv, rfl, rfl⟩
    simpa using huv
  · intro huv
    exact ⟨fun heq ↦ G.ne_of_adj huv (by simp [heq]),
      e.symm x, e.symm y, huv, e.apply_symm_apply x, e.apply_symm_apply y⟩

/-- Transporting an edge decomposition along a graph isomorphism `G ≃g G'`. -/
theorem IsEdgeDecomposition.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) (e : G ≃g G') :
    G'.IsEdgeDecomposition (fun i ↦ (H i).map e.toEquiv.toEmbedding) := by
  refine ⟨fun i j hij ↦ disjoint_iff_inf_le.mpr fun x y ⟨hi, hj⟩ ↦ ?_, ?_⟩
  · rw [map_equiv_adj] at hi hj
    exact absurd (h.adj_unique hi hj) hij
  · ext x y
    simp only [iSup_adj, map_equiv_adj]
    rw [← h.adj_iff]
    exact e.symm.map_adj_iff

/-- Blowing up every part of an edge decomposition of `G` by `lexProd (⊥ : SimpleGraph W)` yields
an edge decomposition of `G.lexProd (⊥ : SimpleGraph W)`. -/
theorem IsEdgeDecomposition.lexProd_bot {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (h : G.IsEdgeDecomposition H) :
    (G.lexProd (⊥ : SimpleGraph W)).IsEdgeDecomposition
      (fun i ↦ (H i).lexProd (⊥ : SimpleGraph W)) := by
  refine ⟨fun i j hij ↦ disjoint_iff_inf_le.mpr fun p q ⟨hi, hj⟩ ↦ ?_, ?_⟩
  · simp only [lexProd_adj, bot_adj, and_false, or_false] at hi hj
    exact absurd (h.adj_unique hi hj) hij
  · ext p q
    simp [iSup_adj, h.adj_iff]

/-- Every `k`-factorization of `G` is in particular an edge decomposition of `G`. -/
theorem IsKFactorization.isEdgeDecomposition {G : SimpleGraph V} {k : ℕ} {H : ι → SimpleGraph V}
    (h : G.IsKFactorization k H) : G.IsEdgeDecomposition H :=
  ⟨h.pairwise_disjoint, h.iSup_eq⟩

/-- Canonical two-part edge decomposition of `⊤ : SimpleGraph (X × Y)` into the fiberwise cliques
`disjointCopies X (⊤ : SimpleGraph Y)` and `(⊤ : SimpleGraph X).lexProd (⊥ : SimpleGraph Y)`. -/
theorem isEdgeDecomposition_top_prod (X Y : Type*) :
    (⊤ : SimpleGraph (X × Y)).IsEdgeDecomposition
      (Bool.rec (disjointCopies X (⊤ : SimpleGraph Y))
        ((⊤ : SimpleGraph X).lexProd (⊥ : SimpleGraph Y))) := by
  refine ⟨fun b₁ b₂ hb ↦ disjoint_iff_inf_le.mpr fun p q ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · cases b₁ <;> cases b₂
    · exact hb rfl
    · simp only [disjointCopies_adj, top_adj, lexProd_adj, bot_adj, and_false, or_false] at h1 h2
      exact h2 h1.1
    · simp only [disjointCopies_adj, top_adj, lexProd_adj, bot_adj, and_false, or_false] at h1 h2
      exact h1 h2.1
    · exact hb rfl
  · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [iSup_adj, Bool.exists_bool, disjointCopies_adj, top_adj, ne_eq, lexProd_adj,
      bot_adj, and_false, or_false, Prod.mk.injEq, not_and]
    by_cases hx : x₁ = x₂ <;> simp [hx]

end EdgeDecomposition

/-! ### 3. Spanning $H$-Factors, Complete-Factor Peeling, and Kotzig's Wreath Decomposition -/

section HFactor

variable {U V V' W W' : Type*}

/-- A graph `F : SimpleGraph V` is a spanning **`H`-factor** of `G : SimpleGraph V` (for a pattern
graph `H : SimpleGraph W`) if `F ≤ G` and `V` admits a nonempty pairwise-disjoint partition `P`
such that every edge of `F` lies inside some block `S ∈ P` and every induced subgraph `F.induce S`
is isomorphic to `H`. Requiring `P.Nonempty` prevents vacuous ghost factors on empty vertex types
when `W` is nonempty. -/
def IsHFactor (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
    (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
    ∀ S ∈ P, Nonempty (F.induce S ≃g H)

/-- Definitional expansion of `SimpleGraph.IsHFactor`. -/
theorem isHFactor_def (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph V) :
    G.IsHFactor H F =
      (F ≤ G ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
        (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
        ∀ S ∈ P, Nonempty (F.induce S ≃g H)) := by
  rfl

@[simp, grind =]
theorem isHFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V} :
    G.IsHFactor H F ↔
      F ≤ G ∧ ∃ P : Set (Set V), P.Nonempty ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
        (∀ ⦃u v : V⦄, F.Adj u v → ∃ S ∈ P, u ∈ S ∧ v ∈ S) ∧
        ∀ S ∈ P, Nonempty (F.induce S ≃g H) := by
  rfl

/-- Every `H`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsHFactor.le {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V}
    (h : G.IsHFactor H F) : F ≤ G :=
  h.1

/-- Monotonicity of `IsHFactor` in the ambient graph `G`. -/
theorem IsHFactor.mono {G G' : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V}
    (h : G.IsHFactor H F) (hle : G ≤ G') : G'.IsHFactor H F :=
  ⟨h.1.trans hle, h.2⟩

private def induceMapEquivIso {F : SimpleGraph V} (e : V ≃ V') (S : Set V) :
    (F.map e.toEmbedding).induce (e '' S) ≃g F.induce S where
  toEquiv := (e.image S).symm
  map_rel_iff' {x y} := by
    rcases x with ⟨_, u, hu, rfl⟩
    rcases y with ⟨_, v, hv, rfl⟩
    change F.Adj (((e.image S).symm ⟨e u, u, hu, rfl⟩).val)
      (((e.image S).symm ⟨e v, v, hv, rfl⟩).val) ↔
      (F.map e.toEmbedding).Adj (e u) (e v)
    rw [map_equiv_adj]
    simp

/-- Transporting an `H`-factor along an ambient graph isomorphism `G ≃g G'`. -/
theorem IsHFactor.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    {F : SimpleGraph V} (h : G.IsHFactor H F) (e : G ≃g G') :
    G'.IsHFactor H (F.map e.toEquiv.toEmbedding) := by
  rcases h with ⟨hle, P, hne, hdisj, hcov, hedges, hiso⟩
  refine ⟨?_, (fun S ↦ e '' S) '' P, hne.image _, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [map_equiv_adj] at hxy
    exact e.symm.map_adj_iff.mp (hle hxy)
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne'
    have hS12 : S₁ ≠ S₂ := by rintro rfl; exact hne' rfl
    exact Set.disjoint_image_of_injective e.injective (hdisj hS₁ hS₂ hS12)
  · ext y
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
    have hy : e.symm y ∈ ⋃₀ P := hcov.symm ▸ Set.mem_univ _
    rcases Set.mem_sUnion.mp hy with ⟨S, hS, hmem⟩
    exact ⟨S, hS, e.symm y, hmem, e.apply_symm_apply y⟩
  · intro x y hxy
    rw [map_equiv_adj] at hxy
    rcases hedges hxy with ⟨S, hS, hxS, hyS⟩
    exact ⟨e '' S, ⟨S, hS, rfl⟩, ⟨e.symm x, hxS, e.apply_symm_apply x⟩,
      ⟨e.symm y, hyS, e.apply_symm_apply y⟩⟩
  · rintro _ ⟨S, hS, rfl⟩
    rcases hiso S hS with ⟨φ⟩
    exact ⟨(induceMapEquivIso e.toEquiv S).trans φ⟩

/-- Replacing the pattern graph `H` along an isomorphism `H ≃g H'`. -/
theorem IsHFactor.congr_pattern {G : SimpleGraph V} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {F : SimpleGraph V} (h : G.IsHFactor H F) (e : H ≃g H') : G.IsHFactor H' F := by
  rcases h with ⟨hle, P, hne, hdisj, hcov, hedges, hiso⟩
  refine ⟨hle, P, hne, hdisj, hcov, hedges, fun S hS ↦ ?_⟩
  rcases hiso S hS with ⟨φ⟩
  exact ⟨φ.trans e⟩

/-- Every graph `G` is a `G`-factor of itself via the singleton partition `{Set.univ}`. -/
theorem isHFactor_self (G : SimpleGraph V) : G.IsHFactor G G :=
  ⟨le_rfl, {Set.univ}, Set.singleton_nonempty _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun _ _ _ ↦ ⟨Set.univ, rfl, trivial, trivial⟩,
    fun _ hS ↦ ⟨hS ▸ G.induceUnivIso⟩⟩

/-- For any nonempty index type `ι`, `disjointCopies ι G` is a `G`-factor of itself. -/
theorem isHFactor_disjointCopies (ι : Type*) [Nonempty ι] (G : SimpleGraph V) :
    (disjointCopies ι G).IsHFactor G (disjointCopies ι G) := by
  refine ⟨le_rfl, Set.range (fun i : ι ↦ {p : ι × V | p.1 = i}), Set.range_nonempty _,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    exact Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (by rw [← hp₁, ← hp₂])
  · ext ⟨i, v⟩
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq,
      Set.mem_univ, exists_eq']
  · rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ ⟨rfl, _⟩
    exact ⟨{p | p.1 = i₁}, ⟨i₁, rfl⟩, rfl, rfl⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨{
      toEquiv := {
        toFun := fun x ↦ x.val.2
        invFun := fun v ↦ ⟨(i, v), rfl⟩
        left_inv := fun ⟨⟨j, v⟩, hj⟩ ↦ by cases hj; rfl
        right_inv := fun _ ↦ rfl
      }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨j₁, v₁⟩, rfl⟩
        rcases y with ⟨⟨j₂, v₂⟩, hj₂⟩
        cases hj₂
        simp
    }⟩

/-- Replicating an `H`-factor `F` of `G` across a nonempty index type `ι` yields an `H`-factor
`disjointCopies ι F` of `disjointCopies ι G`. -/
theorem IsHFactor.disjointCopies (ι : Type*) [Nonempty ι] {G : SimpleGraph V}
    {H : SimpleGraph W} {F : SimpleGraph V} (h : G.IsHFactor H F) :
    (SimpleGraph.disjointCopies ι G).IsHFactor H (SimpleGraph.disjointCopies ι F) := by
  rcases h with ⟨hle, P, hne, hdisj, hcov, hedges, hiso⟩
  let P' : Set (Set (ι × V)) :=
    {T | ∃ i : ι, ∃ S ∈ P, T = ({i} : Set ι) ×ˢ S}
  rcases hne with ⟨S₀, hS₀⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun p q hpq ↦ ⟨hpq.1, hle hpq.2⟩, P', ⟨({i₀} : Set ι) ×ˢ S₀, i₀, S₀, hS₀, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, S₁, hS₁, rfl⟩ _ ⟨i₂, S₂, hS₂, rfl⟩ hT
    refine Set.disjoint_left.mpr fun ⟨i, v⟩ ⟨hi₁, hv₁⟩ ⟨hi₂, hv₂⟩ ↦ hT ?_
    rw [Set.mem_singleton_iff] at hi₁ hi₂
    subst hi₁; subst hi₂
    by_cases hS12 : S₁ = S₂
    · rw [hS12]
    · exact False.elim (Set.disjoint_left.mp (hdisj hS₁ hS₂ hS12) hv₁ hv₂)
  · ext ⟨i, v⟩
    simp only [P', Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hv : v ∈ ⋃₀ P := hcov.symm ▸ Set.mem_univ v
    rcases Set.mem_sUnion.mp hv with ⟨S, hS, hvS⟩
    exact ⟨({i} : Set ι) ×ˢ S, ⟨i, S, hS, rfl⟩, rfl, hvS⟩
  · rintro ⟨i₁, u⟩ ⟨i₂, v⟩ ⟨rfl, huv⟩
    rcases hedges huv with ⟨S, hS, huS, hvS⟩
    exact ⟨({i₁} : Set ι) ×ˢ S, ⟨i₁, S, hS, rfl⟩, ⟨rfl, huS⟩, ⟨rfl, hvS⟩⟩
  · rintro _ ⟨i, S, hS, rfl⟩
    rcases hiso S hS with ⟨φ⟩
    let ψ : (SimpleGraph.disjointCopies ι F).induce (({i} : Set ι) ×ˢ S) ≃g F.induce S := {
      toEquiv := {
        toFun := fun x ↦ ⟨x.val.2, x.property.2⟩
        invFun := fun y ↦ ⟨(i, y.val), ⟨rfl, y.property⟩⟩
        left_inv := fun ⟨⟨j, v⟩, ⟨hj, hv⟩⟩ ↦ by
          rw [Set.mem_singleton_iff] at hj; subst hj; rfl
        right_inv := fun ⟨v, hv⟩ ↦ rfl
      }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨j₁, v₁⟩, ⟨hj₁, hv₁⟩⟩
        rcases y with ⟨⟨j₂, v₂⟩, ⟨hj₂, hv₂⟩⟩
        rw [Set.mem_singleton_iff] at hj₁ hj₂
        subst hj₁; subst hj₂
        simp
    }
    exact ⟨ψ.trans φ⟩

/-- Blowing up an `H`-factor `F` of `G` by `lexProd (⊥ : SimpleGraph U)` yields an
`(H.lexProd (⊥ : SimpleGraph U))`-factor of `G.lexProd (⊥ : SimpleGraph U)`. -/
theorem IsHFactor.lexProd_bot {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V}
    (h : G.IsHFactor H F) :
    (G.lexProd (⊥ : SimpleGraph U)).IsHFactor (H.lexProd (⊥ : SimpleGraph U))
      (F.lexProd (⊥ : SimpleGraph U)) := by
  rcases h with ⟨hle, P, hne, hdisj, hcov, hedges, hiso⟩
  refine ⟨?_, (fun S ↦ S ×ˢ (Set.univ : Set U)) '' P, hne.image _, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    simp only [lexProd_adj, bot_adj, and_false, or_false] at hpq ⊢
    exact hle hpq
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hT
    have hS12 : S₁ ≠ S₂ := by rintro rfl; exact hT rfl
    exact Set.disjoint_left.mpr fun ⟨v, _⟩ hv₁ hv₂ ↦
      Set.disjoint_left.mp (hdisj hS₁ hS₂ hS12) hv₁.1 hv₂.1
  · ext ⟨v, u⟩
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_prod,
      Set.mem_univ, and_true, iff_true]
    have hv : v ∈ ⋃₀ P := hcov.symm ▸ Set.mem_univ v
    exact Set.mem_sUnion.mp hv
  · rintro ⟨v₁, u₁⟩ ⟨v₂, u₂⟩ hvu
    simp only [lexProd_adj, bot_adj, and_false, or_false] at hvu
    rcases hedges hvu with ⟨S, hS, hv₁, hv₂⟩
    exact ⟨S ×ˢ Set.univ, ⟨S, hS, rfl⟩, ⟨hv₁, trivial⟩, ⟨hv₂, trivial⟩⟩
  · rintro _ ⟨S, hS, rfl⟩
    rcases hiso S hS with ⟨φ⟩
    refine ⟨{
      toEquiv := {
        toFun := fun x ↦ (φ ⟨x.val.1, x.property.1⟩, x.val.2)
        invFun := fun y ↦ ⟨((φ.symm y.1).val, y.2), ⟨(φ.symm y.1).property, trivial⟩⟩
        left_inv := fun ⟨⟨v, u⟩, ⟨hv, _⟩⟩ ↦ by simp
        right_inv := fun ⟨w, u⟩ ↦ by simp
      }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨v₁, u₁⟩, ⟨hv₁, _⟩⟩
        rcases y with ⟨⟨v₂, u₂⟩, ⟨hv₂, _⟩⟩
        simp [φ.map_adj_iff]
    }⟩

/-- If `G : SimpleGraph V` admits an `H`-factor for `H : SimpleGraph W` on finite vertex types,
then `Fintype.card W` divides `Fintype.card V`. -/
theorem IsHFactor.card_dvd [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph V} (h : G.IsHFactor H F) : Fintype.card W ∣ Fintype.card V := by
  classical
  rcases h with ⟨_, P, _, hdisj, hcov, _, hiso⟩
  let Q : Finset (Finset V) := P.toFinset.image (fun S ↦ S.toFinset)
  have hQdisj : (Q : Set (Finset V)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hB12
    rcases Finset.mem_image.mp hB₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨S₂, hS₂, rfl⟩
    have hS12 : S₁ ≠ S₂ := by rintro rfl; exact hB12 rfl
    exact Set.disjoint_toFinset.mpr
      (hdisj (Set.mem_toFinset.mp hS₁) (Set.mem_toFinset.mp hS₂) hS12)
  have hQcov : Q.biUnion id = Finset.univ := by
    ext v
    simp only [Q, Finset.mem_biUnion, Finset.mem_image, Set.mem_toFinset, id_eq,
      exists_exists_and_eq_and, Finset.mem_univ, iff_true]
    have hv : v ∈ ⋃₀ P := hcov.symm ▸ Set.mem_univ v
    exact Set.mem_sUnion.mp hv
  have hQcard : ∀ B ∈ Q, B.card = Fintype.card W := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨S, hS, rfl⟩
    rcases hiso S (Set.mem_toFinset.mp hS) with ⟨φ⟩
    rw [Set.toFinset_card]
    exact Fintype.card_congr φ.toEquiv
  refine ⟨Q.card, ?_⟩
  calc Fintype.card V
      = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ = (Q.biUnion id).card := by rw [hQcov]
    _ = ∑ B ∈ Q, B.card := Finset.card_biUnion hQdisj
    _ = ∑ _B ∈ Q, Fintype.card W := Finset.sum_congr rfl hQcard
    _ = Fintype.card W * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- If every vertex of `H` has neighbor-set `ncard` equal to `d`, then every vertex of any
`H`-factor `F` of `G` also has neighbor-set `ncard` equal to `d`. -/
theorem IsHFactor.ncard_neighborSet_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph V} {d : ℕ} (h : G.IsHFactor H F)
    (hH : ∀ w : W, (H.neighborSet w).ncard = d) (v : V) :
    (F.neighborSet v).ncard = d := by
  rcases h with ⟨_, P, _, hdisj, hcov, hedges, hiso⟩
  have hv : v ∈ ⋃₀ P := hcov.symm ▸ Set.mem_univ v
  rcases Set.mem_sUnion.mp hv with ⟨S, hS, hvS⟩
  rcases hiso S hS with ⟨φ⟩
  have hnbhd : F.neighborSet v = Subtype.val '' ((F.induce S).neighborSet ⟨v, hvS⟩) := by
    ext u
    simp only [mem_neighborSet, Set.mem_image, Subtype.exists, comap_adj,
      Function.Embedding.coe_subtype]
    refine ⟨fun huv ↦ ?_, fun ⟨u', _, huv, heq⟩ ↦ heq ▸ huv⟩
    rcases hedges huv with ⟨T, hT, hvT, huT⟩
    have hST : S = T := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hS hT hne) hvS hvT
    exact ⟨u, hST ▸ huT, huv, rfl⟩
  rw [hnbhd, Set.ncard_image_of_injective _ Subtype.val_injective]
  have heq : ((F.induce S).neighborSet ⟨v, hvS⟩).ncard =
      (H.neighborSet (φ ⟨v, hvS⟩)).ncard := by
    simpa [Set.ncard] using Nat.card_congr (φ.mapNeighborSet ⟨v, hvS⟩)
  exact heq.trans (hH _)

/-- Any `H`-factor `F` of `G` on a finite vertex type `V` where every vertex of `H` has
neighbor-set `ncard` equal to `d` is a `d`-factor (`IsKFactor`) of `G`. -/
theorem IsHFactor.isKFactor [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph V} {d : ℕ} (h : G.IsHFactor H F)
    (hH : ∀ w : W, (H.neighborSet w).ncard = d) : G.IsKFactor F d := by
  refine ⟨h.le, fun v ↦ ?_⟩
  rw [← (Set.toFinite (F.neighborSet v)).cast_ncard_eq, h.ncard_neighborSet_eq hH v]

/-- On a nonempty vertex type `V`, every `1`-factor of `G` is a `(⊤ : SimpleGraph (Fin 2))`-factor
of `G`. -/
theorem IsKFactor.isHFactor_top_fin_two [Nonempty V] {G F : SimpleGraph V}
    (h : G.IsKFactor F 1) : G.IsHFactor (⊤ : SimpleGraph (Fin 2)) F := by
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp h
  refine ⟨h.le, Set.range (fun v : V ↦ ({v, μ v} : Set V)), Set.range_nonempty _,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    have hpair : ∀ w : V, u ∈ ({w, μ w} : Set V) → ({u, μ u} : Set V) = {w, μ w} := by
      intro w hw
      rcases hw with rfl | rfl
      · rfl
      · rw [hμ.apply_apply, Set.pair_comm]
    exact (hpair v₁ hu₁).symm.trans (hpair v₂ hu₂)
  · ext v
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨v, Or.inl rfl⟩
  · intro u v huv
    rw [hμ.toSimpleGraph_adj] at huv
    subst huv
    exact ⟨{u, μ u}, ⟨u, rfl⟩, Or.inl rfl, Or.inr rfl⟩
  · rintro _ ⟨v, rfl⟩
    have hvne : v ≠ μ v := (hμ.ne v).symm
    let f : Fin 2 → ({v, μ v} : Set V) :=
      fun i ↦ if (i : ℕ) = 0 then ⟨v, Or.inl rfl⟩ else ⟨μ v, Or.inr rfl⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (congrArg Subtype.val hij) hvne
        · exact absurd (congrArg Subtype.val hij).symm hvne
        · rfl
      · rcases hu with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    let iso : (⊤ : SimpleGraph (Fin 2)) ≃g hμ.toSimpleGraph.induce {v, μ v} := {
      toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j
        · simp [f]
        · simp [f]
        · simpa [f] using hμ.apply_apply v
        · simp [f]
    }
    exact ⟨iso.symm⟩

/-- **Complete-factor peeling from `⊤`**: if `(⊤ : SimpleGraph (Fin (x * t)))` (`1 ≤ t`) admits an
edge decomposition into `r + 1` spanning `(⊤ : SimpleGraph (Fin t))`-factors, aligning
`Fin x × Fin t ≃ Fin (x * t)` with the `x` cliques of the `0`-th factor peels that factor off and
yields an edge decomposition of `(⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin t))` into
`r` spanning `(⊤ : SimpleGraph (Fin t))`-factors. -/
theorem peel_top_factor_lexProd_bot {x t r : ℕ} (ht : 1 ≤ t)
    {F : Fin (r + 1) → SimpleGraph (Fin (x * t))}
    (hdecomp : (⊤ : SimpleGraph (Fin (x * t))).IsEdgeDecomposition F)
    (hfac : ∀ i, (⊤ : SimpleGraph (Fin (x * t))).IsHFactor (⊤ : SimpleGraph (Fin t)) (F i)) :
    ∃ F' : Fin r → SimpleGraph (Fin x × Fin t),
      ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin t))).IsEdgeDecomposition F' ∧
        ∀ j, ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin t))).IsHFactor
          (⊤ : SimpleGraph (Fin t)) (F' j) := by
  classical
  rcases hfac 0 with ⟨_, P₀, _, hdisj₀, hcov₀, hedges₀, hiso₀⟩
  let Q₀ : Finset (Set (Fin (x * t))) := P₀.toFinset
  let Qfin : Finset (Finset (Fin (x * t))) := Q₀.image (fun S ↦ S.toFinset)
  have hQfin_card : Qfin.card = Q₀.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq ↦ Set.toFinset_inj.mp heq
  have hQdisj : (Qfin : Set (Finset (Fin (x * t)))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hB12
    rcases Finset.mem_image.mp hB₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨S₂, hS₂, rfl⟩
    have hS12 : S₁ ≠ S₂ := by rintro rfl; exact hB12 rfl
    exact Set.disjoint_toFinset.mpr
      (hdisj₀ (Set.mem_toFinset.mp hS₁) (Set.mem_toFinset.mp hS₂) hS12)
  have hQcov : Qfin.biUnion id = Finset.univ := by
    ext v
    simp only [Qfin, Q₀, Finset.mem_biUnion, Finset.mem_image, Set.mem_toFinset,
      id_eq, exists_exists_and_eq_and, Finset.mem_univ, iff_true]
    have hv : v ∈ ⋃₀ P₀ := hcov₀.symm ▸ Set.mem_univ v
    exact Set.mem_sUnion.mp hv
  have hQcard_mem : ∀ B ∈ Qfin, B.card = t := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨S, hS, rfl⟩
    rcases hiso₀ S (Set.mem_toFinset.mp hS) with ⟨φ⟩
    rw [Set.toFinset_card]
    simpa using Fintype.card_congr φ.toEquiv
  have hQ₀_card : Q₀.card = x := by
    have hmul : Q₀.card * t = x * t := by
      calc Q₀.card * t
          = Qfin.card * t := by rw [hQfin_card]
        _ = ∑ _B ∈ Qfin, t := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ B ∈ Qfin, B.card := (Finset.sum_congr rfl hQcard_mem).symm
        _ = (Qfin.biUnion id).card := (Finset.card_biUnion hQdisj).symm
        _ = (Finset.univ : Finset (Fin (x * t))).card := by rw [hQcov]
        _ = x * t := by simp
    exact Nat.eq_of_mul_eq_mul_right ht hmul
  let eQ : Fin x ≃ Q₀ :=
    (finCongr hQ₀_card.symm).trans Q₀.equivFin.symm
  let φ : ∀ a : Fin x, (F 0).induce (eQ a).val ≃g (⊤ : SimpleGraph (Fin t)) :=
    fun a ↦ (hiso₀ (eQ a).val (Set.mem_toFinset.mp (eQ a).property)).some
  let raw : Fin x × Fin t → Fin (x * t) := fun p ↦ ((φ p.1).symm p.2).val
  have hraw_inj : Function.Injective raw := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    dsimp [raw] at heq
    have hm₁ : ((φ a₁).symm b₁).val ∈ (eQ a₁).val := ((φ a₁).symm b₁).property
    have hm₂ : ((φ a₁).symm b₁).val ∈ (eQ a₂).val := heq ▸ ((φ a₂).symm b₂).property
    have ha : a₁ = a₂ := by
      by_contra hne
      have hSne : (eQ a₁).val ≠ (eQ a₂).val :=
        fun hS ↦ hne (eQ.injective (Subtype.ext hS))
      exact Set.disjoint_left.mp
        (hdisj₀ (Set.mem_toFinset.mp (eQ a₁).property) (Set.mem_toFinset.mp
            (eQ a₂).property) hSne) hm₁ hm₂
    subst ha
    have hsub : (φ a₁).symm b₁ = (φ a₁).symm b₂ := Subtype.ext heq
    exact Prod.ext rfl ((φ a₁).symm.injective hsub)
  have hraw_bij : Function.Bijective raw :=
    (Fintype.bijective_iff_injective_and_card raw).mpr ⟨hraw_inj, by simp⟩
  let ψ : Fin x × Fin t ≃ Fin (x * t) := Equiv.ofBijective raw hraw_bij
  have hψ_apply : ∀ p : Fin x × Fin t, ψ p = ((φ p.1).symm p.2).val := fun _ ↦ rfl
  have hF0_adj : ∀ p q : Fin x × Fin t, (F 0).Adj (ψ p) (ψ q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [true_and, hψ_apply]
      change ((F 0).induce (eQ a₁).val).Adj ((φ a₁).symm b₁) ((φ a₁).symm b₂) ↔ b₁ ≠ b₂
      rw [(φ a₁).symm.map_adj_iff, top_adj]
    · simp only [ha, false_and, iff_false]
      intro hadj
      rcases hedges₀ hadj with ⟨S, hS, hpS, hqS⟩
      have hS₁ : (eQ a₁).val = S := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hdisj₀ (Set.mem_toFinset.mp (eQ a₁).property) hS hne) ((φ a₁).symm b₁).property hpS
      have hS₂ : (eQ a₂).val = S := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hdisj₀ (Set.mem_toFinset.mp (eQ a₂).property) hS hne) ((φ a₂).symm b₂).property hqS
      exact ha (eQ.injective (Subtype.ext (hS₁.trans hS₂.symm)))
  let F' : Fin r → SimpleGraph (Fin x × Fin t) :=
    fun j ↦ (F j.succ).map ψ.symm.toEmbedding
  have hF'_adj : ∀ (j : Fin r) (p q : Fin x × Fin t),
      (F' j).Adj p q ↔ (F j.succ).Adj (ψ p) (ψ q) :=
    fun _ _ _ ↦ map_equiv_adj ψ.symm
  have hdecomp' :
      ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin t))).IsEdgeDecomposition F' := by
    refine ⟨fun j₁ j₂ hj ↦ disjoint_iff_inf_le.mpr fun p q ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
    · rw [hF'_adj] at h₁ h₂
      exact hj (Fin.succ_injective _ (hdecomp.adj_unique h₁ h₂))
    · ext p q
      simp only [iSup_adj, hF'_adj, lexProd_adj, top_adj, bot_adj, and_false, or_false]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hpq ↦ ?_⟩
      · intro hp1
        have hne : p ≠ q := fun heq ↦ (F j.succ).ne_of_adj hj (congrArg ψ heq)
        have hp2 : p.2 ≠ q.2 := fun hp2 ↦ hne (Prod.ext hp1 hp2)
        have h0 : (F 0).Adj (ψ p) (ψ q) := (hF0_adj p q).mpr ⟨hp1, hp2⟩
        exact Fin.succ_ne_zero j (hdecomp.adj_unique hj h0)
      · have htop : (⊤ : SimpleGraph (Fin (x * t))).Adj (ψ p) (ψ q) :=
          ψ.injective.ne fun heq ↦ hpq (congrArg Prod.fst heq)
        rcases hdecomp.adj_iff.mp htop with ⟨i, hi⟩
        refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ⟨j, hj⟩) i hi
        exact absurd ((hF0_adj p q).mp h0).1 hpq
  refine ⟨F', hdecomp', fun j ↦ ?_⟩
  have htop_fac :
      (⊤ : SimpleGraph (Fin x × Fin t)).IsHFactor (⊤ : SimpleGraph (Fin t)) (F' j) :=
    (hfac j.succ).congr (Iso.completeGraph ψ.symm)
  exact ⟨hdecomp'.le j, htop_fac.2⟩

/-- **Kotzig's $K_2$-wreath decomposition**: for every `x ≥ 2`, the lexicographic blowup
`(⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 2))` admits an edge decomposition into
`2 * x - 2` spanning `(⊤ : SimpleGraph (Fin 2))`-factors. -/
theorem kotzig_lexProd_bot_two_decomposition {x : ℕ} (hx : 2 ≤ x) :
    ∃ F : Fin (2 * x - 2) → SimpleGraph (Fin x × Fin 2),
      ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 2))).IsEdgeDecomposition F ∧
        ∀ i, ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 2))).IsHFactor
          (⊤ : SimpleGraph (Fin 2)) (F i) := by
  have hcard : Fintype.card (Fin (x * 2)) = 2 * (x - 1) + 2 := by
    rw [Fintype.card_fin]; omega
  obtain ⟨F₀, hF₀⟩ :=
    isKFactorable_iff.mp (isKFactorable_top_of_card_eq_two_mul_add_two hcard)
  have hlen : (2 * x - 2) + 1 = 2 * (x - 1) + 1 := by omega
  let F : Fin ((2 * x - 2) + 1) → SimpleGraph (Fin (x * 2)) := F₀ ∘ finCongr hlen
  have hF : (⊤ : SimpleGraph (Fin (x * 2))).IsKFactorization 1 F :=
    hF₀.comp_equiv (finCongr hlen)
  have : Nonempty (Fin (x * 2)) := Fin.pos_iff_nonempty.mp (by omega)
  exact peel_top_factor_lexProd_bot (by decide : 1 ≤ 2) hF.isEdgeDecomposition
    (fun i ↦ (hF.isKFactor i).isHFactor_top_fin_two)

end HFactor

/-! ### 4. $H$-Factorizations -/

section HFactorization

variable {U V V' W W' : Type*}

/-- A graph `G : SimpleGraph V` admits an **`H`-factorization** (`HasHFactorization G H`) if there
exists a nonempty pairwise-disjoint set `S` of spanning `H`-factors of `G` whose supremum is `G`. -/
def HasHFactorization (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set (SimpleGraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = G ∧
    ∀ F ∈ S, G.IsHFactor H F

/-- Definitional expansion of `SimpleGraph.HasHFactorization`. -/
theorem hasHFactorization_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasHFactorization H =
      (∃ S : Set (SimpleGraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = G ∧
        ∀ F ∈ S, G.IsHFactor H F) := by
  rfl

@[simp, grind =]
theorem hasHFactorization_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.HasHFactorization H ↔
      ∃ S : Set (SimpleGraph V), S.Nonempty ∧ S.PairwiseDisjoint id ∧ sSup S = G ∧
        ∀ F ∈ S, G.IsHFactor H F := by
  rfl

/-- Transporting an `H`-factorization along a graph isomorphism `G ≃g G'`. -/
theorem HasHFactorization.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    (h : G.HasHFactorization H) (e : G ≃g G') : G'.HasHFactorization H := by
  rcases h with ⟨S, hne, hdisj, hsup, hfac⟩
  refine ⟨(fun F : SimpleGraph V ↦ F.map e.toEquiv.toEmbedding) '' S, hne.image _,
    ?_, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hne'
    have hF12 : F₁ ≠ F₂ := by rintro rfl; exact hne' rfl
    refine disjoint_iff_inf_le.mpr fun x y ⟨h₁, h₂⟩ ↦ ?_
    dsimp only [id_eq] at h₁ h₂
    rw [map_equiv_adj] at h₁ h₂
    exact disjoint_iff_inf_le.mp (hdisj hF₁ hF₂ hF12) ⟨h₁, h₂⟩
  · ext x y
    simp only [sSup_adj, Set.mem_image, exists_exists_and_eq_and, map_equiv_adj]
    rw [← sSup_adj, hsup]
    exact e.symm.map_adj_iff
  · rintro _ ⟨F, hF, rfl⟩
    exact (hfac F hF).congr e

/-- Invariance of `HasHFactorization` under ambient graph isomorphism. -/
theorem Iso.hasHFactorization_iff {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    (e : G ≃g G') : G.HasHFactorization H ↔ G'.HasHFactorization H :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Replacing the pattern graph `H` along an isomorphism `H ≃g H'` in `HasHFactorization`. -/
theorem HasHFactorization.congr_pattern {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : G.HasHFactorization H) (e : H ≃g H') :
    G.HasHFactorization H' := by
  rcases h with ⟨S, hne, hdisj, hsup, hfac⟩
  exact ⟨S, hne, hdisj, hsup, fun F hF ↦ (hfac F hF).congr_pattern e⟩

/-- Blowing up an `H`-factorization of `G` by `lexProd (⊥ : SimpleGraph U)` yields an
`(H.lexProd (⊥ : SimpleGraph U))`-factorization of `G.lexProd (⊥ : SimpleGraph U)`. -/
theorem HasHFactorization.lexProd_bot {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HasHFactorization H) :
    (G.lexProd (⊥ : SimpleGraph U)).HasHFactorization (H.lexProd (⊥ : SimpleGraph U)) := by
  rcases h with ⟨S, hne, hdisj, hsup, hfac⟩
  refine ⟨(fun F : SimpleGraph V ↦ F.lexProd (⊥ : SimpleGraph U)) '' S, hne.image _,
    ?_, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hK
    have hF12 : F₁ ≠ F₂ := by rintro rfl; exact hK rfl
    refine disjoint_iff_inf_le.mpr fun p q ⟨h₁, h₂⟩ ↦ ?_
    dsimp only [id_eq] at h₁ h₂
    simp only [lexProd_adj, bot_adj, and_false, or_false] at h₁ h₂
    exact disjoint_iff_inf_le.mp (hdisj hF₁ hF₂ hF12) ⟨h₁, h₂⟩
  · ext p q
    simp only [sSup_adj, Set.mem_image, exists_exists_and_eq_and, lexProd_adj, bot_adj,
      and_false, or_false]
    rw [← sSup_adj, hsup]
  · rintro _ ⟨F, hF, rfl⟩
    exact (hfac F hF).lexProd_bot

/-- Constructing `HasHFactorization` from a `Fin r`-indexed edge decomposition into `H`-factors
when `0 < r`. -/
theorem HasHFactorization.of_isEdgeDecomposition {G : SimpleGraph V} {H : SimpleGraph W}
    {r : ℕ} (hr : 0 < r) {F : Fin r → SimpleGraph V} (hdecomp : G.IsEdgeDecomposition F)
    (hfac : ∀ i, G.IsHFactor H (F i)) : G.HasHFactorization H := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  refine ⟨Set.range F, Set.range_nonempty F, ?_, sSup_range.trans hdecomp.iSup_eq, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    exact hdecomp.pairwise_disjoint (fun hi ↦ hne (congrArg F hi))
  · rintro _ ⟨i, rfl⟩
    exact hfac i

/-- On a finite vertex type `V`, any `H`-factorization of `G` can be presented as a `Fin r`-indexed
edge decomposition (`0 < r`) into spanning `H`-factors. -/
theorem HasHFactorization.exists_isEdgeDecomposition [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.HasHFactorization H) :
    ∃ r : ℕ, 0 < r ∧ ∃ F : Fin r → SimpleGraph V,
      G.IsEdgeDecomposition F ∧ ∀ i, G.IsHFactor H (F i) := by
  classical
  have := Fintype.ofFinite V
  rcases h with ⟨S, hne, hdisj, hsup, hfac⟩
  let Q : Finset (SimpleGraph V) := S.toFinset
  have hQpos : 0 < Q.card := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hne)
  let e : Fin Q.card ≃ Q := Q.equivFin.symm
  let F : Fin Q.card → SimpleGraph V := fun i ↦ (e i).val
  refine ⟨Q.card, hQpos, F, ⟨?_, ?_⟩, fun i ↦ hfac _ (Set.mem_toFinset.mp (e i).property)⟩
  · intro i j hij
    have hFij : F i ≠ F j := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact hdisj (Set.mem_toFinset.mp (e i).property) (Set.mem_toFinset.mp (e j).property) hFij
  · ext u v
    simp only [F, iSup_adj]
    rw [← hsup, sSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).val, Set.mem_toFinset.mp (e i).property, hi⟩,
      fun ⟨K, hK, huv⟩ ↦ ⟨e.symm ⟨K, Set.mem_toFinset.mpr hK⟩, by simpa using huv⟩⟩

end HFactorization

/-! ### 5. Uniform Cycle Factors -/

section CycleFactor

variable {V V' : Type*}

/-- A spanning subgraph `F : SimpleGraph V` is an **`m`-cycle factor** of `G : SimpleGraph V` if
`3 ≤ m` and `F` is a `(cycleGraph m)`-factor of `G`. -/
def IsCycleFactor (G : SimpleGraph V) (m : ℕ) (F : SimpleGraph V) : Prop :=
  3 ≤ m ∧ G.IsHFactor (cycleGraph m) F

/-- Definitional expansion of `SimpleGraph.IsCycleFactor`. -/
theorem isCycleFactor_def (G : SimpleGraph V) (m : ℕ) (F : SimpleGraph V) :
    G.IsCycleFactor m F = (3 ≤ m ∧ G.IsHFactor (cycleGraph m) F) := by
  rfl

@[simp, grind =]
theorem isCycleFactor_iff {G : SimpleGraph V} {m : ℕ} {F : SimpleGraph V} :
    G.IsCycleFactor m F ↔ 3 ≤ m ∧ G.IsHFactor (cycleGraph m) F := by
  rfl

/-- An `m`-cycle factor satisfies `3 ≤ m`. -/
theorem IsCycleFactor.three_le {G : SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) : 3 ≤ m :=
  h.1

/-- Underlying `IsHFactor (cycleGraph m)` witness of an `m`-cycle factor. -/
theorem IsCycleFactor.isHFactor {G : SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) : G.IsHFactor (cycleGraph m) F :=
  h.2

/-- Monotonicity of `IsCycleFactor` in the ambient graph `G`. -/
theorem IsCycleFactor.mono {G G' : SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) (hle : G ≤ G') : G'.IsCycleFactor m F :=
  ⟨h.1, h.2.mono hle⟩

/-- Transporting an `m`-cycle factor along an ambient graph isomorphism `G ≃g G'`. -/
theorem IsCycleFactor.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) (e : G ≃g G') :
    G'.IsCycleFactor m (F.map e.toEquiv.toEmbedding) :=
  ⟨h.1, h.2.congr e⟩

/-- If `G : SimpleGraph V` on a finite vertex type admits an `m`-cycle factor, then `m` divides
`Fintype.card V`. -/
theorem IsCycleFactor.dvd_card [Fintype V] {G : SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) : m ∣ Fintype.card V := by
  simpa using h.isHFactor.card_dvd

/-- Every `m`-cycle factor on a finite vertex type is a `2`-factor (`IsKFactor F 2`). -/
theorem IsCycleFactor.isKFactor_two [Finite V] {G : SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : G.IsCycleFactor m F) : G.IsKFactor F 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h.three_le
  refine h.isHFactor.isKFactor fun w ↦ ?_
  have hdeg : (cycleGraph (k + 3)).degree w = 2 := cycleGraph_degree_three_le
  rw [← hdeg, SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]

/-- Being a `3`-cycle factor is equivalent to being a `(⊤ : SimpleGraph (Fin 3))`-factor. -/
theorem isCycleFactor_three_iff {G F : SimpleGraph V} :
    G.IsCycleFactor 3 F ↔ G.IsHFactor (⊤ : SimpleGraph (Fin 3)) F := by
  simp [isCycleFactor_iff, cycleGraph_three_eq_top]

end CycleFactor

/-! ### 6. Uniform Cycle Factorizations -/

section CycleFactorization

variable {V V' : Type*}

/-- A graph `G : SimpleGraph V` admits a uniform **`m`-cycle factorization**
(`HasCycleFactorization`) if `3 ≤ m` and `G` admits a `(cycleGraph m)`-factorization. -/
def HasCycleFactorization (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ G.HasHFactorization (cycleGraph m)

/-- Definitional expansion of `SimpleGraph.HasCycleFactorization`. -/
theorem hasCycleFactorization_def (G : SimpleGraph V) (m : ℕ) :
    G.HasCycleFactorization m = (3 ≤ m ∧ G.HasHFactorization (cycleGraph m)) := by
  rfl

@[simp, grind =]
theorem hasCycleFactorization_iff {G : SimpleGraph V} {m : ℕ} :
    G.HasCycleFactorization m ↔ 3 ≤ m ∧ G.HasHFactorization (cycleGraph m) := by
  rfl

/-- Lower bound `3 ≤ m` from `G.HasCycleFactorization m`. -/
theorem HasCycleFactorization.three_le {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleFactorization m) : 3 ≤ m :=
  h.1

/-- Underlying `(cycleGraph m)`-factorization from `G.HasCycleFactorization m`. -/
theorem HasCycleFactorization.hasHFactorization {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleFactorization m) : G.HasHFactorization (cycleGraph m) :=
  h.2

/-- Transporting a uniform `m`-cycle factorization along a graph isomorphism `G ≃g G'`. -/
theorem HasCycleFactorization.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {m : ℕ}
    (h : G.HasCycleFactorization m) (e : G ≃g G') : G'.HasCycleFactorization m :=
  ⟨h.1, h.2.congr e⟩

/-- Invariance of `HasCycleFactorization` under graph isomorphism. -/
theorem Iso.hasCycleFactorization_iff {G : SimpleGraph V} {G' : SimpleGraph V'} {m : ℕ}
    (e : G ≃g G') : G.HasCycleFactorization m ↔ G'.HasCycleFactorization m :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- On a finite vertex type, any `m`-cycle factorization of `G` yields a `Fin r`-indexed (`0 < r`)
edge decomposition into `m`-cycle factors. -/
theorem HasCycleFactorization.exists_isEdgeDecomposition [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleFactorization m) :
    ∃ r : ℕ, 0 < r ∧ ∃ F : Fin r → SimpleGraph V,
      G.IsEdgeDecomposition F ∧ ∀ i, G.IsCycleFactor m (F i) := by
  obtain ⟨r, hr, F, hdecomp, hfac⟩ := h.2.exists_isEdgeDecomposition
  exact ⟨r, hr, F, hdecomp, fun i ↦ ⟨h.1, hfac i⟩⟩

/-- Constructing `HasCycleFactorization` from a `Fin r`-indexed (`0 < r`) edge decomposition into
`m`-cycle factors. -/
theorem HasCycleFactorization.of_isEdgeDecomposition {G : SimpleGraph V} {m r : ℕ}
    (hr : 0 < r) {F : Fin r → SimpleGraph V} (hdecomp : G.IsEdgeDecomposition F)
    (hfac : ∀ i, G.IsCycleFactor m (F i)) : G.HasCycleFactorization m :=
  ⟨(hfac ⟨0, hr⟩).three_le,
    HasHFactorization.of_isEdgeDecomposition hr hdecomp (fun i ↦ (hfac i).isHFactor)⟩

/-- **Degree-determined factor count**: if a finite nonempty `(2 * d)`-regular graph `G` admits an
`m`-cycle factorization, then `0 < d` and `G` decomposes into exactly `d` spanning `m`-cycle
factors. -/
theorem HasCycleFactorization.exists_of_ncard_neighborSet [Finite V] [Nonempty V]
    {G : SimpleGraph V} {m d : ℕ} (hdeg : ∀ v : V, (G.neighborSet v).ncard = 2 * d)
    (h : G.HasCycleFactorization m) :
    0 < d ∧ ∃ F : Fin d → SimpleGraph V,
      G.IsEdgeDecomposition F ∧ ∀ i, G.IsCycleFactor m (F i) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, hr, F, hdecomp, hfac⟩ := h.exists_isEdgeDecomposition
  have hkfac : G.IsKFactorization 2 F :=
    isKFactorization_iff.mpr
      ⟨fun i ↦ (hfac i).isKFactor_two, hdecomp.pairwise_disjoint, hdecomp.iSup_eq⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg₀ : G.degree v₀ = r * 2 := by
    simpa using hkfac.degree_eq v₀
  have hncard₀ : (G.neighborSet v₀).ncard = G.degree v₀ := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have hrd : r = d := by
    have := (hdeg v₀).symm.trans (hncard₀.trans hdeg₀)
    omega
  subst hrd
  exact ⟨hr, F, hdecomp, hfac⟩

/-- If a finite graph `G` admits an `m`-cycle factorization, then `m` divides `Fintype.card V`. -/
theorem HasCycleFactorization.dvd_card [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleFactorization m) : m ∣ Fintype.card V := by
  obtain ⟨r, hr, F, _, hfac⟩ := h.exists_isEdgeDecomposition
  exact (hfac ⟨0, hr⟩).dvd_card

/-- Every vertex of a finite graph admitting an `m`-cycle factorization has even degree. -/
theorem HasCycleFactorization.even_ncard_neighborSet [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleFactorization m) (v : V) : Even (G.neighborSet v).ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, _, F, hdecomp, hfac⟩ := h.exists_isEdgeDecomposition
  have hkfac : G.IsKFactorization 2 F :=
    isKFactorization_iff.mpr
      ⟨fun i ↦ (hfac i).isKFactor_two, hdecomp.pairwise_disjoint, hdecomp.iSup_eq⟩
  have hdeg : G.degree v = r * 2 := by
    simpa using hkfac.degree_eq v
  have hncard : (G.neighborSet v).ncard = G.degree v := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hncard, hdeg]
  exact ⟨r, by ring⟩

end CycleFactorization

/-! ### 7. Two-Cycle-Length Factorizations -/

section TwoCycleFactorization

variable {V V' : Type*}

/-- A graph `G : SimpleGraph V` admits a **two-cycle-length factorization**
`HasTwoCycleFactorization G m r n s` (the undirected Hamilton--Waterloo signature $(m^r, n^s)$) if
`3 ≤ m`, `3 ≤ n`, and `G` decomposes into `r` spanning `m`-cycle factors and `s` spanning
`n`-cycle factors. -/
def HasTwoCycleFactorization (G : SimpleGraph V) (m r n s : ℕ) : Prop :=
  3 ≤ m ∧ 3 ≤ n ∧ ∃ (Fm : Fin r → SimpleGraph V) (Fn : Fin s → SimpleGraph V),
    G.IsEdgeDecomposition (Sum.elim Fm Fn) ∧
      (∀ i, G.IsCycleFactor m (Fm i)) ∧ (∀ j, G.IsCycleFactor n (Fn j))

/-- Definitional expansion of `SimpleGraph.HasTwoCycleFactorization`. -/
theorem hasTwoCycleFactorization_def (G : SimpleGraph V) (m r n s : ℕ) :
    G.HasTwoCycleFactorization m r n s =
      (3 ≤ m ∧ 3 ≤ n ∧ ∃ (Fm : Fin r → SimpleGraph V) (Fn : Fin s → SimpleGraph V),
        G.IsEdgeDecomposition (Sum.elim Fm Fn) ∧
          (∀ i, G.IsCycleFactor m (Fm i)) ∧ (∀ j, G.IsCycleFactor n (Fn j))) := by
  rfl

@[simp, grind =]
theorem hasTwoCycleFactorization_iff {G : SimpleGraph V} {m r n s : ℕ} :
    G.HasTwoCycleFactorization m r n s ↔
      3 ≤ m ∧ 3 ≤ n ∧ ∃ (Fm : Fin r → SimpleGraph V) (Fn : Fin s → SimpleGraph V),
        G.IsEdgeDecomposition (Sum.elim Fm Fn) ∧
          (∀ i, G.IsCycleFactor m (Fm i)) ∧ (∀ j, G.IsCycleFactor n (Fn j)) := by
  rfl

/-- Transporting a two-cycle-length factorization along a graph isomorphism `G ≃g G'`. -/
theorem HasTwoCycleFactorization.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {m r n s : ℕ}
    (h : G.HasTwoCycleFactorization m r n s) (e : G ≃g G') :
    G'.HasTwoCycleFactorization m r n s := by
  rcases h with ⟨hm, hn, Fm, Fn, hdecomp, hFm, hFn⟩
  refine ⟨hm, hn, fun i ↦ (Fm i).map e.toEquiv.toEmbedding,
    fun j ↦ (Fn j).map e.toEquiv.toEmbedding, ?_,
    fun i ↦ (hFm i).congr e, fun j ↦ (hFn j).congr e⟩
  have heq : (fun k : Fin r ⊕ Fin s ↦ (Sum.elim Fm Fn k).map e.toEquiv.toEmbedding) =
      Sum.elim (fun i ↦ (Fm i).map e.toEquiv.toEmbedding)
        (fun j ↦ (Fn j).map e.toEquiv.toEmbedding) := by
    ext k u v
    cases k <;> rfl
  exact heq ▸ hdecomp.congr e

/-- Invariance of `HasTwoCycleFactorization` under graph isomorphism. -/
theorem Iso.hasTwoCycleFactorization_iff {G : SimpleGraph V} {G' : SimpleGraph V'} {m r n s : ℕ}
    (e : G ≃g G') :
    G.HasTwoCycleFactorization m r n s ↔ G'.HasTwoCycleFactorization m r n s :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Swapping the two cycle types `(m, r)` and `(n, s)` in `HasTwoCycleFactorization`. -/
theorem HasTwoCycleFactorization.symm {G : SimpleGraph V} {m r n s : ℕ}
    (h : G.HasTwoCycleFactorization m r n s) :
    G.HasTwoCycleFactorization n s m r := by
  rcases h with ⟨hm, hn, Fm, Fn, hdecomp, hFm, hFn⟩
  refine ⟨hn, hm, Fn, Fm, ?_, hFn, hFm⟩
  have heq : Sum.elim Fm Fn ∘ Equiv.sumComm (Fin s) (Fin r) = Sum.elim Fn Fm := by
    ext k
    cases k <;> rfl
  exact heq ▸ hdecomp.comp_equiv (Equiv.sumComm (Fin s) (Fin r))

end TwoCycleFactorization

end SimpleGraph

end
