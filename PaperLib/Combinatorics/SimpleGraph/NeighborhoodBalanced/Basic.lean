/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.LexProductMetric

/-!
# Neighborhood Balanced Colorings and Two-Color Neighbor Balance

Reusable foundations for two-color neighbor counting, neighbor balance, vertex balance,
product/sum/join balance identities, and neighborhood balanced colorings
(`PaperLib.SimpleGraph.IsNBC`, `PaperLib.SimpleGraph.AdmitsNBC`) on canonical Mathlib
`SimpleGraph` carriers under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.colorNeighborCount`: number of neighbors of a vertex receiving a given
  `Bool` color under a two-coloring.
- `PaperLib.SimpleGraph.neighborBalance`: signed integer difference between `true`-colored and
  `false`-colored neighbor counts at a vertex.
- `PaperLib.SimpleGraph.colorVertexCount`: global number of vertices assigned a given `Bool` color.
- `PaperLib.SimpleGraph.vertexBalance`: global signed integer difference between `true`-colored and
  `false`-colored vertex counts.
- `PaperLib.SimpleGraph.layerFlip`: symmetric layer-flipped product two-coloring on `V × W`.
- `PaperLib.SimpleGraph.IsNBC`: predicate asserting that a two-coloring is neighborhood balanced.
- `PaperLib.SimpleGraph.AdmitsNBC`: predicate asserting that a finite simple graph admits a
  neighborhood balanced coloring.

## Main results

- **Neighbor and vertex counts and balances**: `PaperLib.SimpleGraph.colorNeighborCount_def`,
  `PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter`,
  `PaperLib.SimpleGraph.colorNeighborCount_not_comp`,
  `PaperLib.SimpleGraph.colorNeighborCount_true_add_false`,
  `PaperLib.SimpleGraph.Iso.colorNeighborCount_comp`,
  `PaperLib.SimpleGraph.neighborBalance_def`, `PaperLib.SimpleGraph.neighborBalance_not_comp`,
  `PaperLib.SimpleGraph.neighborBalance_bot`, `PaperLib.SimpleGraph.Iso.neighborBalance_comp`,
  `PaperLib.SimpleGraph.two_mul_colorNeighborCount_true_eq`,
  `PaperLib.SimpleGraph.two_mul_colorNeighborCount_false_eq`,
  `PaperLib.SimpleGraph.even_degree_iff_even_neighborBalance`,
  `PaperLib.SimpleGraph.odd_degree_iff_odd_neighborBalance`,
  `PaperLib.SimpleGraph.colorVertexCount_def`, `PaperLib.SimpleGraph.colorVertexCount_not_comp`,
  `PaperLib.SimpleGraph.colorVertexCount_true_add_false`,
  `PaperLib.SimpleGraph.vertexBalance_def`, `PaperLib.SimpleGraph.vertexBalance_not_comp`,
  `PaperLib.SimpleGraph.Equiv.vertexBalance_comp`,
  `PaperLib.SimpleGraph.even_card_of_vertexBalance_eq_zero`,
  `PaperLib.SimpleGraph.odd_card_of_vertexBalance_eq_one`.
- **Product, sum, and join balance and degree formulas**: `PaperLib.SimpleGraph.layerFlip_def`,
  `PaperLib.SimpleGraph.layerFlip_apply`, `PaperLib.SimpleGraph.layerFlip_eq_ite_fst`,
  `PaperLib.SimpleGraph.neighborBalance_sum_inl`, `PaperLib.SimpleGraph.neighborBalance_sum_inr`,
  `PaperLib.SimpleGraph.neighborBalance_lexProd_const`,
  `PaperLib.SimpleGraph.neighborBalance_lexProd_layerFlip`,
  `PaperLib.SimpleGraph.odd_degree_lexProd_iff_of_even_card`,
  `PaperLib.SimpleGraph.neighborBalance_tensorProd_layerFlip`,
  `PaperLib.SimpleGraph.odd_degree_tensorProd_iff`,
  `PaperLib.SimpleGraph.neighborBalance_boxProd_layerFlip`,
  `PaperLib.SimpleGraph.odd_degree_boxProd_iff_of_even_right`,
  `PaperLib.SimpleGraph.neighborBalance_strongProd`,
  `PaperLib.SimpleGraph.neighborBalance_strongProd_layerFlip`,
  `PaperLib.SimpleGraph.odd_degree_strongProd_iff_of_even_right`,
  `PaperLib.SimpleGraph.neighborBalance_join_inl`,
  `PaperLib.SimpleGraph.neighborBalance_join_inr`,
  `PaperLib.SimpleGraph.odd_degree_join_inl_iff_of_even_card`,
  `PaperLib.SimpleGraph.odd_degree_join_inr_iff_of_even_card`.
- **Neighborhood balanced colorings**: `PaperLib.SimpleGraph.isNBC_def`,
  `PaperLib.SimpleGraph.isNBC_iff`, `PaperLib.SimpleGraph.isNBC_iff_neighborBalance_eq_zero`,
  `PaperLib.SimpleGraph.admitsNBC_def`, `PaperLib.SimpleGraph.admitsNBC_iff`,
  `PaperLib.SimpleGraph.IsNBC.not_comp`, `PaperLib.SimpleGraph.IsNBC.even_degree`,
  `PaperLib.SimpleGraph.AdmitsNBC.forall_even_degree`, `PaperLib.SimpleGraph.Iso.isNBC_iff`,
  `PaperLib.SimpleGraph.Iso.admitsNBC_iff`, `PaperLib.SimpleGraph.isNBC_bot`,
  `PaperLib.SimpleGraph.admitsNBC_bot`, `PaperLib.SimpleGraph.admitsNBC_of_isEmpty`,
  `PaperLib.SimpleGraph.isNBC_sum_iff`, `PaperLib.SimpleGraph.admitsNBC_sum_iff`,
  `PaperLib.SimpleGraph.admitsNBC_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_admitsNBC_top_fin_three`,
  `PaperLib.SimpleGraph.exists_admitsNBC_and_not_admitsNBC`.

## References

- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer,
  Berlin, 2017. DOI: `10.1007/978-3-662-53622-3`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2011.
  DOI: `10.1007/978-1-4614-1939-6`.
- B. Bollobás and A. D. Scott, *Problems and results on judicious partitions*, Random Structures &
  Algorithms 21 (2002), no. 3–4, 414–430. DOI: `10.1002/rsa.10062`.
- B. Freyberg and A. Marr, *Neighborhood balanced coloring of graphs*, Graphs and Combinatorics
  40 (2024), article 41. DOI: `10.1007/s00373-024-02766-9`.
* Maurice Genevieva Almeida, *Quasi Neighborhood Balanced Coloring of Graphs*, arXiv:2512.24293
  (2025) (source licensed under CC BY 4.0).

## Tags

graph coloring, neighborhood balanced coloring, neighbor balance, graph products, simple graphs
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Two-Color Neighbor and Vertex Counts and Balances -/

section CountsAndBalances

variable {V W : Type*}

private lemma filter_eq_false_eq_not_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.filter (fun x ↦ f x = false) = s.filter (fun x ↦ ¬ f x = true) := by
  ext x
  simp only [Finset.mem_filter]
  cases f x <;> simp

/-- Number of neighbors of `v` in `G` receiving color `b` under a `Bool`-valued vertex coloring
`c`. Uses `Classical.propDecidable` on `G.Adj` so no `DecidableRel G.Adj` argument is required. -/
noncomputable def colorNeighborCount (G : SimpleGraph V) [Fintype V] (c : V → Bool) (b : Bool)
    (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  ((G.neighborFinset v).filter fun u ↦ c u = b).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.colorNeighborCount`. -/
lemma colorNeighborCount_def (G : SimpleGraph V) [Fintype V] (c : V → Bool) (b : Bool)
    (v : V) :
    colorNeighborCount G c b v =
      let _ := Classical.decRel G.Adj
      ((G.neighborFinset v).filter fun u ↦ c u = b).card := by rfl

private lemma colorNeighborCount_eq_ncard (G : SimpleGraph V) [Fintype V] (c : V → Bool) (b : Bool)
    (v : V) :
    colorNeighborCount G c b v = (G.neighborSet v ∩ {u | c u = b}).ncard := by
  classical
  rw [colorNeighborCount_def, Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext u; simp)

/-- When adjacency in `G` is decidable, `colorNeighborCount G c b v` equals the cardinality of
the filtered neighbor finset `(G.neighborFinset v).filter (fun u ↦ c u = b)`. -/
theorem colorNeighborCount_eq_card_filter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (b : Bool) (v : V) :
    colorNeighborCount G c b v = ((G.neighborFinset v).filter fun u ↦ c u = b).card := by
  rw [colorNeighborCount_eq_ncard, Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext u; simp)

private lemma colorNeighborCount_eq_card_filter_of_fintype (G : SimpleGraph V) [Fintype V]
    (c : V → Bool) (b : Bool) (v : V) [Fintype (G.neighborSet v)] :
    colorNeighborCount G c b v = ((G.neighborFinset v).filter fun u ↦ c u = b).card := by
  rw [colorNeighborCount_eq_ncard, Set.ncard_eq_toFinset_card']
  congr 1
  ext u
  simp

/-- Complementing the two-coloring swaps the `true` and `false` neighbor counts. -/
theorem colorNeighborCount_not_comp (G : SimpleGraph V) [Fintype V] (c : V → Bool) (b : Bool)
    (v : V) :
    colorNeighborCount G (fun u ↦ !c u) b v = colorNeighborCount G c (!b) v := by
  simp only [colorNeighborCount_eq_ncard]
  congr 2
  ext u
  cases c u <;> cases b <;> simp

private lemma colorNeighborCount_true_add_false_eq_ncard (G : SimpleGraph V) [Fintype V]
    (c : V → Bool) (v : V) :
    colorNeighborCount G c true v + colorNeighborCount G c false v =
      (G.neighborSet v).ncard := by
  classical
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
    filter_eq_false_eq_not_true, Finset.card_filter_add_card_filter_not,
    card_neighborFinset_eq_degree, ← ncard_neighborSet]

/-- The `true`- and `false`-colored neighbor counts of `v` sum to `G.degree v`. -/
theorem colorNeighborCount_true_add_false (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    colorNeighborCount G c true v + colorNeighborCount G c false v = G.degree v := by
  rw [colorNeighborCount_true_add_false_eq_ncard, ncard_neighborSet]

/-- Graph isomorphisms preserve two-color neighbor counts under pushforward of colorings. -/
theorem Iso.colorNeighborCount_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : V → Bool) (b : Bool) (v : V) :
    colorNeighborCount H (c ∘ e.symm) b (e v) = colorNeighborCount G c b v := by
  rw [colorNeighborCount_eq_ncard, colorNeighborCount_eq_ncard]
  have him : e '' (G.neighborSet v ∩ {u | c u = b}) =
      H.neighborSet (e v) ∩ {w | (c ∘ e.symm) w = b} := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Set.mem_ofPred_eq,
      Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hvu, hcu⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hvu, by simpa using hcu⟩
    · rintro ⟨hvw, hcw⟩
      refine ⟨e.symm w, ⟨e.map_adj_iff.mp ?_, hcw⟩, e.apply_symm_apply w⟩
      simpa using hvw
  rw [← him, Set.ncard_image_of_injective _ e.injective]

/-- The **neighbor balance** of a vertex `v` in `G` under `c : V → Bool`: the integer difference
between the numbers of `true`-colored and `false`-colored neighbors of `v`. -/
noncomputable def neighborBalance (G : SimpleGraph V) [Fintype V] (c : V → Bool) (v : V) : ℤ :=
  (colorNeighborCount G c true v : ℤ) - (colorNeighborCount G c false v : ℤ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.neighborBalance`. -/
lemma neighborBalance_def (G : SimpleGraph V) [Fintype V] (c : V → Bool) (v : V) :
    neighborBalance G c v =
      (colorNeighborCount G c true v : ℤ) - (colorNeighborCount G c false v : ℤ) := by rfl

/-- Complementing the vertex coloring negates the neighbor balance at every vertex. -/
@[simp]
theorem neighborBalance_not_comp (G : SimpleGraph V) [Fintype V] (c : V → Bool) (v : V) :
    neighborBalance G (fun u ↦ !c u) v = -neighborBalance G c v := by
  simp [neighborBalance_def, colorNeighborCount_not_comp, neg_sub]

/-- Every vertex of the edgeless graph `⊥` has neighbor balance `0`. -/
@[simp]
theorem neighborBalance_bot [Fintype V] (c : V → Bool) (v : V) :
    neighborBalance (⊥ : SimpleGraph V) c v = 0 := by
  simp [neighborBalance_def, colorNeighborCount_eq_ncard]

/-- Graph isomorphisms preserve neighbor balance under pushforward of colorings. -/
theorem Iso.neighborBalance_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : V → Bool) (v : V) :
    neighborBalance H (c ∘ e.symm) (e v) = neighborBalance G c v := by
  simp [neighborBalance_def, Iso.colorNeighborCount_comp e]

private lemma two_mul_colorNeighborCount_true_eq_ncard (G : SimpleGraph V) [Fintype V]
    (c : V → Bool) (v : V) :
    2 * (colorNeighborCount G c true v : ℤ) =
      ((G.neighborSet v).ncard : ℤ) + neighborBalance G c v := by
  have hsum := congrArg (Nat.cast (R := ℤ)) (colorNeighborCount_true_add_false_eq_ncard G c v)
  rw [Nat.cast_add] at hsum
  rw [neighborBalance_def, ← hsum]
  ring

private lemma two_mul_colorNeighborCount_false_eq_ncard (G : SimpleGraph V) [Fintype V]
    (c : V → Bool) (v : V) :
    2 * (colorNeighborCount G c false v : ℤ) =
      ((G.neighborSet v).ncard : ℤ) - neighborBalance G c v := by
  have hsum := congrArg (Nat.cast (R := ℤ)) (colorNeighborCount_true_add_false_eq_ncard G c v)
  rw [Nat.cast_add] at hsum
  rw [neighborBalance_def, ← hsum]
  ring

/-- Twice the number of `true`-colored neighbors of `v` equals
`G.degree v + neighborBalance G c v` in `ℤ`. -/
theorem two_mul_colorNeighborCount_true_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    2 * (colorNeighborCount G c true v : ℤ) = (G.degree v : ℤ) + neighborBalance G c v := by
  rw [two_mul_colorNeighborCount_true_eq_ncard, ncard_neighborSet]

/-- Twice the number of `false`-colored neighbors of `v` equals
`G.degree v - neighborBalance G c v` in `ℤ`. -/
theorem two_mul_colorNeighborCount_false_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    2 * (colorNeighborCount G c false v : ℤ) = (G.degree v : ℤ) - neighborBalance G c v := by
  rw [two_mul_colorNeighborCount_false_eq_ncard, ncard_neighborSet]

/-- The degree of a vertex `v` is even if and only if its neighbor balance is even. -/
theorem even_degree_iff_even_neighborBalance (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    Even (G.degree v) ↔ Even (neighborBalance G c v) := by
  have h2 : Even ((G.degree v : ℤ) + neighborBalance G c v) := by
    rw [← two_mul_colorNeighborCount_true_eq]
    exact even_two_mul _
  rw [Int.even_add] at h2
  simpa only [Int.even_natCast] using h2

/-- The degree of a vertex `v` is odd if and only if its neighbor balance is odd. -/
theorem odd_degree_iff_odd_neighborBalance (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    Odd (G.degree v) ↔ Odd (neighborBalance G c v) := by
  rw [← Nat.not_even_iff_odd, ← Int.not_even_iff_odd, even_degree_iff_even_neighborBalance]

/-- Total number of vertices of `V` assigned color `b` by `c : V → Bool`. -/
def colorVertexCount (V : Type*) [Fintype V] (c : V → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun v ↦ c v = b).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.colorVertexCount`. -/
lemma colorVertexCount_def (V : Type*) [Fintype V] (c : V → Bool) (b : Bool) :
    colorVertexCount V c b = (Finset.univ.filter fun v ↦ c v = b).card := by rfl

/-- Complementing a two-coloring swaps the global `true` and `false` vertex counts. -/
theorem colorVertexCount_not_comp (V : Type*) [Fintype V] (c : V → Bool) (b : Bool) :
    colorVertexCount V (fun v ↦ !c v) b = colorVertexCount V c (!b) := by
  simp only [colorVertexCount_def]
  congr 2
  ext v
  cases c v <;> cases b <;> simp

/-- The `true`- and `false`-colored vertex counts partition `Fintype.card V`. -/
theorem colorVertexCount_true_add_false (V : Type*) [Fintype V] (c : V → Bool) :
    colorVertexCount V c true + colorVertexCount V c false = Fintype.card V := by
  rw [colorVertexCount_def, colorVertexCount_def, filter_eq_false_eq_not_true,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- The global **vertex balance** of a coloring `c : V → Bool`: the integer difference between the
numbers of `true`-colored and `false`-colored vertices in `V`. -/
def vertexBalance (V : Type*) [Fintype V] (c : V → Bool) : ℤ :=
  (colorVertexCount V c true : ℤ) - (colorVertexCount V c false : ℤ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.vertexBalance`. -/
lemma vertexBalance_def (V : Type*) [Fintype V] (c : V → Bool) :
    vertexBalance V c =
      (colorVertexCount V c true : ℤ) - (colorVertexCount V c false : ℤ) := by rfl

/-- Complementing a two-coloring negates its global vertex balance. -/
@[simp]
theorem vertexBalance_not_comp (V : Type*) [Fintype V] (c : V → Bool) :
    vertexBalance V (fun v ↦ !c v) = -vertexBalance V c := by
  simp [vertexBalance_def, colorVertexCount_not_comp, neg_sub]

/-- Bijections preserve global vertex balance under pushforward of colorings. -/
theorem Equiv.vertexBalance_comp [Fintype V] [Fintype W] (e : V ≃ W) (c : V → Bool) :
    vertexBalance W (c ∘ e.symm) = vertexBalance V c := by
  have hcnt : ∀ b : Bool, colorVertexCount W (c ∘ e.symm) b = colorVertexCount V c b := by
    intro b
    rw [colorVertexCount_def, colorVertexCount_def]
    refine Finset.card_equiv e.symm ?_
    intro w
    simp
  simp [vertexBalance_def, hcnt]

/-- If a two-coloring on `V` has vertex balance `0`, then `Fintype.card V` is even. -/
theorem even_card_of_vertexBalance_eq_zero {V : Type*} [Fintype V] {c : V → Bool}
    (hc : vertexBalance V c = 0) : Even (Fintype.card V) := by
  rw [vertexBalance_def, sub_eq_zero, Nat.cast_inj] at hc
  rw [← colorVertexCount_true_add_false V c, hc, ← two_mul]
  exact even_two_mul _

/-- If a two-coloring on `V` has vertex balance `1`, then `Fintype.card V` is odd. -/
theorem odd_card_of_vertexBalance_eq_one {V : Type*} [Fintype V] {c : V → Bool}
    (hc : vertexBalance V c = 1) : Odd (Fintype.card V) := by
  have hbal : colorVertexCount V c true = colorVertexCount V c false + 1 := by
    rw [vertexBalance_def] at hc
    omega
  rw [← colorVertexCount_true_add_false V c, hbal]
  exact ⟨colorVertexCount V c false, by ring⟩

end CountsAndBalances

/-! ### 2. Product, Sum, and Join Balance and Degree Identities -/

section ProductFormulas

variable {V W : Type*}

private def colorSign (b : Bool) : ℤ := if b then 1 else -1

private lemma sum_colorSign_eq_sub {α : Type*} (s : Finset α) (f : α → Bool) :
    ∑ x ∈ s, colorSign (f x) =
      ((s.filter fun x ↦ f x = true).card : ℤ) - (s.filter fun x ↦ f x = false).card := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun x ↦ f x = true)
    (fun x ↦ colorSign (f x))).symm
  have h1 : ∑ x ∈ s.filter (fun x ↦ f x = true), colorSign (f x) =
      ((s.filter fun x ↦ f x = true).card : ℤ) := by
    calc ∑ x ∈ s.filter (fun x ↦ f x = true), colorSign (f x)
        = ∑ _x ∈ s.filter (fun x ↦ f x = true), (1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; rfl
      _ = _ := by simp
  have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ f x = true), colorSign (f x) =
      -((s.filter fun x ↦ f x = false).card : ℤ) := by
    rw [← filter_eq_false_eq_not_true]
    calc ∑ x ∈ s.filter (fun x ↦ f x = false), colorSign (f x)
        = ∑ _x ∈ s.filter (fun x ↦ f x = false), (-1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; rfl
      _ = _ := by simp
  rw [h1, h2] at hsplit
  rw [hsplit, sub_eq_add_neg]

private lemma neighborBalance_eq_sum [Fintype V] (G : SimpleGraph V) (c : V → Bool) (v : V)
    [Fintype (G.neighborSet v)] :
    neighborBalance G c v = ∑ u ∈ G.neighborFinset v, colorSign (c u) := by
  rw [neighborBalance_def, colorNeighborCount_eq_card_filter_of_fintype,
    colorNeighborCount_eq_card_filter_of_fintype, sum_colorSign_eq_sub]

private lemma vertexBalance_eq_sum [Fintype V] (c : V → Bool) :
    vertexBalance V c = ∑ v : V, colorSign (c v) := by
  rw [vertexBalance_def, colorVertexCount_def, colorVertexCount_def, sum_colorSign_eq_sub]

/-- Layer-flipped product coloring of `V × W` from factor colorings `g : V → Bool` and
`h : W → Bool`: `layerFlip g h (u, w)` equals `g u` when `h w = true` and `!g u` when
`h w = false`. -/
def layerFlip (g : V → Bool) (h : W → Bool) : V × W → Bool :=
  fun p ↦ if h p.2 then g p.1 else !g p.1

/-- Definitional unfolding of `PaperLib.SimpleGraph.layerFlip`. -/
lemma layerFlip_def (g : V → Bool) (h : W → Bool) :
    layerFlip g h = fun p ↦ if h p.2 then g p.1 else !g p.1 := by rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.layerFlip`. -/
@[simp]
lemma layerFlip_apply (g : V → Bool) (h : W → Bool) (p : V × W) :
    layerFlip g h p = if h p.2 then g p.1 else !g p.1 := by rfl

/-- Symmetry of `PaperLib.SimpleGraph.layerFlip` in the two coordinates: branching on `g p.1`
yields the exact same `Bool`-valued coloring. -/
lemma layerFlip_eq_ite_fst (g : V → Bool) (h : W → Bool) :
    layerFlip g h = fun p ↦ if g p.1 then h p.2 else !h p.2 := by
  ext p
  cases hg : g p.1 <;> cases hh : h p.2 <;> simp [layerFlip_apply, hg, hh]

private lemma colorSign_layerFlip (g : V → Bool) (h : W → Bool) (p : V × W) :
    colorSign (layerFlip g h p) = colorSign (g p.1) * colorSign (h p.2) := by
  cases hg : g p.1 <;> cases hh : h p.2 <;> simp [layerFlip_apply, colorSign, hg, hh]

/-- In a disjoint sum `G ⊕g H`, the neighbor balance of a left vertex `.inl u` under
`Sum.elim g h` equals `neighborBalance G g u`. -/
theorem neighborBalance_sum_inl [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V → Bool) (h : W → Bool) (u : V) :
    neighborBalance (G ⊕g H) (Sum.elim g h) (.inl u) = neighborBalance G g u := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum]
  have hnb : (G ⊕g H).neighborFinset (.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (v | w) <;> simp
  rw [hnb, Finset.sum_map]
  rfl

/-- In a disjoint sum `G ⊕g H`, the neighbor balance of a right vertex `.inr w` under
`Sum.elim g h` equals `neighborBalance H h w`. -/
theorem neighborBalance_sum_inr [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V → Bool) (h : W → Bool) (w : W) :
    neighborBalance (G ⊕g H) (Sum.elim g h) (.inr w) = neighborBalance H h w := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum]
  have hnb : (G ⊕g H).neighborFinset (.inr w) =
      (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (v | w') <;> simp
  rw [hnb, Finset.sum_map]
  rfl

private theorem degree_sum_inl {G : SimpleGraph V} {H : SimpleGraph W} (u : V)
    [Fintype ((G ⊕g H).neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    (G ⊕g H).degree (.inl u) = G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  symm
  refine Fintype.card_of_bijective
    (f := fun x ↦ ⟨.inl x.val, (sum_adj_inl (H := H)).mpr x.property⟩) ⟨?_, ?_⟩
  · rintro ⟨x₁, _⟩ ⟨x₂, _⟩ hx
    exact Subtype.ext (Sum.inl.inj (Subtype.mk.inj hx))
  · rintro ⟨v | _, hv⟩
    · exact ⟨⟨v, (sum_adj_inl (H := H)).mp hv⟩, rfl⟩
    · simp at hv

private theorem degree_sum_inr {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  symm
  refine Fintype.card_of_bijective
    (f := fun x ↦ ⟨.inr x.val, (sum_adj_inr (G := G)).mpr x.property⟩) ⟨?_, ?_⟩
  · rintro ⟨x₁, _⟩ ⟨x₂, _⟩ hx
    exact Subtype.ext (Sum.inr.inj (Subtype.mk.inj hx))
  · rintro ⟨_ | w', hw⟩
    · simp at hw
    · exact ⟨⟨w', (sum_adj_inr (G := G)).mp hw⟩, rfl⟩

private lemma neighborFinset_lexProd_eq [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) (w : W) :
    (G.lexProd H).neighborFinset (u, w) =
      (G.neighborFinset u ×ˢ Finset.univ).disjUnion ({u} ×ˢ H.neighborFinset w) (by
        refine Finset.disjoint_product.mpr (Or.inl ?_)
        rw [Finset.disjoint_singleton_right]
        exact G.notMem_neighborFinset_self u) := by
  ext ⟨u', w'⟩
  simp only [mem_neighborFinset, lexProd_adj, Finset.mem_disjUnion, Finset.mem_product,
    Finset.mem_univ, and_true, Finset.mem_singleton]
  tauto

/-- Neighbor balance in `G.lexProd H` for a layer-constant coloring `fun p ↦ h p.2` equals
`neighborBalance H h w + G.degree u * vertexBalance W h`. -/
theorem neighborBalance_lexProd_const [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (h : W → Bool) (u : V) (w : W) :
    neighborBalance (G.lexProd H) (fun p ↦ h p.2) (u, w) =
      neighborBalance H h w +
        (let _ := Classical.decRel G.Adj; (G.degree u : ℤ)) * vertexBalance W h := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, vertexBalance_eq_sum,
    neighborFinset_lexProd_eq, Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_singleton, nsmul_eq_mul, Nat.cast_one, one_mul,
    card_neighborFinset_eq_degree, add_comm]

/-- Neighbor balance in `G.lexProd H` under `layerFlip g h` (which equals
`fun p ↦ if g p.1 then h p.2 else !h p.2`). -/
theorem neighborBalance_lexProd_layerFlip [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (g : V → Bool) (h : W → Bool) (u : V) (w : W) :
    neighborBalance (G.lexProd H) (layerFlip g h) (u, w) =
      (if g u then 1 else -1) * neighborBalance H h w +
        neighborBalance G g u * vertexBalance W h := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, neighborBalance_eq_sum, vertexBalance_eq_sum,
    neighborFinset_lexProd_eq, Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product]
  simp_rw [colorSign_layerFlip]
  simp only [Finset.sum_singleton, ← Finset.mul_sum, ← Finset.sum_mul, colorSign]
  rw [add_comm]

/-- When `Fintype.card W` or `G.degree u` is even, `(G.lexProd H).degree (u, w)` is odd iff
`H.degree w` is odd. -/
theorem odd_degree_lexProd_iff_of_even_card [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) [Fintype ((G.lexProd H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)]
    (h : Even (Fintype.card W) ∨ Even (G.degree u)) :
    Odd ((G.lexProd H).degree (u, w)) ↔ Odd (H.degree w) := by
  rw [degree_lexProd, Nat.odd_add']
  simp [h.elim (fun hW ↦ hW.mul_right _) (fun hG ↦ hG.mul_left _)]

private lemma neighborFinset_tensorProd_eq [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) (w : W) :
    (G.tensorProd H).neighborFinset (u, w) = G.neighborFinset u ×ˢ H.neighborFinset w := by
  ext ⟨u', w'⟩; simp

/-- Neighbor balance in `G.tensorProd H` under `layerFlip g h` factors multiplicatively as
`neighborBalance G g u * neighborBalance H h w`. -/
theorem neighborBalance_tensorProd_layerFlip [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (g : V → Bool) (h : W → Bool) (u : V) (w : W) :
    neighborBalance (G.tensorProd H) (layerFlip g h) (u, w) =
      neighborBalance G g u * neighborBalance H h w := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, neighborBalance_eq_sum,
    neighborFinset_tensorProd_eq, Finset.sum_product]
  simp_rw [colorSign_layerFlip]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem degree_tensorProd (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W)
    [Fintype ((G.tensorProd H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)] :
    (G.tensorProd H).degree (u, w) = G.degree u * H.degree w := by
  rw [← ncard_neighborSet, neighborSet_tensorProd, Set.ncard_prod, ncard_neighborSet,
    ncard_neighborSet]

/-- The degree of `(u, w)` in `G.tensorProd H` is odd iff both `G.degree u` and `H.degree w` are
odd. -/
theorem odd_degree_tensorProd_iff (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W)
    [Fintype ((G.tensorProd H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)] :
    Odd ((G.tensorProd H).degree (u, w)) ↔ Odd (G.degree u) ∧ Odd (H.degree w) := by
  rw [degree_tensorProd, Nat.odd_mul]

/-- Neighbor balance in the Cartesian (box) product `G □ H` under `layerFlip g h`. -/
theorem neighborBalance_boxProd_layerFlip [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (g : V → Bool) (h : W → Bool) (u : V) (w : W) :
    neighborBalance (G □ H) (layerFlip g h) (u, w) =
      (if h w then 1 else -1) * neighborBalance G g u +
        (if g u then 1 else -1) * neighborBalance H h w := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, neighborBalance_eq_sum,
    neighborFinset_boxProd (u, w), Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product]
  simp_rw [colorSign_layerFlip]
  simp only [Finset.sum_singleton, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_comm _ (colorSign (h w))]
  simp only [colorSign]

/-- When `H.degree w` is even, `(G □ H).degree (u, w)` is odd iff `G.degree u` is odd. -/
theorem odd_degree_boxProd_iff_of_even_right (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    (w : W) [Fintype ((G □ H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)] (hw : Even (H.degree w)) :
    Odd ((G □ H).degree (u, w)) ↔ Odd (G.degree u) := by
  rw [degree_boxProd, Nat.odd_add]
  simp [hw]

private lemma neighborSet_strongProd_eq_union (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) :
    (G ⊠ H).neighborSet p = (G □ H).neighborSet p ∪ (G.tensorProd H).neighborSet p := by
  ext q
  simp only [mem_neighborSet, Set.mem_union, strongProd_adj_iff_three_cases, boxProd_adj,
    tensorProd_adj]
  tauto

private lemma disjoint_neighborSet_boxProd_tensorProd (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) :
    Disjoint ((G □ H).neighborSet p) ((G.tensorProd H).neighborSet p) := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  simp only [mem_neighborSet, boxProd_adj, tensorProd_adj] at hq1 hq2
  rcases hq1 with ⟨_, h2⟩ | ⟨_, h1⟩
  · exact H.loopless.irrefl _ (h2 ▸ hq2.2)
  · exact G.loopless.irrefl _ (h1 ▸ hq2.1)

/-- In the strong product `G ⊠ H`, the neighbor balance of every vertex under any two-coloring `c`
is the sum of its neighbor balances in `G □ H` and `G.tensorProd H`. -/
theorem neighborBalance_strongProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V × W → Bool) (p : V × W) :
    neighborBalance (G ⊠ H) c p =
      neighborBalance (G □ H) c p + neighborBalance (G.tensorProd H) c p := by
  classical
  let instBox : Fintype ((G □ H).neighborSet p) := Fintype.ofFinite _
  rw [neighborBalance_eq_sum (G ⊠ H), neighborBalance_eq_sum (G □ H),
    neighborBalance_eq_sum (G.tensorProd H)]
  have hnb : (G ⊠ H).neighborFinset p =
      ((G □ H).neighborFinset p).disjUnion ((G.tensorProd H).neighborFinset p) (by
        rw [← Finset.disjoint_coe, coe_neighborFinset, coe_neighborFinset]
        exact disjoint_neighborSet_boxProd_tensorProd G H p) := by
    rw [← Finset.coe_inj, Finset.coe_disjUnion, coe_neighborFinset, coe_neighborFinset,
      coe_neighborFinset]
    exact neighborSet_strongProd_eq_union G H p
  rw [hnb, Finset.sum_disjUnion]

/-- Neighbor balance in the strong product `G ⊠ H` under `layerFlip g h`. -/
theorem neighborBalance_strongProd_layerFlip [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (g : V → Bool) (h : W → Bool) (u : V) (w : W) :
    neighborBalance (G ⊠ H) (layerFlip g h) (u, w) =
      (if h w then 1 else -1) * neighborBalance G g u +
        (if g u then 1 else -1) * neighborBalance H h w +
        neighborBalance G g u * neighborBalance H h w := by
  rw [neighborBalance_strongProd, neighborBalance_boxProd_layerFlip,
    neighborBalance_tensorProd_layerFlip]

private theorem degree_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W)
    [Fintype ((G ⊠ H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)] :
    (G ⊠ H).degree (u, w) = G.degree u + H.degree w + G.degree u * H.degree w := by
  have hfin1 : ((G □ H).neighborSet (u, w)).Finite := by
    rw [neighborSet_boxProd]
    exact ((Set.toFinite (G.neighborSet u)).prod (Set.finite_singleton w)).union
      ((Set.finite_singleton u).prod (Set.toFinite (H.neighborSet w)))
  have hfin2 : ((G.tensorProd H).neighborSet (u, w)).Finite := by
    rw [neighborSet_tensorProd]
    exact (Set.toFinite (G.neighborSet u)).prod (Set.toFinite (H.neighborSet w))
  let _ := hfin1.fintype
  let _ := hfin2.fintype
  rw [← ncard_neighborSet, neighborSet_strongProd_eq_union,
    Set.ncard_union_eq (disjoint_neighborSet_boxProd_tensorProd G H (u, w)) hfin1 hfin2,
    ncard_neighborSet, ncard_neighborSet, degree_boxProd, degree_tensorProd]

/-- When `H.degree w` is even, `(G ⊠ H).degree (u, w)` is odd iff `G.degree u` is odd. -/
theorem odd_degree_strongProd_iff_of_even_right (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    (w : W) [Fintype ((G ⊠ H).neighborSet (u, w))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet w)] (hw : Even (H.degree w)) :
    Odd ((G ⊠ H).degree (u, w)) ↔ Odd (G.degree u) := by
  rw [degree_strongProd, add_assoc, Nat.odd_add]
  simp [hw.add (hw.mul_left _)]

/-- Neighbor balance of a left vertex `.inl u` in the complete join `G.join H` under
`Sum.elim g h` equals `neighborBalance G g u + vertexBalance W h`. -/
theorem neighborBalance_join_inl [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V → Bool) (h : W → Bool) (u : V) :
    neighborBalance (G.join H) (Sum.elim g h) (.inl u) =
      neighborBalance G g u + vertexBalance W h := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, vertexBalance_eq_sum]
  have hnb : (G.join H).neighborFinset (.inl u) =
      ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset W).map ⟨Sum.inr, Sum.inr_injective⟩) (by
          rw [Finset.disjoint_left]
          rintro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h2⟩
          cases h2) := by
    ext (v | w) <;> simp
  rw [hnb, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

/-- Neighbor balance of a right vertex `.inr w` in the complete join `G.join H` under
`Sum.elim g h` equals `neighborBalance H h w + vertexBalance V g`. -/
theorem neighborBalance_join_inr [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (g : V → Bool) (h : W → Bool) (w : W) :
    neighborBalance (G.join H) (Sum.elim g h) (.inr w) =
      neighborBalance H h w + vertexBalance V g := by
  classical
  rw [neighborBalance_eq_sum, neighborBalance_eq_sum, vertexBalance_eq_sum]
  have hnb : (G.join H).neighborFinset (.inr w) =
      ((H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩).disjUnion
        ((Finset.univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩) (by
          rw [Finset.disjoint_left]
          rintro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h2⟩
          cases h2) := by
    ext (v | w') <;> simp
  rw [hnb, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

private theorem degree_join_inl [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    [Fintype ((G.join H).neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    (G.join H).degree (.inl u) = G.degree u + Fintype.card W := by
  classical
  have hnb : (G.join H).neighborFinset (.inl u) = (G.neighborFinset u).disjSum Finset.univ := by
    ext (v | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    Finset.card_univ]

private theorem degree_join_inr [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    [Fintype ((G.join H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G.join H).degree (.inr w) = H.degree w + Fintype.card V := by
  classical
  have hnb : (G.join H).neighborFinset (.inr w) = Finset.univ.disjSum (H.neighborFinset w) := by
    ext (v | w') <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    Finset.card_univ, add_comm]

/-- When `Fintype.card W` is even, `(G.join H).degree (.inl u)` is odd iff `G.degree u` is odd. -/
theorem odd_degree_join_inl_iff_of_even_card [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) [Fintype ((G.join H).neighborSet (.inl u))] [Fintype (G.neighborSet u)]
    (hW : Even (Fintype.card W)) :
    Odd ((G.join H).degree (.inl u)) ↔ Odd (G.degree u) := by
  rw [degree_join_inl, Nat.odd_add]
  simp [hW]

/-- When `Fintype.card V` is even, `(G.join H).degree (.inr w)` is odd iff `H.degree w` is odd. -/
theorem odd_degree_join_inr_iff_of_even_card [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) [Fintype ((G.join H).neighborSet (.inr w))] [Fintype (H.neighborSet w)]
    (hV : Even (Fintype.card V)) :
    Odd ((G.join H).degree (.inr w)) ↔ Odd (H.degree w) := by
  rw [degree_join_inr, Nat.odd_add]
  simp [hV]

end ProductFormulas

/-! ### 3. Neighborhood Balanced Colorings (`IsNBC` and `AdmitsNBC`) -/

section NeighborhoodBalancedColoring

variable {V W : Type*}

/-- A two-coloring `c : V → Bool` of a finite simple graph `G` is a **neighborhood balanced
coloring** (`IsNBC`) if every vertex has equally many `true`-colored and `false`-colored
neighbors. -/
def IsNBC (G : SimpleGraph V) [Fintype V] (c : V → Bool) : Prop :=
  ∀ v, colorNeighborCount G c true v = colorNeighborCount G c false v

/-- A finite simple graph `G` admits a neighborhood balanced coloring (`AdmitsNBC`) if there
exists `c : V → Bool` satisfying `IsNBC G c`. -/
def AdmitsNBC (G : SimpleGraph V) [Fintype V] : Prop :=
  ∃ c, IsNBC G c

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsNBC`. -/
lemma isNBC_def (G : SimpleGraph V) [Fintype V] (c : V → Bool) :
    IsNBC G c = (∀ v, colorNeighborCount G c true v = colorNeighborCount G c false v) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsNBC`. -/
@[grind =]
theorem isNBC_iff {G : SimpleGraph V} [Fintype V] {c : V → Bool} :
    IsNBC G c ↔ ∀ v, colorNeighborCount G c true v = colorNeighborCount G c false v :=
  Iff.rfl

/-- A two-coloring `c` is neighborhood balanced if and only if every vertex has neighbor balance
`0`. -/
theorem isNBC_iff_neighborBalance_eq_zero {G : SimpleGraph V} [Fintype V] {c : V → Bool} :
    IsNBC G c ↔ ∀ v, neighborBalance G c v = 0 := by
  simp only [isNBC_iff, neighborBalance_def, sub_eq_zero, Nat.cast_inj]

/-- Definitional unfolding of `PaperLib.SimpleGraph.AdmitsNBC`. -/
lemma admitsNBC_def (G : SimpleGraph V) [Fintype V] :
    AdmitsNBC G = ∃ c, IsNBC G c := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.AdmitsNBC`. -/
@[grind =]
theorem admitsNBC_iff {G : SimpleGraph V} [Fintype V] :
    AdmitsNBC G ↔ ∃ c, IsNBC G c :=
  Iff.rfl

/-- Complementing a neighborhood balanced coloring yields another neighborhood balanced coloring. -/
theorem IsNBC.not_comp {G : SimpleGraph V} [Fintype V] {c : V → Bool} (hc : IsNBC G c) :
    IsNBC G (fun v ↦ !c v) := by
  rw [isNBC_iff_neighborBalance_eq_zero] at hc ⊢
  intro v
  simp [hc v]

/-- Under a neighborhood balanced coloring, every vertex of `G` has even degree. -/
theorem IsNBC.even_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {c : V → Bool}
    (hc : IsNBC G c) (v : V) : Even (G.degree v) := by
  rw [even_degree_iff_even_neighborBalance G c v, isNBC_iff_neighborBalance_eq_zero.mp hc v]
  exact Even.zero

/-- Every vertex of a graph admitting a neighborhood balanced coloring has even degree. -/
theorem AdmitsNBC.forall_even_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : AdmitsNBC G) : ∀ v, Even (G.degree v) := by
  obtain ⟨c, hc⟩ := hG
  exact hc.even_degree

/-- Graph isomorphisms preserve and reflect neighborhood balanced colorings under pushforward. -/
theorem Iso.isNBC_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) (c : V → Bool) :
    IsNBC H (c ∘ e.symm) ↔ IsNBC G c := by
  simp only [isNBC_iff_neighborBalance_eq_zero]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · simpa [Iso.neighborBalance_comp e] using h (e v)
  · have hw := h (e.symm w)
    rw [← Iso.neighborBalance_comp e] at hw
    simpa using hw

/-- Graph isomorphisms preserve and reflect admissibility of a neighborhood balanced coloring. -/
theorem Iso.admitsNBC_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) :
    AdmitsNBC G ↔ AdmitsNBC H := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (Iso.isNBC_iff e c).mpr hc⟩, fun ⟨d, hd⟩ ↦ ⟨d ∘ e, ?_⟩⟩
  have hcomp : ((d ∘ e) ∘ e.symm) = d := by
    ext w
    simp
  exact (Iso.isNBC_iff e (d ∘ e)).mp (by rwa [hcomp])

/-- Every two-coloring of the edgeless graph `⊥` is neighborhood balanced. -/
theorem isNBC_bot [Fintype V] (c : V → Bool) : IsNBC (⊥ : SimpleGraph V) c := by
  rw [isNBC_iff_neighborBalance_eq_zero]
  intro v
  exact neighborBalance_bot c v

/-- Every finite edgeless graph `⊥` admits a neighborhood balanced coloring. -/
theorem admitsNBC_bot [Fintype V] : AdmitsNBC (⊥ : SimpleGraph V) :=
  ⟨fun _ ↦ true, isNBC_bot _⟩

/-- Every graph on an empty vertex type vacuously admits a neighborhood balanced coloring. -/
theorem admitsNBC_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) : AdmitsNBC G :=
  ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun v ↦ IsEmpty.elim ‹IsEmpty V› v⟩

/-- A two-coloring `c : V ⊕ W → Bool` is neighborhood balanced on `G ⊕g H` iff its left and right
restrictions are neighborhood balanced on `G` and `H`. -/
theorem isNBC_sum_iff [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V ⊕ W → Bool) :
    IsNBC (G ⊕g H) c ↔ IsNBC G (c ∘ Sum.inl) ∧ IsNBC H (c ∘ Sum.inr) := by
  have hsum : Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) = c := by
    ext (u | w) <;> rfl
  simp only [isNBC_iff_neighborBalance_eq_zero]
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, ?_⟩
  · have hu := h (.inl u)
    rw [← hsum, neighborBalance_sum_inl] at hu
    exact hu
  · have hw := h (.inr w)
    rw [← hsum, neighborBalance_sum_inr] at hw
    exact hw
  · rintro ⟨hG, hH⟩ (u | w)
    · rw [← hsum, neighborBalance_sum_inl]
      exact hG u
    · rw [← hsum, neighborBalance_sum_inr]
      exact hH w

/-- A disjoint sum `G ⊕g H` admits a neighborhood balanced coloring iff both `G` and `H` do. -/
theorem admitsNBC_sum_iff [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    AdmitsNBC (G ⊕g H) ↔ AdmitsNBC G ∧ AdmitsNBC H := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ ↦ ⟨Sum.elim g h, ?_⟩⟩
  · obtain ⟨hl, hr⟩ := (isNBC_sum_iff G H c).mp hc
    exact ⟨⟨c ∘ Sum.inl, hl⟩, ⟨c ∘ Sum.inr, hr⟩⟩
  · exact (isNBC_sum_iff G H (Sum.elim g h)).mpr ⟨hg, hh⟩

/-- The `4`-cycle `cycleGraph 4` admits a neighborhood balanced coloring, obtained by coloring
vertices `0, 1` with `true` and vertices `2, 3` with `false`. -/
theorem admitsNBC_cycleGraph_four : AdmitsNBC (cycleGraph 4) := by
  refine ⟨fun i ↦ decide (i.val < 2), ?_⟩
  rw [isNBC_iff]
  intro v
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
    cycleGraph_neighborFinset]
  fin_cases v <;> decide

/-- The triangle `⊤ : SimpleGraph (Fin 3)` does not admit a neighborhood balanced coloring, even
though every vertex has even degree `2`. -/
theorem not_admitsNBC_top_fin_three : ¬ AdmitsNBC (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨c, hc⟩
  rw [isNBC_iff] at hc
  simp only [colorNeighborCount_eq_card_filter, neighborFinset_top] at hc
  have hn0 : ({(0 : Fin 3)}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
  have hn1 : ({(1 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
  have hn2 : ({(2 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  rw [hn0, Finset.card_filter, Finset.card_filter,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc0
  rw [hn1, Finset.card_filter, Finset.card_filter,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc1
  rw [hn2, Finset.card_filter, Finset.card_filter,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc2
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all

/-- Positive and negative non-vacuity witnesses for `PaperLib.SimpleGraph.AdmitsNBC` on nontrivial
finite graphs: `cycleGraph 4` admits a neighborhood balanced coloring while
`⊤ : SimpleGraph (Fin 3)` does not. -/
theorem exists_admitsNBC_and_not_admitsNBC :
    (∃ G : SimpleGraph (Fin 4), AdmitsNBC G) ∧
      ∃ H : SimpleGraph (Fin 3), ¬ AdmitsNBC H :=
  ⟨⟨cycleGraph 4, admitsNBC_cycleGraph_four⟩, ⟨⊤, not_admitsNBC_top_fin_three⟩⟩

end NeighborhoodBalancedColoring

end PaperLib.SimpleGraph
