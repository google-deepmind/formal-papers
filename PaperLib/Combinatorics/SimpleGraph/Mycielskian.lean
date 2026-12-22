/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Mycielski.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring

/-!
# The Mycielski Construction on `V ⊕ V ⊕ Unit` (Compatibility Layer)

This module provides the sum-carrier realization `SimpleGraph.mycielskian` of the **Mycielski
construction** on `V ⊕ V ⊕ Unit` (`Sum.inl v` for original vertices, `Sum.inr (.inl v)` for shadow
vertices, and `Sum.inr (.inr ())` for the apex vertex) by pulling back the canonical Mycielskian
`PaperLib.SimpleGraph.mycielski` on `PaperLib.SimpleGraph.MycielskiVert V`
(`PaperLib.Combinatorics.SimpleGraph.Mycielski.Basic` and
`PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring`).

Every adjacency, embedding, degree, edge-count, connectivity, triangle-freeness, chromatic-number,
and Grötzsch-graph theorem is transported directly from the canonical construction via the graph
isomorphism `PaperLib.SimpleGraph.mycielskianIsoMycielski`.

## Main declarations

* `SimpleGraph.mycielskian`, `SimpleGraph.mycielskian_def`,
  `SimpleGraph.instDecidableRelMycielskianAdj`: the Mycielskian graph on `V ⊕ V ⊕ Unit` factored
  through `PaperLib.SimpleGraph.mycielski`, its definitional unfolding, and its decidable adjacency
  instance.
* `PaperLib.SimpleGraph.mycielskianIsoMycielski`: canonical graph isomorphism
  `G.mycielskian ≃g PaperLib.SimpleGraph.mycielski G` with `@[simp]` evaluation lemmas.
* `SimpleGraph.mycielskian_adj_inl_inl`, `SimpleGraph.mycielskian_adj_inl_inr_inl`,
  `SimpleGraph.mycielskian_adj_inl_inr_inr`, `SimpleGraph.mycielskian_adj_inr_inl_inl`,
  `SimpleGraph.mycielskian_adj_inr_inl_inr_inl`, `SimpleGraph.mycielskian_adj_inr_inl_inr_inr`,
  `SimpleGraph.mycielskian_adj_inr_inr_inl`, `SimpleGraph.mycielskian_adj_inr_inr_inr_inl`,
  `SimpleGraph.mycielskian_adj_inr_inr_inr_inr`: adjacency characterizations covering all nine
  `Sum` cases.
* `SimpleGraph.mycielskianInlEmbedding`, `SimpleGraph.mycielskianInlEmbedding_apply`: the
  canonical induced embedding `G ↪g G.mycielskian`.
* `SimpleGraph.degree_mycielskian_inl`, `SimpleGraph.degree_mycielskian_inr_inl`,
  `SimpleGraph.degree_mycielskian_inr_inr`, `SimpleGraph.card_edgeFinset_mycielskian`: vertex
  degrees and edge count `3 * |E| + |V|`.
* `SimpleGraph.mycielskian_connected_of_forall_exists_adj`, `SimpleGraph.Connected.mycielskian`:
  connectivity of the Mycielskian when no vertex is isolated (or when `G` is connected on a
  nontrivial vertex type).
* `SimpleGraph.CliqueFree.mycielskian`, `SimpleGraph.cliqueFree_three_mycielskian_iff`:
  preservation and reflection of triangle-freeness (`CliqueFree 3`).
* `SimpleGraph.Colorable.mycielskian_succ`, `SimpleGraph.Colorable.of_mycielskian_succ`,
  `SimpleGraph.not_colorable_mycielskian_zero`, `SimpleGraph.chromaticNumber_mycielskian`:
  colorability shifts and the exact chromatic number identity
  `G.mycielskian.chromaticNumber = G.chromaticNumber + 1`.
* `SimpleGraph.exists_finite_cliqueFree_three_chromaticNumber_eq`: for every `k : ℕ`, there exists
  a finite triangle-free graph on `Fin n` with chromatic number `k`.
* `SimpleGraph.card_edgeFinset_mycielskian_cycleGraph_five`,
  `SimpleGraph.connected_mycielskian_cycleGraph_five`,
  `SimpleGraph.cliqueFree_three_mycielskian_cycleGraph_five`,
  `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_five`,
  `SimpleGraph.not_cliqueFree_three_mycielskian_top_fin_three`: concrete Grötzsch graph witness
  `(cycleGraph 5).mycielskian` (order `11`, size `20`, connected, triangle-free, chromatic
  number `4`) and a triangle-containing negative witness.

## References

* J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. **3** (1955), no. 2, 161–162,
  `doi:10.4064/cm-3-2-161-162`.
* M. Larsen, J. Propp, and D. Ullman, *The fractional chromatic number of Mycielski's graphs*,
  J. Graph Theory **19** (1995), no. 3, 411–416, `doi:10.1002/jgt.3190190313`.
* G. J. Chang, L. Huang, and X. Zhu, *Circular chromatic numbers of Mycielski's graphs*, Discrete
  Math. **205** (1999), no. 1–3, 23–37, `doi:10.1016/s0012-365x(99)00033-3`.
* R. Balakrishnan and S. Francis Raj, *Connectivity of the Mycielskian of a graph*, Discrete Math.
  **308** (2007), no. 12, 2607–2610, `doi:10.1016/j.disc.2007.05.004`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
* Saieed Akbari, Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected
  Triangle-Free Graphs*, arXiv:2609.07014 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Adjacency API -/

section Defs

variable {V : Type*}

/-- The **Mycielskian** of a simple graph `G : SimpleGraph V`, realized on `V ⊕ V ⊕ Unit` by
pulling back the canonical Mycielskian `PaperLib.SimpleGraph.mycielski G` along the bijection
sending `Sum.inl v` to `.orig v`, `Sum.inr (.inl v)` to `.shadow v`, and `Sum.inr (.inr ())` to
`.apex`. -/
@[expose]
def mycielskian (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) :=
  (PaperLib.SimpleGraph.mycielski G).comap fun
    | .inl v => .orig v
    | .inr (.inl v) => .shadow v
    | .inr (.inr _) => .apex

/-- Definitional unfolding of `SimpleGraph.mycielskian` adjacency. -/
theorem mycielskian_def (G : SimpleGraph V) :
    G.mycielskian.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (.inl v) => G.Adj u v
      | .inl _, .inr (.inr _) => False
      | .inr (.inl u), .inl v => G.Adj u v
      | .inr (.inl _), .inr (.inl _) => False
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inl _ => False
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr _), .inr (.inr _) => False := by
  funext x y
  rcases x with u | u | a <;> rcases y with v | v | b <;> rfl

section AdjSimp

variable {G : SimpleGraph V} {u v : V} {a b : Unit}

/-- Adjacency in `G.mycielskian` between two original vertices `Sum.inl u` and `Sum.inl v`. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inl :
    G.mycielskian.Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Adjacency in `G.mycielskian` between an original vertex and a shadow vertex. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inr_inl :
    G.mycielskian.Adj (.inl u) (.inr (.inl v)) ↔ G.Adj u v :=
  Iff.rfl

/-- Original vertices are never adjacent to the apex vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inl_inr_inr :
    G.mycielskian.Adj (.inl u) (.inr (.inr a)) ↔ False :=
  Iff.rfl

/-- Adjacency in `G.mycielskian` between a shadow vertex and an original vertex. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inl :
    G.mycielskian.Adj (.inr (.inl u)) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Shadow vertices are never mutually adjacent in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inr_inl :
    G.mycielskian.Adj (.inr (.inl u)) (.inr (.inl v)) ↔ False :=
  Iff.rfl

/-- Every shadow vertex is adjacent to the apex vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inl_inr_inr :
    G.mycielskian.Adj (.inr (.inl u)) (.inr (.inr a)) ↔ True :=
  Iff.rfl

/-- The apex vertex is never adjacent to original vertices in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inr_inl :
    G.mycielskian.Adj (.inr (.inr a)) (.inl v) ↔ False :=
  Iff.rfl

/-- The apex vertex is adjacent to every shadow vertex in `G.mycielskian`. -/
@[simp, grind =]
theorem mycielskian_adj_inr_inr_inr_inl :
    G.mycielskian.Adj (.inr (.inr a)) (.inr (.inl v)) ↔ True :=
  Iff.rfl

/-- The apex vertex is non-adjacent to itself in `G.mycielskian`. -/
@[grind =]
theorem mycielskian_adj_inr_inr_inr_inr :
    G.mycielskian.Adj (.inr (.inr a)) (.inr (.inr b)) ↔ False :=
  Iff.rfl

end AdjSimp

/-- Decidable adjacency instance for `SimpleGraph.mycielskian`, inherited from
`PaperLib.SimpleGraph.instDecidableRelMycielskiAdj`. -/
instance instDecidableRelMycielskianAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.mycielskian.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((PaperLib.SimpleGraph.mycielski G).Adj _ _))

end Defs

end SimpleGraph

/-! ### 2. Canonical Isomorphism to `PaperLib.SimpleGraph.mycielski` -/

namespace PaperLib.SimpleGraph

/-- Canonical graph isomorphism `G.mycielskian ≃g PaperLib.SimpleGraph.mycielski G` identifying
the sum-carrier Mycielskian on `V ⊕ V ⊕ Unit` with the canonical Mycielskian on
`MycielskiVert V`. -/
@[expose]
def mycielskianIsoMycielski {V : Type*} (G : _root_.SimpleGraph V) :
    G.mycielskian ≃g mycielski G where
  toFun
    | .inl v => .orig v
    | .inr (.inl v) => .shadow v
    | .inr (.inr _) => .apex
  invFun
    | .orig v => .inl v
    | .shadow v => .inr (.inl v)
    | .apex => .inr (.inr ())
  left_inv x := by rcases x with v | v | ⟨⟩ <;> rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_apply_inl {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    mycielskianIsoMycielski G (.inl v) = .orig v :=
  rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_apply_inr_inl {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    mycielskianIsoMycielski G (.inr (.inl v)) = .shadow v :=
  rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_apply_inr_inr {V : Type*} (G : _root_.SimpleGraph V) (a : Unit) :
    mycielskianIsoMycielski G (.inr (.inr a)) = .apex :=
  rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_symm_apply_orig {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    (mycielskianIsoMycielski G).symm (.orig v) = .inl v :=
  rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_symm_apply_shadow {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    (mycielskianIsoMycielski G).symm (.shadow v) = .inr (.inl v) :=
  rfl

@[simp, grind =]
theorem mycielskianIsoMycielski_symm_apply_apex {V : Type*} (G : _root_.SimpleGraph V) :
    (mycielskianIsoMycielski G).symm .apex = .inr (.inr ()) :=
  rfl

end PaperLib.SimpleGraph

namespace SimpleGraph

/-! ### 3. Canonical Embedding -/

section Embedding

variable {V : Type*}

/-- Canonical induced graph embedding `G ↪g G.mycielskian` onto the original vertex copy
`Sum.inl`, transported from `PaperLib.SimpleGraph.mycielskiOrigEmbedding`. -/
@[expose]
def mycielskianInlEmbedding (G : SimpleGraph V) : G ↪g G.mycielskian :=
  (PaperLib.SimpleGraph.mycielskiOrigEmbedding G).trans
    (PaperLib.SimpleGraph.mycielskianIsoMycielski G).symm.toEmbedding

/-- Evaluation of `SimpleGraph.mycielskianInlEmbedding`. -/
@[simp]
theorem mycielskianInlEmbedding_apply (G : SimpleGraph V) (v : V) :
    G.mycielskianInlEmbedding v = Sum.inl v :=
  rfl

end Embedding

/-! ### 4. Degrees and Edge Count -/

section OrderAndSize

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In `G.mycielskian`, an original vertex `Sum.inl u` has degree `2 * G.degree u`. -/
theorem degree_mycielskian_inl (u : V) :
    G.mycielskian.degree (.inl u) = 2 * G.degree u := by
  rw [← (PaperLib.SimpleGraph.mycielskianIsoMycielski G).degree_eq (.inl u)]
  exact PaperLib.SimpleGraph.degree_mycielski_orig G u

/-- In `G.mycielskian`, a shadow vertex `Sum.inr (.inl u)` has degree `G.degree u + 1`. -/
theorem degree_mycielskian_inr_inl (u : V) :
    G.mycielskian.degree (.inr (.inl u)) = G.degree u + 1 := by
  rw [← (PaperLib.SimpleGraph.mycielskianIsoMycielski G).degree_eq (.inr (.inl u))]
  exact PaperLib.SimpleGraph.degree_mycielski_shadow G u

/-- In `G.mycielskian`, the apex vertex `Sum.inr (.inr a)` has degree `Fintype.card V`. -/
theorem degree_mycielskian_inr_inr (a : Unit) :
    G.mycielskian.degree (.inr (.inr a)) = Fintype.card V := by
  rw [← (PaperLib.SimpleGraph.mycielskianIsoMycielski G).degree_eq (.inr (.inr a))]
  exact PaperLib.SimpleGraph.degree_mycielski_apex G

/-- The Mycielskian of a finite graph with `|V|` vertices and `|E|` edges has `3 * |E| + |V|`
edges. -/
theorem card_edgeFinset_mycielskian :
    G.mycielskian.edgeFinset.card = 3 * G.edgeFinset.card + Fintype.card V := by
  rw [(PaperLib.SimpleGraph.mycielskianIsoMycielski G).card_edgeFinset_eq]
  exact PaperLib.SimpleGraph.card_edgeFinset_mycielski G

end OrderAndSize

/-! ### 5. Connectivity -/

section Connectivity

variable {V : Type*} {G : SimpleGraph V}

/-- If every vertex of `G` has at least one neighbor (in particular, vacuously if `V` is empty),
then `G.mycielskian` is connected. -/
theorem mycielskian_connected_of_forall_exists_adj
    (h : ∀ v : V, ∃ w : V, G.Adj v w) : G.mycielskian.Connected :=
  (PaperLib.SimpleGraph.mycielskianIsoMycielski G).connected_iff.mpr
    (PaperLib.SimpleGraph.mycielski_connected_of_forall_exists_adj h)

/-- If `G` is connected on a nontrivial vertex type `V`, then `G.mycielskian` is connected. -/
theorem Connected.mycielskian [Nontrivial V] (hG : G.Connected) : G.mycielskian.Connected :=
  (PaperLib.SimpleGraph.mycielskianIsoMycielski G).connected_iff.mpr
    (PaperLib.SimpleGraph.Connected.mycielski_of_nontrivial hG)

end Connectivity

/-! ### 6. Preservation and Reflection of Triangle-Freeness -/

section TriangleFree

variable {V : Type*} {G : SimpleGraph V}

/-- The Mycielskian construction preserves triangle-freeness (`CliqueFree 3`). -/
theorem CliqueFree.mycielskian (hG : G.CliqueFree 3) : G.mycielskian.CliqueFree 3 :=
  (PaperLib.SimpleGraph.CliqueFree.mycielski hG (by omega)).comap
    (PaperLib.SimpleGraph.mycielskianIsoMycielski G).toEmbedding.isContained

/-- `G.mycielskian` is triangle-free if and only if `G` is triangle-free. -/
theorem cliqueFree_three_mycielskian_iff : G.mycielskian.CliqueFree 3 ↔ G.CliqueFree 3 :=
  ⟨fun h ↦ h.comap G.mycielskianInlEmbedding.isContained, CliqueFree.mycielskian⟩

end TriangleFree

/-! ### 7. Coloring and Chromatic Number -/

section Coloring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Any `k`-coloring of `G` extends to a `(k + 1)`-coloring of `G.mycielskian`. -/
theorem Colorable.mycielskian_succ (hc : G.Colorable k) : G.mycielskian.Colorable (k + 1) :=
  (PaperLib.SimpleGraph.Colorable.mycielski hc).of_hom
    (PaperLib.SimpleGraph.mycielskianIsoMycielski G).toHom

/-- Any `(k + 1)`-coloring of `G.mycielskian` yields a `k`-coloring of `G` by recoloring
original vertices that share the apex color with their shadow vertices. -/
theorem Colorable.of_mycielskian_succ (hc : G.mycielskian.Colorable (k + 1)) :
    G.Colorable k :=
  PaperLib.SimpleGraph.Colorable.of_mycielski_succ
    (hc.of_hom (PaperLib.SimpleGraph.mycielskianIsoMycielski G).symm.toHom)

/-- `G.mycielskian` is never `0`-colorable, since its vertex type is always nonempty. -/
theorem not_colorable_mycielskian_zero (G : SimpleGraph V) : ¬ G.mycielskian.Colorable 0 :=
  fun h ↦ PaperLib.SimpleGraph.not_mycielski_colorable_zero
    (h.of_hom (PaperLib.SimpleGraph.mycielskianIsoMycielski G).symm.toHom)

/-- For any simple graph `G` (finite or infinite, possibly with infinite chromatic number), the
chromatic number of `G.mycielskian` equals `G.chromaticNumber + 1`. -/
theorem chromaticNumber_mycielskian (G : SimpleGraph V) :
    G.mycielskian.chromaticNumber = G.chromaticNumber + 1 := by
  rw [chromaticNumber_congr (PaperLib.SimpleGraph.mycielskianIsoMycielski G),
    PaperLib.SimpleGraph.chromaticNumber_mycielski]

end Coloring

/-! ### 8. Triangle-Free Graphs of Arbitrary Chromatic Number -/

section ArbitraryChromatic

/-- For every `k : ℕ`, there exists a finite triangle-free graph `G : SimpleGraph (Fin n)` with
chromatic number `k`. -/
theorem exists_finite_cliqueFree_three_chromaticNumber_eq :
    ∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ G.chromaticNumber = k :=
  PaperLib.SimpleGraph.exists_cliqueFree_three_chromaticNumber_eq

end ArbitraryChromatic

/-! ### 9. Concrete Grötzsch Graph Witness and Counterexample -/

section Grotzsch

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` has `20` edges. -/
theorem card_edgeFinset_mycielskian_cycleGraph_five :
    (cycleGraph 5).mycielskian.edgeFinset.card = 20 := by
  rw [(PaperLib.SimpleGraph.mycielskianIsoMycielski (cycleGraph 5)).card_edgeFinset_eq]
  exact PaperLib.SimpleGraph.card_edgeFinset_mycielski_cycleGraph_five

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` is connected. -/
theorem connected_mycielskian_cycleGraph_five : (cycleGraph 5).mycielskian.Connected :=
  (PaperLib.SimpleGraph.mycielskianIsoMycielski (cycleGraph 5)).connected_iff.mpr
    PaperLib.SimpleGraph.connected_mycielski_cycleGraph_five

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` is triangle-free. -/
theorem cliqueFree_three_mycielskian_cycleGraph_five : (cycleGraph 5).mycielskian.CliqueFree 3 :=
  PaperLib.SimpleGraph.cliqueFree_three_mycielski_cycleGraph_five.comap
    (PaperLib.SimpleGraph.mycielskianIsoMycielski (cycleGraph 5)).toEmbedding.isContained

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` has chromatic number `4`. -/
theorem chromaticNumber_mycielskian_cycleGraph_five :
    (cycleGraph 5).mycielskian.chromaticNumber = 4 := by
  rw [chromaticNumber_congr (PaperLib.SimpleGraph.mycielskianIsoMycielski (cycleGraph 5))]
  exact PaperLib.SimpleGraph.chromaticNumber_mycielski_cycleGraph_five

/-- Sharpness negative witness: the Mycielskian of `K₃` is not triangle-free. -/
theorem not_cliqueFree_three_mycielskian_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).mycielskian.CliqueFree 3 :=
  fun h ↦ PaperLib.SimpleGraph.not_cliqueFree_three_mycielski_top_fin_three
    (h.comap (PaperLib.SimpleGraph.mycielskianIsoMycielski _).symm.toEmbedding.isContained)

end Grotzsch

end SimpleGraph
