/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.AchromaticNumber

import PaperLib.Combinatorics.SimpleGraph.AchromaticInterpolation

/-!
# Complete Proper Edge Colorings and the Achromatic Index

This module develops complete proper edge colorings and the *achromatic index* $\psi'(G)$ for
simple graphs (`SimpleGraph V`) unconditionally under standard Lean axioms, built on
`SimpleGraph.IsProperEdgeColoring` (`PaperLib.Combinatorics.EdgeColoring.Vizing`) and
`SimpleGraph.achromaticNumber` (`PaperLib.Combinatorics.SimpleGraph.AchromaticNumber`).

## Main definitions

- `SimpleGraph.IsCompleteEdgeColoring`: predicate that a proper edge coloring is surjective and
  every pair of distinct colors occurs on two incident edges of `G`.
- `SimpleGraph.IsCompletelyEdgeColorable`: existence of a complete proper `n`-edge-coloring.
- `SimpleGraph.achromaticIndex`: the achromatic index `G.lineGraph.achromaticNumber : ℕ∞`.
- `SimpleGraph.pathGraphFiveCompleteEdgeColoring`: explicit complete `3`-edge-coloring witness
  on `pathGraph 5`.

## Main results

- `SimpleGraph.isCompleteEdgeColoring_iff_isComplete_equivLineGraphColoring`,
  `SimpleGraph.Coloring.isComplete_lineGraph_iff`,
  `SimpleGraph.isCompletelyEdgeColorable_iff_lineGraph`, `SimpleGraph.achromaticIndex_eq_lineGraph`:
  line-graph equivalences reducing complete proper edge colorings to complete vertex colorings of
  `G.lineGraph`.
- `SimpleGraph.chromaticNumber_lineGraph_le_achromaticIndex`,
  `SimpleGraph.maxDegree_le_achromaticIndex`, `SimpleGraph.achromaticIndex_le_card_edgeSet`,
  `SimpleGraph.achromaticIndex_le_choose_two`, `SimpleGraph.achromaticIndex_eq_zero_iff`,
  `SimpleGraph.achromaticIndex_eq_one_iff`, `SimpleGraph.achromaticIndex_eq_of_iso`: basic bounds,
  low-value characterizations, and isomorphism invariance.
- `SimpleGraph.IsCompletelyEdgeColorable.exists_of_isProperEdgeColoring`,
  `SimpleGraph.isCompletelyEdgeColorable_iff_chromaticNumber_le_and_le_achromaticIndex`:
  edge-coloring interpolation theorem via `G.lineGraph`.
- `SimpleGraph.natCard_lineGraph_neighborSet_eq`,
  `SimpleGraph.natCard_lineGraph_edgeSet_eq_sum_degree_choose_two`,
  `SimpleGraph.achromaticIndex_choose_two_le_sum_degree_choose_two`,
  `SimpleGraph.achromaticIndex_choose_two_le_maxDegree_sub_one_mul_edges`,
  `SimpleGraph.IsCompleteEdgeColoring.card_sub_one_le_two_mul_maxDegree_sub_one_mul_colorClass`,
  `SimpleGraph.achromaticIndex_starGraph`: line-graph degree-pair and color-class bounds and exact
  evaluation on star graphs.
- `SimpleGraph.achromaticIndex_pathGraph_five`, `SimpleGraph.achromaticIndex_top_fin_four`:
  strict separations `χ'(P_5) = 2 < 3 = ψ'(P_5)` and `ψ'(K_4) = 3 < 6 = |E(K_4)|`.

## References

- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  doi:10.1201/9780429438868.
- F. Harary and S. T. Hedetniemi, *The achromatic number of a graph*, J. Combin. Theory 8 (1970),
  no. 2, 154–161, doi:10.1016/s0021-9800(70)80072-2.
- P. Hell and D. J. Miller, *Graph with given achromatic number*, Discrete Math. 16 (1976), no. 3,
  195–207, doi:10.1016/0012-365x(76)90099-6.
* Gabriela Araujo-Pardo, Cristina Dalfó, Mónica Reyes, *On the achromatic index of Johnson
  graphs $J(n,2)$*, arXiv:2608.05056 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

universe u

/-! ### 1. Complete Proper Edge Colorings and the Achromatic Index -/

section AchromaticIndex

variable {V V' α : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A proper edge coloring `c : G.EdgeLabeling α` is **complete** if `c` is surjective and every
pair of distinct colors appears on two distinct incident edges of `G`. -/
@[expose] def IsCompleteEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  G.IsProperEdgeColoring c ∧ Function.Surjective c ∧
    ∀ ⦃a b : α⦄, a ≠ b → ∃ e₁ e₂ : G.edgeSet, G.lineGraph.Adj e₁ e₂ ∧ c e₁ = a ∧ c e₂ = b

/-- Definitional expansion of `SimpleGraph.IsCompleteEdgeColoring`. -/
theorem isCompleteEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsCompleteEdgeColoring c =
      (G.IsProperEdgeColoring c ∧ Function.Surjective c ∧
        ∀ ⦃a b : α⦄, a ≠ b → ∃ e₁ e₂ : G.edgeSet, G.lineGraph.Adj e₁ e₂ ∧ c e₁ = a ∧ c e₂ = b) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsCompleteEdgeColoring`. -/
@[simp, grind =]
theorem isCompleteEdgeColoring_iff (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsCompleteEdgeColoring c ↔
      G.IsProperEdgeColoring c ∧ Function.Surjective c ∧
        ∀ ⦃a b : α⦄, a ≠ b → ∃ e₁ e₂ : G.edgeSet, G.lineGraph.Adj e₁ e₂ ∧ c e₁ = a ∧ c e₂ = b :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsCompleteEdgeColoring` in terms of incident edge pairs at
a common vertex. -/
theorem isCompleteEdgeColoring_iff_forall_adj (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsCompleteEdgeColoring c ↔
      G.IsProperEdgeColoring c ∧ Function.Surjective c ∧
        ∀ ⦃a b : α⦄, a ≠ b →
          ∃ (v w₁ w₂ : V) (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂),
            c.get v w₁ h₁ = a ∧ c.get v w₂ h₂ = b := by
  refine ⟨fun ⟨hp, hsurj, hadj⟩ ↦ ⟨hp, hsurj, fun a b hab ↦ ?_⟩,
    fun ⟨hp, hsurj, hadj⟩ ↦ ⟨hp, hsurj, fun a b hab ↦ ?_⟩⟩
  · obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hline, h₁, h₂⟩ := hadj hab
    obtain ⟨_, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 hline
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.1 hv₂
    exact ⟨v, w₁, w₂, he₁, he₂, h₁, h₂⟩
  · obtain ⟨v, w₁, w₂, h₁, h₂, hc₁, hc₂⟩ := hadj hab
    refine ⟨⟨s(v, w₁), h₁⟩, ⟨s(v, w₂), h₂⟩, lineGraph_adj_iff_exists.2
      ⟨fun hEq ↦ hab (hc₁ ▸ hc₂ ▸ congrArg c hEq), v, Sym2.mem_mk_left _ _,
        Sym2.mem_mk_left _ _⟩, hc₁, hc₂⟩

/-- Equivalence between complete proper edge colorings of `G` and complete proper vertex
colorings of `G.lineGraph`. -/
theorem isCompleteEdgeColoring_iff_isComplete_equivLineGraphColoring (G : SimpleGraph V)
    (c : G.EdgeLabeling α) :
    G.IsCompleteEdgeColoring c ↔
      ∃ hc : G.IsProperEdgeColoring c, (G.equivLineGraphColoring α ⟨c, hc⟩).IsComplete :=
  ⟨fun ⟨hc, hsurj, hadj⟩ ↦ ⟨hc, hsurj, fun _ _ hab ↦ hadj hab⟩,
    fun ⟨hc, hC⟩ ↦ ⟨hc, hC.1, fun _ _ hab ↦ hC.2 _ _ hab⟩⟩

/-- A proper vertex coloring of `G.lineGraph` is complete iff the corresponding edge labeling of
`G` is a complete proper edge coloring. -/
theorem Coloring.isComplete_lineGraph_iff (G : SimpleGraph V) (C : G.lineGraph.Coloring α) :
    C.IsComplete ↔ G.IsCompleteEdgeColoring (((G.equivLineGraphColoring α).symm C).val) :=
  ⟨fun hC ↦ ⟨((G.equivLineGraphColoring α).symm C).property, hC.1, fun _ _ hab ↦ hC.2 _ _ hab⟩,
    fun ⟨_, hsurj, hadj⟩ ↦ ⟨hsurj, fun _ _ hab ↦ hadj hab⟩⟩

/-- `G.IsCompletelyEdgeColorable n` asserts that `G` admits a complete proper `n`-edge-coloring. -/
@[expose] def IsCompletelyEdgeColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n), G.IsCompleteEdgeColoring c

/-- Definitional expansion of `SimpleGraph.IsCompletelyEdgeColorable`. -/
theorem isCompletelyEdgeColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.IsCompletelyEdgeColorable n = (∃ c : G.EdgeLabeling (Fin n), G.IsCompleteEdgeColoring c) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsCompletelyEdgeColorable`. -/
@[simp, grind =]
theorem isCompletelyEdgeColorable_iff (G : SimpleGraph V) (n : ℕ) :
    G.IsCompletelyEdgeColorable n ↔ ∃ c : G.EdgeLabeling (Fin n), G.IsCompleteEdgeColoring c :=
  Iff.rfl

/-- Complete `n`-edge-colorability of `G` coincides with complete `n`-vertex-colorability of
`G.lineGraph`. -/
theorem isCompletelyEdgeColorable_iff_lineGraph (G : SimpleGraph V) (n : ℕ) :
    G.IsCompletelyEdgeColorable n ↔ G.lineGraph.CompleteColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨hp, hC⟩ := (isCompleteEdgeColoring_iff_isComplete_equivLineGraphColoring G c).1 hc
    exact ⟨G.equivLineGraphColoring (Fin n) ⟨c, hp⟩, hC⟩
  · exact ⟨((G.equivLineGraphColoring (Fin n)).symm C).val,
      (Coloring.isComplete_lineGraph_iff G C).1 hC⟩

/-- The **achromatic index** `G.achromaticIndex` of a simple graph `G : SimpleGraph V` is the
achromatic number of its line graph `G.lineGraph`. -/
@[expose] noncomputable def achromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  G.lineGraph.achromaticNumber

/-- Definitional expansion of `SimpleGraph.achromaticIndex`. -/
theorem achromaticIndex_def (G : SimpleGraph V) :
    G.achromaticIndex = G.lineGraph.achromaticNumber := rfl

/-- Line-graph identity `G.achromaticIndex = G.lineGraph.achromaticNumber`. -/
theorem achromaticIndex_eq_lineGraph (G : SimpleGraph V) :
    G.achromaticIndex = G.lineGraph.achromaticNumber := rfl

/-- Every complete proper edge coloring `c : G.EdgeLabeling α` on a finite palette satisfies
`ENat.card α ≤ G.achromaticIndex`. -/
theorem IsCompleteEdgeColoring.card_le_achromaticIndex [Finite α] {c : G.EdgeLabeling α}
    (hc : G.IsCompleteEdgeColoring c) : ENat.card α ≤ G.achromaticIndex := by
  cases nonempty_fintype α
  obtain ⟨hp, hC⟩ := (isCompleteEdgeColoring_iff_isComplete_equivLineGraphColoring G c).1 hc
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hcc : G.lineGraph.CompleteColorable (Fintype.card α) :=
    ⟨G.lineGraph.recolorOfEquiv e (G.equivLineGraphColoring α ⟨c, hp⟩), hC.recolorOfEquiv e⟩
  simpa [achromaticIndex_eq_lineGraph] using hcc.le_achromaticNumber

/-- Every complete proper edge coloring of a graph with finitely many edges satisfies
`ENat.card α ≤ G.achromaticIndex`. -/
theorem IsCompleteEdgeColoring.card_le_achromaticIndex_of_finite [Finite G.edgeSet]
    {c : G.EdgeLabeling α} (hc : G.IsCompleteEdgeColoring c) :
    ENat.card α ≤ G.achromaticIndex := by
  have : Finite α := Finite.of_surjective c hc.2.1
  exact hc.card_le_achromaticIndex

/-- If `G` admits a complete proper `n`-edge-coloring, then `(n : ℕ∞) ≤ G.achromaticIndex`. -/
theorem IsCompletelyEdgeColorable.le_achromaticIndex {n : ℕ}
    (h : G.IsCompletelyEdgeColorable n) : (n : ℕ∞) ≤ G.achromaticIndex :=
  ((isCompletelyEdgeColorable_iff_lineGraph G n).1 h).le_achromaticNumber

/-- Upper-bound characterization of `G.achromaticIndex` over arbitrary finite color types. -/
theorem achromaticIndex_le_iff_forall {V : Type u} {G : SimpleGraph V} {m : ℕ∞} :
    G.achromaticIndex ≤ m ↔
      ∀ (α : Type u) [Finite α] (c : G.EdgeLabeling α),
        G.IsCompleteEdgeColoring c → ENat.card α ≤ m := by
  refine ⟨fun h α _ c hc ↦ hc.card_le_achromaticIndex.trans h, fun h ↦ ?_⟩
  rw [achromaticIndex_eq_lineGraph, achromaticNumber_def, iSup₂_le_iff]
  intro n ⟨C, hC⟩
  let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  let C' : G.lineGraph.Coloring (ULift.{u} (Fin n)) := G.lineGraph.recolorOfEquiv e.symm C
  have hC' : C'.IsComplete := hC.recolorOfEquiv e.symm
  have hc' := (Coloring.isComplete_lineGraph_iff G C').1 hC'
  simpa [ENat.card_congr e] using h (ULift.{u} (Fin n)) _ hc'

/-- Upper-bound characterization `G.achromaticIndex ≤ n` over natural numbers `m`. -/
theorem achromaticIndex_le_iff_forall_nat {G : SimpleGraph V} {n : ℕ} :
    G.achromaticIndex ≤ n ↔ ∀ m : ℕ, G.IsCompletelyEdgeColorable m → m ≤ n := by
  simp_rw [achromaticIndex_eq_lineGraph, isCompletelyEdgeColorable_iff_lineGraph]
  exact achromaticNumber_le_iff

/-- Every simple graph with finitely many edges has finite achromatic index. -/
theorem achromaticIndex_ne_top_of_finite (G : SimpleGraph V) [Finite G.edgeSet] :
    G.achromaticIndex ≠ ⊤ :=
  G.lineGraph.achromaticNumber_ne_top

/-- The chromatic index `G.lineGraph.chromaticNumber` is at most `G.achromaticIndex`. -/
theorem chromaticNumber_lineGraph_le_achromaticIndex (G : SimpleGraph V) [Finite G.edgeSet] :
    G.lineGraph.chromaticNumber ≤ G.achromaticIndex :=
  G.lineGraph.chromaticNumber_le_achromaticNumber

/-- Maximum-degree lower bound `(G.maxDegree : ℕ∞) ≤ G.achromaticIndex`. -/
theorem maxDegree_le_achromaticIndex [Fintype V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.achromaticIndex :=
  G.maxDegree_le_chromaticNumber_lineGraph.trans G.chromaticNumber_lineGraph_le_achromaticIndex

/-- Degree lower bound `(G.degree v : ℕ∞) ≤ G.achromaticIndex` for every vertex `v`. -/
theorem degree_le_achromaticIndex [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℕ∞) ≤ G.achromaticIndex :=
  (G.degree_le_chromaticNumber_lineGraph v).trans G.chromaticNumber_lineGraph_le_achromaticIndex

/-- Edge-count upper bound `G.achromaticIndex ≤ Fintype.card G.edgeSet`. -/
theorem achromaticIndex_le_card_edgeSet (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.achromaticIndex ≤ Fintype.card G.edgeSet :=
  G.lineGraph.achromaticNumber_le_card

/-- Finset edge-count upper bound `G.achromaticIndex ≤ #G.edgeFinset`. -/
theorem achromaticIndex_le_card_edgeFinset [Fintype V] [DecidableRel G.Adj] :
    G.achromaticIndex ≤ #G.edgeFinset := by
  have h := G.achromaticIndex_le_card_edgeSet
  rwa [G.card_edgeSet] at h

/-- Quadratic vertex-count upper bound `G.achromaticIndex ≤ (Fintype.card V).choose 2`. -/
theorem achromaticIndex_le_choose_two [Fintype V] (G : SimpleGraph V) :
    G.achromaticIndex ≤ ((Fintype.card V).choose 2 : ℕ) := by
  classical
  exact G.achromaticIndex_le_card_edgeFinset.trans
    (Nat.cast_le.2 G.card_edgeFinset_le_card_choose_two)

/-- A finite-edge graph has achromatic index `0` iff it is edgeless (`G = ⊥`). -/
@[simp]
theorem achromaticIndex_eq_zero_iff (G : SimpleGraph V) [Finite G.edgeSet] :
    G.achromaticIndex = 0 ↔ G = ⊥ := by
  rw [achromaticIndex_eq_lineGraph, G.lineGraph.achromaticNumber_eq_zero_iff,
    Set.isEmpty_coe_sort, G.edgeSet_eq_empty]

/-- The edgeless graph `⊥` has achromatic index `0`. -/
@[simp]
theorem achromaticIndex_bot : (⊥ : SimpleGraph V).achromaticIndex = 0 := by
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  exact (⊥ : SimpleGraph V).lineGraph.achromaticNumber_of_isEmpty

/-- A finite graph has achromatic index `1` iff it is nonempty and every vertex has degree at
most `1`. -/
theorem achromaticIndex_eq_one_iff [Fintype V] [DecidableRel G.Adj] :
    G.achromaticIndex = 1 ↔ G ≠ ⊥ ∧ ∀ v : V, G.degree v ≤ 1 := by
  classical
  have hline_one : G.lineGraph.achromaticNumber = 1 ↔ G.lineGraph = ⊥ ∧ Nonempty G.edgeSet :=
    ⟨fun h ↦ by
      have hc := G.lineGraph.completeColorable_toNat_achromaticNumber
      rw [h] at hc
      exact G.lineGraph.completeColorable_one_iff.1 hc,
    fun ⟨hb, _⟩ ↦ hb ▸ achromaticNumber_bot⟩
  rw [achromaticIndex_eq_lineGraph, hline_one]
  constructor
  · rintro ⟨hline, ⟨⟨e, he⟩⟩⟩
    refine ⟨by rintro rfl; simp at he, fun v ↦ by_contra fun hgt ↦ ?_⟩
    rw [← card_neighborFinset_eq_degree] at hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < #(G.neighborFinset v))
    rw [mem_neighborFinset] at hw₁ hw₂
    have hadj : G.lineGraph.Adj ⟨s(v, w₁), hw₁⟩ ⟨s(v, w₂), hw₂⟩ := lineGraph_adj_iff_exists.2
      ⟨fun hEq ↦ hne ((Sym2.congr_right).1 (congrArg Subtype.val hEq)),
        v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    rw [hline] at hadj; exact hadj
  · rintro ⟨hne_bot, hdeg⟩
    obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.1 hne_bot
    refine ⟨?_, ⟨⟨s(u, v), hadj⟩⟩⟩
    ext ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    simp only [bot_adj, iff_false]
    intro hline
    obtain ⟨hne, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.1 hline
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.1 hz₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.1 hz₂
    have hcard : 2 ≤ G.degree z := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair
        (fun hEq ↦ hne (Subtype.ext (by simp [hEq])) : w₁ ≠ w₂)]
      exact Finset.card_le_card (Finset.insert_subset_iff.2
        ⟨(mem_neighborFinset G z w₁).2 h₁,
          Finset.singleton_subset_iff.2 ((mem_neighborFinset G z w₂).2 h₂)⟩)
    exact absurd (hcard.trans (hdeg z)) (by decide)

/-- Graph isomorphisms preserve `SimpleGraph.achromaticIndex`. -/
theorem achromaticIndex_eq_of_iso (e : G ≃g G') :
    G.achromaticIndex = G'.achromaticIndex :=
  e.lineGraph.achromaticNumber_eq

/-- **Edge Interpolation Theorem**: if a finite graph `G` admits a complete proper `m`-edge-coloring
and a proper `k`-edge-coloring with `k ≤ m`, then `G` admits a complete proper `k`-edge-coloring. -/
theorem IsCompletelyEdgeColorable.exists_of_isProperEdgeColoring {G : SimpleGraph V} [Finite V]
    {k m : ℕ} (hm : G.IsCompletelyEdgeColorable m) {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsProperEdgeColoring c) (hkm : k ≤ m) :
    G.IsCompletelyEdgeColorable k := by
  rw [isCompletelyEdgeColorable_iff_lineGraph] at hm ⊢
  exact completeColorable_of_colorable_of_completeColorable
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.2 ⟨c, hc⟩) le_rfl hkm hm

/-- Characterization of complete `k`-edge-colorability for finite graphs via chromatic and
achromatic indices. -/
theorem isCompletelyEdgeColorable_iff_chromaticNumber_le_and_le_achromaticIndex [Finite V]
    {k : ℕ} :
    G.IsCompletelyEdgeColorable k ↔
      G.lineGraph.chromaticNumber ≤ k ∧ (k : ℕ∞) ≤ G.achromaticIndex := by
  rw [isCompletelyEdgeColorable_iff_lineGraph, achromaticIndex_eq_lineGraph]
  exact ⟨fun h ↦ ⟨h.colorable.chromaticNumber_le, h.le_achromaticNumber⟩,
    fun ⟨hlo, hhi⟩ ↦ completeColorable_of_chromaticNumber_le_of_le_achromaticNumber hlo hhi⟩

end AchromaticIndex

/-! ### 2. Line-Graph Degree-Pair and Color-Class Bounds -/

section DegreePairBounds

variable {V α : Type*} {G : SimpleGraph V}

/-- Exact number of edges incident to `⟨s(u, v), hadj⟩` in `G.lineGraph`:
`Nat.card (G.lineGraph.neighborSet ⟨s(u, v), hadj⟩) = (G.degree u - 1) + (G.degree v - 1)`. -/
theorem natCard_lineGraph_neighborSet_eq [Fintype V] [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    Nat.card (G.lineGraph.neighborSet ⟨s(u, v), hadj⟩) = (G.degree u - 1) + (G.degree v - 1) := by
  classical
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  let Nu : Finset V := (G.neighborFinset u).erase v
  let Nv : Finset V := (G.neighborFinset v).erase u
  let valOf : G.lineGraph.neighborSet e → Sym2 V := fun x ↦ x.val.val
  let φ : Nu ⊕ Nv → G.lineGraph.neighborSet e :=
    Sum.elim
      (fun ⟨w, hw⟩ ↦
        ⟨⟨s(u, w), (G.mem_neighborFinset u w).1 (Finset.mem_of_mem_erase hw)⟩,
          (mem_neighborSet _ _ _).2 <| lineGraph_adj_iff_exists.2
            ⟨fun hEq ↦ Finset.ne_of_mem_erase hw
              ((Sym2.congr_right).1 (congrArg Subtype.val hEq).symm),
              u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩)
      (fun ⟨w, hw⟩ ↦
        ⟨⟨s(v, w), (G.mem_neighborFinset v w).1 (Finset.mem_of_mem_erase hw)⟩,
          (mem_neighborSet _ _ _).2 <| lineGraph_adj_iff_exists.2
            ⟨fun hEq ↦ Finset.ne_of_mem_erase hw
              ((Sym2.congr_right).1 ((congrArg Subtype.val hEq).symm.trans Sym2.eq_swap)),
              v, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩)
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨w₁, hw₁⟩ | ⟨w₁, hw₁⟩) (⟨w₂, hw₂⟩ | ⟨w₂, hw₂⟩) hEq
      · obtain rfl := (Sym2.congr_right).1 (congrArg valOf hEq); rfl
      · have hval : s(u, w₁) = s(v, w₂) := congrArg valOf hEq
        rcases Sym2.mem_iff.1 (hval.symm ▸ Sym2.mem_mk_left v w₂) with hvu | hvw
        · exact absurd hvu hadj.ne.symm
        · exact absurd hvw.symm (Finset.ne_of_mem_erase hw₁)
      · have hval : s(v, w₁) = s(u, w₂) := congrArg valOf hEq
        rcases Sym2.mem_iff.1 (hval.symm ▸ Sym2.mem_mk_left u w₂) with huv | huw
        · exact absurd huv hadj.ne
        · exact absurd huw.symm (Finset.ne_of_mem_erase hw₁)
      · obtain rfl := (Sym2.congr_right).1 (congrArg valOf hEq); rfl
    · rintro ⟨⟨e', he'⟩, hmem⟩
      obtain ⟨hne, z, hze, hze'⟩ := lineGraph_adj_iff_exists.1 ((mem_neighborSet _ _ _).1 hmem)
      rcases Sym2.mem_iff.1 hze with hzu | hzv
      · rw [hzu] at hze'
        obtain ⟨w, hw_spec⟩ := Sym2.mem_iff_exists.1 hze'
        have hw_adj : G.Adj u w := (G.mem_edgeSet).1 (hw_spec ▸ he')
        have hw_ne : w ≠ v := fun hEq ↦ hne (Subtype.ext (by rw [hw_spec, hEq]))
        exact ⟨Sum.inl ⟨w, Finset.mem_erase.2 ⟨hw_ne, (G.mem_neighborFinset u w).2 hw_adj⟩⟩,
          Subtype.ext (Subtype.ext hw_spec.symm)⟩
      · rw [hzv] at hze'
        obtain ⟨w, hw_spec⟩ := Sym2.mem_iff_exists.1 hze'
        have hw_adj : G.Adj v w := (G.mem_edgeSet).1 (hw_spec ▸ he')
        have hw_ne : w ≠ u := fun hEq ↦ hne (Subtype.ext (by rw [hw_spec, hEq, Sym2.eq_swap]))
        exact ⟨Sum.inr ⟨w, Finset.mem_erase.2 ⟨hw_ne, (G.mem_neighborFinset v w).2 hw_adj⟩⟩,
          Subtype.ext (Subtype.ext hw_spec.symm)⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 hadj),
    Finset.card_erase_of_mem ((G.mem_neighborFinset v u).2 hadj.symm),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
  simpa [Nat.card_eq_fintype_card] using hcard.symm

/-- Every edge of `G` has at most `2 * (G.maxDegree - 1)` incident edges in `G.lineGraph`. -/
theorem natCard_lineGraph_neighborSet_le [Fintype V] [DecidableRel G.Adj] (e : G.edgeSet) :
    Nat.card (G.lineGraph.neighborSet e) ≤ 2 * (G.maxDegree - 1) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := he
  rw [natCard_lineGraph_neighborSet_eq hadj]
  have hu := G.degree_le_maxDegree u; have hv := G.degree_le_maxDegree v; omega

/-- Exact edge count of the line graph: `Nat.card G.lineGraph.edgeSet = ∑ v, (G.degree v).choose 2`.
-/
theorem natCard_lineGraph_edgeSet_eq_sum_degree_choose_two [Fintype V] [DecidableRel G.Adj] :
    Nat.card G.lineGraph.edgeSet = ∑ v : V, (G.degree v).choose 2 := by
  classical
  have hline := G.lineGraph.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ e : G.edgeSet, G.lineGraph.degree e = ∑ d : G.Dart, (G.degree d.fst - 1) := by
    have hfiber : ∀ e : G.edgeSet,
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.val), (G.degree d.fst - 1) =
          G.lineGraph.degree e := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), he⟩
      have hdeg : G.lineGraph.degree ⟨s(u, v), he⟩ =
          Nat.card (G.lineGraph.neighborSet ⟨s(u, v), he⟩) := by
        rw [← card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
      change ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = d₀.edge),
        (G.degree d.fst - 1) = G.lineGraph.degree ⟨s(u, v), he⟩
      rw [d₀.edge_fiber, Finset.sum_pair d₀.symm_ne.symm, hdeg, natCard_lineGraph_neighborSet_eq he]
      rfl
    calc
      ∑ e : G.edgeSet, G.lineGraph.degree e
          = ∑ e : G.edgeSet, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.val),
              (G.degree d.fst - 1) := Finset.sum_congr rfl fun e _ ↦ (hfiber e).symm
      _ = ∑ d : G.Dart, (G.degree d.fst - 1) := by
            rw [← Finset.sum_fiberwise (s := Finset.univ)
              (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))]
            exact Finset.sum_congr rfl fun e _ ↦
              Finset.sum_congr (by ext d; simp [Subtype.ext_iff]) fun _ _ ↦ rfl
  have hsum_dart : ∑ d : G.Dart, (G.degree d.fst - 1) =
      ∑ v : V, G.degree v * (G.degree v - 1) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun d : G.Dart ↦ d.fst)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), (G.degree d.fst - 1)
          = ∑ _ ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), (G.degree v - 1) :=
            Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.1 hd).2]
      _ = G.degree v * (G.degree v - 1) := by
          rw [Finset.sum_const, smul_eq_mul, G.dart_fst_fiber_card_eq_degree v]
  have heq : 2 * Nat.card G.lineGraph.edgeSet = 2 * ∑ v : V, (G.degree v).choose 2 := by
    rw [Nat.card_eq_fintype_card, G.lineGraph.card_edgeSet, ← hline, hsum_deg, hsum_dart,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  omega

/-- Degree-pair sum upper bound `∑ v, (G.degree v).choose 2 ≤ (G.maxDegree - 1) * #G.edgeFinset`.
-/
theorem sum_degree_choose_two_le [Fintype V] [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v).choose 2 ≤ (G.maxDegree - 1) * #G.edgeFinset := by
  have hsum : 2 * ∑ v : V, (G.degree v).choose 2 ≤ 2 * ((G.maxDegree - 1) * #G.edgeFinset) :=
    calc
      2 * ∑ v : V, (G.degree v).choose 2 = ∑ v : V, 2 * (G.degree v).choose 2 := Finset.mul_sum ..
      _ ≤ ∑ v : V, G.degree v * (G.maxDegree - 1) := Finset.sum_le_sum fun v _ ↦ by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (G.degree_le_maxDegree v) 1)
      _ = (∑ v : V, G.degree v) * (G.maxDegree - 1) := (Finset.sum_mul ..).symm
      _ = 2 * ((G.maxDegree - 1) * #G.edgeFinset) := by
        rw [G.sum_degrees_eq_twice_card_edges, mul_assoc, mul_comm #G.edgeFinset]
  exact Nat.le_of_mul_le_mul_left hsum (by decide)

private theorem completeColorable_choose_two_le_natCard_edgeSet {W : Type*} [Finite W]
    {H : SimpleGraph W} {m : ℕ} (hm : H.CompleteColorable m) :
    m.choose 2 ≤ Nat.card H.edgeSet := by
  classical
  cases nonempty_fintype W
  obtain ⟨c, hc⟩ := hm
  let pairMap : H.edgeSet → {p : Sym2 (Fin m) // ¬ p.IsDiag} := fun e ↦
    ⟨e.val.map c, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using c.valid he⟩
  have hsurj : Function.Surjective pairMap := by
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with | _ a b =>
    obtain ⟨u, v, huv, hu, hv⟩ := hc.forall_adj (mt Sym2.mk_isDiag_iff.2 hp)
    exact ⟨⟨s(u, v), huv⟩, Subtype.ext (by simp [pairMap, hu, hv])⟩
  have hle := Fintype.card_le_of_surjective pairMap hsurj
  simpa only [Sym2.card_subtype_not_diag, Fintype.card_fin, Nat.card_eq_fintype_card] using hle

/-- Quadratic degree-pair upper bound on `G.achromaticIndex.toNat`. -/
theorem achromaticIndex_choose_two_le_sum_degree_choose_two [Fintype V] [DecidableRel G.Adj] :
    (G.achromaticIndex.toNat).choose 2 ≤ ∑ v : V, (G.degree v).choose 2 := by
  rw [← G.natCard_lineGraph_edgeSet_eq_sum_degree_choose_two, achromaticIndex_eq_lineGraph]
  exact completeColorable_choose_two_le_natCard_edgeSet
    G.lineGraph.completeColorable_toNat_achromaticNumber

/-- Quadratic maximum-degree edge-count upper bound on `G.achromaticIndex.toNat`. -/
theorem achromaticIndex_choose_two_le_maxDegree_sub_one_mul_edges [Fintype V] [DecidableRel G.Adj] :
    (G.achromaticIndex.toNat).choose 2 ≤ (G.maxDegree - 1) * #G.edgeFinset :=
  G.achromaticIndex_choose_two_le_sum_degree_choose_two.trans G.sum_degree_choose_two_le

/-- **Color-class lower bound for complete edge colorings**: for every color `a`,
`Fintype.card α - 1 ≤ 2 * (G.maxDegree - 1) * Nat.card {e : G.edgeSet // c e = a}`. -/
theorem IsCompleteEdgeColoring.card_sub_one_le_two_mul_maxDegree_sub_one_mul_colorClass
    [Fintype V] [DecidableRel G.Adj] [Fintype α]
    {c : G.EdgeLabeling α} (hc : G.IsCompleteEdgeColoring c) (a : α) :
    Fintype.card α - 1 ≤ 2 * (G.maxDegree - 1) * Nat.card {e : G.edgeSet // c e = a} := by
  classical
  let Ea := Finset.univ.filter (c · = a)
  have hsub : (Finset.univ.erase a : Finset α) ⊆
      Ea.biUnion (fun e ↦ (G.lineGraph.neighborFinset e).image c) := fun b hb ↦ by
    obtain ⟨e₁, e₂, hadj, hc₁, hc₂⟩ := hc.2.2 (Finset.mem_erase.1 hb).1.symm
    exact Finset.mem_biUnion.2 ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₁⟩,
      Finset.mem_image.2 ⟨e₂, (G.lineGraph.mem_neighborFinset e₁ e₂).2 hadj, hc₂⟩⟩
  have hnc : ∀ e : G.edgeSet,
      (G.lineGraph.neighborFinset e).card = Nat.card (G.lineGraph.neighborSet e) := fun e ↦ by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, card_neighborFinset_eq_degree]
  calc
    Fintype.card α - 1 = (Finset.univ.erase a : Finset α).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    _ ≤ (Ea.biUnion (fun e ↦ (G.lineGraph.neighborFinset e).image c)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ e ∈ Ea, ((G.lineGraph.neighborFinset e).image c).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ Ea, Nat.card (G.lineGraph.neighborSet e) :=
      Finset.sum_le_sum fun e _ ↦ Finset.card_image_le.trans_eq (hnc e)
    _ ≤ ∑ _ ∈ Ea, 2 * (G.maxDegree - 1) :=
      Finset.sum_le_sum fun e _ ↦ G.natCard_lineGraph_neighborSet_le e
    _ = 2 * (G.maxDegree - 1) * Nat.card {e : G.edgeSet // c e = a} := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      simp [Ea, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact achromatic index of a star graph: `(starGraph r).achromaticIndex = Fintype.card V - 1`.
-/
theorem achromaticIndex_starGraph [Fintype V] (r : V) :
    (starGraph r).achromaticIndex = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  have htop : (starGraph r).lineGraph = ⊤ := by
    ext ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    rw [lineGraph_adj_iff_exists, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, r, ?_⟩⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [mem_edgeSet, starGraph_adj] at h₁ h₂
    exact ⟨by rcases h₁.2 with rfl | rfl <;> simp, by rcases h₂.2 with rfl | rfl <;> simp⟩
  let φ : {v : V // v ≠ r} → (starGraph r).edgeSet :=
    fun ⟨v, hv⟩ ↦ ⟨s(r, v), (starGraph_adj).2 ⟨hv.symm, Or.inl rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ Subtype.ext ((Sym2.congr_right).1 (congrArg Subtype.val hEq)),
      fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, starGraph_adj] at he
    rcases he with ⟨hab, rfl | rfl⟩
    · exact ⟨⟨b, hab.symm⟩, rfl⟩
    · exact ⟨⟨a, hab⟩, Subtype.ext Sym2.eq_swap⟩
  rw [achromaticIndex_eq_lineGraph, htop, achromaticNumber_top,
    ← Fintype.card_of_bijective hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end DegreePairBounds

/-! ### 3. Non-Vacuity, Separation, and Sharpness Witnesses -/

section Witnesses

private lemma le_of_choose_two_le {m k n : ℕ} (h1 : m.choose 2 ≤ k)
    (h2 : k < (n + 1).choose 2) : m ≤ n := by
  by_contra hgt
  have hle : (n + 1).choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

/-- Complete `3`-edge-coloring of `P_5 = pathGraph 5` assigning colors `(0, 1, 2, 0)` along the
four edges of the path. -/
@[expose] def pathGraphFiveCompleteEdgeColoring : (pathGraph 5).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun x y _ ↦ ⟨(min x.val y.val) % 3, Nat.mod_lt _ (by decide)⟩)
    fun _ _ _ ↦ by simp [min_comm]

/-- `pathGraphFiveCompleteEdgeColoring` is a complete proper `3`-edge-coloring of `pathGraph 5`.
-/
theorem isCompleteEdgeColoring_pathGraphFive :
    (pathGraph 5).IsCompleteEdgeColoring pathGraphFiveCompleteEdgeColoring := by
  have hprop : (pathGraph 5).IsProperEdgeColoring pathGraphFiveCompleteEdgeColoring := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hEq
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ hEq <;> decide
  rw [isCompleteEdgeColoring_iff_forall_adj]
  refine ⟨hprop, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases a
    · exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
    · exact ⟨⟨s(1, 2), by decide⟩, rfl⟩
    · exact ⟨⟨s(2, 3), by decide⟩, rfl⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact ⟨1, 0, 2, by decide, by decide, rfl, rfl⟩ |
      exact ⟨1, 2, 0, by decide, by decide, rfl, rfl⟩ |
      exact ⟨2, 1, 3, by decide, by decide, rfl, rfl⟩ |
      exact ⟨2, 3, 1, by decide, by decide, rfl, rfl⟩ |
      exact ⟨3, 2, 4, by decide, by decide, rfl, rfl⟩ |
      exact ⟨3, 4, 2, by decide, by decide, rfl, rfl⟩

/-- The chromatic index of `pathGraph 5` is `2`. -/
theorem chromaticNumber_lineGraph_pathGraph_five :
    (pathGraph 5).lineGraph.chromaticNumber = 2 := by
  apply le_antisymm
  · let c : (pathGraph 5).EdgeLabeling (Fin 2) :=
      EdgeLabeling.mk (fun x y _ ↦ ⟨(min x.val y.val) % 2, Nat.mod_lt _ (by decide)⟩)
        fun _ _ _ ↦ by simp [min_comm]
    refine (colorable_lineGraph_iff_exists_isProperEdgeColoring.2 ⟨c, ?_⟩).chromaticNumber_le
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hEq
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ hEq <;> decide
  · simpa [show (pathGraph 5).degree 1 = 2 from by decide] using
      (pathGraph 5).degree_le_chromaticNumber_lineGraph 1

/-- Strict separation `χ'(P_5) = 2 < 3 = ψ'(P_5)`. -/
theorem achromaticIndex_pathGraph_five : (pathGraph 5).achromaticIndex = 3 := by
  apply le_antisymm
  · have hbound := (pathGraph 5).achromaticIndex_choose_two_le_maxDegree_sub_one_mul_edges
    have hmax : (pathGraph 5).maxDegree = 2 := le_antisymm
      (maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide)
      ((by decide : 2 = (pathGraph 5).degree 1) ▸ (pathGraph 5).degree_le_maxDegree 1)
    rw [hmax, show #(pathGraph 5).edgeFinset = 4 from by decide] at hbound
    rw [← ENat.natCast_toNat (pathGraph 5).achromaticIndex_ne_top_of_finite]
    exact Nat.cast_le.2
      (le_of_choose_two_le (by simpa using hbound) (by decide : 4 < (4 : ℕ).choose 2))
  · simpa using IsCompleteEdgeColoring.card_le_achromaticIndex isCompleteEdgeColoring_pathGraphFive

/-- Exact achromatic index `(⊤ : SimpleGraph (Fin 2)).achromaticIndex = 1`. -/
theorem achromaticIndex_top_fin_two : (⊤ : SimpleGraph (Fin 2)).achromaticIndex = 1 :=
  le_antisymm (by
      have h := (⊤ : SimpleGraph (Fin 2)).achromaticIndex_le_card_edgeFinset
      rwa [show #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 from by decide] at h)
    (by simpa using (⊤ : SimpleGraph (Fin 2)).maxDegree_le_achromaticIndex)

/-- Exact achromatic index `(⊤ : SimpleGraph (Fin 3)).achromaticIndex = 3`. -/
theorem achromaticIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).achromaticIndex = 3 :=
  le_antisymm (by
      have h := (⊤ : SimpleGraph (Fin 3)).achromaticIndex_le_card_edgeFinset
      rwa [show #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 from by decide] at h)
    (chromaticNumber_lineGraph_top_fin_three ▸
      (⊤ : SimpleGraph (Fin 3)).chromaticNumber_lineGraph_le_achromaticIndex)

private lemma fin4_edge_toFinset_card {e : (⊤ : SimpleGraph (Fin 4)).edgeSet} :
    (e.val : Sym2 (Fin 4)).toFinset.card = 2 := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  exact Sym2.card_toFinset_of_not_isDiag _ (by simpa [Sym2.mk_isDiag_iff, top_adj] using he)

/-- Exact achromatic index `(⊤ : SimpleGraph (Fin 4)).achromaticIndex = 3`, showing strict
inequality `ψ'(K_4) = 3 < 6 = |E(K_4)|`. -/
theorem achromaticIndex_top_fin_four : (⊤ : SimpleGraph (Fin 4)).achromaticIndex = 3 := by
  classical
  -- Step 1: Assume `ψ'(K_4) ≥ 4` and extract a complete proper `4`-edge-coloring.
  refine le_antisymm (by_contra fun hgt ↦ ?_) (chromaticNumber_lineGraph_top_fin_four ▸
    (⊤ : SimpleGraph (Fin 4)).chromaticNumber_lineGraph_le_achromaticIndex)
  have hne_top := (⊤ : SimpleGraph (Fin 4)).achromaticIndex_ne_top_of_finite
  have hfour : ((4 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 4)).achromaticIndex := by
    rw [← ENat.natCast_toNat hne_top] at hgt ⊢
    have : 3 < (⊤ : SimpleGraph (Fin 4)).achromaticIndex.toNat := by simpa using hgt
    exact Nat.cast_le.2 (by omega)
  obtain ⟨c, hc⟩ :=
    (isCompletelyEdgeColorable_iff_chromaticNumber_le_and_le_achromaticIndex
      (G := (⊤ : SimpleGraph (Fin 4))) (k := 4)).2
      ⟨by rw [chromaticNumber_lineGraph_top_fin_four]; decide, hfour⟩
  -- Step 2: Every color class is a matching of size 1 or 2, forcing two singleton colors `a ≠ b`.
  let S : Fin 4 → Finset (⊤ : SimpleGraph (Fin 4)).edgeSet := fun a ↦ Finset.univ.filter (c · = a)
  have hS_le : ∀ a : Fin 4, (S a).card ≤ 2 := fun a ↦ by
    have hdisj : ((S a : Set (⊤ : SimpleGraph (Fin 4)).edgeSet)).PairwiseDisjoint
        fun e ↦ (e.val : Sym2 (Fin 4)).toFinset := fun e₁ he₁ e₂ he₂ hne ↦
      Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ hc.1
        (lineGraph_adj_iff_exists.2 ⟨hne, v, Sym2.mem_toFinset.1 hv₁, Sym2.mem_toFinset.1 hv₂⟩)
        ((Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm)
    have hle4 : ((S a).biUnion fun e ↦ (e.val : Sym2 (Fin 4)).toFinset).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun _ _ ↦ fin4_edge_toFinset_card),
      Finset.sum_const, smul_eq_mul] at hle4; omega
  have hS_pos : ∀ a : Fin 4, 1 ≤ (S a).card := fun a ↦
    let ⟨e, he⟩ := hc.2.1 a; Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  have hsum6 : ∑ a : Fin 4, (S a).card = 6 := by
    have hfib : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).card =
        ∑ a : Fin 4, (S a).card := by
      convert Finset.card_eq_sum_card_fiberwise (f := c) fun _ _ ↦ Finset.mem_univ _
    rw [← hfib, Finset.card_univ]; decide
  let ones := Finset.univ.filter (fun a : Fin 4 ↦ (S a).card = 1)
  have hones_card : ones.card = 2 := by
    have hstep : ∀ a : Fin 4, (S a).card + (if a ∈ ones then 1 else 0) = 2 := fun a ↦ by
      have := hS_pos a; have := hS_le a
      simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
    have hsum8 : ∑ a : Fin 4, ((S a).card + if a ∈ ones then 1 else 0) = 8 :=
      (Finset.sum_congr rfl fun a _ ↦ hstep a).trans (by decide)
    rw [Finset.sum_add_distrib, hsum6, show (∑ a : Fin 4, if a ∈ ones then 1 else 0) = ones.card
      from by simp] at hsum8; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < ones.card)
  have ha1 : (S a).card = 1 := (Finset.mem_filter.1 ha).2
  have hb1 : (S b).card = 1 := (Finset.mem_filter.1 hb).2
  -- Step 3: Adjacent singleton edges `e₁, e₂` span ≤ 3 vertices, leaving a 4th vertex `w`.
  obtain ⟨e₁, e₂, hadj_line, hc₁, hc₂⟩ := hc.2.2 hab
  obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.1 hadj_line
  have hU_le : ((e₁.val : Sym2 (Fin 4)).toFinset ∪ (e₂.val : Sym2 (Fin 4)).toFinset).card ≤ 3 := by
    have hinter : 1 ≤ ((e₁.val : Sym2 (Fin 4)).toFinset ∩ (e₂.val : Sym2 (Fin 4)).toFinset).card :=
      Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨Sym2.mem_toFinset.2 hz₁, Sym2.mem_toFinset.2 hz₂⟩⟩
    have hci := Finset.card_union_add_card_inter
      (e₁.val : Sym2 (Fin 4)).toFinset (e₂.val : Sym2 (Fin 4)).toFinset
    rw [fin4_edge_toFinset_card, fin4_edge_toFinset_card] at hci; omega
  obtain ⟨w, hw⟩ : ((e₁.val : Sym2 (Fin 4)).toFinset ∪
      (e₂.val : Sym2 (Fin 4)).toFinset)ᶜ.Nonempty := by
    rw [← Finset.card_pos]
    have hcomp := Finset.card_compl_add_card
      ((e₁.val : Sym2 (Fin 4)).toFinset ∪ (e₂.val : Sym2 (Fin 4)).toFinset)
    rw [Fintype.card_fin] at hcomp; omega
  simp only [Finset.mem_compl, Finset.mem_union, Sym2.mem_toFinset, not_or] at hw
  -- Step 4: The 3 edges incident to `w` must inject into the 2 remaining colors, contradiction.
  let f : {x : Fin 4 // x ≠ w} → {d : Fin 4 // d ≠ a ∧ d ≠ b} := fun x ↦
    let e : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(w, x.val), x.property.symm⟩
    ⟨c e,
      fun hca ↦ hw.1 ((Finset.card_le_one.1 ha1.le e
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hca⟩)
        e₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₁⟩)) ▸ Sym2.mem_mk_left w x.val),
      fun hcb ↦ hw.2 ((Finset.card_le_one.1 hb1.le e
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcb⟩)
        e₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₂⟩)) ▸ Sym2.mem_mk_left w x.val)⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦ by_contra fun hne ↦
    hc.1 (lineGraph_adj_iff_exists.2 ⟨fun hmk ↦ hne (Subtype.ext ((Sym2.congr_right).1
      (congrArg Subtype.val hmk))), w, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
      (congrArg Subtype.val hEq)
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  have hleft : Fintype.card {x : Fin 4 // x ≠ w} = 3 := by simp [Fintype.card_subtype_compl]
  have hright : Fintype.card {d : Fin 4 // d ≠ a ∧ d ≠ b} = 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun d : Fin 4 ↦ d ≠ a ∧ d ≠ b) =
        Finset.univ \ {a, b} from by ext d; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  omega

/-- Exact achromatic index `(pathGraph 4).achromaticIndex = 2`. -/
theorem achromaticIndex_pathGraph_four : (pathGraph 4).achromaticIndex = 2 := by
  refine le_antisymm ?_ ((by decide : (2 : ℕ∞) ≤ (pathGraph 4).maxDegree).trans
    (pathGraph 4).maxDegree_le_achromaticIndex)
  have hbound := (pathGraph 4).achromaticIndex_choose_two_le_sum_degree_choose_two
  rw [show ∑ v : Fin 4, ((pathGraph 4).degree v).choose 2 = 2 from by decide] at hbound
  rw [← ENat.natCast_toNat (pathGraph 4).achromaticIndex_ne_top_of_finite]
  exact Nat.cast_le.2 (le_of_choose_two_le hbound (by decide : 2 < (3 : ℕ).choose 2))

/-- Exact achromatic index of the claw `(starGraph (0 : Fin 4)).achromaticIndex = 3`. -/
theorem achromaticIndex_starGraph_fin_four : (starGraph (0 : Fin 4)).achromaticIndex = 3 := by
  simpa using achromaticIndex_starGraph (0 : Fin 4)

/-- Exact achromatic index `(⊥ : SimpleGraph ℕ).achromaticIndex = 0`. -/
theorem achromaticIndex_bot_nat : (⊥ : SimpleGraph ℕ).achromaticIndex = 0 := achromaticIndex_bot

end Witnesses

end SimpleGraph
