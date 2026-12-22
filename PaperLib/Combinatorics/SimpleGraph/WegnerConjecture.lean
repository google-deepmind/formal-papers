/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.DistancePower
import PaperLib.Combinatorics.SimpleGraph.ReedConjecture
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Wegner's Planar Square-Coloring Conjecture and Distance-Two Degree Bounds

Reusable graph-coloring infrastructure around **Wegner's conjecture** (1977) on the chromatic
number of the square `G.graphPower 2` of a finite planar simple graph `G`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Piecewise bound calculus**: `PaperLib.SimpleGraph.wegnerBound` (`7` for `Δ ≤ 3`, `Δ + 5` for
   `4 ≤ Δ ≤ 7`, and `⌊3Δ / 2⌋ + 1` for `Δ ≥ 8`), branch `@[simp]` evaluations, monotonicity,
   universal lower bounds (`7 ≤ wegnerBound Δ` and `Δ + 1 ≤ wegnerBound Δ`), and linear comparison
   `wegnerBound Δ ≤ 3 * Δ + 4` for `1 ≤ Δ`.
2. **Canonical open conjecture predicates & structural equivalences**:
   `PaperLib.SimpleGraph.SatisfiesWegnerBound` and `PaperLib.SimpleGraph.WegnerConjecture`, with
   `_def`/`@[simp]` APIs, `Colorable` reformulation, graph-isomorphism invariance,
   connected-component reduction, universe-polymorphic `Fintype` equivalence, and maximum-degree
   upper-bound equivalence.
3. **Closed-neighborhood lower bounds, squared-degree bounds & unconditional regimes**:
   `Δ(G) + 1 ≤ ω(G^{(2)}) ≤ χ(G^{(2)})` on every nonempty finite simple graph,
   `Δ(G^{(2)}) ≤ Δ(G)^2` and `χ(G^{(2)}) ≤ Δ(G)^2 + 1`, unconditional satisfaction of
   `SatisfiesWegnerBound` for edgeless graphs (`⊥`), graphs with `Δ(G) ≤ 2`, and finite acyclic
   graphs (`G.IsAcyclic`, where `χ(G^{(2)}) ≤ Δ(G) + 1` by leaf peeling).
4. **Concrete planar models & non-planar hypothesis sharpness**:
   explicit evaluations on `cycleGraph 5` (`Δ = 2`, `(C_5)^2 = K_5` non-planar with `χ = 5 ≤ 7`)
   and `completeGraph (Fin 4)` (`Δ = 3`, `(K_4)^2 = K_4` with `χ = 4 ≤ 7`), alongside the
   balanced complete bipartite sharpness witness `completeBipartiteGraph (Fin 6) (Fin 6)` (`Δ = 6`,
   `wegnerBound 6 = 11`, `(K_{6,6})^2 = K_{12}` with `χ = 12 > 11`), showing that topological
   planarity cannot be omitted.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.wegnerBound`: Wegner's piecewise planar square-coloring bound in terms of
  maximum degree `Δ`.
- `PaperLib.SimpleGraph.SatisfiesWegnerBound`: object-level predicate asserting
  `χ(G^{(2)}) ≤ wegnerBound Δ(G)` for a topologically planar finite simple graph `G`.
- `PaperLib.SimpleGraph.WegnerConjecture`: canonical open conjecture statement asserting that every
  finite simple graph satisfies Wegner's bound.

## Main results

- **Piecewise bound calculus**: `PaperLib.SimpleGraph.wegnerBound_def`,
  `PaperLib.SimpleGraph.wegnerBound_of_le_three`,
  `PaperLib.SimpleGraph.wegnerBound_of_four_le_le_seven`,
  `PaperLib.SimpleGraph.wegnerBound_of_eight_le`, `PaperLib.SimpleGraph.seven_le_wegnerBound`,
  `PaperLib.SimpleGraph.wegnerBound_mono`, `PaperLib.SimpleGraph.add_one_le_wegnerBound`,
  `PaperLib.SimpleGraph.wegnerBound_le_three_mul_add_four`.
- **Conjecture API & structural equivalences**:
  `PaperLib.SimpleGraph.satisfiesWegnerBound_def`, `PaperLib.SimpleGraph.satisfiesWegnerBound_iff`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_iff_colorable`,
  `PaperLib.SimpleGraph.Iso.satisfiesWegnerBound_iff`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_of_forall_connectedComponent`,
  `PaperLib.SimpleGraph.wegnerConjecture_def`,
  `PaperLib.SimpleGraph.wegnerConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.wegnerConjecture_iff_forall_maxDegree_le`,
  `PaperLib.SimpleGraph.wegnerConjecture_iff_forall_connected`.
- **Degree bounds & unconditional base cases**:
  `PaperLib.SimpleGraph.maxDegree_add_one_le_cliqueNum_graphPower_two`,
  `PaperLib.SimpleGraph.maxDegree_add_one_le_chromaticNumber_graphPower_two`,
  `PaperLib.SimpleGraph.maxDegree_graphPower_two_le_sq`,
  `PaperLib.SimpleGraph.chromaticNumber_graphPower_two_le_sq_add_one`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_bot`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_of_maxDegree_le_two`,
  `PaperLib.SimpleGraph.IsAcyclic.chromaticNumber_graphPower_two_le_maxDegree_add_one`,
  `PaperLib.SimpleGraph.IsAcyclic.satisfiesWegnerBound`.
- **Planar witnesses & non-planar sharpness**:
  `PaperLib.SimpleGraph.graphPower_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.chromaticNumber_graphPower_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isTopologicallyPlanar_graphPower_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_cycleGraph_five`,
  `PaperLib.SimpleGraph.graphPower_two_completeGraph_fin4`,
  `PaperLib.SimpleGraph.maxDegree_completeGraph_fin4`,
  `PaperLib.SimpleGraph.chromaticNumber_graphPower_two_completeGraph_fin4`,
  `PaperLib.SimpleGraph.satisfiesWegnerBound_completeGraph_fin4`,
  `PaperLib.SimpleGraph.graphPower_two_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.maxDegree_completeBipartiteGraph_fin_self`,
  `PaperLib.SimpleGraph.not_chromaticNumber_graphPower_two_le_wegnerBound_k66`.

## References

* G. Wegner (1977), *Graphs with given diameter and a coloring problem*, Technical Report,
  University of Dortmund.
* J. van den Heuvel and S. McGuinness (2003), *Coloring the square of a planar graph*,
  Journal of Graph Theory **42**, no. 2, 110–124, doi:10.1002/jgt.10077.
* M. Molloy and M. R. Salavatipour (2005), *A bound on the chromatic number of the square of a
  planar graph*, Journal of Combinatorial Theory, Series B **94**, no. 2, 189–213,
  doi:10.1016/j.jctb.2004.12.005.
* Z. Dvořák, D. Král’, P. Nejedlý, and R. Škrekovski (2008), *Coloring squares of planar graphs
  with girth six*, European Journal of Combinatorics **29**, no. 4, 838–849,
  doi:10.1016/j.ejc.2007.11.005.
* G. Chartrand and P. Zhang (2008), *Chromatic Graph Theory*, Chapman and Hall/CRC,
  doi:10.1201/9780429438868.
* Mateusz Krzyziński, Paweł Rzążewski, Szymon Tur, *Coloring squares of planar graphs with small
  maximum degree*, arXiv:2105.11235 (2021) (source licensed under CC BY 4.0).

## Tags

simple graph, graph power, distance-two coloring, planar graph, Wegner conjecture, forest
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Wegner's Piecewise Planar Square-Coloring Bound -/

section Bound

/-- **Wegner's planar square-coloring bound** (1977) at maximum degree `Δ`: equal to `7` for
`Δ ≤ 3`, `Δ + 5` for `4 ≤ Δ ≤ 7`, and `(3 * Δ) / 2 + 1` for `8 ≤ Δ`. -/
@[expose] def wegnerBound (Δ : ℕ) : ℕ :=
  if Δ ≤ 3 then 7 else if Δ ≤ 7 then Δ + 5 else (3 * Δ) / 2 + 1

/-- Definitional expansion of `PaperLib.SimpleGraph.wegnerBound`. -/
lemma wegnerBound_def (Δ : ℕ) :
    wegnerBound Δ = if Δ ≤ 3 then 7 else if Δ ≤ 7 then Δ + 5 else (3 * Δ) / 2 + 1 :=
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.wegnerBound` in the low-degree regime `Δ ≤ 3`. -/
@[simp, grind =]
theorem wegnerBound_of_le_three {Δ : ℕ} (h : Δ ≤ 3) : wegnerBound Δ = 7 := by
  rw [wegnerBound_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]

/-- Evaluation of `PaperLib.SimpleGraph.wegnerBound` in the intermediate regime `4 ≤ Δ ≤ 7`. -/
@[simp, grind =]
theorem wegnerBound_of_four_le_le_seven {Δ : ℕ} (h₁ : 4 ≤ Δ) (h₂ : Δ ≤ 7) :
    wegnerBound Δ = Δ + 5 := by
  rw [wegnerBound_def]; split_ifs <;> omega

/-- Evaluation of `PaperLib.SimpleGraph.wegnerBound` in the high-degree regime `8 ≤ Δ`. -/
@[simp, grind =]
theorem wegnerBound_of_eight_le {Δ : ℕ} (h : 8 ≤ Δ) : wegnerBound Δ = (3 * Δ) / 2 + 1 := by
  rw [wegnerBound_def]; split_ifs <;> omega

/-- `PaperLib.SimpleGraph.wegnerBound` is always at least `7`. -/
theorem seven_le_wegnerBound (Δ : ℕ) : 7 ≤ wegnerBound Δ := by
  rw [wegnerBound_def]; split_ifs <;> omega

/-- Monotonicity of `PaperLib.SimpleGraph.wegnerBound`. -/
theorem wegnerBound_mono {Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) : wegnerBound Δ₁ ≤ wegnerBound Δ₂ := by
  rw [wegnerBound_def, wegnerBound_def]; split_ifs <;> omega

/-- Universal closed-neighborhood lower comparison: `Δ + 1 ≤ wegnerBound Δ` for all `Δ : ℕ`. -/
theorem add_one_le_wegnerBound (Δ : ℕ) : Δ + 1 ≤ wegnerBound Δ := by
  rw [wegnerBound_def]; split_ifs <;> omega

/-- Linear upper comparison: `wegnerBound Δ ≤ 3 * Δ + 4` whenever `1 ≤ Δ`. -/
theorem wegnerBound_le_three_mul_add_four {Δ : ℕ} (hΔ : 1 ≤ Δ) : wegnerBound Δ ≤ 3 * Δ + 4 := by
  rw [wegnerBound_def]; split_ifs <;> omega

end Bound

/-! ### 2. Canonical Open Conjecture Predicates and Structural Equivalences -/

section Conjecture

universe u

private lemma maxDegree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (G.degree_le_maxDegree v.val)

private lemma edist_induce_connectedComponent_le {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    (G.induce C.supp).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.edist u v := by
  classical
  rcases eq_top_or_lt_top (G.edist u v) with htop | hlt
  · simp [htop]
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hlt.ne
    have hsupp : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.eq.mpr (p.takeUntil x hx).reachable.symm).trans hu
    calc (G.induce C.supp).edist ⟨u, hu⟩ ⟨v, hv⟩
        ≤ (p.induce C.supp hsupp).length := edist_le _
      _ = p.length := congrArg Nat.cast (p.length_induce hsupp)
      _ = G.edist u v := hp

/-- A finite simple graph `G` **satisfies Wegner's bound** if topological planarity of `G` implies
`(G.graphPower 2).chromaticNumber ≤ (wegnerBound G.maxDegree : ℕ)`. -/
@[expose] def SatisfiesWegnerBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.IsTopologicallyPlanar → (G.graphPower 2).chromaticNumber ≤ (wegnerBound G.maxDegree : ℕ)

/-- Definitional expansion of `PaperLib.SimpleGraph.SatisfiesWegnerBound`. -/
lemma satisfiesWegnerBound_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SatisfiesWegnerBound G =
      (G.IsTopologicallyPlanar →
        (G.graphPower 2).chromaticNumber ≤ (wegnerBound G.maxDegree : ℕ)) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.SatisfiesWegnerBound`. -/
@[simp, grind =]
theorem satisfiesWegnerBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    SatisfiesWegnerBound G ↔
      (G.IsTopologicallyPlanar →
        (G.graphPower 2).chromaticNumber ≤ (wegnerBound G.maxDegree : ℕ)) :=
  Iff.rfl

/-- `SatisfiesWegnerBound G` in terms of `SimpleGraph.Colorable` on `G.graphPower 2`. -/
theorem satisfiesWegnerBound_iff_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    SatisfiesWegnerBound G ↔
      (G.IsTopologicallyPlanar → (G.graphPower 2).Colorable (wegnerBound G.maxDegree)) := by
  rw [satisfiesWegnerBound_iff, chromaticNumber_le_iff_colorable]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.SatisfiesWegnerBound`. -/
theorem Iso.satisfiesWegnerBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : SatisfiesWegnerBound G ↔ SatisfiesWegnerBound H := by
  have hpl : G.IsTopologicallyPlanar ↔ H.IsTopologicallyPlanar := e.isTopologicallyPlanar_iff
  have hχ : (G.graphPower 2).chromaticNumber = (H.graphPower 2).chromaticNumber :=
    chromaticNumber_congr (Iso.graphPower e 2)
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  simp only [SatisfiesWegnerBound, hpl, hχ, hΔ]

/-- Connected-component sufficiency for `PaperLib.SimpleGraph.SatisfiesWegnerBound`: if every
connected component of `G` satisfies Wegner's bound, then `G` satisfies Wegner's bound. -/
theorem satisfiesWegnerBound_of_forall_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj],
      SatisfiesWegnerBound (G.induce C.supp)) :
    SatisfiesWegnerBound G := by
  classical
  rw [satisfiesWegnerBound_iff_colorable]
  intro hpl
  -- Step 1: obtain a `(wegnerBound G.maxDegree)`-coloring on the square of each component.
  have hcol : ∀ C : G.ConnectedComponent,
      ((G.induce C.supp).graphPower 2).Colorable (wegnerBound G.maxDegree) := fun C ↦
    (satisfiesWegnerBound_iff_colorable.mp (h C) (hpl.induce C.supp)).mono
      (wegnerBound_mono maxDegree_induce_le)
  let fc : ∀ C : G.ConnectedComponent,
      ((G.induce C.supp).graphPower 2).Coloring (Fin (wegnerBound G.maxDegree)) :=
    fun C ↦ (hcol C).some
  have hfc_eq : ∀ {w : V} {C D : G.ConnectedComponent}, D = C →
      ∀ (hwD : w ∈ D.supp) (hwC : w ∈ C.supp), fc D ⟨w, hwD⟩ = fc C ⟨w, hwC⟩ := by
    rintro w C _ rfl _ _; rfl
  -- Step 2: glue the component colorings and verify validity across distance-two pairs.
  refine ⟨Coloring.mk (fun v ↦ fc (G.connectedComponentMk v)
    ⟨v, by simp [ConnectedComponent.mem_supp_iff]⟩) fun {u v} hadj ↦ ?_⟩
  rw [graphPower_adj] at hadj
  obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hadj.2)
  have hu : u ∈ (G.connectedComponentMk u).supp := by simp [ConnectedComponent.mem_supp_iff]
  have hvu : G.connectedComponentMk v = G.connectedComponentMk u :=
    ConnectedComponent.eq.mpr ⟨p.reverse⟩
  have hv : v ∈ (G.connectedComponentMk u).supp := by simp [ConnectedComponent.mem_supp_iff, hvu]
  have hadjC : ((G.induce (G.connectedComponentMk u).supp).graphPower 2).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    graphPower_adj.mpr ⟨fun hEq ↦ hadj.1 (congrArg Subtype.val hEq),
      (edist_induce_connectedComponent_le hu hv).trans hadj.2⟩
  rw [hfc_eq hvu _ hv]
  exact (fc (G.connectedComponentMk u)).valid hadjC

/-- **Wegner's Conjecture (1977)** (open in general): every finite planar simple graph `G`
satisfies `χ(G^{(2)}) ≤ wegnerBound Δ(G)` (`PaperLib.SimpleGraph.SatisfiesWegnerBound`). -/
@[expose] def WegnerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], SatisfiesWegnerBound G

/-- Definitional expansion of `PaperLib.SimpleGraph.WegnerConjecture`. -/
lemma wegnerConjecture_def :
    WegnerConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], SatisfiesWegnerBound G :=
  rfl

/-- `PaperLib.SimpleGraph.WegnerConjecture` holds if and only if every finite simple graph on an
arbitrary `[Fintype V]` carrier satisfies `PaperLib.SimpleGraph.SatisfiesWegnerBound`. -/
theorem wegnerConjecture_iff_forall_fintype :
    WegnerConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        SatisfiesWegnerBound G :=
  ⟨fun h V _ G _ ↦ by
      classical
      exact (Iso.satisfiesWegnerBound_iff (Iso.map (Fintype.equivFin V) G)).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact (Iso.satisfiesWegnerBound_iff (Iso.map (Equiv.ulift.{u}.symm) G)).mpr (h _)⟩

/-- Upper-bound degree equivalence for `PaperLib.SimpleGraph.WegnerConjecture`. -/
theorem wegnerConjecture_iff_forall_maxDegree_le :
    WegnerConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
        G.IsTopologicallyPlanar → G.maxDegree ≤ Δ →
          (G.graphPower 2).chromaticNumber ≤ (wegnerBound Δ : ℕ) := by
  rw [wegnerConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h V _ G _ Δ hpl hΔ ↦
      (h G hpl).trans (by exact_mod_cast wegnerBound_mono hΔ),
    fun h V _ G _ hpl ↦ h G G.maxDegree hpl le_rfl⟩

/-- `PaperLib.SimpleGraph.WegnerConjecture` holds if and only if it holds for all finite connected
simple graphs. -/
theorem wegnerConjecture_iff_forall_connected :
    WegnerConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → SatisfiesWegnerBound G := by
  rw [wegnerConjecture_iff_forall_fintype.{u}]
  exact ⟨fun h V _ G _ _ ↦ h G, fun h V _ G _ ↦
    satisfiesWegnerBound_of_forall_connectedComponent fun C _ _ ↦
      h (G.induce C.supp) C.connected_toSimpleGraph⟩

end Conjecture

/-! ### 3. Closed-Neighborhood Lower Bounds, Squared-Degree Bounds, and Unconditional Regimes -/

section Unconditional

variable {V : Type*}

private lemma adj_or_exists_common_neighbor_of_graphPower_two_adj {G : SimpleGraph V} {u v : V}
    (h : (G.graphPower 2).Adj u v) :
    G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  rw [graphPower_adj] at h
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) h.2)
  have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ h.2)
  cases p with
  | nil => exact (h.1 rfl).elim
  | @cons _ w _ hadj₁ q =>
    cases q with
    | nil => exact Or.inl hadj₁
    | @cons _ z _ hadj₂ r =>
      cases r with
      | nil => exact Or.inr ⟨w, hadj₁, hadj₂⟩
      | @cons _ _ _ _ _ => simp only [Walk.length_cons] at hlen; omega

/-- In every nonempty finite simple graph `G`, the closed neighborhood of a maximum-degree vertex
forms a `(G.maxDegree + 1)`-clique in `G.graphPower 2`, so
`G.maxDegree + 1 ≤ (G.graphPower 2).cliqueNum`. -/
theorem maxDegree_add_one_le_cliqueNum_graphPower_two [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree + 1 ≤ (G.graphPower 2).cliqueNum := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let S : Finset V := insert v (G.neighborFinset v)
  have hv_notMem : v ∉ G.neighborFinset v := by simp [mem_neighborFinset]
  have hcard : S.card = G.maxDegree + 1 := by
    rw [Finset.card_insert_of_notMem hv_notMem, card_neighborFinset_eq_degree, ← hv, add_comm]
  have hcl : (G.graphPower 2).IsClique (S : Set V) := by
    intro a ha b hb hab
    rw [graphPower_adj]
    refine ⟨hab, ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact (hab rfl).elim
    · exact (edist_eq_one_iff_adj.mpr ((mem_neighborFinset G a b).mp hb')).le.trans
        (by norm_num)
    · exact (edist_eq_one_iff_adj.mpr ((mem_neighborFinset G b a).mp ha').symm).le.trans
        (by norm_num)
    · have hadja : G.Adj a v := ((mem_neighborFinset G v a).mp ha').symm
      have hadjb : G.Adj v b := (mem_neighborFinset G v b).mp hb'
      exact (G.edist_triangle (v := v)).trans
        (by rw [edist_eq_one_iff_adj.mpr hadja, edist_eq_one_iff_adj.mpr hadjb]; norm_num)
  exact hcard ▸ hcl.card_le_cliqueNum

/-- In every nonempty finite simple graph `G`,
`(G.maxDegree + 1 : ℕ) ≤ (G.graphPower 2).chromaticNumber`. -/
theorem maxDegree_add_one_le_chromaticNumber_graphPower_two [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree + 1 : ℕ) ≤ (G.graphPower 2).chromaticNumber := by
  exact (Nat.cast_le.mpr (maxDegree_add_one_le_cliqueNum_graphPower_two G)).trans
    (G.graphPower 2).cliqueNum_le_chromaticNumber

private lemma neighborFinset_graphPower_two_subset {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W)
    [Fintype ((G.graphPower 2).neighborSet v)] :
    (G.graphPower 2).neighborFinset v ⊆
      G.neighborFinset v ∪
        (G.neighborFinset v).biUnion (fun w ↦ (G.neighborFinset w).erase v) := by
  intro u hu
  have hadj2 : (G.graphPower 2).Adj v u := (mem_neighborFinset (G.graphPower 2) v u).mp hu
  rcases adj_or_exists_common_neighbor_of_graphPower_two_adj hadj2 with hadj | ⟨w, hvw, hwu⟩
  · exact Finset.mem_union_left _ ((mem_neighborFinset G v u).mpr hadj)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, (mem_neighborFinset G v w).mpr hvw,
      Finset.mem_erase.mpr ⟨hadj2.ne.symm, (mem_neighborFinset G w u).mpr hwu⟩⟩)

/-- Every finite simple graph `G` satisfies `(G.graphPower 2).maxDegree ≤ G.maxDegree ^ 2`. -/
theorem maxDegree_graphPower_two_le_sq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] :
    (G.graphPower 2).maxDegree ≤ G.maxDegree ^ 2 := by
  classical
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  have hcard := (Finset.card_le_card (@neighborFinset_graphPower_two_subset _ _ _ G _ v
    (Subtype.fintype _))).trans (Finset.card_union_le _ _)
  rcases (G.neighborFinset v).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · exact hcard.trans (by simp [hemp])
  · have hdv := G.degree_le_maxDegree v
    rw [← card_neighborFinset_eq_degree] at hdv
    have hΔpos : 1 ≤ G.maxDegree := (Finset.card_pos.mpr ⟨w₀, hw₀⟩).trans_le hdv
    have hbi : ((G.neighborFinset v).biUnion (fun w ↦ (G.neighborFinset w).erase v)).card ≤
        (G.neighborFinset v).card * (G.maxDegree - 1) :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun w hw ↦ by
        have hvw : v ∈ G.neighborFinset w :=
          (mem_neighborFinset G w v).mpr ((mem_neighborFinset G v w).mp hw).symm
        have hdw := G.degree_le_maxDegree w
        rw [← card_neighborFinset_eq_degree] at hdw
        rw [Finset.card_erase_of_mem hvw]; omega).trans_eq (Finset.sum_const_nat fun _ _ ↦ rfl)
    refine hcard.trans ?_
    calc (G.neighborFinset v).card +
          ((G.neighborFinset v).biUnion (fun w ↦ (G.neighborFinset w).erase v)).card
        ≤ (G.neighborFinset v).card + (G.neighborFinset v).card * (G.maxDegree - 1) :=
          Nat.add_le_add_left hbi _
      _ = (G.neighborFinset v).card * (G.maxDegree - 1 + 1) := by ring
      _ = (G.neighborFinset v).card * G.maxDegree := by rw [Nat.sub_add_cancel hΔpos]
      _ ≤ G.maxDegree * G.maxDegree := Nat.mul_le_mul_right _ hdv
      _ = G.maxDegree ^ 2 := (sq G.maxDegree).symm

/-- Greedy square-coloring bound: `(G.graphPower 2).chromaticNumber ≤ (G.maxDegree ^ 2 + 1 : ℕ)`
for every finite simple graph `G`. -/
theorem chromaticNumber_graphPower_two_le_sq_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.graphPower 2).chromaticNumber ≤ (G.maxDegree ^ 2 + 1 : ℕ) := by
  classical
  have hdeg : (G.graphPower 2).chromaticNumber ≤ ((G.graphPower 2).maxDegree + 1 : ℕ) :=
    (G.graphPower 2).chromaticNumber_le_degeneracy_add_one.trans
      (by exact_mod_cast Nat.add_le_add_right (G.graphPower 2).degeneracy_le_maxDegree 1)
  exact hdeg.trans (Nat.cast_le.mpr (Nat.add_le_add_right (maxDegree_graphPower_two_le_sq G) 1))

/-- Every finite edgeless graph `⊥ : SimpleGraph V` satisfies Wegner's bound unconditionally. -/
theorem satisfiesWegnerBound_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    SatisfiesWegnerBound (⊥ : SimpleGraph V) := by
  rw [satisfiesWegnerBound_iff_colorable]; intro _; rw [graphPower_bot]
  exact Colorable.mono (by have := seven_le_wegnerBound (⊥ : SimpleGraph V).maxDegree; omega)
    ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) fun h ↦ False.elim h⟩

/-- Every finite simple graph with `G.maxDegree ≤ 2` satisfies Wegner's bound unconditionally
(since `(G.graphPower 2).maxDegree ≤ 4`, giving `(G.graphPower 2).chromaticNumber ≤ 5 ≤ 7`). -/
theorem satisfiesWegnerBound_of_maxDegree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : SatisfiesWegnerBound G := fun _ ↦
  (chromaticNumber_graphPower_two_le_sq_add_one G).trans <| by
    rw [wegnerBound_of_le_three (by omega : G.maxDegree ≤ 3)]
    exact_mod_cast (show G.maxDegree ^ 2 + 1 ≤ 7 by nlinarith)

private lemma degree_graphPower_two_le_of_degree_le_one {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {u : W} (hu : G.degree u ≤ 1)
    [Fintype ((G.graphPower 2).neighborSet u)] :
    ((G.graphPower 2).neighborFinset u).card ≤ G.maxDegree := by
  classical
  have hsub := neighborFinset_graphPower_two_subset G u
  rcases (G.neighborFinset u).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · exact (Finset.card_le_card hsub).trans (by simp [hemp])
  · have heq_u : G.neighborFinset u = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv,
      fun z hz ↦ Finset.card_le_one.mp (by rwa [card_neighborFinset_eq_degree]) z hz v hv⟩
    have hvu : u ∈ G.neighborFinset v :=
      (mem_neighborFinset G v u).mpr ((mem_neighborFinset G u v).mp hv).symm
    have hv_not : v ∉ (G.neighborFinset v).erase u := fun h ↦
      G.ne_of_adj ((mem_neighborFinset G v v).mp (Finset.mem_of_mem_erase h)) rfl
    have hsub' : (G.graphPower 2).neighborFinset u ⊆ insert v ((G.neighborFinset v).erase u) := by
      rw [heq_u, Finset.singleton_biUnion, Finset.singleton_union] at hsub; exact hsub
    have hcard_ins : (insert v ((G.neighborFinset v).erase u)).card = G.degree v := by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hvu,
        card_neighborFinset_eq_degree]
      have : 1 ≤ G.degree v :=
        (card_neighborFinset_eq_degree G v) ▸ Finset.card_pos.mpr ⟨u, hvu⟩
      omega
    exact (Finset.card_le_card hsub').trans (hcard_ins.trans_le (G.degree_le_maxDegree v))

private lemma graphPower_two_induce_compl_adj {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {u a b : W} (hu : G.degree u ≤ 1) (ha : a ≠ u) (hb : b ≠ u)
    (hab : (G.graphPower 2).Adj a b) :
    ((G.induce ({u}ᶜ : Set W)).graphPower 2).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine graphPower_adj.mpr ⟨fun hEq ↦ hab.ne (congrArg Subtype.val hEq), ?_⟩
  rcases adj_or_exists_common_neighbor_of_graphPower_two_adj hab with hadj | ⟨z, haz, hzb⟩
  · exact (edist_eq_one_iff_adj.mpr (show (G.induce ({u}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
      hadj)).le.trans (by norm_num)
  · have hzu : z ≠ u := fun hzu_eq ↦ by
      subst hzu_eq
      have h1 : (G.neighborFinset z).card ≤ 1 := by rwa [card_neighborFinset_eq_degree]
      exact hab.ne (Finset.card_le_one.mp h1 a ((mem_neighborFinset G z a).mpr haz.symm) b
        ((mem_neighborFinset G z b).mpr hzb))
    have hadj1 : (G.induce ({u}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨z, hzu⟩ := haz
    have hadj2 : (G.induce ({u}ᶜ : Set W)).Adj ⟨z, hzu⟩ ⟨b, hb⟩ := hzb
    exact ((G.induce ({u}ᶜ : Set W)).edist_triangle (v := ⟨z, hzu⟩)).trans
      (by rw [edist_eq_one_iff_adj.mpr hadj1, edist_eq_one_iff_adj.mpr hadj2]; norm_num)

private lemma colorable_graphPower_two_acyclic_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.IsAcyclic → (G.graphPower 2).Colorable (G.maxDegree + 1)
  | 0, W, _, G, _, hcard, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Coloring.mk isEmptyElim fun {a} _ ↦ isEmptyElim a⟩
  | n + 1, W, _, G, _, hcard, hacyc => by
    classical
    -- Step 1: peel a vertex `u` of degree `≤ 1` and color the square of `G[{u}ᶜ]`.
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u, hu⟩ := hacyc.exists_degree_le_one
    let S : Set W := ({u}ᶜ : Set W)
    have hcardS : Fintype.card S = n := by
      rw [Fintype.card_compl_set]; have : Fintype.card ({u} : Set W) = 1 := Fintype.card_unique
      omega
    obtain ⟨c'⟩ := (colorable_graphPower_two_acyclic_aux n (G.induce S) hcardS
      (hacyc.embedding (Embedding.induce S))).mono (Nat.add_le_add_right maxDegree_induce_le 1)
    -- Step 2: choose an available color `cu` outside the `G^{(2)}`-neighborhood of `u`.
    let N₂ : Finset W := (G.graphPower 2).neighborFinset u
    have hdeg2_u : N₂.card ≤ G.maxDegree := degree_graphPower_two_le_of_degree_le_one G hu
    let used : Finset (Fin (G.maxDegree + 1)) := N₂.attach.image fun w ↦
      c' ⟨w.val, fun hEq ↦ (G.graphPower 2).ne_of_adj
        ((mem_neighborFinset (G.graphPower 2) u w.val).mp w.property) hEq.symm⟩
    have hused_lt : used.card < (Finset.univ : Finset (Fin (G.maxDegree + 1))).card := by
      rw [Finset.card_fin]
      exact (Finset.card_image_le.trans
        (by rw [Finset.card_attach]; exact hdeg2_u)).trans_lt (Nat.lt_succ_self _)
    obtain ⟨cu, _, hcu⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    -- Step 3: extend `c'` to `u` and verify properness on `G.graphPower 2`.
    refine ⟨Coloring.mk (fun x ↦ if hx : x = u then cu else c' ⟨x, hx⟩) fun {a b} hab ↦ ?_⟩
    by_cases ha : a = u <;> by_cases hb : b = u
    · exact (hab.ne (ha.trans hb.symm)).elim
    · subst ha; simp only [↓reduceDIte, hb, ne_eq]; intro hEq
      exact hcu (Finset.mem_image.mpr
        ⟨⟨b, (mem_neighborFinset (G.graphPower 2) a b).mpr hab⟩, Finset.mem_attach _ _, hEq.symm⟩)
    · subst hb; simp only [ha, ↓reduceDIte, ne_eq]; intro hEq
      exact hcu (Finset.mem_image.mpr
        ⟨⟨a, (mem_neighborFinset (G.graphPower 2) b a).mpr hab.symm⟩, Finset.mem_attach _ _, hEq⟩)
    · simp only [ha, hb, ↓reduceDIte]
      exact c'.valid (graphPower_two_induce_compl_adj G hu ha hb hab)

/-- Every finite acyclic simple graph (forest) `G` satisfies
`(G.graphPower 2).chromaticNumber ≤ (G.maxDegree + 1 : ℕ)`. -/
theorem IsAcyclic.chromaticNumber_graphPower_two_le_maxDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    (G.graphPower 2).chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_graphPower_two_acyclic_aux (Fintype.card V) G rfl hG)

/-- Every finite acyclic simple graph (forest) satisfies Wegner's bound unconditionally. -/
theorem IsAcyclic.satisfiesWegnerBound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : SatisfiesWegnerBound G :=
  fun _ ↦ (IsAcyclic.chromaticNumber_graphPower_two_le_maxDegree_add_one hG).trans
    (Nat.cast_le.mpr (add_one_le_wegnerBound G.maxDegree))

end Unconditional

/-! ### 4. Concrete Planar Models and Non-Planar Hypothesis Sharpness -/

section Witnesses

/-- The distance-`2` square of the `5`-cycle `cycleGraph 5` is the complete graph
`completeGraph (Fin 5)`. -/
theorem graphPower_two_cycleGraph_five :
    (cycleGraph 5).graphPower 2 = completeGraph (Fin 5) := by
  ext u v
  rw [graphPower_cycleGraph_adj, completeGraph_eq_top, top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  revert u v hne; decide

/-- The square of `cycleGraph 5` has chromatic number `5`. -/
theorem chromaticNumber_graphPower_two_cycleGraph_five :
    ((cycleGraph 5).graphPower 2).chromaticNumber = 5 := by
  rw [graphPower_two_cycleGraph_five, completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin]
  rfl

/-- Although `cycleGraph 5` is topologically planar
(`SimpleGraph.isTopologicallyPlanar_cycleGraph`), its square
`(cycleGraph 5).graphPower 2 = completeGraph (Fin 5)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_graphPower_two_cycleGraph_five :
    ¬ ((cycleGraph 5).graphPower 2).IsTopologicallyPlanar := by
  rw [graphPower_two_cycleGraph_five]
  exact not_isTopologicallyPlanar_completeGraph_fin5

/-- The `5`-cycle `cycleGraph 5` (`Δ = 2`, `(C_5)^2 = K_5`, `χ((C_5)^2) = 5 ≤ 7`) satisfies
Wegner's bound. -/
theorem satisfiesWegnerBound_cycleGraph_five : SatisfiesWegnerBound (cycleGraph 5) :=
  satisfiesWegnerBound_of_maxDegree_le_two (by rw [_root_.SimpleGraph.maxDegree_cycleGraph_five])

/-- The distance-`2` square of `completeGraph (Fin 4)` is `completeGraph (Fin 4)`. -/
theorem graphPower_two_completeGraph_fin4 :
    (completeGraph (Fin 4)).graphPower 2 = completeGraph (Fin 4) := by
  simpa only [completeGraph_eq_top] using graphPower_top (V := Fin 4) one_le_two

/-- `completeGraph (Fin 4)` has maximum degree `3`. -/
theorem maxDegree_completeGraph_fin4 : (completeGraph (Fin 4)).maxDegree = 3 := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; revert v; decide
  exact hreg.maxDegree_eq

/-- The square of `completeGraph (Fin 4)` has chromatic number `4`. -/
theorem chromaticNumber_graphPower_two_completeGraph_fin4 :
    ((completeGraph (Fin 4)).graphPower 2).chromaticNumber = 4 := by
  rw [graphPower_two_completeGraph_fin4, completeGraph_eq_top, chromaticNumber_top,
    Fintype.card_fin]
  rfl

/-- `completeGraph (Fin 4)` (`Δ = 3`, `(K_4)^2 = K_4`, `χ((K_4)^2) = 4 ≤ 7`) satisfies Wegner's
bound. -/
theorem satisfiesWegnerBound_completeGraph_fin4 :
    SatisfiesWegnerBound (completeGraph (Fin 4)) := by
  rw [satisfiesWegnerBound_iff, chromaticNumber_graphPower_two_completeGraph_fin4,
    maxDegree_completeGraph_fin4, wegnerBound_of_le_three le_rfl]
  intro _
  norm_num

/-- For any two nonempty vertex types `α` and `β`, the distance-`2` square of the complete
bipartite graph `completeBipartiteGraph α β` is the complete graph `⊤`. -/
theorem graphPower_two_completeBipartiteGraph (α β : Type*) [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).graphPower 2 = ⊤ := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  ext u v
  rw [graphPower_adj, top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  cases u with
  | inl a₁ =>
    cases v with
    | inl a₂ =>
      have h1 : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₀) := Or.inl ⟨rfl, rfl⟩
      have h2 : (completeBipartiteGraph α β).Adj (Sum.inr b₀) (Sum.inl a₂) := Or.inr ⟨rfl, rfl⟩
      exact ((completeBipartiteGraph α β).edist_triangle (v := Sum.inr b₀)).trans
        (by rw [edist_eq_one_iff_adj.mpr h1, edist_eq_one_iff_adj.mpr h2]; norm_num)
    | inr b₂ =>
      have h1 : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₂) := Or.inl ⟨rfl, rfl⟩
      exact (edist_eq_one_iff_adj.mpr h1).le.trans (by norm_num)
  | inr b₁ =>
    cases v with
    | inl a₂ =>
      have h1 : (completeBipartiteGraph α β).Adj (Sum.inr b₁) (Sum.inl a₂) := Or.inr ⟨rfl, rfl⟩
      exact (edist_eq_one_iff_adj.mpr h1).le.trans (by norm_num)
    | inr b₂ =>
      have h1 : (completeBipartiteGraph α β).Adj (Sum.inr b₁) (Sum.inl a₀) := Or.inr ⟨rfl, rfl⟩
      have h2 : (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b₂) := Or.inl ⟨rfl, rfl⟩
      exact ((completeBipartiteGraph α β).edist_triangle (v := Sum.inl a₀)).trans
        (by rw [edist_eq_one_iff_adj.mpr h1, edist_eq_one_iff_adj.mpr h2]; norm_num)

/-- For `1 ≤ n`, the balanced complete bipartite graph `completeBipartiteGraph (Fin n) (Fin n)`
is `n`-regular and hence has maximum degree `n`. -/
theorem maxDegree_completeBipartiteGraph_fin_self (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).maxDegree = n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hreg : (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    cases v with
    | inl a =>
      have heq : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inl a) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext w; cases w <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
      rw [heq, Finset.card_map, Finset.card_fin]
    | inr b =>
      have heq : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inr b) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext w; cases w <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
      rw [heq, Finset.card_map, Finset.card_fin]
  exact hreg.maxDegree_eq

/-- Sharpness of `SimpleGraph.IsTopologicallyPlanar` in
`PaperLib.SimpleGraph.SatisfiesWegnerBound`: the non-planar complete bipartite graph
`completeBipartiteGraph (Fin 6) (Fin 6)` (`K_{6,6}`) has maximum degree `6` and
`wegnerBound 6 = 11`, whereas its square is `K_{12}` with chromatic number `12 > 11`. -/
theorem not_chromaticNumber_graphPower_two_le_wegnerBound_k66
    (G : SimpleGraph (Fin 6 ⊕ Fin 6)) [DecidableRel G.Adj]
    (hG : G = completeBipartiteGraph (Fin 6) (Fin 6)) :
    ¬ ((G.graphPower 2).chromaticNumber ≤ (wegnerBound G.maxDegree : ℕ)) := by
  subst hG
  rw [graphPower_two_completeBipartiteGraph, chromaticNumber_top,
    maxDegree_completeBipartiteGraph_fin_self 6 (by omega : 1 ≤ 6),
    wegnerBound_of_four_le_le_seven (by omega) (by omega)]
  have hcard : Fintype.card (Fin 6 ⊕ Fin 6) = 12 := by simp
  rw [hcard]
  intro h
  have hle : 12 ≤ 6 + 5 := by exact_mod_cast h
  omega

end Witnesses

end PaperLib.SimpleGraph
