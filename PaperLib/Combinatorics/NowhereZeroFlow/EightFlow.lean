/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.NowhereZeroFlow.SixFlow
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.LineGraph

/-!
# Jaeger's 8-Flow Theorem, Tait–Tutte Cubic 4-Flows, and Tutte's 4-Flow Conjecture

This module proves **Jaeger's 8-Flow Theorem** (1979) in integer `8`-flow and `(Fin 3 → ZMod 2)`
group-flow forms, provides `SimpleGraph` bridges for group-flow order invariance and nowhere-zero
`6`- and `8`-flows, establishes the **Tait–Tutte equivalence** between proper `3`-edge-colorings
and nowhere-zero `(ZMod 2 × ZMod 2)`-flows (and integer `4`-flows) on finite `3`-regular graphs,
states **Tutte's 4-Flow Conjecture** (`SimpleGraph.TutteFourFlowConjecture`) together with its
universe-polymorphic eliminator and `2`-edge-connected component reduction, and proves concrete
positive (`K₄`) and sharpness (`SimpleGraph.petersenGraph`) witnesses under standard Lean axioms.

## Main declarations

* `Graph.Orientation.exists_isIntKFlow_eight_of_forall_not_isBridge`,
  `Graph.exists_isIntKFlow_eight_of_forall_not_isBridge`,
  `Graph.Orientation.exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge`,
  `Graph.exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge`: **Jaeger's 8-Flow
  Theorem** on finite bridgeless multigraphs.
* `SimpleGraph.exists_isNowhereZeroFlow_iff_of_card_eq`,
  `SimpleGraph.exists_isNowhereZeroFlow_iff_exists_isIntKFlow`,
  `SimpleGraph.exists_isIntKFlow_six_of_forall_not_isBridge`,
  `SimpleGraph.exists_isIntKFlow_eight_of_forall_not_isBridge`,
  `SimpleGraph.exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge`: `SimpleGraph`
  flow bridges (along with `IsEdgeConnected 2` specializations).
* `Graph.Orientation.nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein`,
  `Graph.nonempty_edgeColoring_fin3_iff_exists_isIntKFlow_four`,
  `SimpleGraph.nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four`,
  `SimpleGraph.nonempty_edgeColoring_fin3_iff_exists_isIntKFlow_four`: **Tait–Tutte theorem**.
* `SimpleGraph.TutteFourFlowConjecture`,
  `SimpleGraph.TutteFourFlowConjecture.exists_isIntKFlow_four`,
  `SimpleGraph.tutteFourFlowConjecture_iff_forall_isEdgeConnected_two`: **Tutte's 4-Flow
  Conjecture** and `2`-edge-connected component reduction.
* `SimpleGraph.exists_isIntKFlow_four_completeGraph_fin4`,
  `SimpleGraph.isEdgeConnected_three_petersenGraph`, `SimpleGraph.edgeConnectivity_petersenGraph`,
  `SimpleGraph.not_exists_isIntKFlow_four_petersenGraph`,
  `SimpleGraph.petersenGraph_tutteFourFlow_obstruction`: `K₄` and Petersen graph witnesses.

## References

* F. Jaeger, *Flows and generalized coloring theorems in graphs*, J. Combin. Theory Ser. B **26**
  (1979), 205–216; P. D. Seymour, *Nowhere-zero 6-flows*, ibid. **30** (1981), 130–135; W. T.
  Tutte, *On the algebraic theory of graph colorings*, J. Combin. Theory **1** (1966), 15–50.
* János Barát, Zoltán L. Blázsik, *Improved upper bound on the Frank number of
  $3$-edge-connected graphs*, arXiv:2305.19050 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

universe u v w w'

/-! ### 1. Jaeger's 8-Flow Theorem on Multigraphs -/

namespace Graph

section EightFlow

variable {α : Type u} {β : Type v}

namespace Orientation

/-- **Jaeger's 8-Flow Theorem (orientation-indexed)**: every finite bridgeless multigraph admits a
nowhere-zero integer `8`-flow under every orientation. -/
theorem exists_isIntKFlow_eight_of_forall_not_isBridge {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (hbr : ∀ e, ¬ G.IsBridge e) : ∃ F : E(G) → ℤ, o.IsIntKFlow 8 F :=
  let ⟨F, hF⟩ := o.exists_isIntKFlow_six_of_forall_not_isBridge hbr
  ⟨F, o.isIntKFlow_mono (by decide : 6 ≤ 8) hF⟩

/-- **Jaeger's `(ℤ/2ℤ)³`-Flow Theorem (orientation-indexed)**: every finite bridgeless multigraph
admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow under every orientation. -/
theorem exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ f : E(G) → Fin 3 → ZMod 2, o.IsNowhereZeroFlow f :=
  (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by decide : 2 ≤ 8)
    (by decide : Fintype.card (Fin 3 → ZMod 2) = 8)).mpr
    (o.exists_isIntKFlow_eight_of_forall_not_isBridge hbr)

end Orientation

/-- **Jaeger's 8-Flow Theorem**: every finite bridgeless multigraph admits an orientation and a
nowhere-zero integer `8`-flow. -/
theorem exists_isIntKFlow_eight_of_forall_not_isBridge (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) : ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 8 F :=
  ⟨Orientation.ofEdgeEnds G,
    (Orientation.ofEdgeEnds G).exists_isIntKFlow_eight_of_forall_not_isBridge hbr⟩

/-- **Jaeger's `(ℤ/2ℤ)³`-Flow Theorem**: every finite bridgeless multigraph admits an orientation
and a nowhere-zero `(Fin 3 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ (o : G.Orientation) (f : E(G) → Fin 3 → ZMod 2), o.IsNowhereZeroFlow f :=
  ⟨Orientation.ofEdgeEnds G,
    (Orientation.ofEdgeEnds G).exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge
      hbr⟩

end EightFlow

/-! ### 2. Tait–Tutte Cubic 3-Edge-Coloring Equivalence on Multigraphs -/

section TaitTutteGraph

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace EdgeColoring

end EdgeColoring

private def kleinToFin3 (x : ZMod 2 × ZMod 2) : Fin 3 :=
  if x = (1, 0) then 0 else if x = (0, 1) then 1 else 2

private def fin3ToKlein : Fin 3 → {x : ZMod 2 × ZMod 2 // x ≠ 0}
  | 0 => ⟨(1, 0), by decide⟩ | 1 => ⟨(0, 1), by decide⟩ | 2 => ⟨(1, 1), by decide⟩

private lemma fin3ToKlein_kleinToFin3 :
    ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → (fin3ToKlein (kleinToFin3 x)).val = x := by decide

private lemma klein_neg_eq_self : ∀ x : ZMod 2 × ZMod 2, -x = x := by decide

private lemma klein_add_self : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide

private lemma outwardVal_klein_eq_of_inc [G.Loopless] (o : G.Orientation)
    (f : E(G) → ZMod 2 × ZMod 2) {v : V(G)} {e : E(G)} (hinc : G.Inc e.val v.val) :
    o.outwardVal f v e = f e := by
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt _ _ ((o.tail_eq_head_iff_isLoopAt e).mp h)
  obtain ⟨w, hlink⟩ := hinc
  rcases Sym2.mem_iff.mp ((hlink.isLink_iff_sym2_eq.mp
      (o.isLink e)) ▸ Sym2.mem_mk_left v.val w) with
    h | h
  · exact Subtype.ext h ▸ o.outwardVal_eq_of_tail f rfl hne.symm
  · rw [Subtype.ext h, o.outwardVal_eq_of_head f hne rfl, klein_neg_eq_self]

private lemma isFlow_klein_iff [G.Loopless] [Fintype E(G)] (o : G.Orientation)
    (f : E(G) → ZMod 2 × ZMod 2) :
    o.IsFlow f ↔ ∀ v : V(G), by classical exact (∑ e : E(G) with G.Inc e.val v.val, f e) = 0 := by
  classical
  rw [o.isFlow_iff_sum_outwardVal_inc_eq_zero]
  exact forall_congr' fun v ↦ by
    rw [Finset.sum_congr rfl fun e he ↦
      outwardVal_klein_eq_of_inc o f (Finset.mem_filter.mp he).2]

namespace Orientation

/-- **Tait–Tutte Theorem (orientation-indexed multigraph form)**: for any finite loopless
`3`-regular multigraph `G` and orientation `o`, `G` admits a proper `3`-edge-coloring iff `(G, o)`
admits a nowhere-zero `(ZMod 2 × ZMod 2)`-flow. -/
theorem nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein [G.Loopless]
    [Finite E(G)] (o : G.Orientation) (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.EdgeColoring (Fin 3)) ↔
      ∃ f : E(G) → ZMod 2 × ZMod 2, o.IsNowhereZeroFlow f := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have card_inc (v : V(G)) : (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val).card = 3 := by
    have heq : (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val) = G.incidentEdges {v} := by
      ext e; simp [Graph.mem_incidentEdges]
    rw [heq, G.card_incidentEdges_singleton v, hreg.incidenceCount_eq v.property]
  constructor
  · rintro ⟨c⟩
    let f : E(G) → ZMod 2 × ZMod 2 := fun e ↦ (fin3ToKlein (c e)).val
    refine ⟨f, (o.isNowhereZeroFlow_def f).mpr ⟨(isFlow_klein_iff o f).mpr fun v ↦ ?_,
      fun e ↦ (fin3ToKlein (c e)).property⟩⟩
    let I : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val
    have hinj : Set.InjOn c (I : Set E(G)) := fun e₁ he₁ e₂ he₂ hc ↦
      by_contra fun hne ↦ c.ne_of_inc hne (Finset.mem_filter.mp he₁).2
        (Finset.mem_filter.mp he₂).2 hc
    have himg : I.image c = (Finset.univ : Finset (Fin 3)) :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, card_inc v]; decide)
    change (∑ e ∈ I, (fin3ToKlein (c e)).val) = 0
    rw [← Finset.sum_image (f := fun i ↦ (fin3ToKlein i).val) hinj, himg]; decide
  · rintro ⟨f, hf⟩
    obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
    refine ⟨EdgeColoring.mk (fun e ↦ kleinToFin3 (f e)) fun e₁ e₂ x hne hi₁ hi₂ hc ↦ ?_⟩
    have hfeq : f e₁ = f e₂ := by
      rw [← fin3ToKlein_kleinToFin3 (f e₁) (hnz e₁), hc, fin3ToKlein_kleinToFin3 (f e₂) (hnz e₂)]
    let v : V(G) := ⟨x, hi₁.choose_spec.left_mem⟩
    let I : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val
    have he₁ : e₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
    have he₂ : e₂ ∈ I.erase e₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩⟩
    obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem he₂, Finset.card_erase_of_mem he₁, card_inc v])
    have hsum0 : (∑ e ∈ I, f e) = 0 := (isFlow_klein_iff o f).mp hflow v
    rw [← Finset.add_sum_erase _ _ he₁, ← Finset.add_sum_erase _ _ he₂, he₃_eq,
      Finset.sum_singleton, hfeq, ← add_assoc, klein_add_self, zero_add] at hsum0
    exact hnz e₃ hsum0

end Orientation

/-- **Tait–Tutte Theorem (multigraph `(ZMod 2 × ZMod 2)`-flow form)**: a finite loopless
`3`-regular multigraph `G` is properly `3`-edge-colorable iff `G` admits a nowhere-zero
`(ZMod 2 × ZMod 2)`-flow. -/
theorem nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein [G.Loopless] [Finite E(G)]
    (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.EdgeColoring (Fin 3)) ↔
      ∃ (o : G.Orientation) (f : E(G) → ZMod 2 × ZMod 2), o.IsNowhereZeroFlow f :=
  ⟨fun hc ↦ ⟨Orientation.ofEdgeEnds G,
    ((Orientation.ofEdgeEnds G).nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein
      hreg).mp hc⟩,
   fun ⟨o, f, hf⟩ ↦
    (o.nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein hreg).mpr ⟨f, hf⟩⟩

/-- **Tait–Tutte Theorem (multigraph integer `4`-flow form)**: a finite loopless `3`-regular
multigraph `G` is properly `3`-edge-colorable iff `G` admits a nowhere-zero integer `4`-flow. -/
theorem nonempty_edgeColoring_fin3_iff_exists_isIntKFlow_four [G.Loopless] [Finite V(G)]
    [Finite E(G)] (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.EdgeColoring (Fin 3)) ↔ ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 4 F :=
  (G.nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein hreg).trans
    (G.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by decide : 2 ≤ 4)
      (by decide : Fintype.card (ZMod 2 × ZMod 2) = 4))

end TaitTutteGraph

end Graph

/-! ### 3. `SimpleGraph` Flow Bridges and Tait–Tutte Equivalence -/

namespace SimpleGraph

section FlowBridges

variable {V : Type u}

private lemma forall_not_isBridge_ofSimpleGraph {G : SimpleGraph V}
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : ∀ e, ¬ (Graph.ofSimpleGraph G).IsBridge e :=
  fun e hb ↦ let ⟨he, hbe⟩ := (Graph.isBridge_ofSimpleGraph_iff (H := G)).mp hb; hbr e he hbe

/-- **Tutte's Group-Flow Order Invariance on `SimpleGraph`**. -/
theorem exists_isNowhereZeroFlow_iff_of_card_eq [Finite V] (G : SimpleGraph V)
    {A : Type w} [AddCommGroup A] [Fintype A] {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → A),
      o.IsNowhereZeroFlow f) ↔
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (g : E(Graph.ofSimpleGraph G) → B),
      o.IsNowhereZeroFlow g) :=
  (Graph.ofSimpleGraph G).exists_isNowhereZeroFlow_iff_of_card_eq hcard

/-- **Tutte's Group-Flow / Integer `k`-Flow Equivalence on `SimpleGraph`**. -/
theorem exists_isNowhereZeroFlow_iff_exists_isIntKFlow [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) {A : Type w} [AddCommGroup A] [Fintype A] (hcard : Fintype.card A = k) :
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → A),
      o.IsNowhereZeroFlow f) ↔
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow k F) :=
  (Graph.ofSimpleGraph G).exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard

/-- **Seymour's 6-Flow Theorem on `SimpleGraph`**: every finite simple graph `G` with no bridge
edge (`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`) admits a nowhere-zero integer `6`-flow. -/
theorem exists_isIntKFlow_six_of_forall_not_isBridge [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 6 F :=
  (Graph.ofSimpleGraph G).exists_isIntKFlow_six_of_forall_not_isBridge
    (forall_not_isBridge_ofSimpleGraph hbr)

/-- Every finite `2`-edge-connected simple graph admits a nowhere-zero integer `6`-flow. -/
theorem exists_isIntKFlow_six_of_isEdgeConnected_two [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 2) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 6 F :=
  G.exists_isIntKFlow_six_of_forall_not_isBridge fun e _ ↦
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp hG e

/-- **Jaeger's 8-Flow Theorem on `SimpleGraph`**: every finite simple graph `G` with no bridge
edge (`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`) admits a nowhere-zero integer `8`-flow. -/
theorem exists_isIntKFlow_eight_of_forall_not_isBridge [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 8 F :=
  (Graph.ofSimpleGraph G).exists_isIntKFlow_eight_of_forall_not_isBridge
    (forall_not_isBridge_ofSimpleGraph hbr)

/-- Every finite `2`-edge-connected simple graph admits a nowhere-zero integer `8`-flow. -/
theorem exists_isIntKFlow_eight_of_isEdgeConnected_two [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 2) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 8 F :=
  G.exists_isIntKFlow_eight_of_forall_not_isBridge fun e _ ↦
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp hG e

/-- **Jaeger's `(ℤ/2ℤ)³`-Flow Theorem on `SimpleGraph`**: every finite simple graph `G` with no
bridge edge (`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`) admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge [Finite V]
    (G : SimpleGraph V) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation)
      (f : E(Graph.ofSimpleGraph G) → Fin 3 → ZMod 2), o.IsNowhereZeroFlow f :=
  (Graph.ofSimpleGraph G).exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge
    (forall_not_isBridge_ofSimpleGraph hbr)

/-- Every finite `2`-edge-connected simple graph admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin_three_zmod2_of_isEdgeConnected_two [Finite V]
    (G : SimpleGraph V) (hG : G.IsEdgeConnected 2) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation)
      (f : E(Graph.ofSimpleGraph G) → Fin 3 → ZMod 2), o.IsNowhereZeroFlow f :=
  G.exists_isNowhereZeroFlow_fin_three_zmod2_of_forall_not_isBridge fun e _ ↦
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp hG e

/-- Equivalence between `Graph.EdgeColoring` on `Graph.ofSimpleGraph G` and proper vertex
colorings of `G.lineGraph`. -/
theorem nonempty_edgeColoring_iff_nonempty_lineGraph_coloring (G : SimpleGraph V) (C : Type w) :
    Nonempty ((Graph.ofSimpleGraph G).EdgeColoring C) ↔ Nonempty (G.lineGraph.Coloring C) :=
  let iso := Graph.lineGraphOfSimpleGraphIso G
  ⟨fun ⟨c⟩ ↦ ⟨c.comp iso.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp iso.toHom⟩⟩

/-- **Tait–Tutte Theorem on `SimpleGraph` (`(ZMod 2 × ZMod 2)`-flow form)**. -/
theorem nonempty_lineGraph_coloring_fin3_iff_exists_isNowhereZeroFlow_klein [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.lineGraph.Coloring (Fin 3)) ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation)
        (f : E(Graph.ofSimpleGraph G) → ZMod 2 × ZMod 2), o.IsNowhereZeroFlow f :=
  (G.nonempty_edgeColoring_iff_nonempty_lineGraph_coloring (Fin 3)).symm.trans
    ((Graph.ofSimpleGraph G).nonempty_edgeColoring_fin3_iff_exists_isNowhereZeroFlow_klein
      (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg))

/-- **Tait–Tutte Theorem on `SimpleGraph` (line-graph `3`-coloring / integer `4`-flow form)**. -/
theorem nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.lineGraph.Coloring (Fin 3)) ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow 4 F :=
  (G.nonempty_lineGraph_coloring_fin3_iff_exists_isNowhereZeroFlow_klein hreg).trans
    (G.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by decide : 2 ≤ 4)
      (by decide : Fintype.card (ZMod 2 × ZMod 2) = 4))

/-- **Tait–Tutte Theorem on `SimpleGraph` (`Graph.EdgeColoring` / integer `4`-flow form)**. -/
theorem nonempty_edgeColoring_fin3_iff_exists_isIntKFlow_four [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    Nonempty ((Graph.ofSimpleGraph G).EdgeColoring (Fin 3)) ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow 4 F :=
  (G.nonempty_edgeColoring_iff_nonempty_lineGraph_coloring (Fin 3)).trans
    (G.nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four hreg)

end FlowBridges

/-! ### 4. Tutte's 4-Flow Conjecture and `2`-Edge-Connected Component Reduction -/

section TutteFourFlow

/-- **Tutte's 4-Flow Conjecture** (W. T. Tutte, 1966): every finite bridgeless simple graph
(`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`) with no Petersen graph minor (`¬ IsMinor petersenGraph G`)
admits an orientation and a nowhere-zero integer `4`-flow on `Graph.ofSimpleGraph G`. -/
def TutteFourFlowConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) → ¬ IsMinor petersenGraph G →
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow 4 F

/-- Definitional equality for `SimpleGraph.TutteFourFlowConjecture`. -/
theorem tutteFourFlowConjecture_def :
    TutteFourFlowConjecture =
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) → ¬ IsMinor petersenGraph G →
          ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
            o.IsIntKFlow 4 F := by rfl

@[simp, grind =]
theorem tutteFourFlowConjecture_iff :
    TutteFourFlowConjecture ↔
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) → ¬ IsMinor petersenGraph G →
          ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
            o.IsIntKFlow 4 F := Iff.rfl

private def ofSimpleGraphIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : (Graph.ofSimpleGraph G).Iso (Graph.ofSimpleGraph H) where
  vertexEquiv :=
    ⟨fun v ↦ ⟨φ v.val, trivial⟩, fun w ↦ ⟨φ.symm w.val, trivial⟩,
      fun v ↦ Subtype.ext (φ.symm_apply_apply v.val), fun w ↦ Subtype.ext
          (φ.apply_symm_apply w.val)⟩
  edgeEquiv :=
    ⟨fun ⟨e, he⟩ ↦ ⟨e.map φ, Sym2.ind (fun _ _ h ↦ φ.map_rel_iff.mpr h) e he⟩,
      fun ⟨e, he⟩ ↦ ⟨e.map φ.symm, Sym2.ind (fun _ _ h ↦ φ.symm.map_rel_iff.mpr h) e he⟩,
      fun e ↦ Subtype.ext (by simp [Sym2.map_map]),
      fun e ↦ Subtype.ext (by simp [Sym2.map_map])⟩
  map_isLink_iff := fun ⟨e, he⟩ x y ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hinj := (Sym2.map.injective φ.injective).eq_iff (a := s(a, b)) (b := s(x.val, y.val))
    exact ⟨fun ⟨h, _⟩ ↦ ⟨hinj.mp h, he⟩, fun ⟨h, _⟩ ↦ ⟨hinj.mpr h, φ.map_rel_iff.mpr he⟩⟩

private lemma isEdgeConnected_two_induce_supp {V : Type u} {G : SimpleGraph V}
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (C : G.ConnectedComponent) :
    (G.induce C.supp).IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge]
  intro e; induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.isBridge_iff, not_not]
  obtain ⟨q⟩ : (G.deleteEdges {s(x.val, y.val)}).Reachable x.val y.val := by
    by_cases hadj : G.Adj x.val y.val
    · exact not_not.mp (SimpleGraph.isBridge_iff.not.mp (hbr s(x.val, y.val) hadj))
    · obtain ⟨p⟩ := ConnectedComponent.exact (x.property.trans y.property.symm)
      exact ⟨p.transfer _ fun d hd ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨p.edges_subset_edgeSet hd, fun h ↦ ?_⟩
        have hs : s(x.val, y.val) ∈ G.edgeSet :=
          Set.mem_singleton_iff.mp h ▸ p.edges_subset_edgeSet hd
        exact hadj (G.mem_edgeSet.mp hs)⟩
  have hsupp : ∀ z ∈ q.support, z ∈ C.supp := fun z hz ↦ by
    classical exact (ConnectedComponent.eq.mpr
      ⟨(q.takeUntil z hz).mapLe (G.deleteEdges_le _)⟩).symm.trans x.property
  have hle : (G.deleteEdges {s(x.val, y.val)}).induce C.supp ≤
      (G.induce C.supp).deleteEdges {s(x, y)} := fun a b hab ↦ by
    change (G.deleteEdges {s(x.val, y.val)}).Adj a.val b.val at hab
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab ⊢
    exact ⟨hab.1, fun h ↦ hab.2 (by simpa [Sym2.eq_iff, Subtype.ext_iff] using h)⟩
  exact ⟨(q.induce C.supp hsupp).mapLe hle⟩

private lemma exists_isIntKFlow_four_of_components {V : Type u} [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (hmin : ¬ IsMinor petersenGraph G)
    (hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsEdgeConnected 2 →
      ¬ IsMinor petersenGraph (G.induce C.supp) →
      ∃ (o : (Graph.ofSimpleGraph (G.induce C.supp)).Orientation)
        (F : E(Graph.ofSimpleGraph (G.induce C.supp)) → ℤ), o.IsIntKFlow 4 F) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 4 F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  choose oC fC hfC using fun C : G.ConnectedComponent ↦
    ((G.induce C.supp).exists_isNowhereZeroFlow_iff_exists_isIntKFlow (A := ZMod 2 × ZMod 2)
      (by decide : 2 ≤ 4) (by decide)).mpr
      (hcomp C (isEdgeConnected_two_induce_supp hbr C)
        fun hm ↦ hmin (hm.trans (isMinor_induce G C.supp)))
  have hex (e : E(Graph.ofSimpleGraph G)) :
      ∃ (C : G.ConnectedComponent) (e' : E(Graph.ofSimpleGraph (G.induce C.supp))),
        e'.val.map Subtype.val = e.val := by
    rcases e with ⟨d, hd⟩; induction d using Sym2.ind with | _ x y =>
    exact ⟨G.connectedComponentMk x,
      ⟨s(⟨x, rfl⟩, ⟨y, ConnectedComponent.eq.mpr hd.symm.reachable⟩), hd⟩, rfl⟩
  let o := Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)
  let f : E(Graph.ofSimpleGraph G) → ZMod 2 × ZMod 2 :=
    fun e ↦ fC (hex e).choose (hex e).choose_spec.choose
  have hflow : o.IsFlow f := by
    rw [Graph.isFlow_klein_iff]; intro v
    let C := G.connectedComponentMk v.val
    let _ : Fintype E(Graph.ofSimpleGraph (G.induce C.supp)) := Fintype.ofFinite _
    have hsumC := (Graph.isFlow_klein_iff (oC C) (fC C)).mp
      (((oC C).isNowhereZeroFlow_def (fC C)).mp (hfC C)).1 ⟨⟨v.val, rfl⟩, trivial⟩
    let ι : E(Graph.ofSimpleGraph (G.induce C.supp)) → E(Graph.ofSimpleGraph G) :=
      fun ⟨e', he'⟩ ↦ ⟨e'.map Subtype.val, Sym2.ind (fun _ _ h ↦ h) e' he'⟩
    have hinj : Function.Injective ι := fun ⟨a, _⟩ ⟨b, _⟩ h ↦
      Subtype.ext ((Sym2.map.injective Subtype.val_injective) (congrArg Subtype.val h))
    let S₁ := Finset.univ.filter fun e : E(Graph.ofSimpleGraph G) ↦
      (Graph.ofSimpleGraph G).Inc e.val v.val
    let S₂ := Finset.univ.filter fun e' : E(Graph.ofSimpleGraph (G.induce C.supp)) ↦
      (Graph.ofSimpleGraph (G.induce C.supp)).Inc e'.val ⟨v.val, rfl⟩
    have himg : S₂.image ι = S₁ := by
      ext ⟨d, hd⟩
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Graph.inc_ofSimpleGraph]
      refine ⟨fun ⟨⟨e', _⟩, ⟨_, hv'⟩, hι⟩ ↦ ⟨hd, ?_⟩, fun ⟨_, hvd⟩ ↦ ?_⟩
      · have hd_eq : e'.map Subtype.val = d := congrArg Subtype.val hι
        rw [← hd_eq]
        exact Sym2.mem_map.mpr ⟨⟨v.val, rfl⟩, hv', rfl⟩
      · induction d using Sym2.ind with | _ a b =>
        have ha : a ∈ C.supp := (Sym2.mem_iff.mp hvd).elim (fun h ↦ h ▸ rfl)
          fun h ↦ ConnectedComponent.eq.mpr (h ▸ hd.reachable)
        have hb : b ∈ C.supp := (Sym2.mem_iff.mp hvd).elim
          (fun h ↦ ConnectedComponent.eq.mpr (h ▸ hd.symm.reachable)) fun h ↦ h ▸ rfl
        refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hd⟩, ⟨hd, ?_⟩, rfl⟩
        rcases Sym2.mem_iff.mp hvd with rfl | rfl <;> simp
    have hval : ∀ e' ∈ S₂, f (ι e') = fC C e' := fun e' _ ↦ by
      have hm : (hex (ι e')).choose_spec.choose.val.map Subtype.val = e'.val.map Subtype.val :=
        (hex (ι e')).choose_spec.choose_spec
      change fC (hex (ι e')).choose (hex (ι e')).choose_spec.choose = fC C e'
      generalize (hex (ι e')).choose = C₁, (hex (ι e')).choose_spec.choose = e'₁ at hm ⊢
      have hC : C₁ = C := by
        rcases e'₁ with ⟨d₁, _⟩; rcases e' with ⟨d₂, _⟩
        induction d₁ using Sym2.ind with | _ a₁ b₁ =>
        induction d₂ using Sym2.ind with | _ a₂ b₂ =>
        exact (Sym2.eq_iff.mp hm).elim (fun ⟨h, _⟩ ↦ a₁.property.symm.trans (h ▸ a₂.property))
          fun ⟨h, _⟩ ↦ a₁.property.symm.trans (h ▸ b₂.property)
      subst hC
      exact congrArg (fC _) (Subtype.ext ((Sym2.map.injective Subtype.val_injective) hm))
    change (∑ e ∈ S₁, f e) = 0
    rw [← himg, Finset.sum_image hinj.injOn, Finset.sum_congr rfl hval, hsumC]
  exact (G.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by decide : 2 ≤ 4) (by decide)).mp
    ⟨o, f, (o.isNowhereZeroFlow_def f).mpr
      ⟨hflow, fun e ↦ (((oC _).isNowhereZeroFlow_def _).mp (hfC _)).2 _⟩⟩

/-- **Component Reduction for Tutte's 4-Flow Conjecture**: `TutteFourFlowConjecture` holds for all
finite bridgeless Petersen-minor-free simple graphs if and only if it holds for all finite
`2`-edge-connected Petersen-minor-free simple graphs. -/
theorem tutteFourFlowConjecture_iff_forall_isEdgeConnected_two :
    TutteFourFlowConjecture ↔
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.IsEdgeConnected 2 → ¬ IsMinor petersenGraph G →
          ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
            o.IsIntKFlow 4 F :=
  ⟨fun hT _ _ G h2 hmin ↦
    hT G (fun e _ ↦ SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp h2 e) hmin,
   fun h2ec _ _ G hbr hmin ↦
    exists_isIntKFlow_four_of_components G hbr hmin fun C h2C hminC ↦
      h2ec (G.induce C.supp) h2C hminC⟩

/-- Universe-polymorphic elimination principle for `SimpleGraph.TutteFourFlowConjecture` over any
`{V : Type u}` with `[Finite V]`. -/
theorem TutteFourFlowConjecture.exists_isIntKFlow_four (hT : TutteFourFlowConjecture)
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (hmin : ¬ IsMinor petersenGraph G) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 4 F := by
  refine exists_isIntKFlow_four_of_components G hbr hmin fun C h2C hminC ↦ ?_
  let H := G.induce C.supp
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C.supp
  let H' : SimpleGraph (Fin n) := H.comap e.symm
  let φ : H ≃g H' := ⟨e, by intro x y; simp [H']⟩
  have h4' := tutteFourFlowConjecture_iff_forall_isEdgeConnected_two.mp hT H'
    (φ.isEdgeConnected_iff.mpr h2C) (fun hm ↦ hminC (φ.isMinor_congr_right.mpr hm))
  obtain ⟨o', f', hf'⟩ := (H'.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (A := ZMod 4)
    (by decide : 2 ≤ 4) (by decide)).mpr h4'
  have hpos : 0 < (Graph.ofSimpleGraph H).flowCount (ZMod 4) := by
    rw [(ofSimpleGraphIso φ).flowCount_eq (ZMod 4)]
    exact (o'.exists_isNowhereZeroFlow_iff_flowCount_pos (ZMod 4)).mp ⟨f', hf'⟩
  let o := Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph H)
  obtain ⟨f, hf⟩ := (o.exists_isNowhereZeroFlow_iff_flowCount_pos (ZMod 4)).mpr hpos
  exact (H.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (A := ZMod 4)
    (by decide : 2 ≤ 4) (by decide)).mp ⟨o, f, hf⟩

end TutteFourFlow

/-! ### 5. Positive Witness on `K₄` and Sharpness Witness on `petersenGraph` -/

section Witnesses

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) is `3`-edge-connected. -/
theorem isEdgeConnected_three_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsEdgeConnected 3 :=
  (isEdgeConnected_iff_forall_card_edgeBoundaryFinset
    (G := (⊤ : SimpleGraph (Fin 4))) (k := 3)).mpr (by decide)

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) does not contain `petersenGraph` as a
minor. -/
theorem not_isMinor_petersenGraph_completeGraph_fin4 :
    ¬ IsMinor petersenGraph (⊤ : SimpleGraph (Fin 4)) := fun h ↦ by
  have hle := h.card_le; revert hle; decide

private def k4EdgeColor (e : Sym2 (Fin 4)) : Fin 3 :=
  if e = s(0, 1) ∨ e = s(2, 3) then 0 else if e = s(0, 2) ∨ e = s(1, 3) then 1 else 2

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) admits a proper `3`-edge-coloring. -/
theorem nonempty_lineGraph_coloring_fin3_completeGraph_fin4 :
    Nonempty ((⊤ : SimpleGraph (Fin 4)).lineGraph.Coloring (Fin 3)) := by
  refine ⟨Coloring.mk (fun e ↦ k4EdgeColor e.val) ?_⟩
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ ⟨hne, v, hv₁, hv₂⟩
  have hene : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
  change v ∈ e₁ at hv₁; change v ∈ e₂ at hv₂; change k4EdgeColor e₁ ≠ k4EdgeColor e₂
  revert hene hv₁ hv₂; revert v e₁ e₂; decide

/-- Positive witness for `TutteFourFlowConjecture`: `K₄` is `3`-regular, `3`-edge-connected,
Petersen-minor-free, and admits a nowhere-zero integer `4`-flow. -/
theorem exists_isIntKFlow_four_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsEdgeConnected 3 ∧
      ¬ IsMinor petersenGraph (⊤ : SimpleGraph (Fin 4)) ∧
      ∃ (o : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Orientation)
        (F : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) → ℤ), o.IsIntKFlow 4 F := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  exact ⟨hreg, isEdgeConnected_three_completeGraph_fin4,
    not_isMinor_petersenGraph_completeGraph_fin4,
    ((⊤ : SimpleGraph (Fin 4)).nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four
      hreg).mp nonempty_lineGraph_coloring_fin3_completeGraph_fin4⟩

private def outerCutIdx (A : Finset (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter fun i : Fin 5 ↦ decide (i ∈ A) != decide (i + 1 ∈ A)

private def innerCutIdx (B : Finset (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter fun i : Fin 5 ↦ decide (i ∈ B) != decide (i + 2 ∈ B)

private def spokeCutIdx (A B : Finset (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter fun i : Fin 5 ↦ decide (i ∈ A) != decide (i ∈ B)

private def petEnds : Fin 3 × Fin 5 → (Fin 5 × Bool) × (Fin 5 × Bool)
  | (0, i) => ((i, false), (i + 1, false))
  | (1, i) => ((i, true), (i + 2, true))
  | (2, i) => ((i, false), (i, true))

private lemma petEnds_adj : ∀ p, petersenGraph.Adj (petEnds p).1 (petEnds p).2 := by decide

private lemma petEnds_sym2_inj :
    Function.Injective (fun p ↦ s((petEnds p).1, (petEnds p).2)) := by decide

private lemma cutIdx_sum_ge_three (A B : Finset (Fin 5))
    (hne : ¬ (A = ∅ ∧ B = ∅)) (hnu : ¬ (A = Finset.univ ∧ B = Finset.univ)) :
    3 ≤ (outerCutIdx A).card + (innerCutIdx B).card + (spokeCutIdx A B).card := by
  have hO : ∀ X : Finset (Fin 5), X ≠ ∅ → X ≠ Finset.univ → 2 ≤ (outerCutIdx X).card := by decide
  have hI : ∀ X : Finset (Fin 5), X ≠ ∅ → X ≠ Finset.univ → 2 ≤ (innerCutIdx X).card := by decide
  have hSp {X Y : Finset (Fin 5)} (h : X ≠ Y) : 1 ≤ (spokeCutIdx X Y).card := by
    have hnot := Finset.ext_iff.not.mp h; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      by by_cases hx : i ∈ X <;> simp_all⟩⟩
  by_cases hA : A = ∅ ∨ A = Finset.univ
  · by_cases hB : B = ∅ ∨ B = Finset.univ
    · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd ⟨rfl, rfl⟩ hne
      · decide
      · decide
      · exact absurd ⟨rfl, rfl⟩ hnu
    · push Not at hB
      have hBne := hB.1.ne_empty
      have hAB : A ≠ B := by rcases hA with rfl | rfl <;> exact Ne.symm (by tauto)
      have := hI B hBne hB.2; have := hSp hAB; omega
  · push Not at hA; have := hO A hA.1.ne_empty hA.2
    by_cases hB : B = ∅ ∨ B = Finset.univ
    · have hAB : A ≠ B := by
        rcases hB with rfl | rfl
        · exact hA.1.ne_empty
        · exact hA.2
      have := hSp hAB; omega
    · push Not at hB; have := hI B hB.1.ne_empty hB.2; omega

/-- The Petersen graph is `3`-edge-connected. -/
theorem isEdgeConnected_three_petersenGraph : petersenGraph.IsEdgeConnected 3 := by
  refine (isEdgeConnected_iff_forall_card_edgeBoundaryFinset
    (G := petersenGraph) (k := 3)).mpr fun S hS hSc ↦ ?_
  let A : Finset (Fin 5) := Finset.univ.filter fun i ↦ (i, false) ∈ S
  let B : Finset (Fin 5) := Finset.univ.filter fun i ↦ (i, true) ∈ S
  let K : Finset (Fin 3 × Fin 5) := Finset.univ.filter fun p ↦
    decide ((petEnds p).1 ∈ S) != decide ((petEnds p).2 ∈ S)
  let eOf : Fin 3 × Fin 5 → Sym2 (Fin 5 × Bool) := fun p ↦ s((petEnds p).1, (petEnds p).2)
  have hsub : K.image eOf ⊆ petersenGraph.edgeBoundaryFinset S := by
    refine Finset.image_subset_iff.mpr fun p hp ↦ sym2_mem_edgeBoundaryFinset_iff.mpr
      ⟨petEnds_adj p, ?_⟩
    have hx := (Finset.mem_filter.mp hp).2
    by_cases h1 : (petEnds p).1 ∈ S <;> by_cases h2 : (petEnds p).2 ∈ S <;> simp_all
  have hK_card : K.card = (outerCutIdx A).card + (innerCutIdx B).card + (spokeCutIdx A B).card := by
    rw [show K = ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 5))).filter
      (fun p ↦ decide ((petEnds p).1 ∈ S) != decide ((petEnds p).2 ∈ S)) from rfl,
      Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Fin.sum_univ_three]
    simp only [petEnds, outerCutIdx, innerCutIdx, spokeCutIdx, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.card_eq_sum_ones, Finset.sum_filter]
    congr
  have hne : ¬ (A = ∅ ∧ B = ∅) := fun ⟨hA0, hB0⟩ ↦ by
    obtain ⟨⟨i, b⟩, hx⟩ := hS; cases b
    · exact Finset.notMem_empty i (hA0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
    · exact Finset.notMem_empty i (hB0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
  have hnu : ¬ (A = Finset.univ ∧ B = Finset.univ) := fun ⟨hAu, hBu⟩ ↦ by
    obtain ⟨⟨i, b⟩, hx⟩ := hSc; rw [Finset.mem_compl] at hx; cases b
    · have hiA : i ∈ A := by rw [hAu]; exact Finset.mem_univ i
      exact hx (Finset.mem_filter.mp hiA).2
    · have hiB : i ∈ B := by rw [hBu]; exact Finset.mem_univ i
      exact hx (Finset.mem_filter.mp hiB).2
  calc 3 ≤ (outerCutIdx A).card + (innerCutIdx B).card + (spokeCutIdx A B).card :=
        cutIdx_sum_ge_three A B hne hnu
    _ = (K.image eOf).card := by rw [Finset.card_image_of_injective _ petEnds_sym2_inj, hK_card]
    _ ≤ (petersenGraph.edgeBoundaryFinset S).card := Finset.card_le_card hsub

/-- The exact edge-connectivity of `SimpleGraph.petersenGraph` is `3`. -/
theorem edgeConnectivity_petersenGraph : petersenGraph.edgeConnectivity = 3 :=
  le_antisymm
    ((petersenGraph.edgeConnectivity_le_degree (0, false)).trans_eq
      (by exact_mod_cast isRegularOfDegree_petersenGraph (0, false)))
    (isEdgeConnected_iff_le_edgeConnectivity.mp isEdgeConnected_three_petersenGraph)

private lemma isEdgeConnected_two_petersenGraph : petersenGraph.IsEdgeConnected 2 :=
  isEdgeConnected_iff_le_edgeConnectivity.mpr ((by decide : (2 : ℕ∞) ≤ 3).trans
    (isEdgeConnected_iff_le_edgeConnectivity.mp isEdgeConnected_three_petersenGraph))

/-- No pair in `petersenGraph` is a bridge (`petersenGraph` is connected and bridgeless). -/
theorem forall_not_isBridge_petersenGraph : ∀ e, ¬ petersenGraph.IsBridge e :=
  SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp isEdgeConnected_two_petersenGraph

/-- Reflexivity witness: `petersenGraph` contains itself as a minor. -/
theorem isMinor_refl_petersenGraph : IsMinor petersenGraph petersenGraph :=
  IsMinor.refl petersenGraph

private def petO (i : Fin 5) : petersenGraph.edgeSet := ⟨s((i, false), (i + 1, false)), by simp⟩

private def petI (i : Fin 5) : petersenGraph.edgeSet := ⟨s((i, true), (i + 2, true)), by simp⟩

private def petS (i : Fin 5) : petersenGraph.edgeSet := ⟨s((i, false), (i, true)), by simp⟩

private lemma pet_c_ne (c : petersenGraph.lineGraph.Coloring (Fin 3)) (v : Fin 5 × Bool)
    (e₁ e₂ : petersenGraph.edgeSet) (hn : e₁.val ≠ e₂.val := by decide)
    (h₁ : v ∈ e₁.val := by decide) (h₂ : v ∈ e₂.val := by decide) : c e₁ ≠ c e₂ :=
  c.valid ⟨fun h ↦ hn (congrArg Subtype.val h), v, h₁, h₂⟩

private lemma no_odd_five_cycle_fin3 (x₀ x₁ x₂ x₃ x₄ : Fin 3)
    (h0 : x₀ ≠ 0) (h1 : x₁ ≠ 0) (h2 : x₂ ≠ 0) (h3 : x₃ ≠ 0) (h4 : x₄ ≠ 0)
    (e01 : x₀ ≠ x₁) (e12 : x₁ ≠ x₂) (e23 : x₂ ≠ x₃) (e34 : x₃ ≠ x₄) (e40 : x₄ ≠ x₀) : False := by
  have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
  have := Fin.val_ne_of_ne h3; have := Fin.val_ne_of_ne h4
  have := Fin.val_ne_of_ne e01; have := Fin.val_ne_of_ne e12; have := Fin.val_ne_of_ne e23
  have := Fin.val_ne_of_ne e34; have := Fin.val_ne_of_ne e40
  have := x₀.isLt; have := x₁.isLt; have := x₂.isLt; have := x₃.isLt; have := x₄.isLt; omega

private lemma fin3_pair_of_ne :
    ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (x = 1 → (y = 0 ∧ z = 2) ∨ (y = 2 ∧ z = 0)) ∧
      (x = 2 → (y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0)) := by decide

private lemma fin3_eq_of_ne :
    ∀ x a b d : Fin 3, a ≠ b → d ≠ a → d ≠ b → x ≠ a → x ≠ b → x = d := by decide

private lemma fin3_zero_of_ne :
    ∀ x y z : Fin 3, y ≠ 0 → z ≠ 0 → y ≠ z → x ≠ y → x ≠ z → x = 0 := by decide

/-- The Petersen graph is not properly `3`-edge-colorable. -/
theorem not_nonempty_lineGraph_coloring_fin3_petersenGraph :
    ¬ Nonempty (petersenGraph.lineGraph.Coloring (Fin 3)) := by
  rintro ⟨craw⟩
  have hnorm : ∀ a b : Fin 3, a ≠ b →
      ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ a = 0 ∧ σ b = 1 := by decide
  obtain ⟨σ, hσ, hs0, ho0⟩ := hnorm _ _ (pet_c_ne craw (0, false) (petS 0) (petO 0))
  let c : petersenGraph.lineGraph.Coloring (Fin 3) :=
    Coloring.mk (fun e ↦ σ (craw e)) fun h ↦ hσ.ne (craw.valid h)
  change c (petS 0) = 0 at hs0; change c (petO 0) = 1 at ho0
  have ho4 : c (petO 4) = 2 := fin3_eq_of_ne _ 0 1 2 (by decide) (by decide) (by decide)
    (hs0 ▸ pet_c_ne c (0, false) (petO 4) (petS 0)) (ho0 ▸ pet_c_ne c (0, false) (petO 4) (petO 0))
  have inner_absurd (h0 : c (petI 0) ≠ 0) (h2 : c (petI 2) ≠ 0) (h4 : c (petI 4) ≠ 0)
      (h1 : c (petI 1) ≠ 0) (h3 : c (petI 3) ≠ 0) : False :=
    no_odd_five_cycle_fin3 _ _ _ _ _ h0 h2 h4 h1 h3
      (pet_c_ne c (2, true) (petI 0) (petI 2)) (pet_c_ne c (4, true) (petI 2) (petI 4))
      (pet_c_ne c (1, true) (petI 4) (petI 1)) (pet_c_ne c (3, true) (petI 1) (petI 3))
      (pet_c_ne c (0, true) (petI 3) (petI 0))
  have hi0 : c (petI 0) ≠ 0 := hs0 ▸ pet_c_ne c (0, true) (petI 0) (petS 0)
  have hi3 : c (petI 3) ≠ 0 := hs0 ▸ pet_c_ne c (0, true) (petI 3) (petS 0)
  have h1F := (fin3_pair_of_ne _ _ _ (pet_c_ne c (1, false) (petO 0) (petS 1))
    (pet_c_ne c (1, false) (petO 0) (petO 1)) (pet_c_ne c (1, false) (petS 1) (petO 1))).1 ho0
  have h4F := (fin3_pair_of_ne _ _ _ (pet_c_ne c (4, false) (petO 4) (petS 4))
    (pet_c_ne c (4, false) (petO 4) (petO 3)) (pet_c_ne c (4, false) (petS 4) (petO 3))).2 ho4
  rcases h1F with ⟨hs1, ho1⟩ | ⟨hs1, ho1⟩ <;> rcases h4F with ⟨hs4, ho3⟩ | ⟨hs4, ho3⟩
  · exact inner_absurd hi0 (hs4 ▸ pet_c_ne c (4, true) (petI 2) (petS 4))
      (hs4 ▸ pet_c_ne c (4, true) (petI 4) (petS 4))
      (hs1 ▸ pet_c_ne c (1, true) (petI 1) (petS 1)) hi3
  · have ho2 : c (petO 2) = 1 := fin3_eq_of_ne _ 0 2 1 (by decide) (by decide) (by decide)
      (ho3 ▸ pet_c_ne c (3, false) (petO 2) (petO 3))
      (ho1 ▸ pet_c_ne c (2, false) (petO 2) (petO 1))
    have hs2 : c (petS 2) = 0 := fin3_eq_of_ne _ 1 2 0 (by decide) (by decide) (by decide)
      (ho2 ▸ pet_c_ne c (2, false) (petS 2) (petO 2))
      (ho1 ▸ pet_c_ne c (2, false) (petS 2) (petO 1))
    exact inner_absurd hi0 (hs2 ▸ pet_c_ne c (2, true) (petI 2) (petS 2))
      (hs1 ▸ pet_c_ne c (1, true) (petI 4) (petS 1))
      (hs1 ▸ pet_c_ne c (1, true) (petI 1) (petS 1)) hi3
  · have ho2 : c (petO 2) = 2 := fin3_eq_of_ne _ 0 1 2 (by decide) (by decide) (by decide)
      (ho1 ▸ pet_c_ne c (2, false) (petO 2) (petO 1))
      (ho3 ▸ pet_c_ne c (3, false) (petO 2) (petO 3))
    have hs3 : c (petS 3) = 0 := fin3_eq_of_ne _ 1 2 0 (by decide) (by decide) (by decide)
      (ho3 ▸ pet_c_ne c (3, false) (petS 3) (petO 3))
      (ho2 ▸ pet_c_ne c (3, false) (petS 3) (petO 2))
    exact inner_absurd hi0 (hs4 ▸ pet_c_ne c (4, true) (petI 2) (petS 4))
      (hs4 ▸ pet_c_ne c (4, true) (petI 4) (petS 4))
      (hs3 ▸ pet_c_ne c (3, true) (petI 1) (petS 3)) hi3
  · have hs2 : c (petS 2) ≠ 0 := ho1 ▸ pet_c_ne c (2, false) (petS 2) (petO 1)
    have hi2 : c (petI 2) = 0 := fin3_zero_of_ne _ _ _ hs2 hi0
      (pet_c_ne c (2, true) (petS 2) (petI 0))
      (pet_c_ne c (2, true) (petI 2) (petS 2)) (pet_c_ne c (2, true) (petI 2) (petI 0))
    exact no_odd_five_cycle_fin3 _ _ _ _ _ (ho0 ▸ by decide) (hs1 ▸ by decide)
      (hi2 ▸ pet_c_ne c (4, true) (petI 4) (petI 2)) (hs4 ▸ by decide) (ho4 ▸ by decide)
      (pet_c_ne c (1, false) (petO 0) (petS 1)) (pet_c_ne c (1, true) (petS 1) (petI 4))
      (pet_c_ne c (4, true) (petI 4) (petS 4)) (pet_c_ne c (4, false) (petS 4) (petO 4))
      (pet_c_ne c (0, false) (petO 4) (petO 0))

/-- The Petersen graph admits no nowhere-zero integer `4`-flow under any orientation. -/
theorem not_exists_isIntKFlow_four_petersenGraph :
    ¬ ∃ (o : (Graph.ofSimpleGraph petersenGraph).Orientation)
      (F : E(Graph.ofSimpleGraph petersenGraph) → ℤ), o.IsIntKFlow 4 F :=
  fun h ↦ not_nonempty_lineGraph_coloring_fin3_petersenGraph
    ((petersenGraph.nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four
      isRegularOfDegree_petersenGraph).mpr h)

/-- Sharpness of the Petersen-minor exclusion in `SimpleGraph.TutteFourFlowConjecture`:
`petersenGraph` is cubic, `3`-edge-connected (hence bridgeless), contains itself as a minor, and
admits a nowhere-zero `6`-flow, yet admits no nowhere-zero `4`-flow. -/
theorem petersenGraph_tutteFourFlow_obstruction :
    petersenGraph.IsRegularOfDegree 3 ∧
      petersenGraph.IsEdgeConnected 3 ∧
      (∀ e ∈ petersenGraph.edgeSet, ¬ petersenGraph.IsBridge e) ∧
      IsMinor petersenGraph petersenGraph ∧
      (∃ (o : (Graph.ofSimpleGraph petersenGraph).Orientation)
        (F : E(Graph.ofSimpleGraph petersenGraph) → ℤ), o.IsIntKFlow 6 F) ∧
      ¬ ∃ (o : (Graph.ofSimpleGraph petersenGraph).Orientation)
        (F : E(Graph.ofSimpleGraph petersenGraph) → ℤ), o.IsIntKFlow 4 F :=
  ⟨isRegularOfDegree_petersenGraph, isEdgeConnected_three_petersenGraph,
    fun e _ ↦ forall_not_isBridge_petersenGraph e, isMinor_refl_petersenGraph,
    petersenGraph.exists_isIntKFlow_six_of_isEdgeConnected_two isEdgeConnected_two_petersenGraph,
    not_exists_isIntKFlow_four_petersenGraph⟩

end Witnesses

end SimpleGraph
