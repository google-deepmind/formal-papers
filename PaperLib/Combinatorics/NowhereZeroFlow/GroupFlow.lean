/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.NowhereZeroFlow.Lifting
public import PaperLib.Combinatorics.NowhereZeroFlow.Reduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Tutte's Flow-Counting Invariance and Group-Flow Theorem

This module formalizes Tutte's flow-counting polynomial invariance and Group-Flow Theorem for
nowhere-zero abelian group flows and integer $k$-flows on finite-edge multigraphs (`Graph α β`).
It defines `Graph.Orientation.flowCount` and `Graph.flowCount`, establishes orientation and
multigraph isomorphism invariance, the empty-edge base case, bridge/coloop vanishing, loop deletion,
and the non-loop deletion-contraction identity, deduces invariance across finite abelian groups of
equal cardinality, and derives Tutte's Group-Flow Theorem via `Graph.Orientation.exists_intLift`.

## Main declarations

* `Graph.Orientation.flowCount`, `Graph.Orientation.flowCount_def`,
  `Graph.Orientation.flowCount_eq_natCard`, `Graph.Orientation.flowCount_eq_of_orientation`,
  `Graph.Orientation.flowCount_pos_iff`, `Graph.Orientation.flowCount_eq_zero_iff`,
  `Graph.flowCount`, `Graph.flowCount_def`, `Graph.Orientation.flowCount_eq`,
  `Graph.Orientation.exists_isNowhereZeroFlow_iff_flowCount_pos`, `Graph.Iso.flowCount_eq`.
* `Graph.flowCount_eq_one_of_edgeSet_empty`, `Graph.flowCount_eq_zero_of_isBridge`,
  `Graph.flowCount_eq_zero_of_cycleMatroid_isColoop`.
* `Graph.instFiniteEdgeSetContractEdges`, `Graph.Orientation.contractEdges`,
  `Graph.Orientation.contractEdges_tail`, `Graph.Orientation.contractEdges_head`,
  `Graph.flowCount_deleteEdges_isLoopAt`, `Graph.flowCount_contractEdges_eq_add_deleteEdges`.
* `Graph.flowCount_eq_of_card_eq`, `Graph.Orientation.flowCount_eq_of_card_eq`,
  `Graph.Orientation.exists_isNowhereZeroFlow_iff_of_card_eq`,
  `Graph.exists_isNowhereZeroFlow_iff_of_card_eq`,
  `Graph.Orientation.exists_isNowhereZeroFlow_iff_exists_isIntKFlow`,
  `Graph.exists_isNowhereZeroFlow_iff_exists_isIntKFlow`.
* `Graph.flowCount_banana_bool_fin_one`, `Graph.flowCount_banana_bool_fin_two`,
  `Graph.flowCount_banana_bool_fin_two_klein_eq_zmod_four`, `Graph.flowCount_k4_zmod_two`,
  `Graph.flowCount_k4_zmod_three`, `Graph.flowCount_k4_klein_eq_zmod_four`,
  `Graph.exists_k4_fin_three_zmod_two_flow_iff_int_eight_flow`.

## References

* Shiva Kintali, *Three-Bit Flows and Cycle Covers. Part I*, arXiv:2607.14140 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

universe u v u' v' w w'

namespace Graph

/-! ### Flow-Counting Function and Invariance Properties -/

section FlowCounting

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

namespace Orientation

/-- Number of nowhere-zero `A`-flows on `G` with respect to orientation `o`. -/
@[expose] noncomputable def flowCount [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] [Fintype A] : ℕ := by
  let _ := Fintype.ofFinite E(G); classical
  exact Fintype.card {f : E(G) → A // o.IsNowhereZeroFlow f}

/-- Characterization of `Orientation.flowCount` via any `Fintype` instance on nowhere-zero flows. -/
theorem flowCount_def [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A]
    [Fintype A] [Fintype {f : E(G) → A // o.IsNowhereZeroFlow f}] :
    o.flowCount A = Fintype.card {f : E(G) → A // o.IsNowhereZeroFlow f} := by
  rw [flowCount]; convert Fintype.card_congr (Equiv.refl _)

/-- `Orientation.flowCount` equals `Nat.card` of nowhere-zero `A`-flows under `o`. -/
theorem flowCount_eq_natCard [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A]
    [Fintype A] : o.flowCount A = Nat.card {f : E(G) → A // o.IsNowhereZeroFlow f} := by
  let _ := Fintype.ofFinite E(G); classical
  rw [o.flowCount_def A, Nat.card_eq_fintype_card]

/-- Flow counting is invariant under changing the reference orientation. -/
theorem flowCount_eq_of_orientation [Finite E(G)] (o₁ o₂ : G.Orientation) (A : Type w)
    [AddCommGroup A] [Fintype A] : o₁.flowCount A = o₂.flowCount A := by
  let _ := Fintype.ofFinite E(G); classical
  rw [o₁.flowCount_def A, o₂.flowCount_def A]
  exact Fintype.card_congr (o₁.flowGraphIso o₂ A).toEquiv

/-- Positive flow count characterizes existence of a nowhere-zero `A`-flow under `o`. -/
theorem flowCount_pos_iff [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A]
    [Fintype A] : 0 < o.flowCount A ↔ ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  let _ := Fintype.ofFinite E(G); classical
  rw [o.flowCount_def A, Fintype.card_pos_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩⟩⟩

/-- Zero flow count characterizes nonexistence of a nowhere-zero `A`-flow under `o`. -/
theorem flowCount_eq_zero_iff [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A]
    [Fintype A] : o.flowCount A = 0 ↔ ¬ ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  rw [← (o.flowCount_pos_iff A).not, Nat.not_lt, Nat.le_zero]

end Orientation

/-- Number of nowhere-zero `A`-flows on a finite-edge multigraph `G` (orientation-independent). -/
@[expose] noncomputable def flowCount (G : Graph α β) [Finite E(G)] (A : Type w) [AddCommGroup A]
    [Fintype A] : ℕ :=
  (Orientation.ofEdgeEnds G).flowCount A

/-- Unfolding characterization of `Graph.flowCount` at the canonical edge-ends orientation. -/
theorem flowCount_def (G : Graph α β) [Finite E(G)] (A : Type w) [AddCommGroup A] [Fintype A] :
    G.flowCount A = (Orientation.ofEdgeEnds G).flowCount A := rfl

namespace Orientation

/-- For every orientation `o` of `G`, `o.flowCount A` equals `G.flowCount A`. -/
@[simp] theorem flowCount_eq [Finite E(G)] (o : G.Orientation) (A : Type w) [AddCommGroup A]
    [Fintype A] : o.flowCount A = G.flowCount A :=
  o.flowCount_eq_of_orientation (Orientation.ofEdgeEnds G) A

/-- A nowhere-zero `A`-flow under an orientation `o` of `G` exists iff `0 < G.flowCount A`. -/
theorem exists_isNowhereZeroFlow_iff_flowCount_pos [Finite E(G)] (o : G.Orientation)
    (A : Type w) [AddCommGroup A] [Fintype A] :
    (∃ f : E(G) → A, o.IsNowhereZeroFlow f) ↔ 0 < G.flowCount A := by
  rw [← o.flowCount_eq A, o.flowCount_pos_iff A]

end Orientation

private theorem boundary_mapOrientation [Finite E(G)] [Finite E(H)] {A : Type w}
    [AddCommGroup A] (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) (v : V(G)) :
    (Φ.mapOrientation o).boundary (f ∘ Φ.edgeEquiv.symm) (Φ.vertexEquiv v) = o.boundary f v := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(H); classical
  have hsum : ∀ (πG : E(G) → V(G)) (πH : E(H) → V(H)),
      (∀ e : E(G), πH (Φ.edgeEquiv e) = Φ.vertexEquiv (πG e)) →
      (∑ e' : E(H) with πH e' = Φ.vertexEquiv v, (f ∘ Φ.edgeEquiv.symm) e') =
        ∑ e : E(G) with πG e = v, f e := fun πG πH hπ ↦
    Finset.sum_bij (fun (e' : E(H)) _ ↦ Φ.edgeEquiv.symm e')
      (fun e' he' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        exact Φ.vertexEquiv.injective (by rw [← hπ, Equiv.apply_symm_apply, he']))
      (fun _ _ _ _ h ↦ Φ.edgeEquiv.symm.injective h)
      (fun e he ↦ ⟨Φ.edgeEquiv e, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; rw [hπ, he], by simp⟩)
      fun _ _ ↦ rfl
  rw [(Φ.mapOrientation o).boundary_eq_sum, o.boundary_eq_sum,
    hsum o.head (Φ.mapOrientation o).head (Φ.mapOrientation_head o),
    hsum o.tail (Φ.mapOrientation o).tail (Φ.mapOrientation_tail o)]

private theorem isNowhereZeroFlow_mapOrientation_iff [Finite E(G)] [Finite E(H)] {A : Type w}
    [AddCommGroup A] (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) :
    (Φ.mapOrientation o).IsNowhereZeroFlow (f ∘ Φ.edgeEquiv.symm) ↔ o.IsNowhereZeroFlow f := by
  rw [Orientation.isNowhereZeroFlow_def, Orientation.isNowhereZeroFlow_def,
    Orientation.isFlow_def, Orientation.isFlow_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ ?_, fun e ↦ by simpa using h2 (Φ.edgeEquiv e)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun w ↦ ?_, fun e' ↦ h2 (Φ.edgeEquiv.symm e')⟩⟩
  · rw [← boundary_mapOrientation Φ o f v]; exact h1 _
  · rw [show w = Φ.vertexEquiv (Φ.vertexEquiv.symm w) by simp, boundary_mapOrientation]; exact h1 _

/-- Multigraph isomorphism invariance of `Graph.flowCount`. -/
theorem Iso.flowCount_eq [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (A : Type w) [AddCommGroup A]
    [Fintype A] : G.flowCount A = H.flowCount A := by
  let oG := Orientation.ofEdgeEnds G; let oH := Φ.mapOrientation oG
  rw [← oG.flowCount_eq A, ← oH.flowCount_eq A]
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(H); classical
  rw [oG.flowCount_def A, oH.flowCount_def A]
  exact Fintype.card_congr
    { toFun := fun f ↦ ⟨f.val ∘ Φ.edgeEquiv.symm,
        (isNowhereZeroFlow_mapOrientation_iff Φ oG f.val).mpr f.property⟩
      invFun := fun g ↦ ⟨g.val ∘ Φ.edgeEquiv,
        (isNowhereZeroFlow_mapOrientation_iff Φ oG _).mp
            (by simpa [Function.comp_assoc] using g.property)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }

/-- A multigraph with empty edge set has a unique nowhere-zero `A`-flow (`G.flowCount A = 1`). -/
theorem flowCount_eq_one_of_edgeSet_empty [Finite E(G)] (hE : E(G) = ∅) (A : Type w)
    [AddCommGroup A] [Fintype A] : G.flowCount A = 1 := by
  let o := Orientation.ofEdgeEnds G; have hEmpty : IsEmpty E(G) := Set.isEmpty_coe_sort.mpr hE
  let _ := Fintype.ofFinite E(G); classical
  rw [← o.flowCount_eq A, o.flowCount_def A]
  have : Unique {f : E(G) → A // o.IsNowhereZeroFlow f} :=
    ⟨⟨fun e ↦ IsEmpty.elim hEmpty e, (o.isNowhereZeroFlow_def _).mpr
      ⟨(o.isFlow_def _).mpr fun v ↦ by rw [o.boundary_eq_sum]; simp,
        fun e ↦ IsEmpty.elim hEmpty e⟩⟩,
      fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e ↦ IsEmpty.elim hEmpty e)⟩
  exact Fintype.card_unique

/-- A multigraph containing a bridge admits no nowhere-zero `A`-flow (`G.flowCount A = 0`). -/
theorem flowCount_eq_zero_of_isBridge [Finite E(G)] {e : β} (hb : G.IsBridge e) (A : Type w)
    [AddCommGroup A] [Fintype A] : G.flowCount A = 0 := by
  let _ := Fintype.ofFinite E(G); classical
  let o := Orientation.ofEdgeEnds G; rw [← o.flowCount_eq A, o.flowCount_eq_zero_iff A]
  rintro ⟨f, hf⟩; obtain ⟨S, -, hS⟩ := hb.isEdgeCut_singleton.exists_edgeCut
  let V_inc : Finset V(G) := (Finset.univ.image o.tail) ∪ (Finset.univ.image o.head)
  let S_fin : Finset V(G) := V_inc.filter (fun v ↦ v.val ∈ S)
  have hsum0 : ∑ v ∈ S_fin, o.boundary f v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ (o.isFlow_def f).mp ((o.isNowhereZeroFlow_def f).mp hf).1 v
  have hq (q : E(G) → V(G)) (hqm : ∀ e', q e' ∈ V_inc) :
      (∑ v ∈ S_fin, ∑ e' : E(G) with q e' = v, f e') =
        ∑ e' : E(G), if (q e').val ∈ S then f e' else 0 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finset.sum_ite_eq]; simp [S_fin, hqm e']
  have hsum_eq : ∑ v ∈ S_fin, o.boundary f v =
      ∑ e' : E(G), ((if (o.head e').val ∈ S then f e' else 0) -
        (if (o.tail e').val ∈ S then f e' else 0)) := by
    rw [Finset.sum_congr rfl (fun v _ ↦ o.boundary_eq_sum f v), Finset.sum_sub_distrib,
      hq o.head (fun _ ↦ by simp [V_inc]), hq o.tail (fun _ ↦ by simp [V_inc]),
      ← Finset.sum_sub_distrib]
  rw [hsum_eq] at hsum0; let e₀ : E(G) := ⟨e, hb.mem_edgeSet⟩
  have hsingle : ∑ e' : E(G), ((if (o.head e').val ∈ S then f e' else 0) -
      (if (o.tail e').val ∈ S then f e' else 0)) =
      (if (o.head e₀).val ∈ S then f e₀ else 0) - (if (o.tail e₀).val ∈ S then f e₀ else 0) := by
    refine Finset.sum_eq_single e₀ (fun e' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hnot : e'.val ∉ G.edgeCut S := by rw [hS]; exact fun h ↦ hne (Subtype.ext h)
    rw [(o.isLink e').mem_edgeCut_iff] at hnot; push Not at hnot
    by_cases hs : (o.tail e').val ∈ S
    · simp [hs, hnot.1 hs]
    · have hh : (o.head e').val ∉ S := fun hh ↦ absurd (hnot.2 hh) hs; simp [hs, hh]
  rw [hsingle] at hsum0; have hecut : e₀.val ∈ G.edgeCut S := by rw [hS]; rfl
  rw [(o.isLink e₀).mem_edgeCut_iff] at hecut
  exact ((o.isNowhereZeroFlow_def f).mp hf).2 e₀ (by
    rcases hecut with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp_all)

/-- A multigraph with a coloop in its cycle matroid `G.cycleMatroid` has `G.flowCount A = 0`. -/
theorem flowCount_eq_zero_of_cycleMatroid_isColoop [Finite E(G)] {e : β}
    (hc : G.cycleMatroid.IsColoop e) (A : Type w) [AddCommGroup A] [Fintype A] :
    G.flowCount A = 0 :=
  flowCount_eq_zero_of_isBridge (G.cycleMatroid_isColoop_iff.mp hc) A

end FlowCounting

/-! ### Edge Contraction of Orientations and Deletion-Contraction Recurrence -/

section DeletionContraction

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Edge finiteness transfers to `G.contractEdges C`. -/
instance instFiniteEdgeSetContractEdges [Finite E(G)] (C : Set β) :
    Finite E(G.contractEdges C) := by
  rw [edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype

private def sdiffEdge {α' : Type*} {G' : Graph α' β} {C : Set β}
    (hE' : E(G') = E(G) \ C) (e : E(G')) : E(G) :=
  ⟨e.val, (hE'.subset e.property).1⟩

private theorem sdiffEdge_ne {α' : Type*} {G' : Graph α' β} {e : β}
    (hE' : E(G') = E(G) \ {e}) (e' : E(G')) : (sdiffEdge hE' e').val ≠ e :=
  fun h ↦ (hE'.subset e'.property).2 (Set.mem_singleton_iff.mpr h)

private noncomputable def sdiffExtendZero {α' : Type*} {G' : Graph α' β} {e : β}
    (hE' : E(G') = E(G) \ {e}) {A : Type w} [Zero A] (g : E(G') → A) (e' : E(G)) : A := by
  classical exact if h : e'.val = e then 0 else g ⟨e'.val, hE'.symm.subset ⟨e'.property, h⟩⟩

private theorem sdiffExtendZero_self {α' : Type*} {G' : Graph α' β} {e : β}
    (hE' : E(G') = E(G) \ {e}) {A : Type w} [Zero A] (g : E(G') → A) (he : e ∈ E(G)) :
    sdiffExtendZero hE' g ⟨e, he⟩ = 0 := by
  classical dsimp only [sdiffExtendZero]; split_ifs with h; exacts [rfl, absurd rfl h]

private theorem sdiffExtendZero_ne {α' : Type*} {G' : Graph α' β} {e : β}
    (hE' : E(G') = E(G) \ {e}) {A : Type w} [Zero A] (g : E(G') → A) {e' : E(G)}
    (h : e'.val ≠ e) : sdiffExtendZero hE' g e' = g ⟨e'.val, hE'.symm.subset ⟨e'.property, h⟩⟩ := by
  classical dsimp only [sdiffExtendZero]; split_ifs with h'; exacts [absurd h' h, rfl]

private theorem sdiffExtendZero_sdiffEdge {α' : Type*} {G' : Graph α' β} {e : β}
    (hE' : E(G') = E(G) \ {e}) {A : Type w} [Zero A] (g : E(G') → A) (e' : E(G')) :
    sdiffExtendZero hE' g (sdiffEdge hE' e') = g e' := by
  rw [sdiffExtendZero_ne hE' g (sdiffEdge_ne hE' e')]; rfl

namespace Orientation

/-- Push an orientation `o` of `G` forward to the edge contraction `G.contractEdges C`. -/
@[expose] def contractEdges (o : G.Orientation) (C : Set β) : (G.contractEdges C).Orientation where
  tail e := ⟨G.contractProj C (o.tail ⟨e.val,
      ((G.edgeSet_contractEdges C).subset e.property).1⟩).val, by
    rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ (o.tail _).property⟩
  head e := ⟨G.contractProj C (o.head ⟨e.val,
      ((G.edgeSet_contractEdges C).subset e.property).1⟩).val, by
    rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ (o.head _).property⟩
  isLink e := by
    rw [contractEdges_isLink]; have he := (G.edgeSet_contractEdges C).subset e.property
    exact ⟨(o.tail ⟨e.val, he.1⟩).val,
        (o.head ⟨e.val, he.1⟩).val, o.isLink ⟨e.val, he.1⟩, he.2, rfl, rfl⟩

@[simp, grind =] theorem contractEdges_tail (o : G.Orientation) (C : Set β)
    (e : E(G.contractEdges C)) :
    ((o.contractEdges C).tail e).val =
      G.contractProj C (o.tail ⟨e.val,
          ((G.edgeSet_contractEdges C).subset e.property).1⟩).val := rfl

@[simp, grind =] theorem contractEdges_head (o : G.Orientation) (C : Set β)
    (e : E(G.contractEdges C)) :
    ((o.contractEdges C).head e).val =
      G.contractProj C (o.head ⟨e.val,
          ((G.edgeSet_contractEdges C).subset e.property).1⟩).val := rfl

end Orientation

private theorem card_ne_zero_eq (A : Type w) [Zero A] [Fintype A] [Fintype {a : A // a ≠ 0}] :
    Fintype.card {a : A // a ≠ 0} = Fintype.card A - 1 := by
  classical
  have hcomp := Fintype.card_subtype_compl (fun a : A ↦ a = 0)
  have : Unique {a : A // a = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
  have hu : Fintype.card {a : A // a = 0} = 1 := Fintype.card_unique
  rw [hu] at hcomp; convert hcomp

private theorem sum_filter_sdiff_eq [Fintype E(G)] {α' : Type*} {G' : Graph α' β} [Fintype E(G')]
    {A : Type w} [AddCommGroup A] (e₀ : E(G)) (hE' : E(G') = E(G) \ {e₀.val})
    (P : E(G) → Prop) [DecidablePred P] (Q : E(G') → Prop) [DecidablePred Q]
    (hPQ : ∀ e : E(G'), Q e ↔ P (sdiffEdge hE' e)) (φ : E(G) → A) :
    (∑ e : E(G) with P e, φ e) =
      (if P e₀ then φ e₀ else 0) + ∑ e : E(G') with Q e, φ (sdiffEdge hE' e) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase (Finset.univ : Finset E(G))
    (fun e ↦ if P e then φ e else 0) (Finset.mem_univ e₀)]
  congr 1
  refine (Finset.sum_bij (fun (e : E(G')) _ ↦ sdiffEdge hE' e)
    (fun e _ ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ sdiffEdge_ne hE' e (congrArg Subtype.val heq), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (by simpa [sdiffEdge] using congrArg Subtype.val h))
    (fun e he ↦ ⟨⟨e.val, hE'.symm.subset ⟨e.property, fun h ↦ (Finset.mem_erase.mp he).1
        (Subtype.ext h)⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩) fun e _ ↦ by simp only [hPQ e]).symm

private theorem boundary_restrictDeleteEdges [Finite E(G)] [DecidableEq V(G)] {A : Type w}
    [AddCommGroup A] (o : G.Orientation) {e : β} (he : e ∈ E(G)) (f : E(G) → A) (x : V(G)) :
    (o.restrictDeleteEdges {e}).boundary
        (fun e' ↦ f (sdiffEdge (G.edgeSet_deleteEdges {e}) e')) ⟨x.val, x.property⟩ =
      o.boundary f x -
        ((if o.head ⟨e, he⟩ = x then f ⟨e, he⟩ else 0) -
          (if o.tail ⟨e, he⟩ = x then f ⟨e, he⟩ else 0)) := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.deleteEdges {e}); classical
  let e₀ : E(G) := ⟨e, he⟩; let hE' := G.edgeSet_deleteEdges {e}
  have h1 := sum_filter_sdiff_eq e₀ hE' (fun e' ↦ o.head e' = x)
    (fun e' ↦ (o.restrictDeleteEdges {e}).head e' = ⟨x.val, x.property⟩)
    (fun e' ↦ by simp [Subtype.ext_iff, sdiffEdge]) f
  have h2 := sum_filter_sdiff_eq e₀ hE' (fun e' ↦ o.tail e' = x)
    (fun e' ↦ (o.restrictDeleteEdges {e}).tail e' = ⟨x.val, x.property⟩)
    (fun e' ↦ by simp [Subtype.ext_iff, sdiffEdge]) f
  rw [(o.restrictDeleteEdges {e}).boundary_eq_sum, o.boundary_eq_sum, h1, h2]; abel

private theorem boundary_restrictDeleteEdges_of_eq_zero [Finite E(G)] {A : Type w}
    [AddCommGroup A] (o : G.Orientation) {e : β} (he : e ∈ E(G)) (f : E(G) → A)
    (hf0 : f ⟨e, he⟩ = 0) (x : V(G)) :
    (o.restrictDeleteEdges {e}).boundary
        (fun e' ↦ f (sdiffEdge (G.edgeSet_deleteEdges {e}) e')) ⟨x.val, x.property⟩ =
      o.boundary f x := by
  classical
  rw [boundary_restrictDeleteEdges o he f x, hf0]; simp

private theorem boundary_restrictDeleteEdges_of_isLoopAt [Finite E(G)] {A : Type w}
    [AddCommGroup A] (o : G.Orientation) {e : β} {v : α} (hl : G.IsLoopAt e v)
    (f : E(G) → A) (x : V(G)) :
    (o.restrictDeleteEdges {e}).boundary
        (fun e' ↦ f (sdiffEdge (G.edgeSet_deleteEdges {e}) e')) ⟨x.val, x.property⟩ =
      o.boundary f x := by
  classical
  have hht : o.head ⟨e, hl.edge_mem⟩ = o.tail ⟨e, hl.edge_mem⟩ :=
    ((o.tail_eq_head_iff_isLoopAt ⟨e, hl.edge_mem⟩).mpr (by
      rwa [(o.tail_inc ⟨e, hl.edge_mem⟩).eq_or_eq_of_isLink hl |>.elim id id])).symm
  rw [boundary_restrictDeleteEdges o hl.edge_mem f x, hht, sub_self, sub_zero]

/-- **Loop-deletion flow-counting identity**: if `e` is a loop of `G`, then
`G.flowCount A = (Fintype.card A - 1) * (G.deleteEdges {e}).flowCount A`. -/
theorem flowCount_deleteEdges_isLoopAt [Finite E(G)] {e : β} {v : α} (hl : G.IsLoopAt e v)
    (A : Type w) [AddCommGroup A] [Fintype A] :
    G.flowCount A = (Fintype.card A - 1) * (G.deleteEdges {e}).flowCount A := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.deleteEdges {e}); classical
  let o := Orientation.ofEdgeEnds G; let o' := o.restrictDeleteEdges {e}
  rw [← o.flowCount_eq A, ← o'.flowCount_eq A, o.flowCount_def A, o'.flowCount_def A]
  let e₀ : E(G) := ⟨e, hl.edge_mem⟩; have hE' := G.edgeSet_deleteEdges {e}
  let ext (g : E(G.deleteEdges {e}) → A) (a : A) (e' : E(G)) : A :=
    if e' = e₀ then a else sdiffExtendZero hE' g e'
  have hne_s (e' : E(G.deleteEdges {e})) : sdiffEdge hE' e' ≠ e₀ :=
    fun h ↦ sdiffEdge_ne hE' e' (congrArg Subtype.val h)
  have hfn (g : E(G.deleteEdges {e}) → A) (a : A) :
      (fun e' ↦ ext g a (sdiffEdge hE' e')) = g :=
    funext fun e' ↦ by simp [ext, hne_s e', sdiffExtendZero_sdiffEdge]
  have hequiv :
      {f : E(G) → A // o.IsNowhereZeroFlow f} ≃
        {a : A // a ≠ 0} × {g : E(G.deleteEdges {e}) → A // o'.IsNowhereZeroFlow g} :=
    { toFun := fun f ↦
        (⟨f.val e₀, ((o.isNowhereZeroFlow_def f.val).mp f.property).2 e₀⟩,
          ⟨fun e' ↦ f.val (sdiffEdge hE' e'), (o'.isNowhereZeroFlow_def _).mpr
            ⟨(o'.isFlow_def _).mpr fun x ↦ by
              rw [boundary_restrictDeleteEdges_of_isLoopAt o hl f.val ⟨x.val, x.property⟩]
              exact (o.isFlow_def f.val).mp
                  ((o.isNowhereZeroFlow_def f.val).mp f.property).1 ⟨x.val, x.property⟩,
            fun e' ↦ ((o.isNowhereZeroFlow_def f.val).mp f.property).2 (sdiffEdge hE' e')⟩⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨g, hg⟩⟩ ↦ ⟨ext g a, (o.isNowhereZeroFlow_def _).mpr
        ⟨(o.isFlow_def _).mpr fun x ↦ by
          rw [← boundary_restrictDeleteEdges_of_isLoopAt o hl (ext g a) x, hfn]
          exact (o'.isFlow_def g).mp ((o'.isNowhereZeroFlow_def g).mp hg).1 ⟨x.val, x.property⟩,
        fun e' ↦ by
          by_cases he : e' = e₀
          · simp [ext, he, ha]
          · have hne : e'.val ≠ e := fun h ↦ he (Subtype.ext h)
            simp only [ext, he, ↓reduceIte, sdiffExtendZero_ne hE' g hne]
            exact ((o'.isNowhereZeroFlow_def g).mp hg).2 ⟨e'.val, hE'.symm.subset ⟨e'.property,
                hne⟩⟩⟩⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e' ↦ by
        by_cases he : e' = e₀
        · simp [ext, he]
        · have hne : e'.val ≠ e := fun h ↦ he (Subtype.ext h)
          simp only [ext, he, ↓reduceIte, sdiffExtendZero_ne hE' _ hne]; rfl)
      right_inv := fun ⟨⟨a, _⟩, ⟨g, _⟩⟩ ↦
        Prod.ext (Subtype.ext (by simp [ext])) (Subtype.ext (hfn g a)) }
  rw [Fintype.card_congr hequiv, Fintype.card_prod, card_ne_zero_eq A]

private theorem contractProj_singleton_eq_iff {e : β} {u v : α} (hlink : G.IsLink e u v)
    {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {e} x = G.contractProj {e} y ↔
      x = y ∨ ((x = u ∨ x = v) ∧ (y = u ∨ y = v)) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]; constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact .inl rfl
    | @cons a b c f hf p ih =>
      rw [restrict_isLink] at hf; have hf' : f = e := Set.mem_singleton_iff.mp hf.1; subst hf'
      have hab : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by
        rcases hlink.isLink_iff.mp hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases ih hf.2.right_mem with rfl | ⟨_, hc⟩; exacts [.inr hab, .inr ⟨hab.1, hc⟩]
  · rintro (rfl | ⟨hxuv, hyuv⟩)
    · exact Reachable.refl hx
    · have huv : (G.restrict {e}).Reachable u v := IsLink.reachable (e := e) ⟨rfl, hlink⟩
      rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
      exacts [Reachable.refl hlink.left_mem, huv, huv.symm, Reachable.refl hlink.right_mem]

private theorem boundary_single [Finite E(G)] [DecidableEq E(G)] [DecidableEq V(G)]
    {A : Type w} [AddCommGroup A] (o : G.Orientation) (e₀ : E(G)) (c : A) (x : V(G)) :
    o.boundary (fun e' ↦ if e' = e₀ then c else 0) x =
      (if o.head e₀ = x then c else 0) - (if o.tail e₀ = x then c else 0) := by
  let _ := Fintype.ofFinite E(G)
  have hq (q : E(G) → V(G)) :
      (∑ e' : E(G) with q e' = x, if e' = e₀ then c else 0) = if q e₀ = x then c else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single e₀
      (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
  rw [o.boundary_eq_sum, hq o.head, hq o.tail]

private theorem boundary_contractEdges_of_eq_zero [Finite E(G)] {A : Type w} [AddCommGroup A]
    (o : G.Orientation) {e : β} {u v : α} (hlink : G.IsLink e u v) (hne : u ≠ v)
    (f : E(G) → A) (hf0 : f ⟨e, hlink.edge_mem⟩ = 0) :
    let o_c := o.contractEdges {e}
    let g : E(G.contractEdges {e}) → A := fun e' ↦ f (sdiffEdge (G.edgeSet_contractEdges {e}) e')
    let w₀ : V(G.contractEdges {e}) := ⟨G.contractProj {e} u, by
      rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hlink.left_mem⟩
    o_c.boundary g w₀ =
        o.boundary f ⟨u, hlink.left_mem⟩ + o.boundary f ⟨v, hlink.right_mem⟩ ∧
      ∀ (x : V(G)), x.val ≠ u → x.val ≠ v →
        o_c.boundary g ⟨G.contractProj {e} x.val, by
          rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ x.property⟩ =
              o.boundary f x := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.contractEdges {e}); classical
  intro o_c g w₀
  let e₀ : E(G) := ⟨e, hlink.edge_mem⟩; let uV : V(G) := ⟨u, hlink.left_mem⟩
  let vV : V(G) := ⟨v, hlink.right_mem⟩; have huv : uV ≠ vV := fun h ↦ hne (congrArg Subtype.val h)
  have hEc := G.edgeSet_contractEdges {e}
  have hsum_split (Q : E(G) → V(G)) :
      (∑ e' : E(G.contractEdges {e}) with
        G.contractProj {e} (Q (sdiffEdge hEc e')).val = G.contractProj {e} u,
        f (sdiffEdge hEc e')) =
      (∑ e' : E(G) with Q e' = uV, f e') + (∑ e' : E(G) with Q e' = vV, f e') := by
    have hfilt : (Finset.univ.filter fun e' : E(G.contractEdges {e}) ↦
        G.contractProj {e} (Q (sdiffEdge hEc e')).val = G.contractProj {e} u) =
        (Finset.univ.filter fun e' : E(G.contractEdges {e}) ↦ Q (sdiffEdge hEc e') = uV) ∪
          (Finset.univ.filter fun e' : E(G.contractEdges {e}) ↦ Q (sdiffEdge hEc e') = vV) := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [eq_comm, contractProj_singleton_eq_iff hlink hlink.left_mem]
      simp [Subtype.ext_iff, uV, vV, eq_comm]
    rw [hfilt, Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2))]
    have hq (w : V(G)) : (∑ e' : E(G.contractEdges {e}) with Q (sdiffEdge hEc e') = w,
        f (sdiffEdge hEc e')) = ∑ e' : E(G) with Q e' = w, f e' := by
      have h := sum_filter_sdiff_eq e₀ hEc (fun e' ↦ Q e' = w)
        (fun e' ↦ Q (sdiffEdge hEc e') = w) (fun _ ↦ Iff.rfl) f
      rw [show (if Q e₀ = w then f e₀ else 0) = 0 by simp [e₀, hf0], zero_add] at h; exact h.symm
    rw [hq uV, hq vV]
  refine ⟨?_, fun x hxu hxv ↦ ?_⟩
  · rw [o_c.boundary_eq_sum, o.boundary_eq_sum, o.boundary_eq_sum]
    have hw {Q : E(G) → V(G)} {Qc : E(G.contractEdges {e}) → V(G.contractEdges {e})}
        (hQc : ∀ e', (Qc e').val = G.contractProj {e} (Q (sdiffEdge hEc e')).val) :
        (∑ e' : E(G.contractEdges {e}) with Qc e' = w₀, g e') =
          (∑ e' : E(G) with Q e' = uV, f e') + (∑ e' : E(G) with Q e' = vV, f e') := by
      rw [← hsum_split Q]
      exact Finset.sum_congr (Finset.filter_congr fun e' _ ↦ by rw [Subtype.ext_iff, hQc])
        fun _ _ ↦ rfl
    rw [hw (Orientation.contractEdges_head o {e}), hw (Orientation.contractEdges_tail o {e})]; abel
  · rw [o_c.boundary_eq_sum, o.boundary_eq_sum]
    have hproj : ∀ z : α, G.contractProj {e} z = G.contractProj {e} x.val ↔ z = x.val := fun z ↦ by
      rw [eq_comm, contractProj_singleton_eq_iff hlink x.property]; simp [hxu, hxv, eq_comm]
    let xC : V(G.contractEdges {e}) := ⟨G.contractProj {e} x.val, by
      rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ x.property⟩
    have hx {Q : E(G) → V(G)} {Qc : E(G.contractEdges {e}) → V(G.contractEdges {e})}
        (hQc : ∀ e', (Qc e').val = G.contractProj {e} (Q (sdiffEdge hEc e')).val) :
        (∑ e' : E(G.contractEdges {e}) with Qc e' = xC, g e') =
          ∑ e' : E(G) with Q e' = x, f e' := by
      have h := sum_filter_sdiff_eq e₀ hEc (fun e' ↦ Q e' = x) (fun e' ↦ Qc e' = xC)
        (fun e' ↦ by rw [Subtype.ext_iff, hQc]; exact (hproj _).trans Subtype.ext_iff.symm) f
      rw [show (if Q e₀ = x then f e₀ else 0) = 0 by simp [e₀, hf0], zero_add] at h; exact h.symm
    rw [hx (Orientation.contractEdges_head o {e}), hx (Orientation.contractEdges_tail o {e})]

private noncomputable def contractEdgesFlowEquiv [Finite E(G)] (o : G.Orientation) {e : β}
    {u v : α} (hlink : G.IsLink e u v) (hne : u ≠ v) (A : Type w) [AddCommGroup A] :
    {g : E(G.contractEdges {e}) → A // (o.contractEdges {e}).IsNowhereZeroFlow g} ≃
      {f : E(G) → A // o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0} := by
  classical
  let o_c := o.contractEdges {e}; let e₀ : E(G) := ⟨e, hlink.edge_mem⟩
  let uV : V(G) := ⟨u, hlink.left_mem⟩; let vV : V(G) := ⟨v, hlink.right_mem⟩
  have hEc := G.edgeSet_contractEdges {e}
  let w₀ : V(G.contractEdges {e}) := ⟨G.contractProj {e} u, by
    rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hlink.left_mem⟩
  have hends : (o.tail e₀ = uV ∧ o.head e₀ = vV) ∨ (o.tail e₀ = vV ∧ o.head e₀ = uV) := by
    simpa [Subtype.ext_iff, uV, vV] using (o.isLink e₀).eq_and_eq_or_eq_and_eq hlink
  have hne_th : o.tail e₀ ≠ o.head e₀ := by
    rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh]
    exacts [fun h ↦ hne (congrArg Subtype.val h), fun h ↦ hne (congrArg Subtype.val h.symm)]
  have hne_uvV : uV ≠ vV := fun h ↦ hne (congrArg Subtype.val h)
  have hsum_single (c : A) :
      o.boundary (fun e' ↦ if e' = e₀ then c else 0) uV +
        o.boundary (fun e' ↦ if e' = e₀ then c else 0) vV = 0 := by
    rw [boundary_single, boundary_single]
    rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hne_uvV, hne_uvV.symm]
  have hsingle_off (c : A) {x : V(G)} (hxu : x.val ≠ u) (hxv : x.val ≠ v) :
      o.boundary (fun e' ↦ if e' = e₀ then c else 0) x = 0 := by
    rw [boundary_single]
    rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp [show o.head e₀ ≠ x from fun h ↦ hxv (congrArg Subtype.val (hh.symm.trans h)).symm,
        show o.tail e₀ ≠ x from fun h ↦ hxu (congrArg Subtype.val (ht.symm.trans h)).symm]
    · simp [show o.head e₀ ≠ x from fun h ↦ hxu (congrArg Subtype.val (hh.symm.trans h)).symm,
        show o.tail e₀ ≠ x from fun h ↦ hxv (congrArg Subtype.val (ht.symm.trans h)).symm]
  let extCon (g : E(G.contractEdges {e}) → A) (e' : E(G)) : A :=
    if e' = e₀ then o.boundary (sdiffExtendZero hEc g) (o.tail e₀) else sdiffExtendZero hEc g e'
  have hf_split (f : E(G) → A) :
      f = sdiffExtendZero hEc (fun e'' ↦ f (sdiffEdge hEc e'')) +
        fun e'' ↦ if e'' = e₀ then f e₀ else 0 := funext fun e'' ↦ by
    by_cases h : e'' = e₀
    · rw [h]; simp only [Pi.add_apply, ↓reduceIte]
      rw [sdiffExtendZero_self hEc _ hlink.edge_mem, zero_add]
    · have h1 : e''.val ≠ e := fun hv ↦ h (Subtype.ext hv)
      simp only [Pi.add_apply, sdiffExtendZero_ne hEc _ h1, h, ↓reduceIte, add_zero]; rfl
  exact
    { toFun := fun ⟨g, hg⟩ ↦ ⟨extCon g, by
        let g₀ := sdiffExtendZero hEc g; let c := o.boundary g₀ (o.tail e₀)
        have hg_split : extCon g = g₀ + fun e' ↦ if e' = e₀ then c else 0 := funext fun e' ↦ by
          by_cases he : e' = e₀
          · rw [he]; simp only [extCon, g₀, c, ↓reduceIte, Pi.add_apply]
            rw [sdiffExtendZero_self hEc g hlink.edge_mem, zero_add]
          · simp [extCon, g₀, c, he]
        obtain ⟨hc_w0, hc_other⟩ := boundary_contractEdges_of_eq_zero o hlink hne g₀
          (sdiffExtendZero_self hEc g hlink.edge_mem)
        have hg₀_eq : (fun e' ↦ g₀ (sdiffEdge hEc e')) = g :=
          funext fun e' ↦ sdiffExtendZero_sdiffEdge hEc g e'
        rw [hg₀_eq] at hc_w0 hc_other
        have hg_flow := (o_c.isFlow_def g).mp ((o_c.isNowhereZeroFlow_def g).mp hg).1
        refine ⟨(o.isFlow_def _).mpr fun x ↦ ?_, fun e' he' ↦ ?_⟩
        · rw [hg_split, o.boundary_add]
          by_cases hxt : x = o.tail e₀
          · subst hxt; rw [boundary_single]; simp [hne_th.symm, c]
          · by_cases hxh : x = o.head e₀
            · subst hxh; rw [boundary_single]; simp only [hne_th, ↓reduceIte, sub_zero, c]
              have huv_sum : o.boundary g₀ (o.head e₀) + o.boundary g₀ (o.tail e₀) =
                  o.boundary g₀ uV + o.boundary g₀ vV := by
                rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> [rw [ht, hh, add_comm]; rw [ht, hh]]
              rw [huv_sum, ← hc_w0]; exact hg_flow w₀
            · have hset : x = uV ∨ x = vV ↔ x = o.tail e₀ ∨ x = o.head e₀ := by
                rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh]; simp [or_comm]
              have hne_uv : x ≠ uV ∧ x ≠ vV := not_or.mp (mt hset.mp (not_or.mpr ⟨hxt, hxh⟩))
              have hxu : x.val ≠ u := fun h ↦ hne_uv.1 (Subtype.ext h)
              have hxv : x.val ≠ v := fun h ↦ hne_uv.2 (Subtype.ext h)
              rw [hsingle_off c hxu hxv, add_zero, ← hc_other x hxu hxv]; exact hg_flow _
        · have hne' : e' ≠ e₀ := fun h ↦ he' (congrArg Subtype.val h)
          simp only [extCon, hne', ↓reduceIte, sdiffExtendZero_ne hEc g he']
          exact ((o_c.isNowhereZeroFlow_def g).mp hg).2 ⟨e'.val, hEc.symm.subset ⟨e'.property,
              he'⟩⟩⟩
      invFun := fun ⟨f, hf_flow, hf_nz⟩ ↦ ⟨fun e' ↦ f (sdiffEdge hEc e'), by
        let g : E(G.contractEdges {e}) → A := fun e' ↦ f (sdiffEdge hEc e')
        let f₀ := sdiffExtendZero hEc g
        have hf_sub : f₀ = f - fun e' ↦ if e' = e₀ then f e₀ else 0 :=
          eq_sub_of_add_eq (hf_split f).symm
        obtain ⟨hc_w0, hc_other⟩ := boundary_contractEdges_of_eq_zero o hlink hne f₀
          (sdiffExtendZero_self hEc g hlink.edge_mem)
        rw [show (fun e' ↦ f₀ (sdiffEdge hEc e')) = g from
          funext fun e' ↦ sdiffExtendZero_sdiffEdge hEc g e'] at hc_w0 hc_other
        have hfl := (o.isFlow_def f).mp hf_flow
        refine (o_c.isNowhereZeroFlow_def g).mpr ⟨(o_c.isFlow_def g).mpr fun w ↦ ?_,
          fun e' ↦ hf_nz (sdiffEdge hEc e') (sdiffEdge_ne hEc e')⟩
        by_cases hw : w = w₀
        · subst hw; rw [hc_w0, hf_sub, o.boundary_sub, o.boundary_sub, hfl uV, hfl vV, zero_sub,
            zero_sub, ← neg_add, hsum_single (f e₀), neg_zero]
        · obtain ⟨x, hxV, hxw⟩ := (vertexSet_contractEdges G {e} ▸ w.property :
            w.val ∈ G.contractProj {e} '' V(G))
          have hxu : x ≠ u := fun h ↦ hw (Subtype.ext (by rw [← hxw, h]))
          have hxv : x ≠ v := fun h ↦ hw (Subtype.ext (by
            have hp : G.contractProj {e} u = G.contractProj {e} v :=
              (contractProj_singleton_eq_iff hlink hlink.left_mem).mpr (.inr ⟨.inl rfl, .inr rfl⟩)
            rw [← hxw, h, ← hp]))
          rw [show w = ⟨G.contractProj {e} x, by
                rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hxV⟩ from
              Subtype.ext hxw.symm,
            hc_other ⟨x, hxV⟩ hxu hxv, hf_sub, o.boundary_sub, hfl ⟨x, hxV⟩,
            hsingle_off (f e₀) hxu hxv, sub_zero]⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun e' ↦ by
        simp [extCon, show sdiffEdge hEc e' ≠ e₀ from
          fun h ↦ sdiffEdge_ne hEc e' (congrArg Subtype.val h), sdiffExtendZero_sdiffEdge])
      right_inv := fun ⟨f, hf_flow, _⟩ ↦ Subtype.ext (funext fun e' ↦ by
        by_cases he : e' = e₀
        · have h0 : o.boundary f (o.tail e₀) = 0 := (o.isFlow_def f).mp hf_flow (o.tail e₀)
          rw [hf_split f, o.boundary_add, boundary_single] at h0
          simp only [hne_th.symm, ↓reduceIte, zero_sub] at h0
          rw [he]; simp only [extCon, ↓reduceIte]
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
        · have h1 : e'.val ≠ e := fun hv ↦ he (Subtype.ext hv)
          simp only [extCon, he, ↓reduceIte, sdiffExtendZero_ne hEc _ h1]; rfl) }

private noncomputable def deleteEdgesZeroFlowEquiv [Finite E(G)] (o : G.Orientation) {e : β}
    (heG : e ∈ E(G)) (A : Type w) [AddCommGroup A] :
    {f : E(G) → A // (o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0) ∧ ¬ f ⟨e, heG⟩ ≠ 0} ≃
      {h : E(G.deleteEdges {e}) → A // (o.restrictDeleteEdges {e}).IsNowhereZeroFlow h} := by
  classical
  let e₀ : E(G) := ⟨e, heG⟩; let o_d := o.restrictDeleteEdges {e}
  have hEd := G.edgeSet_deleteEdges {e}
  exact
    { toFun := fun ⟨f, ⟨hf_flow, hf_nz⟩, hfe0⟩ ↦ ⟨fun e' ↦ f (sdiffEdge hEd e'), by
        refine (o_d.isNowhereZeroFlow_def _).mpr ⟨(o_d.isFlow_def _).mpr fun x ↦ ?_,
          fun e' ↦ hf_nz (sdiffEdge hEd e') (sdiffEdge_ne hEd e')⟩
        rw [boundary_restrictDeleteEdges_of_eq_zero o heG f (not_not.mp hfe0) ⟨x.val, x.property⟩]
        exact (o.isFlow_def f).mp hf_flow ⟨x.val, x.property⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨sdiffExtendZero hEd h, by
        have hf0 := sdiffExtendZero_self hEd h heG
        refine ⟨⟨(o.isFlow_def _).mpr fun x ↦ ?_, fun e' he' ↦ ?_⟩, not_not.mpr hf0⟩
        · rw [← boundary_restrictDeleteEdges_of_eq_zero o heG _ hf0 x,
            show (fun e' ↦ sdiffExtendZero hEd h (sdiffEdge hEd e')) = h from
              funext fun e' ↦ sdiffExtendZero_sdiffEdge hEd h e']
          exact (o_d.isFlow_def h).mp ((o_d.isNowhereZeroFlow_def h).mp hh).1 ⟨x.val, x.property⟩
        · rw [sdiffExtendZero_ne hEd h he']
          exact ((o_d.isNowhereZeroFlow_def h).mp hh).2 ⟨e'.val, hEd.symm.subset ⟨e'.property,
              he'⟩⟩⟩
      left_inv := fun ⟨f, _, hfe0⟩ ↦ Subtype.ext (funext fun e' ↦ by
        change sdiffExtendZero hEd (fun e'' ↦ f (sdiffEdge hEd e'')) e' = f e'
        by_cases he : e'.val = e
        · rw [show e' = e₀ from Subtype.ext he, sdiffExtendZero_self hEd _ heG,
            (not_not.mp hfe0).symm]
        · rw [sdiffExtendZero_ne hEd _ he]; rfl)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (funext fun e' ↦ sdiffExtendZero_sdiffEdge hEd h e') }

/-- **Non-loop deletion-contraction identity**: if `e` links distinct vertices `u ≠ v` in a
finite-edge multigraph `G`, then
`(G.contractEdges {e}).flowCount A = G.flowCount A + (G.deleteEdges {e}).flowCount A`. -/
theorem flowCount_contractEdges_eq_add_deleteEdges [Finite E(G)] {e : β} {u v : α}
    (hlink : G.IsLink e u v) (hne : u ≠ v) (A : Type w) [AddCommGroup A] [Fintype A] :
    (G.contractEdges {e}).flowCount A = G.flowCount A + (G.deleteEdges {e}).flowCount A := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.contractEdges {e})
  let _ := Fintype.ofFinite E(G.deleteEdges {e}); classical
  let o := Orientation.ofEdgeEnds G; let o_c := o.contractEdges {e}
  let o_d := o.restrictDeleteEdges {e}; let e₀ : E(G) := ⟨e, hlink.edge_mem⟩
  rw [← o.flowCount_eq A, ← o_c.flowCount_eq A, ← o_d.flowCount_eq A,
    o.flowCount_def A, o_c.flowCount_def A, o_d.flowCount_def A]
  have heq_nz :
      {f : E(G) → A // (o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0) ∧ f e₀ ≠ 0} ≃
        {f : E(G) → A // o.IsNowhereZeroFlow f} :=
    Equiv.subtypeEquivRight fun f ↦ by
      rw [o.isNowhereZeroFlow_def]
      exact ⟨fun ⟨⟨hf, hne'⟩, h0⟩ ↦ ⟨hf, fun e' ↦
        if he : e'.val = e then (Subtype.ext he : e' = e₀) ▸ h0 else hne' e' he⟩,
        fun ⟨hf, hne'⟩ ↦ ⟨⟨hf, fun e' _ ↦ hne' e'⟩, hne' e₀⟩⟩
  have hwrap (Q : (E(G) → A) → Prop) [DecidablePred Q] :
      Fintype.card {x : {f : E(G) → A // o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0} //
        Q x.val} =
      Fintype.card {f : E(G) → A // (o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0) ∧ Q f} :=
    Fintype.card_congr ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, fun x ↦ ⟨⟨x.val,
        x.property.1⟩, x.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let P : {f : E(G) → A // o.IsFlow f ∧ ∀ e' : E(G), e'.val ≠ e → f e' ≠ 0} → Prop :=
    fun f ↦ f.val e₀ ≠ 0
  have hcomp := Fintype.card_subtype_compl P; have hle := Fintype.card_subtype_le P
  have hc1 : Fintype.card {x // P x} = Fintype.card {f : E(G) → A // o.IsNowhereZeroFlow f} :=
    (hwrap (fun f ↦ f e₀ ≠ 0)).trans (Fintype.card_congr heq_nz)
  have hc2 : Fintype.card {x // ¬ P x} =
      Fintype.card {h : E(G.deleteEdges {e}) → A // o_d.IsNowhereZeroFlow h} :=
    (hwrap (fun f ↦ ¬ f e₀ ≠ 0)).trans
      (Fintype.card_congr (deleteEdgesZeroFlowEquiv o hlink.edge_mem A))
  rw [Fintype.card_congr (contractEdgesFlowEquiv o hlink hne A), ← hc1, ← hc2]; omega

end DeletionContraction

/-! ### Tutte's Flow-Counting Invariance and Group-Flow Theorem -/

section TutteGroupFlow

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem flowCount_eq_of_card_eq_aux (A : Type w) [AddCommGroup A] [Fintype A]
    (B : Type w') [AddCommGroup B] [Fintype B] (hcard : Fintype.card A = Fintype.card B) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite E(G)],
      E(G).ncard = n → G.flowCount A = G.flowCount B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α G _ hn
    by_cases hE : E(G) = ∅
    · rw [flowCount_eq_one_of_edgeSet_empty hE A, flowCount_eq_one_of_edgeSet_empty hE B]
    · obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hE
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
      have hdel := ih E(G.deleteEdges {e}).ncard (by
          rw [edgeSet_deleteEdges, ← hn]
          exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _))
        (G.deleteEdges {e}) rfl
      by_cases huv : u = v
      · subst huv
        rw [flowCount_deleteEdges_isLoopAt hlink A, flowCount_deleteEdges_isLoopAt hlink B,
          hcard, hdel]
      · have hcon := ih E(G.contractEdges {e}).ncard (by
            rw [edgeSet_contractEdges, ← hn]
            exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _))
          (G.contractEdges {e}) rfl
        have hA := flowCount_contractEdges_eq_add_deleteEdges hlink huv A
        have hB := flowCount_contractEdges_eq_add_deleteEdges hlink huv B
        omega

/-- **Tutte's flow-counting invariance**: on any finite-edge multigraph `G`, the number of
nowhere-zero `A`-flows depends only on `Fintype.card A`. -/
theorem flowCount_eq_of_card_eq [Finite E(G)] {A : Type w} [AddCommGroup A] [Fintype A]
    {B : Type w'} [AddCommGroup B] [Fintype B] (hcard : Fintype.card A = Fintype.card B) :
    G.flowCount A = G.flowCount B :=
  flowCount_eq_of_card_eq_aux A B hcard E(G).ncard G rfl

/-- Orientation-indexed form of Tutte's flow-counting invariance. -/
theorem Orientation.flowCount_eq_of_card_eq [Finite E(G)] (o : G.Orientation) {A : Type w}
    [AddCommGroup A] [Fintype A] {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) : o.flowCount A = o.flowCount B := by
  rw [o.flowCount_eq A, o.flowCount_eq B]; exact G.flowCount_eq_of_card_eq hcard

/-- **Tutte's Group-Flow Theorem (equal-order form, fixed orientation)**: when
`Fintype.card A = Fintype.card B`, `G` admits a nowhere-zero `A`-flow under `o` iff `B`-flow. -/
theorem Orientation.exists_isNowhereZeroFlow_iff_of_card_eq [Finite E(G)] (o : G.Orientation)
    {A : Type w} [AddCommGroup A] [Fintype A] {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    (∃ f : E(G) → A, o.IsNowhereZeroFlow f) ↔ (∃ g : E(G) → B, o.IsNowhereZeroFlow g) := by
  rw [o.exists_isNowhereZeroFlow_iff_flowCount_pos A,
    o.exists_isNowhereZeroFlow_iff_flowCount_pos B, G.flowCount_eq_of_card_eq hcard]

/-- **Tutte's Group-Flow Theorem (equal-order form)**: when `Fintype.card A = Fintype.card B`, `G`
admits a nowhere-zero `A`-flow under some orientation iff a `B`-flow under some orientation. -/
theorem exists_isNowhereZeroFlow_iff_of_card_eq [Finite E(G)] {A : Type w} [AddCommGroup A]
    [Fintype A] {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    (∃ (o : G.Orientation) (f : E(G) → A), o.IsNowhereZeroFlow f) ↔
      (∃ (o : G.Orientation) (g : E(G) → B), o.IsNowhereZeroFlow g) :=
  ⟨fun ⟨o, f, hf⟩ ↦ ⟨o, (o.exists_isNowhereZeroFlow_iff_of_card_eq hcard).mp ⟨f, hf⟩⟩,
   fun ⟨o, g, hg⟩ ↦ ⟨o, (o.exists_isNowhereZeroFlow_iff_of_card_eq hcard).mpr ⟨g, hg⟩⟩⟩

/-- **Tutte's Group-Flow Theorem (integer `k`-flow equivalence, fixed orientation)**: for `2 ≤ k`
and `Fintype.card A = k`, `G` admits a nowhere-zero `A`-flow under `o` iff an integer `k`-flow. -/
theorem Orientation.exists_isNowhereZeroFlow_iff_exists_isIntKFlow [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) {k : ℕ} (hk : 2 ≤ k) {A : Type w} [AddCommGroup A] [Fintype A]
    (hcard : Fintype.card A = k) :
    (∃ f : E(G) → A, o.IsNowhereZeroFlow f) ↔ (∃ F : E(G) → ℤ, o.IsIntKFlow k F) := by
  have : NeZero k := ⟨by omega⟩
  rw [o.exists_isNowhereZeroFlow_iff_of_card_eq (B := ZMod k) (hcard.trans (ZMod.card k).symm)]
  exact ⟨fun ⟨g, hg⟩ ↦ let ⟨F, hF⟩ := o.exists_intLift hk hg; ⟨F, hF.isIntKFlow⟩,
    fun ⟨F, hF⟩ ↦ ⟨_, o.isNowhereZeroFlow_cast_zmod hk hF⟩⟩

/-- **Tutte's Group-Flow Theorem (integer `k`-flow equivalence)**: on a finite multigraph `G`, for
`2 ≤ k` and `Fintype.card A = k`, `G` admits a nowhere-zero `A`-flow iff an integer `k`-flow. -/
theorem exists_isNowhereZeroFlow_iff_exists_isIntKFlow [Finite V(G)] [Finite E(G)] {k : ℕ}
    (hk : 2 ≤ k) {A : Type w} [AddCommGroup A] [Fintype A] (hcard : Fintype.card A = k) :
    (∃ (o : G.Orientation) (f : E(G) → A), o.IsNowhereZeroFlow f) ↔
      (∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F) :=
  ⟨fun ⟨o, f, hf⟩ ↦ ⟨o, (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard).mp ⟨f, hf⟩⟩,
   fun ⟨o, F, hF⟩ ↦ ⟨o, (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard).mpr ⟨F, hF⟩⟩⟩

end TutteGroupFlow

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def bananaOrient (n : ℕ) :
    (Graph.banana false true (Set.univ : Set (Fin n))).Orientation :=
  ⟨fun _ ↦ ⟨false, by simp⟩, fun _ ↦ ⟨true, by simp⟩, fun _ ↦ by simp⟩

private theorem banana_boundary_eq (n : ℕ) {A : Type w} [AddCommGroup A]
    (f : E(Graph.banana false true (Set.univ : Set (Fin n))) → A)
    (v : V(Graph.banana false true (Set.univ : Set (Fin n)))) :
    (bananaOrient n).boundary f v = if v.val = true then ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩
      else -(∑ i : Fin n, f ⟨i, Set.mem_univ _⟩) := by
  let _ : Fintype E(Graph.banana false true (Set.univ : Set (Fin n))) := Fintype.ofFinite _
  rw [(bananaOrient n).boundary_eq_sum]
  have hsum : (∑ e : E(Graph.banana false true (Set.univ : Set (Fin n))), f e) =
      ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩ :=
    Finset.sum_bij (fun e _ ↦ e.val) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i _ ↦ ⟨⟨i, Set.mem_univ _⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rcases (show v.val = false ∨ v.val = true by cases v.val <;> simp) with hv | hv <;>
    · have hv' : v = ⟨_, by simp⟩ := Subtype.ext hv; subst hv'; simp [bananaOrient, hsum]

private theorem banana_isFlow_iff (n : ℕ) {A : Type w} [AddCommGroup A]
    (f : E(Graph.banana false true (Set.univ : Set (Fin n))) → A) :
    (bananaOrient n).IsFlow f ↔ ∑ i : Fin n, f ⟨i, Set.mem_univ _⟩ = 0 :=
  (Orientation.isFlow_def _ _).trans
    ⟨fun hf ↦ by simpa using (banana_boundary_eq n f ⟨true, by simp⟩).symm.trans (hf _),
     fun h0 v ↦ by rw [banana_boundary_eq n, h0]; simp⟩

/-- Negative witness: the 1-edge banana multigraph (a bridge) has flow count `0`. -/
theorem flowCount_banana_bool_fin_one (A : Type w) [AddCommGroup A] [Fintype A] :
    (Graph.banana false true (Set.univ : Set (Fin 1))).flowCount A = 0 := by
  let o := bananaOrient 1; rw [← o.flowCount_eq A, o.flowCount_eq_zero_iff A]
  rintro ⟨f, hf⟩
  exact ((o.isNowhereZeroFlow_def f).mp hf).2 ⟨0, Set.mem_univ _⟩
    (by simpa using (banana_isFlow_iff 1 f).mp ((o.isNowhereZeroFlow_def f).mp hf).1)

/-- Positive witness: the 2-edge banana multigraph has flow count `Fintype.card A - 1`. -/
theorem flowCount_banana_bool_fin_two (A : Type w) [AddCommGroup A] [Fintype A] :
    (Graph.banana false true (Set.univ : Set (Fin 2))).flowCount A = Fintype.card A - 1 := by
  let G := Graph.banana false true (Set.univ : Set (Fin 2)); let o := bananaOrient 2
  let _ := Fintype.ofFinite E(G); classical
  rw [← o.flowCount_eq A, o.flowCount_def A]
  have heq : {f : E(G) → A // o.IsNowhereZeroFlow f} ≃ {a : A // a ≠ 0} :=
    { toFun := fun f ↦ ⟨f.val ⟨0, Set.mem_univ _⟩,
        ((o.isNowhereZeroFlow_def f.val).mp f.property).2 _⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨fun e ↦ if e.val = 0 then a else -a, (o.isNowhereZeroFlow_def _).mpr
          ⟨(banana_isFlow_iff 2 _).mpr (by simp [Fin.sum_univ_two]),
            fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [ha]⟩⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun ⟨i, _⟩ ↦ by
        have hb := (banana_isFlow_iff 2 f).mp ((o.isNowhereZeroFlow_def f).mp hf).1
        rw [Fin.sum_univ_two] at hb
        fin_cases i; exacts [rfl, (eq_neg_of_add_eq_zero_right hb).symm])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  rw [Fintype.card_congr heq, card_ne_zero_eq A]

/-- Non-vacuity witness on the 2-edge banana multigraph comparing `Fin 2 → ZMod 2` and `ZMod 4`. -/
theorem flowCount_banana_bool_fin_two_klein_eq_zmod_four :
    let B₂ := Graph.banana false true (Set.univ : Set (Fin 2))
    B₂.flowCount (Fin 2 → ZMod 2) = B₂.flowCount (ZMod 4) ∧ B₂.flowCount (ZMod 4) = 3 := by
  dsimp only
  rw [flowCount_banana_bool_fin_two (Fin 2 → ZMod 2), flowCount_banana_bool_fin_two (ZMod 4)]
  simp [ZMod.card]

private abbrev k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

private def k4Orient : k4Graph.Orientation where
  tail e := ⟨Sym2.lift ⟨fun a b ↦ min a b, fun a b ↦ min_comm a b⟩ e.val, Set.mem_univ _⟩
  head e := ⟨Sym2.lift ⟨fun a b ↦ max a b, fun a b ↦ max_comm a b⟩ e.val, Set.mem_univ _⟩
  isLink e := by
    obtain ⟨s, hs⟩ := e; induction s with | mk a b =>
    have hab : a ≠ b := by simpa [k4Graph, SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff] using hs
    rw [ofSimpleGraph_isLink]; refine ⟨?_, by simpa [SimpleGraph.top_adj] using hab⟩
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

private def k4EdgeOfFin : Fin 6 → E(k4Graph)
  | 0 => ⟨s(0, 1), by simp [k4Graph]⟩ | 1 => ⟨s(0, 2), by simp [k4Graph]⟩
  | 2 => ⟨s(0, 3), by simp [k4Graph]⟩ | 3 => ⟨s(1, 2), by simp [k4Graph]⟩
  | 4 => ⟨s(1, 3), by simp [k4Graph]⟩ | 5 => ⟨s(2, 3), by simp [k4Graph]⟩

private def k4EdgeEquiv : Fin 6 ≃ E(k4Graph) where
  toFun := k4EdgeOfFin
  invFun e :=
    if e.val = s(0, 1) then 0 else if e.val = s(0, 2) then 1 else if e.val = s(0, 3) then 2
    else if e.val = s(1, 2) then 3 else if e.val = s(1, 3) then 4 else 5
  left_inv k := by fin_cases k <;> decide
  right_inv e := by
    obtain ⟨s, hs⟩ := e; induction s with | mk a b =>
    have hab : a ≠ b := by simpa [k4Graph, SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff] using hs
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact Subtype.ext (by simp [k4EdgeOfFin])

private abbrev K4Triple (A : Type w) [AddCommGroup A] : Type w :=
  {p : A × A × A // p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
    p.1 + p.2.1 ≠ 0 ∧ p.2.2 - p.1 ≠ 0 ∧ p.2.1 + p.2.2 ≠ 0}

private noncomputable def k4_flow_equiv {A : Type w} [AddCommGroup A] :
    {f : E(k4Graph) → A // k4Orient.IsNowhereZeroFlow f} ≃ K4Triple A := by
  classical
  let e01 := k4EdgeEquiv 0; let e02 := k4EdgeEquiv 1; let e03 := k4EdgeEquiv 2
  let e12 := k4EdgeEquiv 3; let e13 := k4EdgeEquiv 4; let e23 := k4EdgeEquiv 5
  have hbd (f : E(k4Graph) → A) :
      k4Orient.IsFlow f ↔
        f e01 = f e12 + f e13 ∧ f e02 = f e23 - f e12 ∧ f e03 = -(f e13 + f e23) := by
    let _ : Fintype E(k4Graph) := Fintype.ofFinite E(k4Graph)
    have hb (v : Fin 4) : k4Orient.boundary f ⟨v, Set.mem_univ _⟩ =
        (∑ k : Fin 6, if (k4Orient.head (k4EdgeEquiv k)).val = v then f (k4EdgeEquiv k) else 0) -
        (∑ k : Fin 6, if (k4Orient.tail (k4EdgeEquiv k)).val =
            v then f (k4EdgeEquiv k) else 0) := by
      have hp (q : E(k4Graph) → V(k4Graph)) :
          (∑ e : E(k4Graph) with q e = ⟨v, Set.mem_univ _⟩, f e) =
            ∑ k : Fin 6, if (q (k4EdgeEquiv k)).val = v then f (k4EdgeEquiv k) else 0 := by
        rw [Finset.sum_filter]
        exact (Fintype.sum_equiv k4EdgeEquiv _ _ fun k ↦ by simp [Subtype.ext_iff]).symm
      rw [k4Orient.boundary_eq_sum, hp, hp]
    have ht : (k4Orient.tail e01).val = 0 ∧ (k4Orient.tail e02).val = 0 ∧
        (k4Orient.tail e03).val = 0 ∧ (k4Orient.tail e12).val = 1 ∧
        (k4Orient.tail e13).val = 1 ∧ (k4Orient.tail e23).val = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hh : (k4Orient.head e01).val = 1 ∧ (k4Orient.head e02).val = 2 ∧
        (k4Orient.head e03).val = 3 ∧ (k4Orient.head e12).val = 2 ∧
        (k4Orient.head e13).val = 3 ∧ (k4Orient.head e23).val = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h0123 : (∀ v : V(k4Graph), k4Orient.boundary f v = 0) ↔
        (-(f e01 + f e02 + f e03) = 0 ∧ f e01 - (f e12 + f e13) = 0 ∧
          (f e02 + f e12) - f e23 = 0 ∧ f e03 + f e13 + f e23 = 0) := by
      have hs (v : Fin 4) : k4Orient.boundary f ⟨v, Set.mem_univ _⟩ =
          if v = 0 then -(f e01 + f e02 + f e03)
          else if v = 1 then f e01 - (f e12 + f e13)
          else if v = 2 then (f e02 + f e12) - f e23 else f e03 + f e13 + f e23 := by
        fin_cases v <;> simp [hb, Fin.sum_univ_six, e01, e02, e03, e12, e13, e23, hh, ht]
      refine ⟨fun h ↦ ⟨by simpa [hs] using h ⟨0, Set.mem_univ _⟩,
          by simpa [hs] using h ⟨1, Set.mem_univ _⟩, by simpa [hs] using h ⟨2, Set.mem_univ _⟩,
          by simpa [hs] using h ⟨3, Set.mem_univ _⟩⟩,
        fun ⟨b0, b1, b2, b3⟩ ⟨v, _⟩ ↦ by
          fin_cases v
          exacts [by simpa [hs] using b0, by simpa [hs] using b1,
            by simpa [hs] using b2, by simpa [hs] using b3]⟩
    rw [Orientation.isFlow_def, h0123]
    refine ⟨fun ⟨_, c1, c2, c3⟩ ↦ ⟨sub_eq_zero.mp c1, eq_sub_of_add_eq (sub_eq_zero.mp c2),
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact c3)⟩,
      fun ⟨a1, a2, a3⟩ ↦ ⟨by rw [a1, a2, a3]; abel, by rw [a1, sub_self],
        by rw [a2]; abel, by rw [a3]; abel⟩⟩
  let build : A × A × A → E(k4Graph) → A := fun p e ↦
    match k4EdgeEquiv.symm e with
    | 0 => p.1 + p.2.1 | 1 => p.2.2 - p.1 | 2 => -(p.2.1 + p.2.2)
    | 3 => p.1 | 4 => p.2.1 | 5 => p.2.2
  exact
    { toFun := fun ⟨f, hf⟩ ↦
        have hfl := (hbd f).mp ((k4Orient.isNowhereZeroFlow_def f).mp hf).1
        have hnz := ((k4Orient.isNowhereZeroFlow_def f).mp hf).2
        ⟨(f e12, f e13, f e23), hnz e12, hnz e13, hnz e23,
          hfl.1 ▸ hnz e01, hfl.2.1 ▸ hnz e02, neg_ne_zero.mp (hfl.2.2 ▸ hnz e03)⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨build p, (k4Orient.isNowhereZeroFlow_def _).mpr
          ⟨(hbd _).mpr (by simp [build, e01, e02, e03, e12, e13, e23]), fun e ↦ by
            rw [← k4EdgeEquiv.apply_symm_apply e]
            rcases k4EdgeEquiv.symm e with ⟨_ | _ | _ | _ | _ | _ | _, hk⟩
            exacts [hp.2.2.2.1, hp.2.2.2.2.1, neg_ne_zero.mpr hp.2.2.2.2.2,
              hp.1, hp.2.1, hp.2.2.1, by omega]⟩⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun e ↦ by
        have hfl := (hbd f).mp ((k4Orient.isNowhereZeroFlow_def f).mp hf).1
        rw [← k4EdgeEquiv.apply_symm_apply e]; generalize k4EdgeEquiv.symm e = k
        fin_cases k <;> first | exact hfl.1.symm | exact hfl.2.1.symm | exact hfl.2.2.symm | rfl)
      right_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ Subtype.ext (by simp [build, e12, e13, e23]) }

private theorem k4_flowCount_eq (A : Type w) [AddCommGroup A] [Fintype A]
    [Fintype (K4Triple A)] : k4Graph.flowCount A = Fintype.card (K4Triple A) := by
  let _ := Fintype.ofFinite E(k4Graph); classical
  rw [← k4Orient.flowCount_eq A, k4Orient.flowCount_def A, Fintype.card_congr k4_flow_equiv]

private theorem k4_zmod_two_card : Fintype.card (K4Triple (ZMod 2)) = 0 := by decide

private theorem k4_zmod_three_card : Fintype.card (K4Triple (ZMod 3)) = 0 := by decide

private theorem k4_zmod_four_card : Fintype.card (K4Triple (ZMod 4)) = 6 := by decide

/-- Negative witness: `K_4` admits no nowhere-zero `ZMod 2`-flow (`flowCount (ZMod 2) = 0`). -/
theorem flowCount_k4_zmod_two :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).flowCount (ZMod 2) = 0 :=
  (k4_flowCount_eq (ZMod 2)).trans k4_zmod_two_card

/-- Negative witness: `K_4` admits no nowhere-zero `ZMod 3`-flow (`flowCount (ZMod 3) = 0`) and
consequently admits no nowhere-zero integer `3`-flow. -/
theorem flowCount_k4_zmod_three :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    K₄.flowCount (ZMod 3) = 0 ∧ ¬ ∃ (o : K₄.Orientation) (F : E(K₄) → ℤ), o.IsIntKFlow 3 F := by
  dsimp only
  have hz : k4Graph.flowCount (ZMod 3) = 0 := (k4_flowCount_eq (ZMod 3)).trans k4_zmod_three_card
  refine ⟨hz, fun ⟨o, F, hF⟩ ↦ ?_⟩
  obtain ⟨o', f, hf⟩ := (k4Graph.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by omega)
    (A := ZMod 3) (ZMod.card 3)).mpr ⟨o, F, hF⟩
  have hpos := (o'.exists_isNowhereZeroFlow_iff_flowCount_pos (ZMod 3)).mp ⟨f, hf⟩; omega

/-- Positive witness on `K_4`: `K_4` has `6` nowhere-zero `(Fin 2 → ZMod 2)`-flows and `6`
nowhere-zero `ZMod 4`-flows, and admits a nowhere-zero integer `4`-flow. -/
theorem flowCount_k4_klein_eq_zmod_four :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    K₄.flowCount (Fin 2 → ZMod 2) = K₄.flowCount (ZMod 4) ∧ K₄.flowCount (ZMod 4) = 6 ∧
      ∃ (o : K₄.Orientation) (F : E(K₄) → ℤ), o.IsIntKFlow 4 F := by
  dsimp only
  have hcard_eq : Fintype.card (Fin 2 → ZMod 2) = Fintype.card (ZMod 4) := by simp [ZMod.card]
  have hflow4 : k4Graph.flowCount (ZMod 4) = 6 := (k4_flowCount_eq (ZMod 4)).trans k4_zmod_four_card
  exact ⟨k4Graph.flowCount_eq_of_card_eq hcard_eq, hflow4,
    (k4Graph.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by omega) (A := ZMod 4)
      (ZMod.card 4)).mp ⟨k4Orient, (k4Orient.exists_isNowhereZeroFlow_iff_flowCount_pos _).mpr
        (by omega)⟩⟩

/-- Positive witness of Tutte's Group-Flow Theorem on `K_4`: `K_4` admits a nowhere-zero
`(Fin 3 → ZMod 2)`-flow iff it admits a nowhere-zero integer `8`-flow, and both exist. -/
theorem exists_k4_fin_three_zmod_two_flow_iff_int_eight_flow :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    ((∃ (o : K₄.Orientation) (f : E(K₄) → (Fin 3 → ZMod 2)), o.IsNowhereZeroFlow f) ↔
      (∃ (o : K₄.Orientation) (F : E(K₄) → ℤ), o.IsIntKFlow 8 F)) ∧
      (∃ (o : K₄.Orientation) (f : E(K₄) → (Fin 3 → ZMod 2)), o.IsNowhereZeroFlow f) := by
  dsimp only
  refine ⟨k4Graph.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (by omega)
    (by simp [ZMod.card]), k4Orient,
    (k4_flow_equiv.symm ⟨(![1, 0, 0], ![0, 1, 0], ![1, 1, 0]), by
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩).val,
    (k4_flow_equiv.symm _).property⟩

end Witnesses

end Graph
