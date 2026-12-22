/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Restriction
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism

/-!
# Unit Vector Flows and Canonical Open Flow Conjectures

Theory of $d$-dimensional Euclidean unit vector flows on finite multigraphs (`Graph α β`) and
canonical `Prop` formulations of Jain's Unit Vector Flow Conjecture and Tutte's 5-Flow Conjecture,
proved under standard Lean axioms.

## Main declarations

* `Graph.Orientation.not_exists_isNowhereZeroFlow_of_isBridge`,
  `Graph.not_exists_isNowhereZeroFlow_of_isBridge`, `Graph.Iso.isBridge_iff`: general bridge
  obstruction and isomorphism invariance of bridges.
* `Graph.Orientation.IsUnitVectorFlow`, `Graph.Orientation.exists_isUnitVectorFlow_iff_sphere`,
  `Graph.Iso.exists_isUnitVectorFlow_iff`, `Graph.Iso.exists_isIntKFlow_iff`: unit vector flows,
  sphere-flow equivalence, and `Graph.Iso` invariance.
* `Graph.not_exists_isUnitVectorFlow_of_isBridge`,
  `Graph.not_exists_isUnitVectorFlow_of_zero_dim`, `Graph.IsEven.exists_isUnitVectorFlow`,
  `Graph.exists_isUnitVectorFlow_banana_two`, `Graph.not_exists_isUnitVectorFlow_banana_one`.
* `Graph.JainUnitVectorFlowConjecture`, `Graph.TutteFiveFlowConjecture`,
  `Graph.TutteCubicFiveFlowConjecture`, universe-polymorphic elimination, `_iff_univ`
  equivalences, and `Graph.TutteFiveFlowConjecture.tutteCubicFiveFlowConjecture`.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6 (1954),
  80–91.
* K. Jain, *Unit vector flows*, Open Problem Garden.
* Nikolay Ulyanov, *Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows
  Conjecture*, arXiv:2603.23328 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

universe u v u' v' w

namespace Graph

/-! ### General Bridge Obstruction for Group Flows and Isomorphism Invariance of Bridges -/

section BridgeObstruction

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Under any orientation of a finite-edge multigraph `G`, a bridge `e` obstructs the existence of
a nowhere-zero flow over any abelian group `A`. -/
theorem Orientation.not_exists_isNowhereZeroFlow_of_isBridge [Finite E(G)] (o : G.Orientation)
    {e : β} (hb : G.IsBridge e) (A : Type w) [AddCommGroup A] :
    ¬ ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  let _ := Fintype.ofFinite E(G); classical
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

/-- A finite-edge multigraph with a bridge admits no orientation and nowhere-zero `A`-flow. -/
theorem not_exists_isNowhereZeroFlow_of_isBridge [Finite E(G)] {e : β} (hb : G.IsBridge e)
    (A : Type w) [AddCommGroup A] :
    ¬ ∃ (o : G.Orientation) (f : E(G) → A), o.IsNowhereZeroFlow f :=
  fun ⟨o, f, hf⟩ ↦ o.not_exists_isNowhereZeroFlow_of_isBridge hb A ⟨f, hf⟩

private theorem isBridge_of_iso_map {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (e : E(G))
    (hb : H.IsBridge (Φ.edgeEquiv e)) : G.IsBridge e := by
  rw [G.isBridge_iff_forall_cycle_notMem e.property]; intro u p hp he
  have hu : u ∈ V(G) := by cases p with | nil => simp at he | cons _ hf _ => exact hf.left_mem
  let u₀ : V(G) := ⟨u, hu⟩
  exact hb.notMem_edges_of_isCycle ((Φ.isCycle_mapWalk (x := u₀) p).mpr hp)
    ((Φ.edgeEquiv_mem_edges_mapWalk_iff (x := u₀) (y := u₀) p e).mpr he)

/-- Multigraph isomorphisms preserve bridges on actual edges. -/
theorem Iso.isBridge_iff (Φ : G.Iso H) (e : E(G)) :
    H.IsBridge (Φ.edgeEquiv e) ↔ G.IsBridge e :=
  ⟨isBridge_of_iso_map Φ e, fun hb ↦ isBridge_of_iso_map Φ.symm (Φ.edgeEquiv e)
    (by simpa [Φ.symm_edgeEquiv_apply_edgeEquiv] using hb)⟩

end BridgeObstruction

/-! ### Unit Vector Flows in $\mathbb{R}^d$ -/

section UnitVectorFlows

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

namespace Orientation

/-- A `d`-dimensional unit vector flow on `(G, o)` is a Kirchhoff-balanced flow
`f : E(G) → EuclideanSpace ℝ (Fin d)` assigning a unit vector `‖f e‖ = 1` to every edge. -/
def IsUnitVectorFlow [Finite E(G)] (d : ℕ) (o : G.Orientation)
    (f : E(G) → EuclideanSpace ℝ (Fin d)) : Prop :=
  o.IsFlow f ∧ ∀ e : E(G), ‖f e‖ = 1

/-- Definitional unfolding of `IsUnitVectorFlow`. -/
theorem isUnitVectorFlow_def [Finite E(G)] (d : ℕ) (o : G.Orientation)
    (f : E(G) → EuclideanSpace ℝ (Fin d)) :
    o.IsUnitVectorFlow d f = (o.IsFlow f ∧ ∀ e : E(G), ‖f e‖ = 1) := by rfl

/-- Logical equivalence unfolding `IsUnitVectorFlow` into Kirchhoff balance and unit norm. -/
@[simp, grind =] theorem isUnitVectorFlow_iff [Finite E(G)] (d : ℕ) (o : G.Orientation)
    (f : E(G) → EuclideanSpace ℝ (Fin d)) :
    o.IsUnitVectorFlow d f ↔ o.IsFlow f ∧ ∀ e : E(G), ‖f e‖ = 1 := Iff.rfl

/-- Every `d`-dimensional unit vector flow is a nowhere-zero `EuclideanSpace ℝ (Fin d)`-flow. -/
theorem IsUnitVectorFlow.isNowhereZeroFlow [Finite E(G)] {d : ℕ} {o : G.Orientation}
    {f : E(G) → EuclideanSpace ℝ (Fin d)} (hf : o.IsUnitVectorFlow d f) :
    o.IsNowhereZeroFlow f :=
  (o.isNowhereZeroFlow_def f).mpr
    ⟨hf.1, fun e h0 ↦ zero_ne_one (norm_zero (E := EuclideanSpace ℝ (Fin d)) ▸ h0 ▸ hf.2 e)⟩

/-- Negating every edge vector preserves `d`-dimensional unit vector flows. -/
theorem IsUnitVectorFlow.neg [Finite E(G)] {d : ℕ} {o : G.Orientation}
    {f : E(G) → EuclideanSpace ℝ (Fin d)} (hf : o.IsUnitVectorFlow d f) :
    o.IsUnitVectorFlow d (-f) := ⟨hf.1.neg, fun e ↦ by simp [hf.2 e]⟩

/-- Transporting an edge assignment via `transportFlow` preserves `d`-dimensional unit vector
flows. -/
theorem isUnitVectorFlow_transportFlow_iff [Finite E(G)] (d : ℕ) (o₁ o₂ : G.Orientation)
    (f : E(G) → EuclideanSpace ℝ (Fin d)) :
    o₂.IsUnitVectorFlow d (o₁.transportFlow o₂ f) ↔ o₁.IsUnitVectorFlow d f := by
  simp only [isUnitVectorFlow_iff, o₁.isFlow_transportFlow_iff o₂ f]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  rw [o₁.transportFlow_def o₂ f e]
  rcases o₁.relSign_eq_one_or_neg_one o₂ e with hs | hs <;> simp [hs]

/-- Existence of a `d`-dimensional unit vector flow under `o` is equivalent to existence of a
Kirchhoff-balanced map into `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem exists_isUnitVectorFlow_iff_sphere [Finite E(G)] (d : ℕ) (o : G.Orientation) :
    (∃ f : E(G) → EuclideanSpace ℝ (Fin d), o.IsUnitVectorFlow d f) ↔
      ∃ f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin d))) :=
  ⟨fun ⟨f, hfFlow, hfNorm⟩ ↦ ⟨fun e ↦ ⟨f e, mem_sphere_zero_iff_norm.mpr (hfNorm e)⟩, hfFlow⟩,
  fun ⟨f, hfFlow⟩ ↦ ⟨fun e ↦ (f e : EuclideanSpace ℝ (Fin d)), hfFlow,
    fun e ↦ mem_sphere_zero_iff_norm.mp (f e).property⟩⟩

end Orientation

namespace Iso

private theorem boundary_comp_edgeEquiv_symm_aux [Finite E(G)] [Finite E(H)] {A : Type w}
    [AddCommGroup A] (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) (v : V(G)) :
    (Φ.mapOrientation o).boundary (f ∘ Φ.edgeEquiv.symm) (Φ.vertexEquiv v) = o.boundary f v := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(H); classical
  rw [(Φ.mapOrientation o).boundary_eq_sum, o.boundary_eq_sum]; congr 1 <;>
  · refine (Finset.sum_bij (fun (e : E(G)) _ ↦ Φ.edgeEquiv e)
      (fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; simp [he])
      (fun _ _ _ _ h ↦ Φ.edgeEquiv.injective h)
      (fun e' he' ↦ ⟨Φ.edgeEquiv.symm e', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        exact Φ.vertexEquiv.injective (by
          have h1 := Φ.mapOrientation_head o (Φ.edgeEquiv.symm e')
          have h2 := Φ.mapOrientation_tail o (Φ.edgeEquiv.symm e')
          simp only [Equiv.apply_symm_apply] at h1 h2
          first | exact h1.symm.trans he' | exact h2.symm.trans he'), by simp⟩)
      fun _ _ ↦ by simp).symm

private theorem isFlow_comp_edgeEquiv_symm_iff_aux [Finite E(G)] [Finite E(H)] {A : Type w}
    [AddCommGroup A] (Φ : G.Iso H) (o : G.Orientation) (f : E(G) → A) :
    (Φ.mapOrientation o).IsFlow (f ∘ Φ.edgeEquiv.symm) ↔ o.IsFlow f := by
  rw [Orientation.isFlow_def, Orientation.isFlow_def]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · rw [← boundary_comp_edgeEquiv_symm_aux Φ o f v]; exact h _
  · rw [show w = Φ.vertexEquiv (Φ.vertexEquiv.symm w) by simp, boundary_comp_edgeEquiv_symm_aux]
    exact h _

private theorem exists_isUnitVectorFlow_map [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (d : ℕ) :
    (∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f) →
      ∃ (o : H.Orientation) (f : E(H) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f :=
  fun ⟨o, f, hfFlow, hfNorm⟩ ↦ ⟨Φ.mapOrientation o, f ∘ Φ.edgeEquiv.symm,
    (isFlow_comp_edgeEquiv_symm_iff_aux Φ o f).mpr hfFlow, fun e' ↦ hfNorm (Φ.edgeEquiv.symm e')⟩

/-- Multigraph isomorphism invariance of the existence of a `d`-dimensional unit vector flow. -/
theorem exists_isUnitVectorFlow_iff [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (d : ℕ) :
    (∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f) ↔
      ∃ (o : H.Orientation) (f : E(H) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f :=
  ⟨exists_isUnitVectorFlow_map Φ d, exists_isUnitVectorFlow_map Φ.symm d⟩

private theorem exists_isIntKFlow_map [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (k : ℕ) :
    (∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F) →
      ∃ (o : H.Orientation) (F : E(H) → ℤ), o.IsIntKFlow k F := by
  rintro ⟨o, F, hF⟩; rw [Orientation.isIntKFlow_def, Orientation.isNowhereZeroFlow_def] at hF
  refine ⟨Φ.mapOrientation o, F ∘ Φ.edgeEquiv.symm, ?_⟩
  rw [Orientation.isIntKFlow_def, Orientation.isNowhereZeroFlow_def]
  exact ⟨⟨(isFlow_comp_edgeEquiv_symm_iff_aux Φ o F).mpr hF.1.1,
    fun e' ↦ hF.1.2 (Φ.edgeEquiv.symm e')⟩, fun e' ↦ hF.2 (Φ.edgeEquiv.symm e')⟩

/-- Multigraph isomorphism invariance of the existence of a nowhere-zero integer `k`-flow. -/
theorem exists_isIntKFlow_iff [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) (k : ℕ) :
    (∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F) ↔
      ∃ (o : H.Orientation) (F : E(H) → ℤ), o.IsIntKFlow k F :=
  ⟨exists_isIntKFlow_map Φ k, exists_isIntKFlow_map Φ.symm k⟩

end Iso

/-! ### Obstructions, Even Multigraphs, and Banana Benchmarks -/

/-- A finite-edge multigraph containing a bridge admits no `d`-dimensional unit vector flow. -/
theorem not_exists_isUnitVectorFlow_of_isBridge [Finite E(G)] {e : β} (hb : G.IsBridge e)
    (d : ℕ) :
    ¬ ∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f :=
  fun ⟨o, f, hf⟩ ↦ G.not_exists_isNowhereZeroFlow_of_isBridge hb (EuclideanSpace ℝ (Fin d))
    ⟨o, f, hf.isNowhereZeroFlow⟩

/-- A finite multigraph with nonempty edge set admits no `0`-dimensional unit vector flow. -/
theorem not_exists_isUnitVectorFlow_of_zero_dim [Finite E(G)] (hne : E(G).Nonempty) :
    ¬ ∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin 0)), o.IsUnitVectorFlow 0 f := by
  rintro ⟨o, f, hf⟩; obtain ⟨e, he⟩ := hne
  have h1 := hf.2 ⟨e, he⟩; rw [Subsingleton.elim (f ⟨e, he⟩) 0, norm_zero] at h1
  exact zero_ne_one h1

/-- Every finite even multigraph admits a `d`-dimensional unit vector flow for every `d > 0`,
obtained by assigning a standard basis vector along an Eulerian orientation. -/
theorem IsEven.exists_isUnitVectorFlow [Finite V(G)] [Finite E(G)] (hG : G.IsEven) {d : ℕ}
    (hd : 0 < d) :
    ∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f := by
  obtain ⟨o, ho⟩ := hG.exists_eulerian_orientation
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  exact ⟨o, fun _ ↦ u, ho.isFlow_const u, fun _ ↦ by simp [u]⟩

/-- Positive benchmark: the 2-edge banana multigraph admits a 3-dimensional unit vector flow. -/
theorem exists_isUnitVectorFlow_banana_two :
    ∃ (o : (Graph.banana false true (Set.univ : Set (Fin 2))).Orientation)
      (f : E(Graph.banana false true (Set.univ : Set (Fin 2))) → EuclideanSpace ℝ (Fin 3)),
      o.IsUnitVectorFlow 3 f :=
  isFlowConnected_banana_bool_fin_two_zmod_two.1.exists_isUnitVectorFlow (by decide)

/-- Negative benchmark: the 1-edge banana multigraph (a bridge) admits no 3-dimensional unit
vector flow. -/
theorem not_exists_isUnitVectorFlow_banana_one :
    ¬ ∃ (o : (Graph.banana false true (Set.univ : Set (Fin 1))).Orientation)
      (f : E(Graph.banana false true (Set.univ : Set (Fin 1))) → EuclideanSpace ℝ (Fin 3)),
      o.IsUnitVectorFlow 3 f := by
  have huniv : (Set.univ : Set (Fin 1)) = {(0 : Fin 1)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ 0, fun x _ ↦ Subsingleton.elim x 0⟩
  have hb : (Graph.banana false true (Set.univ : Set (Fin 1))).IsBridge (0 : Fin 1) := by
    rw [huniv]; exact Graph.isBridge_banana_singleton Bool.false_ne_true (0 : Fin 1)
  exact not_exists_isUnitVectorFlow_of_isBridge hb 3

end UnitVectorFlows

/-! ### Canonical Open Conjectures on Unit Vector Flows and 5-Flows -/

section OpenConjectures

private def reindexGraph {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} (G : Graph α β)
    (ev : V(G) ≃ α') (ee : E(G) ≃ β') : Graph α' β' where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := G.IsLink (ee.symm e).val (ev.symm x).val (ev.symm y).val
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (h₁.left_eq_or_eq h₂).imp (fun h ↦ ev.symm.injective (Subtype.ext h))
      (fun h ↦ ev.symm.injective (Subtype.ext h))
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (ee.symm e).property
    exact ⟨ev ⟨x, hxy.left_mem⟩, ev ⟨y, hxy.right_mem⟩, by simpa using hxy⟩,
    fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private def reindexIso {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} (G : Graph α β)
    (ev : V(G) ≃ α') (ee : E(G) ≃ β') : G.Iso (reindexGraph G ev ee) where
  vertexEquiv := { toFun := fun x ↦ ⟨ev x, Set.mem_univ _⟩, invFun := fun y ↦ ev.symm y.val
                   left_inv := fun x ↦ ev.symm_apply_apply x
                   right_inv := fun y ↦ Subtype.ext (ev.apply_symm_apply y.val) }
  edgeEquiv := { toFun := fun e ↦ ⟨ee e, Set.mem_univ _⟩, invFun := fun f ↦ ee.symm f.val
                 left_inv := fun e ↦ ee.symm_apply_apply e
                 right_inv := fun f ↦ Subtype.ext (ee.apply_symm_apply f.val) }
  map_isLink_iff e x y := by
    change G.IsLink (ee.symm (ee e)).val (ev.symm (ev x)).val (ev.symm (ev y)).val ↔ _; simp

private noncomputable def uliftGraph {α₀ β₀ : Type} (G₀ : Graph α₀ β₀) :
    Graph (ULift.{u} V(G₀)) (ULift.{v} E(G₀)) :=
  reindexGraph G₀ Equiv.ulift.{u, 0}.symm Equiv.ulift.{v, 0}.symm

private noncomputable def uliftIso {α₀ β₀ : Type} (G₀ : Graph α₀ β₀) :
    G₀.Iso (uliftGraph.{u, v} G₀) :=
  reindexIso G₀ Equiv.ulift.{u, 0}.symm Equiv.ulift.{v, 0}.symm

private theorem exists_iso_fin {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)]
    [Finite E(G)] : ∃ (nv ne : ℕ) (H : Graph (Fin nv) (Fin ne)), Nonempty (G.Iso H) :=
  let ⟨nv, ⟨ev⟩⟩ := Finite.exists_equiv_fin V(G); let ⟨ne, ⟨ee⟩⟩ := Finite.exists_equiv_fin E(G)
  ⟨nv, ne, reindexGraph G ev ee, ⟨reindexIso G ev ee⟩⟩

private theorem forall_not_isBridge_iff_of_iso {α : Type u} {β : Type v} {α' : Type u'}
    {β' : Type v'} {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    (∀ e, ¬ G.IsBridge e) ↔ ∀ e', ¬ H.IsBridge e' :=
  ⟨fun h e' hb ↦ h (Φ.symm.edgeEquiv ⟨e', hb.mem_edgeSet⟩).val
    ((Φ.symm.isBridge_iff ⟨e', hb.mem_edgeSet⟩).mpr hb), fun h e hb ↦
    h (Φ.edgeEquiv ⟨e, hb.mem_edgeSet⟩).val ((Φ.isBridge_iff ⟨e, hb.mem_edgeSet⟩).mpr hb)⟩

private theorem forall_degree_eq_iff_of_iso {α : Type u} {β : Type v} {α' : Type u'}
    {β' : Type v'} {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (d : ℕ) :
    (∀ v ∈ V(G), G.degree v = d) ↔ ∀ w ∈ V(H), H.degree w = d := by
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · let x := Φ.vertexEquiv.symm ⟨w, hw⟩
    have hx : (Φ.vertexEquiv x : α') = w :=
      congrArg Subtype.val (Φ.vertexEquiv.apply_symm_apply _)
    rw [← hx, Φ.degree_eq x]; exact h x.val x.property
  · rw [← Φ.degree_eq ⟨v, hv⟩]; exact h _ (Φ.vertexEquiv ⟨v, hv⟩).property

private theorem exists_sphere_flow_iff_exists_isUnitVectorFlow {α : Type u} {β : Type v}
    (G : Graph α β) [Finite E(G)] (d : ℕ) :
    (∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin d)))) ↔
      ∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin d)), o.IsUnitVectorFlow d f :=
  exists_congr fun o ↦ (o.exists_isUnitVectorFlow_iff_sphere d).symm

/-- **Jain's Unit Vector Flow Conjecture** (K. Jain, *Unit vector flows*, Open Problem Garden):
every finite bridgeless multigraph admits an orientation and a Kirchhoff-balanced flow valued in
the Euclidean unit sphere $S^2 \subset \mathbb{R}^3$. -/
def JainUnitVectorFlowConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)], (∀ e, ¬ G.IsBridge e) →
    ∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `JainUnitVectorFlowConjecture`. -/
theorem jainUnitVectorFlowConjecture_def :
    JainUnitVectorFlowConjecture =
      (∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)], (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin 3)))) := by rfl

/-- Logical equivalence unfolding `JainUnitVectorFlowConjecture`. -/
@[simp, grind =] theorem jainUnitVectorFlowConjecture_iff :
    JainUnitVectorFlowConjecture ↔
      ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)], (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin 3))) := Iff.rfl

/-- Universe-polymorphic elimination of `JainUnitVectorFlowConjecture` yielding a 3-dimensional
unit vector flow on any finite bridgeless multigraph `G : Graph α β`. -/
theorem JainUnitVectorFlowConjecture.exists_isUnitVectorFlow (hJ : JainUnitVectorFlowConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ (o : G.Orientation) (f : E(G) → EuclideanSpace ℝ (Fin 3)), o.IsUnitVectorFlow 3 f :=
  let ⟨_, _, H, ⟨Φ⟩⟩ := exists_iso_fin G
  (Φ.exists_isUnitVectorFlow_iff 3).mpr ((exists_sphere_flow_iff_exists_isUnitVectorFlow H 3).mp
    (hJ H ((forall_not_isBridge_iff_of_iso Φ).mp hbr)))

/-- Universe-polymorphic elimination of `JainUnitVectorFlowConjecture` in sphere-valued form. -/
theorem JainUnitVectorFlowConjecture.exists_sphere_flow (hJ : JainUnitVectorFlowConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin 3))) :=
  (exists_sphere_flow_iff_exists_isUnitVectorFlow G 3).mpr (hJ.exists_isUnitVectorFlow G hbr)

/-- Equivalence of `JainUnitVectorFlowConjecture` with quantification over `Type u`, `Type v`. -/
theorem jainUnitVectorFlowConjecture_iff_univ :
    JainUnitVectorFlowConjecture ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (f : E(G) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          o.IsFlow (fun e ↦ (f e : EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun hJ _ _ G _ _ hbr ↦ hJ.exists_sphere_flow G hbr, fun h _ _ G₀ _ _ hbr₀ ↦
    (exists_sphere_flow_iff_exists_isUnitVectorFlow G₀ 3).mpr
      (((uliftIso.{u, v} G₀).exists_isUnitVectorFlow_iff 3).mpr
        ((exists_sphere_flow_iff_exists_isUnitVectorFlow (uliftGraph.{u, v} G₀) 3).mp
          (h (uliftGraph.{u, v} G₀)
            ((forall_not_isBridge_iff_of_iso (uliftIso.{u, v} G₀)).mp hbr₀))))⟩

/-- **Tutte's 5-Flow Conjecture** (W. T. Tutte, *A contribution to the theory of chromatic
polynomials*, Canad. J. Math. 6 (1954), 80–91): every finite bridgeless multigraph admits an
orientation and a nowhere-zero integer `5`-flow. -/
def TutteFiveFlowConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
    (∀ e, ¬ G.IsBridge e) → ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F

/-- Definitional unfolding of `TutteFiveFlowConjecture`. -/
theorem tutteFiveFlowConjecture_def :
    TutteFiveFlowConjecture =
      (∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ e, ¬ G.IsBridge e) → ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F) := by rfl

/-- Logical equivalence unfolding `TutteFiveFlowConjecture`. -/
@[simp, grind =] theorem tutteFiveFlowConjecture_iff :
    TutteFiveFlowConjecture ↔
      ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ e, ¬ G.IsBridge e) → ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F := Iff.rfl

/-- Universe-polymorphic elimination of `TutteFiveFlowConjecture`. -/
theorem TutteFiveFlowConjecture.exists_isIntKFlow (hT : TutteFiveFlowConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) : ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F :=
  let ⟨_, _, H, ⟨Φ⟩⟩ := exists_iso_fin G
  (Φ.exists_isIntKFlow_iff 5).mpr (hT H ((forall_not_isBridge_iff_of_iso Φ).mp hbr))

/-- Equivalence of `TutteFiveFlowConjecture` with quantification over `Type u`, `Type v`. -/
theorem tutteFiveFlowConjecture_iff_univ :
    TutteFiveFlowConjecture ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ e, ¬ G.IsBridge e) → ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F :=
  ⟨fun hT _ _ G _ _ hbr ↦ hT.exists_isIntKFlow G hbr, fun h _ _ G₀ _ _ hbr₀ ↦
    ((uliftIso.{u, v} G₀).exists_isIntKFlow_iff 5).mpr
      (h (uliftGraph.{u, v} G₀) ((forall_not_isBridge_iff_of_iso (uliftIso.{u, v} G₀)).mp hbr₀))⟩

/-- **Tutte's Cubic 5-Flow Conjecture** (W. T. Tutte, Canad. J. Math. 6 (1954), 80–91): every
finite bridgeless cubic ($3$-regular) multigraph admits an orientation and a nowhere-zero integer
`5`-flow. -/
def TutteCubicFiveFlowConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
    (∀ v ∈ V(G), G.degree v = 3) → (∀ e, ¬ G.IsBridge e) →
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F

/-- Definitional unfolding of `TutteCubicFiveFlowConjecture`. -/
theorem tutteCubicFiveFlowConjecture_def :
    TutteCubicFiveFlowConjecture =
      (∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ v ∈ V(G), G.degree v = 3) → (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F) := by rfl

/-- Logical equivalence unfolding `TutteCubicFiveFlowConjecture`. -/
@[simp, grind =] theorem tutteCubicFiveFlowConjecture_iff :
    TutteCubicFiveFlowConjecture ↔
      ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ v ∈ V(G), G.degree v = 3) → (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F := Iff.rfl

/-- Universe-polymorphic elimination of `TutteCubicFiveFlowConjecture`. -/
theorem TutteCubicFiveFlowConjecture.exists_isIntKFlow (hT : TutteCubicFiveFlowConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hcub : ∀ v ∈ V(G), G.degree v = 3) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F :=
  let ⟨_, _, H, ⟨Φ⟩⟩ := exists_iso_fin G
  (Φ.exists_isIntKFlow_iff 5).mpr
    (hT H ((forall_degree_eq_iff_of_iso Φ 3).mp hcub) ((forall_not_isBridge_iff_of_iso Φ).mp hbr))

/-- Equivalence of `TutteCubicFiveFlowConjecture` with quantification over `Type u`, `Type v`. -/
theorem tutteCubicFiveFlowConjecture_iff_univ :
    TutteCubicFiveFlowConjecture ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
        (∀ v ∈ V(G), G.degree v = 3) → (∀ e, ¬ G.IsBridge e) →
        ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 5 F :=
  ⟨fun hT _ _ G _ _ hcub hbr ↦ hT.exists_isIntKFlow G hcub hbr, fun h _ _ G₀ _ _ hcub₀ hbr₀ ↦
    ((uliftIso.{u, v} G₀).exists_isIntKFlow_iff 5).mpr
      (h (uliftGraph.{u, v} G₀) ((forall_degree_eq_iff_of_iso (uliftIso.{u, v} G₀) 3).mp hcub₀)
        ((forall_not_isBridge_iff_of_iso (uliftIso.{u, v} G₀)).mp hbr₀))⟩

/-- Conditional implication: Tutte's 5-Flow Conjecture implies Tutte's Cubic 5-Flow Conjecture. -/
theorem TutteFiveFlowConjecture.tutteCubicFiveFlowConjecture (hT : TutteFiveFlowConjecture) :
    TutteCubicFiveFlowConjecture := fun G _ _ _ hbr ↦ hT G hbr

end OpenConjectures

end Graph
