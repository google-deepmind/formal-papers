/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Iso
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Recursive Hepp Bound on Finite Multigraphs

This module defines the superficial degree polynomial `Graph.heppOmegaPoly` and rational function
`Graph.heppOmega` over `RatFunc ℚ` (in `RatFunc.X`), real-valued dimension specializations
`Graph.heppOmegaEval` and `Graph.heppBoundEval`, and the recursive Hepp bound `Graph.heppBound`. It
proves non-vanishing, isomorphism invariance (`Graph.Iso.heppBound_eq`), unit value on finite
forests (`Graph.heppBound_eq_one_of_isForest`), and bridge-deletion invariance
(`Graph.IsBridge.heppBound_deleteEdges`).

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace Graph

/-! ### Superficial Degree Polynomial and Rational Function -/

section SuperficialDegree

variable {α : Type u} {β : Type v}

/-- The superficial degree polynomial `|E(G)| - (\beta_1(G) / 2) X` over `ℚ`. -/
noncomputable def heppOmegaPoly (G : Graph α β) : Polynomial ℚ :=
  Polynomial.C (E(G).ncard : ℚ) - Polynomial.C ((G.cyclomaticNumber : ℚ) / 2) * Polynomial.X

/-- Unfolding characterization of `Graph.heppOmegaPoly`. -/
theorem heppOmegaPoly_def :
    (heppOmegaPoly (α := α) (β := β)) = fun G ↦ Polynomial.C (E(G).ncard : ℚ) -
      Polynomial.C ((G.cyclomaticNumber : ℚ) / 2) * Polynomial.X := by funext G; rw [heppOmegaPoly]

/-- Pointwise evaluation of `Graph.heppOmegaPoly`. -/
@[simp, grind =] theorem heppOmegaPoly_apply (G : Graph α β) :
    G.heppOmegaPoly = Polynomial.C (E(G).ncard : ℚ) -
      Polynomial.C ((G.cyclomaticNumber : ℚ) / 2) * Polynomial.X := by rw [heppOmegaPoly]

/-- Evaluating `G.heppOmegaPoly` at `0` yields `(E(G).ncard : ℚ)`. -/
theorem heppOmegaPoly_eval_zero (G : Graph α β) :
    G.heppOmegaPoly.eval 0 = (E(G).ncard : ℚ) := by simp [heppOmegaPoly_apply]

/-- For a multigraph with finitely many nonempty edges, `G.heppOmegaPoly ≠ 0`. -/
theorem heppOmegaPoly_ne_zero {G : Graph α β} [Finite E(G)] (hne : E(G).Nonempty) :
    G.heppOmegaPoly ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  rw [heppOmegaPoly_eval_zero, Polynomial.eval_zero, Nat.cast_eq_zero] at hev
  exact ((Set.ncard_pos (Set.toFinite E(G))).mpr hne).ne' hev

/-- The superficial degree `|E(G)| - (\beta_1(G) / 2) X` of `G` in `RatFunc ℚ`. -/
noncomputable def heppOmega (G : Graph α β) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) G.heppOmegaPoly

/-- Unfolding characterization of `Graph.heppOmega`. -/
theorem heppOmega_def :
    (heppOmega (α := α) (β := β)) = fun G ↦
      algebraMap (Polynomial ℚ) (RatFunc ℚ) G.heppOmegaPoly := by funext G; rw [heppOmega]

/-- Pointwise evaluation of `Graph.heppOmega`. -/
@[simp, grind =] theorem heppOmega_apply (G : Graph α β) :
    G.heppOmega = algebraMap (Polynomial ℚ) (RatFunc ℚ) G.heppOmegaPoly := by rw [heppOmega]

/-- Express `G.heppOmega` directly in terms of `RatFunc.C` and `RatFunc.X`. -/
theorem heppOmega_eq (G : Graph α β) :
    G.heppOmega =
      RatFunc.C (E(G).ncard : ℚ) - RatFunc.C ((G.cyclomaticNumber : ℚ) / 2) * RatFunc.X := by
  rw [heppOmega_apply, heppOmegaPoly_apply, map_sub, map_mul, RatFunc.algebraMap_C,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- On any finite-edge multigraph with at least one edge, `G.heppOmega ≠ 0`. -/
theorem heppOmega_ne_zero {G : Graph α β} [Finite E(G)] (hne : E(G).Nonempty) :
    G.heppOmega ≠ 0 := RatFunc.algebraMap_ne_zero (heppOmegaPoly_ne_zero hne)

/-- The real-valued superficial degree `|E(G)| - (D / 2) \beta_1(G)` at dimension `D : ℝ`. -/
noncomputable def heppOmegaEval (D : ℝ) (G : Graph α β) : ℝ :=
  (E(G).ncard : ℝ) - (D / 2) * (G.cyclomaticNumber : ℝ)

/-- Unfolding characterization of `Graph.heppOmegaEval`. -/
theorem heppOmegaEval_def (D : ℝ) :
    (heppOmegaEval (α := α) (β := β) D) = fun G ↦
      (E(G).ncard : ℝ) - (D / 2) * (G.cyclomaticNumber : ℝ) := by funext G; rw [heppOmegaEval]

/-- Pointwise evaluation of `Graph.heppOmegaEval`. -/
@[simp, grind =] theorem heppOmegaEval_apply (D : ℝ) (G : Graph α β) :
    G.heppOmegaEval D = (E(G).ncard : ℝ) - (D / 2) * (G.cyclomaticNumber : ℝ) := by
  rw [heppOmegaEval]

/-- Evaluating `G.heppOmega` at `D : ℝ` coincides with `G.heppOmegaEval D`. -/
theorem eval_heppOmega (D : ℝ) (G : Graph α β) :
    RatFunc.eval (algebraMap ℚ ℝ) D G.heppOmega = G.heppOmegaEval D := by
  rw [heppOmega_apply, RatFunc.eval_algebraMap, heppOmegaPoly_apply, heppOmegaEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_sub,
    Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  simp only [map_div₀, map_natCast, map_ofNat]; ring

private theorem heppOmega_eq_ncard_of_isForest {G : Graph α β} [Finite V(G)] (hF : G.IsForest) :
    G.heppOmega = RatFunc.C (E(G).ncard : ℚ) := by
  have : Finite E(G) := hF.finite_edgeSet.to_subtype
  rw [heppOmega_eq, cyclomaticNumber_eq_zero_iff_isForest.mpr hF]; simp

private theorem heppOmega_eq_one_add_deleteEdges_of_isBridge {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {e : β} (he : G.IsBridge e) :
    G.heppOmega = 1 + (G.deleteEdges {e}).heppOmega := by
  have : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  have : Finite E(G.deleteEdges {e}) :=
    ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype
  have hcard : E(G.deleteEdges {e}).ncard + 1 = E(G).ncard := by
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one he.mem_edgeSet (Set.toFinite _)
  rw [heppOmega_eq, heppOmega_eq, he.cyclomaticNumber_deleteEdges, ← hcard]
  push_cast; rw [map_add, map_one]; ring

end SuperficialDegree

/-! ### Recursive Hepp Bound Definition and Recursion Law -/

section RecursiveDefinition

variable {α : Type u} {β : Type v}

private noncomputable def heppBoundByCard : ℕ → Graph α β → RatFunc ℚ
  | 0, _ => 1
  | n + 1, G => by
    classical
    exact if hE : E(G).Finite then
      if E(G).Nonempty then
        (G.heppOmega)⁻¹ * ∑ e ∈ hE.toFinset, heppBoundByCard n (G.deleteEdges {e})
      else 1
    else 0

/-- The recursive Hepp bound `H(G) ∈ RatFunc ℚ` on finite-edge multigraphs, taking `1` when
`E(G) = ∅`, `G.heppOmega⁻¹ * ∑ e ∈ E(G), (G.deleteEdges {e}).heppBound` when `E(G).Nonempty`,
and `0` when `E(G)` is infinite. -/
noncomputable def heppBound (G : Graph α β) : RatFunc ℚ := by
  classical
  exact if E(G).Finite then heppBoundByCard E(G).ncard G else 0

/-- A multigraph with infinitely many actual edges has default Hepp bound `0`. -/
theorem heppBound_of_infinite_edgeSet {G : Graph α β} (hE : E(G).Infinite) : G.heppBound = 0 := by
  classical
  rw [heppBound, ite_eq_right_iff.mpr fun hfin ↦ (hE hfin).elim]

/-- Any multigraph with empty edge set has Hepp bound `1`. -/
theorem heppBound_of_edgeSet_eq_empty {G : Graph α β} (hE : E(G) = ∅) : G.heppBound = 1 := by
  classical
  have hfin : E(G).Finite := hE ▸ Set.finite_empty
  rw [heppBound, ite_eq_left_iff.mpr fun h ↦ (h hfin).elim, hE, Set.ncard_empty, heppBoundByCard]

/-- The empty multigraph `⊥` has Hepp bound `1`. -/
@[simp] theorem heppBound_bot : (⊥ : Graph α β).heppBound = 1 :=
  heppBound_of_edgeSet_eq_empty edgeSet_bot

/-- Every edgeless multigraph `Graph.noEdge X β` has Hepp bound `1`. -/
@[simp] theorem heppBound_noEdge (X : Set α) : (Graph.noEdge X β).heppBound = 1 :=
  heppBound_of_edgeSet_eq_empty (edgeSet_noEdge X β)

private theorem heppBound_eq_heppBoundByCard {G : Graph α β} {n : ℕ} (hfin : E(G).Finite)
    (hn : E(G).ncard = n) : G.heppBound = heppBoundByCard n G := by
  classical
  rw [heppBound, ite_eq_left_iff.mpr fun hneg ↦ (hneg hfin).elim, hn]

/-- **Recursive Hepp Bound Formula** on nonempty finite-edge multigraphs. -/
theorem heppBound_rec {G : Graph α β} [Finite E(G)] (hne : E(G).Nonempty) :
    G.heppBound =
      (G.heppOmega)⁻¹ * ∑ e ∈ (Set.toFinite E(G)).toFinset, (G.deleteEdges {e}).heppBound := by
  classical
  have hfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Set.ncard_pos hfin).mpr hne).ne'
  rw [heppBound_eq_heppBoundByCard hfin hn, heppBoundByCard]
  split_ifs; congr 1
  refine Finset.sum_congr (by ext x; simp) fun e he ↦ ?_
  have heG : e ∈ E(G) := (Set.Finite.mem_toFinset hfin).mp he
  have hcard' : E(G.deleteEdges {e}).ncard = n := by
    have := Set.ncard_sdiff_singleton_add_one heG hfin; rw [edgeSet_deleteEdges]; omega
  exact (heppBound_eq_heppBoundByCard (hfin.subset deleteEdges_le.edgeSet_mono) hcard').symm

/-- Finset-indexed form of `Graph.heppBound_rec`. -/
theorem heppBound_rec_finset {G : Graph α β} (s : Finset β) (hs : (s : Set β) = E(G))
    (hne : s.Nonempty) :
    G.heppBound = (G.heppOmega)⁻¹ * ∑ e ∈ s, (G.deleteEdges {e}).heppBound := by
  have : Finite E(G) := (hs ▸ s.finite_toSet).to_subtype
  rw [heppBound_rec (by rw [← hs]; exact hne)]
  congr 1; exact Finset.sum_congr (by ext e; simp [← hs]) fun _ _ ↦ rfl

/-- Unfolding characterization of `Graph.heppBound` across infinite, empty, and nonempty
finite-edge regimes. -/
theorem heppBound_def (G : Graph α β) :
    (E(G).Infinite → G.heppBound = 0) ∧ (E(G) = ∅ → G.heppBound = 1) ∧
    (∀ hE : E(G).Finite, E(G).Nonempty →
      G.heppBound = (G.heppOmega)⁻¹ * ∑ e ∈ hE.toFinset, (G.deleteEdges {e}).heppBound) :=
  ⟨heppBound_of_infinite_edgeSet, heppBound_of_edgeSet_eq_empty, fun hE hne ↦ by
    have : Finite E(G) := hE.to_subtype; exact heppBound_rec hne⟩

/-- Real-valued specialization of `G.heppBound` at dimension `D : ℝ`. -/
noncomputable def heppBoundEval (D : ℝ) (G : Graph α β) : ℝ :=
  RatFunc.eval (algebraMap ℚ ℝ) D G.heppBound

/-- Unfolding characterization of `Graph.heppBoundEval`. -/
theorem heppBoundEval_def (D : ℝ) :
    (heppBoundEval (α := α) (β := β) D) = fun G ↦
      RatFunc.eval (algebraMap ℚ ℝ) D G.heppBound := by funext G; rw [heppBoundEval]

/-- Pointwise evaluation of `Graph.heppBoundEval`. -/
@[simp, grind =] theorem heppBoundEval_apply (D : ℝ) (G : Graph α β) :
    G.heppBoundEval D = RatFunc.eval (algebraMap ℚ ℝ) D G.heppBound := by rw [heppBoundEval]

end RecursiveDefinition

/-! ### Isomorphism Invariance -/

section Isomorphism

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph isomorphism preserves actual-edge cardinality. -/
theorem Iso.ncard_edgeSet_eq (f : Iso G H) : E(G).ncard = E(H).ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr f.edgeEquiv

/-- A multigraph isomorphism preserves the cyclomatic number. -/
theorem Iso.cyclomaticNumber_eq (f : Iso G H) : G.cyclomaticNumber = H.cyclomaticNumber := by
  rw [cyclomaticNumber_def, cyclomaticNumber_def, f.ncard_edgeSet_eq, f.componentCount_eq.symm,
    PaperLib.Graph.Iso.ncard_vertexSet_eq f]

/-- A multigraph isomorphism preserves `heppOmegaPoly`. -/
theorem Iso.heppOmegaPoly_eq (f : Iso G H) : G.heppOmegaPoly = H.heppOmegaPoly := by
  rw [heppOmegaPoly_apply, heppOmegaPoly_apply, f.ncard_edgeSet_eq, f.cyclomaticNumber_eq]

/-- A multigraph isomorphism preserves `heppOmega`. -/
theorem Iso.heppOmega_eq (f : Iso G H) : G.heppOmega = H.heppOmega := by
  rw [heppOmega_apply, heppOmega_apply, f.heppOmegaPoly_eq]

/-- Restricting a multigraph isomorphism `f : Iso G H` by deleting an edge `e` and its image
`(f.edgeEquiv e).1` yields an isomorphism between the edge-deleted multigraphs. -/
def Iso.deleteEdgesSingleton (f : Iso G H) (e : E(G)) :
    Iso (G.deleteEdges {e.val}) (H.deleteEdges {(f.edgeEquiv e).val}) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨(f.vertexEquiv ⟨x.val,
          Eq.mp (congrArg (x.val ∈ ·) (vertexSet_deleteEdges G {e.val})) x.property⟩).val,
          by rw [vertexSet_deleteEdges]; exact (f.vertexEquiv _).property⟩
      invFun := fun y ↦
        ⟨(f.vertexEquiv.symm ⟨y.val,
          Eq.mp (congrArg (y.val ∈ ·)
            (vertexSet_deleteEdges H {(f.edgeEquiv e).val})) y.property⟩).val,
          by rw [vertexSet_deleteEdges]; exact (f.vertexEquiv.symm _).property⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  edgeEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx' : x ∈ E(G) ∧ x ≠ e.val := by simpa [edgeSet_deleteEdges] using hx
        ⟨(f.edgeEquiv ⟨x, hx'.1⟩).val, by
          simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨(f.edgeEquiv _).property, fun h ↦ hx'.2
            (congrArg Subtype.val (f.edgeEquiv.injective (Subtype.ext h)))⟩⟩
      invFun := fun ⟨y, hy⟩ ↦
        have hy' : y ∈ E(H) ∧ y ≠ (f.edgeEquiv e).val := by simpa [edgeSet_deleteEdges] using hy
        ⟨(f.edgeEquiv.symm ⟨y, hy'.1⟩).val, by
          simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨(f.edgeEquiv.symm _).property, fun h ↦ hy'.2
            (congrArg Subtype.val ((Equiv.symm_apply_eq f.edgeEquiv).mp (Subtype.ext h)))⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  map_isLink_iff := fun ⟨x', hx'⟩ ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ by
    have hxG : x' ∈ E(G) ∧ x' ≠ e.val := by simpa [edgeSet_deleteEdges] using hx'
    have haG : a' ∈ V(G) := by rwa [vertexSet_deleteEdges] at ha'
    have hbG : b' ∈ V(G) := by rwa [vertexSet_deleteEdges] at hb'
    have hlink := f.map_isLink_iff ⟨x', hxG.1⟩ ⟨a', haG⟩ ⟨b', hbG⟩
    simp only [deleteEdges_isLink, Set.mem_singleton_iff, Equiv.coe_fn_mk]
    exact ⟨fun ⟨hl, _⟩ ↦ ⟨hlink.mp hl, hxG.2⟩, fun ⟨hl, _⟩ ↦ ⟨hlink.mpr hl,
      fun h ↦ hxG.2 (congrArg Subtype.val (f.edgeEquiv.injective (Subtype.ext h)))⟩⟩

/-- Vertex action of `Graph.Iso.deleteEdgesSingleton`. -/
@[simp] theorem Iso.deleteEdgesSingleton_vertexEquiv_apply (f : Iso G H) (e : E(G))
    (x : V(G.deleteEdges {e.val})) :
    ((f.deleteEdgesSingleton e).vertexEquiv x : α') =
      (f.vertexEquiv ⟨x.val,
        Eq.mp (congrArg (x.val ∈ ·) (vertexSet_deleteEdges G {e.val})) x.property⟩).val := by
  unfold Iso.deleteEdgesSingleton; rfl

/-- Edge action of `Graph.Iso.deleteEdgesSingleton`. -/
@[simp] theorem Iso.deleteEdgesSingleton_edgeEquiv_apply (f : Iso G H) (e : E(G))
    (x : E(G.deleteEdges {e.val})) :
    ((f.deleteEdgesSingleton e).edgeEquiv x : β') =
      (f.edgeEquiv ⟨x.val,
        (Eq.mp (congrArg (x.val ∈ ·) (edgeSet_deleteEdges G {e.val})) x.property).1⟩).val := by
  unfold Iso.deleteEdgesSingleton; rfl

private theorem heppBound_iso_aux :
    ∀ (n : ℕ) {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
      {G : Graph α β} {H : Graph α' β'}, Iso G H →
      E(G).Finite → E(G).ncard = n → G.heppBound = H.heppBound
  | 0, _, _, _, _, G, H, f, hfinG, hn => by
    have : Finite E(G) := hfinG.to_subtype
    have : Finite E(H) := Finite.of_equiv _ f.edgeEquiv
    rw [heppBound_of_edgeSet_eq_empty ((Set.ncard_eq_zero hfinG).mp hn),
      heppBound_of_edgeSet_eq_empty
        ((Set.ncard_eq_zero (Set.toFinite E(H))).mp (f.ncard_edgeSet_eq.symm.trans hn))]
  | n + 1, _, _, _, _, G, H, f, hfinG, hn => by
    classical
    have : Finite E(G) := hfinG.to_subtype
    have : Finite E(H) := Finite.of_equiv _ f.edgeEquiv
    have hfinH := Set.toFinite E(H)
    rw [heppBound_rec ((Set.ncard_pos hfinG).mp (by omega)),
      heppBound_rec ((Set.ncard_pos hfinH).mp (by rw [← f.ncard_edgeSet_eq, hn]; omega)),
      f.heppOmega_eq]
    congr 1
    refine Finset.sum_bij (fun e he ↦ (f.edgeEquiv ⟨e, (Set.Finite.mem_toFinset hfinG).mp he⟩).val)
      (fun e he ↦ (Set.Finite.mem_toFinset hfinH).mpr (f.edgeEquiv _).property)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (f.edgeEquiv.injective (Subtype.ext heq)))
      (fun e' he' ↦ ⟨(f.edgeEquiv.symm ⟨e', (Set.Finite.mem_toFinset hfinH).mp he'⟩).val,
        (Set.Finite.mem_toFinset hfinG).mpr (f.edgeEquiv.symm _).property, by simp⟩) fun e he ↦ ?_
    have heG := (Set.Finite.mem_toFinset hfinG).mp he
    have := Set.ncard_sdiff_singleton_add_one heG hfinG
    exact heppBound_iso_aux n (f.deleteEdgesSingleton ⟨e, heG⟩)
      (hfinG.subset deleteEdges_le.edgeSet_mono) (by rw [edgeSet_deleteEdges]; omega)

/-- Isomorphic finite-edge multigraphs have equal Hepp bounds. -/
theorem heppBound_iso (f : Graph.Iso G H) [Finite E(G)] : G.heppBound = H.heppBound :=
  heppBound_iso_aux E(G).ncard f (Set.toFinite E(G)) rfl

/-- Isomorphic multigraphs have equal Hepp bounds without finiteness hypotheses. -/
theorem Iso.heppBound_eq (f : Graph.Iso G H) : G.heppBound = H.heppBound := by
  by_cases hfinG : E(G).Finite
  · exact heppBound_iso_aux E(G).ncard f hfinG rfl
  · have hinfH : E(H).Infinite := fun hfinH ↦ by
      have : Finite E(H) := hfinH.to_subtype
      have : Finite E(G) := Finite.of_equiv _ f.edgeEquiv.symm
      exact hfinG (Set.toFinite E(G))
    rw [heppBound_of_infinite_edgeSet hfinG, heppBound_of_infinite_edgeSet hinfH]

end Isomorphism

/-! ### Forests and Bridge Deletion Invariance -/

section ForestsAndBridges

variable {α : Type u} {β : Type v}

private theorem heppBound_eq_one_of_isForest_aux :
    ∀ (n : ℕ) {G : Graph α β} [Finite V(G)], G.IsForest → E(G).ncard = n → G.heppBound = 1
  | 0, _, _, hF, hn => heppBound_of_edgeSet_eq_empty ((Set.ncard_eq_zero hF.finite_edgeSet).mp hn)
  | n + 1, G, _, hF, hn => by
    have hfinE := hF.finite_edgeSet; have : Finite E(G) := hfinE.to_subtype
    rw [heppBound_rec ((Set.ncard_pos hfinE).mp (by omega)), heppOmega_eq_ncard_of_isForest hF]
    have hterm : ∀ e ∈ (Set.toFinite E(G)).toFinset, (G.deleteEdges {e}).heppBound = 1 :=
      fun e he ↦ by
        have : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
        have := Set.ncard_sdiff_singleton_add_one ((Set.Finite.mem_toFinset _).mp he) hfinE
        exact heppBound_eq_one_of_isForest_aux n (hF.anti deleteEdges_le)
          (by rw [edgeSet_deleteEdges]; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Set.toFinite E(G)).toFinset.card = E(G).ncard by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset], ← map_natCast RatFunc.C,
      ← RatFunc.algebraMap_C]
    exact inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero
      (Polynomial.C_ne_zero.mpr (by rw [hn]; positivity)))

/-- Every finite forest has Hepp bound `1`. -/
theorem heppBound_eq_one_of_isForest {G : Graph α β} [Finite V(G)] (hF : G.IsForest) :
    G.heppBound = 1 := heppBound_eq_one_of_isForest_aux E(G).ncard hF rfl

private theorem heppBound_deleteEdges_of_isBridge_aux :
    ∀ (n : ℕ) {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β},
      G.IsBridge e → E(G).ncard = n → (G.deleteEdges {e}).heppBound = G.heppBound
  | 0, G, _, _, e, he, hn => by
    exfalso; have := (Set.ncard_pos (Set.toFinite E(G))).mpr ⟨e, he.mem_edgeSet⟩; omega
  | n + 1, G, _, _, e, he, hn => by
    classical
    have hfinE := Set.toFinite E(G); have heG := he.mem_edgeSet
    have hne : E(G).Nonempty := ⟨e, heG⟩
    by_cases hne' : E(G.deleteEdges {e}).Nonempty
    · have : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
      have : Finite E(G.deleteEdges {e}) := (hfinE.subset deleteEdges_le.edgeSet_mono).to_subtype
      have hOm := heppOmega_ne_zero hne; have hOm' := heppOmega_ne_zero hne'
      have hmul : G.heppOmega * G.heppBound =
          ∑ f ∈ hfinE.toFinset, (G.deleteEdges {f}).heppBound := by
        rw [heppBound_rec hne, ← mul_assoc, mul_inv_cancel₀ hOm, one_mul]
      rw [← Finset.add_sum_erase _ _ ((Set.Finite.mem_toFinset hfinE).mpr heG),
        show hfinE.toFinset.erase e = (Set.toFinite E(G.deleteEdges {e})).toFinset by
          ext f; simp [edgeSet_deleteEdges, and_comm]] at hmul
      have hsum_eq : ∑ f ∈ (Set.toFinite E(G.deleteEdges {e})).toFinset,
          (G.deleteEdges {f}).heppBound =
            ∑ f ∈ (Set.toFinite E(G.deleteEdges {e})).toFinset,
              ((G.deleteEdges {e}).deleteEdges {f}).heppBound :=
        Finset.sum_congr rfl fun f hf ↦ by
          have hf' : f ∈ E(G) ∧ f ≠ e := by
            simpa [edgeSet_deleteEdges] using (Set.Finite.mem_toFinset _).mp hf
          have hVf : Finite V(G.deleteEdges {f}) := by rw [vertexSet_deleteEdges]; infer_instance
          have : Finite E(G.deleteEdges {f}) :=
            (hfinE.subset deleteEdges_le.edgeSet_mono).to_subtype
          have := Set.ncard_sdiff_singleton_add_one hf'.1 hfinE
          rw [← @heppBound_deleteEdges_of_isBridge_aux n (G.deleteEdges {f}) hVf _ e
            (he.anti_of_mem deleteEdges_le (by simp [edgeSet_deleteEdges, heG, Ne.symm hf'.2]))
            (by rw [edgeSet_deleteEdges]; omega), deleteEdges_deleteEdges,
            deleteEdges_deleteEdges, Set.union_comm]
      have hmul' : (G.deleteEdges {e}).heppOmega * (G.deleteEdges {e}).heppBound =
          ∑ f ∈ (Set.toFinite E(G.deleteEdges {e})).toFinset,
            ((G.deleteEdges {e}).deleteEdges {f}).heppBound := by
        rw [heppBound_rec hne', ← mul_assoc, mul_inv_cancel₀ hOm', one_mul]
      rw [hsum_eq, ← hmul'] at hmul
      have hstep : G.heppOmega * G.heppBound =
          (1 + (G.deleteEdges {e}).heppOmega) * (G.deleteEdges {e}).heppBound := by rw [hmul]; ring
      rw [← heppOmega_eq_one_add_deleteEdges_of_isBridge he] at hstep
      exact (mul_left_cancel₀ hOm hstep).symm
    · have hF : G.IsForest := isForest_iff_forall_isBridge.mpr fun f hf ↦ by
        by_cases hfe : f = e
        · exact hfe ▸ he
        · exact (hne' ⟨f, by simp [edgeSet_deleteEdges, hf, hfe]⟩).elim
      rw [heppBound_of_edgeSet_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne'),
        heppBound_eq_one_of_isForest hF]

/-- Deleting a bridge from a finite multigraph leaves its Hepp bound unchanged. -/
theorem IsBridge.heppBound_deleteEdges {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β}
    (he : G.IsBridge e) : (G.deleteEdges {e}).heppBound = G.heppBound :=
  heppBound_deleteEdges_of_isBridge_aux E(G).ncard he rfl

/-- Deleting any subset of bridges from a finite multigraph leaves its Hepp bound unchanged. -/
theorem heppBound_deleteEdges_of_subset_bridgeSet {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Set β} (hF : F ⊆ G.bridgeSet) : (G.deleteEdges F).heppBound = G.heppBound := by
  have hFfin : F.Finite := (Set.toFinite E(G)).subset (hF.trans G.bridgeSet_subset_edgeSet)
  induction F, hFfin using Set.Finite.induction_on with
  | empty => simp
  | @insert f F hfF _ ih =>
    have hf : G.IsBridge f := mem_bridgeSet.mp (hF (Set.mem_insert f F))
    have : Finite V(G.deleteEdges F) := by rw [vertexSet_deleteEdges]; infer_instance
    have : Finite E(G.deleteEdges F) :=
      ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype
    have hbr := (hf.anti_of_mem (deleteEdges_le (F := F))
      (by simp [edgeSet_deleteEdges, hf.mem_edgeSet, hfF])).heppBound_deleteEdges
    rw [← Set.union_singleton, ← deleteEdges_deleteEdges, hbr,
      ih ((Set.subset_insert f F).trans hF)]

end ForestsAndBridges

end Graph
