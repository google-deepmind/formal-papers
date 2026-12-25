/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import TauCeti.Combinatorics.Graph.LineGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Proper Multigraph Colourings, Birkhoff's Chromatic Polynomial, and Edge-Colouring Polynomials

This module develops proper vertex colourings of multigraphs (`Graph.Coloring`), Birkhoff's
chromatic polynomial (`Graph.chromaticPoly`) on arbitrary multigraphs via the graphic cycle matroid
`G.cycleMatroid`, its Tutte specialization, spanning-subgraph subset expansion, natural-number
colouring-count evaluation, deletion--contraction recurrence (including bridges), disjoint-union
multiplicativity, compatibility with `PaperLib.Combinatorics.chromaticPolynomial` on
`Graph.ofSimpleGraph`,
and multigraph edge-colouring polynomials (`Graph.edgeChromaticPoly`) via line graphs.

## Main declarations

* `Graph.Coloring`, `Graph.IsLoopAt.isEmpty_coloring`, `Graph.Iso.coloringEquiv`,
  `Graph.ofSimpleGraphColoringEquiv`: proper vertex colourings of multigraphs, loop emptiness,
  isomorphism transport, and canonical equivalence with `SimpleGraph.Coloring`.
* `Graph.chromaticPoly`, `Graph.Iso.componentCount_eq`, `Graph.Iso.chromaticPoly_eq`,
  `Graph.chromaticPoly_eq_aeval_tuttePoly`, `Graph.chromaticPoly_eq_finsum_powerset`,
  `Graph.eval_natCast_chromaticPoly`: Birkhoff's chromatic polynomial, isomorphism invariance,
  Tutte specialization, subset expansion, and evaluation at palette sizes `q : ℕ`.
* `Graph.IsLoopAt.chromaticPoly_eq_zero`, `Graph.noEdge_chromaticPoly`,
  `Graph.chromaticPoly_deleteEdges_sub_contractEdges`, `Graph.disjointUnion_chromaticPoly`,
  `Graph.chromaticPoly_ofSimpleGraph`: loop vanishing, edgeless formula, uniform
  deletion--contraction for non-loop edges, disjoint-union multiplicativity, and agreement with
  `PaperLib.Combinatorics.chromaticPolynomial`.
* `Graph.edgeChromaticPoly`, `Graph.Iso.edgeChromaticPoly_eq`,
  `Graph.eval_natCast_edgeChromaticPoly`, `Graph.lineGraph_eq_bot_iff`,
  `Graph.edgeChromaticPoly_of_forall_ncard_incidenceSet_le_one`,
  `Graph.banana_bool_chromaticPoly`: edge-colouring polynomial via line graphs, edgeless line-graph
  characterization, and the `Graph.banana` benchmark witness.

## References

* Graham Farr, Kerri Morgan, *Graph polynomials: some questions on the edge*, arXiv:2406.15746
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Matroid Sym2

universe u v u' v' w

namespace Graph

/-! ### 1. Proper Vertex Colourings of Multigraphs -/

section MultigraphColoring

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- A proper vertex colouring of a multigraph `G : Graph α β` with palette `C`, assigning a colour
`toFun v : C` to each actual vertex `v : V(G)` such that linked endpoints receive distinct
colours. -/
@[ext]
structure Coloring (G : Graph α β) (C : Type w) where
  /-- Underlying colour assignment on the actual vertices `V(G)` of `G`. -/
  toFun : V(G) → C
  /-- Linked endpoints in `G` receive distinct colours. -/
  ne_of_isLink : ∀ ⦃e : β⦄ ⦃x y : α⦄,
    G.IsLink e x y → ∀ (hx : x ∈ V(G)) (hy : y ∈ V(G)), toFun ⟨x, hx⟩ ≠ toFun ⟨y, hy⟩

namespace Coloring

variable {G : Graph α β} {C : Type w}

/-- Coercion from `G.Coloring C` to functions `V(G) → C`. -/
instance instFunLike (G : Graph α β) (C : Type w) : FunLike (G.Coloring C) V(G) C where
  coe f := f.toFun
  coe_injective _ _ h := Coloring.ext h

/-- `f.toFun` coincides with function coercion `(f : V(G) → C)`. -/
@[simp, grind =]
theorem toFun_eq_coe (f : G.Coloring C) : f.toFun = (f : V(G) → C) := rfl

/-- Evaluating `Coloring.mk` applies the underlying vertex function. -/
@[simp, grind =]
theorem mk_apply (toFun : V(G) → C)
    (h : ∀ ⦃e : β⦄ ⦃x y : α⦄, G.IsLink e x y →
      ∀ (hx : x ∈ V(G)) (hy : y ∈ V(G)), toFun ⟨x, hx⟩ ≠ toFun ⟨y, hy⟩)
    (v : V(G)) : (Coloring.mk toFun h) v = toFun v := rfl

/-- Properness of `f : G.Coloring C` at the canonical endpoint subtypes of `h : G.IsLink e x y`. -/
theorem ne_of_isLink' (f : G.Coloring C) {e : β} {x y : α} (h : G.IsLink e x y) :
    f ⟨x, h.left_mem⟩ ≠ f ⟨y, h.right_mem⟩ :=
  f.ne_of_isLink h h.left_mem h.right_mem

/-- On a finite-vertex multigraph and finite palette, `G.Coloring C` is finite. -/
instance instFinite [Finite V(G)] [Finite C] : Finite (G.Coloring C) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

end Coloring

/-- If a multigraph `G` has a loop at some vertex `x`, it admits no proper vertex colourings for
any palette `C`. -/
theorem IsLoopAt.isEmpty_coloring {G : Graph α β} {e : β} {x : α} (hl : G.IsLoopAt e x)
    {C : Type w} : IsEmpty (G.Coloring C) :=
  ⟨fun f ↦ f.ne_of_isLink (isLink_self_iff.mpr hl) hl.vertex_mem hl.vertex_mem rfl⟩

/-- Canonical equivalence `G.Coloring C ≃ G'.Coloring C` induced by a multigraph isomorphism
`φ : G.Iso G'`. -/
def Iso.coloringEquiv {G : Graph α β} {G' : Graph α' β'} {C : Type w} (φ : G.Iso G') :
    G.Coloring C ≃ G'.Coloring C where
  toFun f :=
    { toFun := fun v' ↦ f (φ.vertexEquiv.symm v')
      ne_of_isLink := fun e' x' y' hxy' hx' hy' ↦ by
        have hlink : G.IsLink (φ.edgeEquiv.symm ⟨e', hxy'.edge_mem⟩)
            (φ.vertexEquiv.symm ⟨x', hx'⟩) (φ.vertexEquiv.symm ⟨y', hy'⟩) := by
          simpa using (φ.map_isLink_iff (φ.edgeEquiv.symm ⟨e', hxy'.edge_mem⟩)
            (φ.vertexEquiv.symm ⟨x', hx'⟩) (φ.vertexEquiv.symm ⟨y', hy'⟩)).mp (by simpa using hxy')
        exact f.ne_of_isLink hlink _ _ }
  invFun f' :=
    { toFun := fun v ↦ f' (φ.vertexEquiv v)
      ne_of_isLink := fun e x y hxy hx hy ↦ by
        have hlink' : G'.IsLink (φ.edgeEquiv ⟨e, hxy.edge_mem⟩)
            (φ.vertexEquiv ⟨x, hx⟩) (φ.vertexEquiv ⟨y, hy⟩) :=
          (φ.map_isLink_iff ⟨e, hxy.edge_mem⟩ ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy
        exact f'.ne_of_isLink hlink' _ _ }
  left_inv f := by ext v; simp
  right_inv f' := by ext v'; simp

/-- Evaluation of `Iso.coloringEquiv`. -/
@[simp, grind =]
theorem Iso.coloringEquiv_apply {G : Graph α β} {G' : Graph α' β'} {C : Type w}
    (φ : G.Iso G') (f : G.Coloring C) (v' : V(G')) :
    φ.coloringEquiv f v' = f (φ.vertexEquiv.symm v') := by rfl

/-- The inverse of `φ.coloringEquiv` is `φ.symm.coloringEquiv`. -/
@[simp]
theorem Iso.coloringEquiv_symm {G : Graph α β} {G' : Graph α' β'} {C : Type w}
    (φ : G.Iso G') : (φ.coloringEquiv (C := C)).symm = φ.symm.coloringEquiv := by
  ext f' v
  change f' (φ.vertexEquiv v) = f' (φ.symm.vertexEquiv.symm v)
  congr 1
  exact φ.symm.vertexEquiv.injective (by simp)

/-- Evaluation of `(φ.coloringEquiv).symm`. -/
@[grind =]
theorem Iso.coloringEquiv_symm_apply {G : Graph α β} {G' : Graph α' β'} {C : Type w}
    (φ : G.Iso G') (f' : G'.Coloring C) (v : V(G)) :
    φ.coloringEquiv.symm f' v = f' (φ.vertexEquiv v) := by rfl

/-- `Iso.coloringEquiv` sends the identity isomorphism to `Equiv.refl`. -/
@[simp]
theorem Iso.coloringEquiv_refl (G : Graph α β) (C : Type w) :
    (Iso.refl G).coloringEquiv (C := C) = Equiv.refl (G.Coloring C) := by
  ext f v
  change f ((Iso.refl G).vertexEquiv.symm v) = f v
  congr 1
  exact (Iso.refl G).vertexEquiv.injective (by simp)

/-- `Iso.coloringEquiv` respects composition of multigraph isomorphisms. -/
@[simp]
theorem Iso.coloringEquiv_trans {G : Graph α β} {G' : Graph α' β'}
    {α'' : Type*} {β'' : Type*} {G'' : Graph α'' β''} {C : Type w}
    (φ : G.Iso G') (ψ : G'.Iso G'') :
    (φ.trans ψ).coloringEquiv (C := C) = φ.coloringEquiv.trans ψ.coloringEquiv := by
  ext f v''
  change f ((φ.trans ψ).vertexEquiv.symm v'') = f (φ.vertexEquiv.symm (ψ.vertexEquiv.symm v''))
  congr 1
  exact (φ.trans ψ).vertexEquiv.injective (by simp)

/-- Canonical equivalence between proper multigraph colourings of `Graph.ofSimpleGraph H` and
proper simple-graph colourings `H.Coloring C`. -/
def ofSimpleGraphColoringEquiv (H : SimpleGraph α) (C : Type w) :
    (Graph.ofSimpleGraph H).Coloring C ≃ H.Coloring C where
  toFun f := SimpleGraph.Coloring.mk (fun x ↦ f ⟨x, by simp⟩) fun {x y} hadj ↦
    f.ne_of_isLink (e := s(x, y)) (by simp [hadj]) (by simp) (by simp)
  invFun g :=
    { toFun := fun v ↦ g v.val
      ne_of_isLink := fun _ _ _ hxy _ _ ↦ by
        rw [ofSimpleGraph_isLink] at hxy
        have hadj : s(_, _) ∈ H.edgeSet := hxy.1 ▸ hxy.2
        rw [SimpleGraph.mem_edgeSet] at hadj
        exact g.valid hadj }
  left_inv f := by ext ⟨v, _⟩; rfl
  right_inv g := by ext v; rfl

/-- Evaluation of `ofSimpleGraphColoringEquiv`. -/
@[simp, grind =]
theorem ofSimpleGraphColoringEquiv_apply (H : SimpleGraph α) (C : Type w)
    (f : (Graph.ofSimpleGraph H).Coloring C) (x : α) :
    ofSimpleGraphColoringEquiv H C f x = f ⟨x, by simp⟩ := by rfl

/-- Evaluation of `(ofSimpleGraphColoringEquiv H C).symm`. -/
@[simp, grind =]
theorem ofSimpleGraphColoringEquiv_symm_apply (H : SimpleGraph α) (C : Type w)
    (g : H.Coloring C) (v : V(Graph.ofSimpleGraph H)) :
    (ofSimpleGraphColoringEquiv H C).symm g v = g v.val := by rfl

end MultigraphColoring

/-! ### 2. Birkhoff's Chromatic Polynomial of a Multigraph -/

section ChromaticPoly

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- **Birkhoff's chromatic polynomial** $P(G; X) = X^{c(G)} \chi_{M(G)}(X) \in \mathbb{Z}[X]$ of a
multigraph `G : Graph α β`. -/
noncomputable def chromaticPoly (G : Graph α β) : Polynomial ℤ :=
  Polynomial.X ^ G.componentCount * G.cycleMatroid.charPoly

/-- Unfolded definition of `Graph.chromaticPoly`. -/
theorem chromaticPoly_def (G : Graph α β) :
    G.chromaticPoly = Polynomial.X ^ G.componentCount * G.cycleMatroid.charPoly := by rfl

private def Iso.restrictMapEdgeSetIso {G : Graph α β} {G' : Graph α' β'}
    (φ : G.Iso G') (A : Set β) :
    (G.restrict A).Iso (G'.restrict (φ.mapEdgeSet A)) where
  vertexEquiv :=
    (Equiv.subtypeEquivRight (by simp)).trans
      (φ.vertexEquiv.trans (Equiv.subtypeEquivRight (by simp)))
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨(φ.edgeEquiv ⟨e.val, e.property.1⟩).val, (φ.edgeEquiv ⟨e.val, e.property.1⟩).property,
          (φ.mem_mapEdgeSet_iff A (φ.edgeEquiv ⟨e.val, e.property.1⟩)).mpr
              (by simpa using e.property.2)⟩
      invFun := fun e' ↦
        ⟨(φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).val,
            (φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).property,
          (φ.mem_mapEdgeSet_iff A ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩
      left_inv := fun e ↦ by ext; simp
      right_inv := fun e' ↦ by ext; simp }
  map_isLink_iff e x y := by
    simp only [restrict_isLink, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
    have hmem : ((φ.edgeEquiv ⟨e.val, e.property.1⟩ : E(G')) : β') ∈ φ.mapEdgeSet A :=
      (φ.mem_mapEdgeSet_iff A (φ.edgeEquiv ⟨e.val, e.property.1⟩)).mpr (by simpa using e.property.2)
    refine ⟨fun h ↦ ⟨e.property.2,
        (φ.map_isLink_iff ⟨e.val, e.property.1⟩ ⟨x.val, by simpa using x.property⟩
      ⟨y.val, by simpa using y.property⟩).mp h.2⟩,
      fun h ↦ ⟨hmem, (φ.map_isLink_iff ⟨e.val, e.property.1⟩ ⟨x.val, by simpa using x.property⟩
        ⟨y.val, by simpa using y.property⟩).mpr h.2⟩⟩

private noncomputable def cycleMatroidIsoAux {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G') :
    G.cycleMatroid.Iso G'.cycleMatroid :=
  let eG : G.cycleMatroid.E ≃ E(G) := equivOfEq G.cycleMatroid_ground
  let eG' : G'.cycleMatroid.E ≃ E(G') := equivOfEq G'.cycleMatroid_ground
  Matroid.Iso.ofForallIndep (eG.trans (φ.edgeEquiv.trans eG'.symm)) fun I ↦ by
    let A : Set β := (↑) '' I
    have hA : A ⊆ E(G) := G.cycleMatroid_ground ▸ Subtype.coe_image_subset G.cycleMatroid.E I
    have himg : ((↑) '' ((eG.trans (φ.edgeEquiv.trans eG'.symm)) '' I) : Set β') =
        φ.mapEdgeSet A := by
      ext b'
      constructor
      · rintro ⟨_, ⟨⟨b, hb⟩, hbI, rfl⟩, rfl⟩
        change (φ.edgeEquiv (eG ⟨b, hb⟩) : β') ∈ φ.mapEdgeSet A
        refine (φ.mem_mapEdgeSet_iff A (φ.edgeEquiv (eG ⟨b, hb⟩))).mpr ?_
        rw [Equiv.symm_apply_apply]
        exact ⟨⟨b, hb⟩, hbI, rfl⟩
      · intro hb'
        have hbE' : b' ∈ E(G') := φ.mapEdgeSet_subset_edgeSet A hb'
        have hbA : (φ.edgeEquiv.symm ⟨b', hbE'⟩ : β) ∈ A :=
          (φ.mem_mapEdgeSet_iff A ⟨b', hbE'⟩).mp hb'
        rcases hbA with ⟨⟨b, hb⟩, hbI, hEq⟩
        refine ⟨(eG'.symm ⟨b', hbE'⟩), ⟨⟨b, hb⟩, hbI, ?_⟩, rfl⟩
        ext1
        have hsymm : φ.edgeEquiv.symm ⟨b', hbE'⟩ = eG ⟨b, hb⟩ := Subtype.ext hEq.symm
        simpa [eG, eG'] using congr_arg (fun z ↦ (φ.edgeEquiv z : β')) hsymm.symm
    rw [himg, cycleMatroid_indep_iff, cycleMatroid_indep_iff]
    exact ⟨fun h ↦ ⟨φ.mapEdgeSet_subset_edgeSet A,
        (φ.restrictMapEdgeSetIso A).isForest_iff.mpr h.2⟩,
      fun h ↦ ⟨hA, (φ.restrictMapEdgeSetIso A).isForest_iff.mp h.2⟩⟩

/-- Isomorphic multigraphs have identical chromatic polynomials. -/
theorem Iso.chromaticPoly_eq {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G') :
    G.chromaticPoly = G'.chromaticPoly := by
  rw [chromaticPoly_def, chromaticPoly_def, ← φ.componentCount_eq,
    (cycleMatroidIsoAux φ).charPoly_eq]

/-- **Tutte Specialization of the Chromatic Polynomial**: for any finite-edge multigraph `G`,
$P(G; X) = (-1)^{r(M(G))} X^{c(G)} T_{M(G)}(1 - X, 0)$. -/
theorem chromaticPoly_eq_aeval_tuttePoly (G : Graph α β) [Finite E(G)] :
    G.chromaticPoly =
      (-1 : Polynomial ℤ) ^ G.cycleMatroid.rank * Polynomial.X ^ G.componentCount *
        MvPolynomial.aeval ![1 - Polynomial.X, 0] G.cycleMatroid.tuttePoly := by
  rw [chromaticPoly_def, G.cycleMatroid.charPoly_eq_aeval_tuttePoly]
  ring

/-- **Birkhoff's Spanning-Subgraph Expansion**: for any vertex-finite multigraph `G`,
$P(G; X) = \sum_{A \subseteq E(G)} (-1)^{|A|} X^{c(G \upharpoonright A)}$. -/
theorem chromaticPoly_eq_finsum_powerset (G : Graph α β) [Finite V(G)] :
    G.chromaticPoly =
      ∑ᶠ A ∈ 𝒫 E(G),
        (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount := by
  have hchar : G.cycleMatroid.charPoly =
      ∑ᶠ A ∈ 𝒫 E(G),
        (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A := by
    rw [Matroid.charPoly_def, G.cycleMatroid_ground]
    exact finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A)
      (· ⊆ E(G))
  rw [chromaticPoly_def, hchar, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have _ : Finite V(G.restrict A) := by rw [vertexSet_restrict]; infer_instance
  have h1 := G.cycleMatroid_rank_add_componentCount
  have h2 : G.cycleMatroid.rk A = V(G).ncard - (G.restrict A).componentCount := by
    have hres := (G.restrict A).cycleMatroid_rank_eq
    rw [vertexSet_restrict, G.cycleMatroid_restrict hA, ← Matroid.rk_ground,
      Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl] at hres
    exact hres
  have h3 : (G.restrict A).componentCount ≤ V(G).ncard := by
    simpa [vertexSet_restrict] using (G.restrict A).componentCount_le_ncard_vertexSet
  have h4 := G.cycleMatroid.rk_add_corank A
  have hexp : G.componentCount + G.cycleMatroid.corank A = (G.restrict A).componentCount := by
    omega
  rw [← hexp, pow_add]
  ring

private lemma ite_forall_not_eq_sum_powerset {γ : Type*} (S : Finset γ)
    (P : γ → Prop) [DecidablePred P] :
    (if ∀ e ∈ S, ¬ P e then (1 : ℤ) else 0) =
      ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card * (if ∀ e ∈ A, P e then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha]
    by_cases hPa : P a
    · have hL : ¬ ∀ e ∈ insert a S, ¬ P e := fun h ↦ h a (Finset.mem_insert_self a S) hPa
      simp only [hL, ↓reduceIte]
      have hcancel : (∑ x ∈ S.powerset, (-1 : ℤ) ^ (insert a x).card *
          if ∀ e ∈ insert a x, P e then (1 : ℤ) else 0) =
          -(∑ x ∈ S.powerset, (-1 : ℤ) ^ x.card * if ∀ e ∈ x, P e then 1 else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hax : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hax, pow_succ]
        by_cases hPx : ∀ e ∈ x, P e
        · have hIns : ∀ e ∈ insert a x, P e := fun e he ↦
            (Finset.mem_insert.mp he).elim (fun h ↦ h ▸ hPa) (hPx e)
          rw [ite_eq_left hIns, ite_eq_left hPx]; ring
        · have hIns : ¬ ∀ e ∈ insert a x, P e := fun h ↦
            hPx fun e he ↦ h e (Finset.mem_insert_of_mem he)
          rw [ite_eq_right hIns, ite_eq_right hPx]; ring
      rw [hcancel, add_neg_cancel]
    · have hzero : (∑ x ∈ S.powerset, (-1 : ℤ) ^ (insert a x).card *
          if ∀ e ∈ insert a x, P e then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hnot : ¬ ∀ e ∈ insert a x, P e := fun h ↦ hPa (h a (Finset.mem_insert_self a x))
          rw [ite_eq_right hnot, mul_zero]
      rw [hzero, add_zero, ← ih]
      by_cases hPS : ∀ e ∈ S, ¬ P e
      · have hIns : ∀ e ∈ insert a S, ¬ P e := fun e he ↦
          (Finset.mem_insert.mp he).elim (fun h ↦ h ▸ hPa) (hPS e)
        rw [ite_eq_left hIns, ite_eq_left hPS]
      · have hIns : ¬ ∀ e ∈ insert a S, ¬ P e := fun h ↦
          hPS fun e he ↦ h e (Finset.mem_insert_of_mem he)
        rw [ite_eq_right hIns, ite_eq_right hPS]

private def monoAssignEquivComponentFun {G : Graph α β} {A : Set β} (hAE : A ⊆ E(G)) (q : ℕ) :
    {f : V(G) → Fin q // ∀ e ∈ A, ∃ x y : V(G), G.IsLink e x.val y.val ∧ f x = f y} ≃
      ((G.restrict A).toSimpleGraph.ConnectedComponent → Fin q) := by
  let K := G.restrict A
  let eV : V(K) ≃ V(G) := Equiv.subtypeEquivRight (by simp [K])
  have hwalk : ∀ {f : V(G) → Fin q},
      (∀ e ∈ A, ∃ x y : V(G), G.IsLink e x.val y.val ∧ f x = f y) →
        ∀ {u w : V(K)}, K.toSimpleGraph.Walk u w → f (eV u) = f (eV w) := by
    intro f hf u w p
    induction p with
    | nil => rfl
    | @cons u m w hadj _ ih =>
      refine Eq.trans ?_ ih
      rw [toSimpleGraph_adj] at hadj
      obtain ⟨_, e, heK⟩ := hadj
      rw [restrict_isLink] at heK
      obtain ⟨x, y, hxy, hfxy⟩ := hf e heK.1
      rcases heK.2.eq_and_eq_or_eq_and_eq hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [show eV u = x from Subtype.ext hx, show eV m = y from Subtype.ext hy, hfxy]
      · rw [show eV u = y from Subtype.ext hx, show eV m = x from Subtype.ext hy, hfxy]
  refine
    { toFun := fun ⟨f, hf⟩ ↦
        SimpleGraph.ConnectedComponent.lift (fun u ↦ f (eV u)) fun _ _ p _ ↦ hwalk hf p
      invFun := fun g ↦
        ⟨fun v ↦ g (K.toSimpleGraph.connectedComponentMk (eV.symm v)), fun e heA ↦ by
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hAE heA)
          refine ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy, ?_⟩
          have hr : K.Reachable x y := IsLink.reachable (e := e) ⟨heA, hxy⟩
          have hcc : K.toSimpleGraph.connectedComponentMk ⟨x, by simp [K, hxy.left_mem]⟩ =
              K.toSimpleGraph.connectedComponentMk ⟨y, by simp [K, hxy.right_mem]⟩ :=
            toSimpleGraph_connectedComponentMk_eq_iff.mpr hr
          exact congr_arg g hcc⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext v; rfl
      right_inv := fun g ↦ by
        ext C
        refine C.ind fun u ↦ ?_
        rfl }

/-- **Colouring-Count Evaluation**: for any finite multigraph `G` and `q : ℕ`, evaluating
`G.chromaticPoly` at `(q : ℤ)` yields the number of proper `(Fin q)`-colourings of `G`. -/
theorem eval_natCast_chromaticPoly (G : Graph α β) [Finite V(G)] [Finite E(G)] (q : ℕ) :
    G.chromaticPoly.eval (q : ℤ) = (Nat.card (G.Coloring (Fin q)) : ℤ) := by
  classical
  cases nonempty_fintype V(G)
  let hE : E(G).Finite := Set.toFinite E(G)
  let IsMono (e : β) (f : V(G) → Fin q) : Prop :=
    ∃ x y : V(G), G.IsLink e x.val y.val ∧ f x = f y
  have hcolEquiv :
      G.Coloring (Fin q) ≃ {f : V(G) → Fin q // ∀ e ∈ hE.toFinset, ¬ IsMono e f} :=
    { toFun := fun c ↦
        ⟨c, fun e _ ⟨x, y, hxy, hEq⟩ ↦ c.ne_of_isLink hxy x.property y.property hEq⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨f, fun e x y hxy hx hy hEq ↦
          hf e (hE.mem_toFinset.mpr hxy.edge_mem) ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hEq⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hcardCol : (Nat.card (G.Coloring (Fin q)) : ℤ) =
      ∑ f : V(G) → Fin q, if ∀ e ∈ hE.toFinset, ¬ IsMono e f then (1 : ℤ) else 0 := by
    rw [Nat.card_congr hcolEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  have hexpand : (Nat.card (G.Coloring (Fin q)) : ℤ) =
      ∑ A ∈ hE.toFinset.powerset, (-1 : ℤ) ^ A.card *
        (∑ f : V(G) → Fin q, if ∀ e ∈ A, IsMono e f then (1 : ℤ) else 0) := by
    rw [hcardCol]
    simp_rw [ite_forall_not_eq_sum_powerset hE.toFinset (fun e ↦ IsMono e _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.mul_sum]
  have hmonoCount : ∀ A ∈ hE.toFinset.powerset,
      (∑ f : V(G) → Fin q, if ∀ e ∈ A, IsMono e f then (1 : ℤ) else 0) =
        (q : ℤ) ^ (G.restrict (A : Set β)).componentCount := by
    intro A hA
    have hAE : (A : Set β) ⊆ E(G) := by
      intro e he
      exact hE.mem_toFinset.mp (Finset.mem_powerset.mp hA he)
    have hsum_card : (∑ f : V(G) → Fin q, if ∀ e ∈ A, IsMono e f then (1 : ℤ) else 0) =
        (Nat.card {f : V(G) → Fin q // ∀ e ∈ (A : Set β), IsMono e f} : ℤ) := by
      have hsub : {f : V(G) → Fin q // ∀ e ∈ A, IsMono e f} ≃
          {f : V(G) → Fin q // ∀ e ∈ (A : Set β), IsMono e f} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      rw [← Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [Finset.sum_boole]
    rw [hsum_card, Nat.card_congr (monoAssignEquivComponentFun hAE q)]
    have _ : Finite V(G.restrict (A : Set β)) := by rw [vertexSet_restrict]; infer_instance
    have _ : Finite (G.restrict (A : Set β)).toSimpleGraph.ConnectedComponent :=
      Finite.of_equiv _ (G.restrict (A : Set β)).connectedComponentEquiv
    cases nonempty_fintype (G.restrict (A : Set β)).toSimpleGraph.ConnectedComponent
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← componentCount_eq_natCard_toSimpleGraph, Nat.cast_pow]
  have hpolyEval : G.chromaticPoly.eval (q : ℤ) =
      ∑ A ∈ hE.toFinset.powerset,
        (-1 : ℤ) ^ A.card * (q : ℤ) ^ (G.restrict (A : Set β)).componentCount := by
    have hmap : (Polynomial.evalRingHom (q : ℤ))
        (∑ᶠ A ∈ 𝒫 E(G),
          (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount) =
        ∑ᶠ A ∈ 𝒫 E(G), (Polynomial.evalRingHom (q : ℤ))
          ((-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount) :=
      (AddMonoidHom.ofClass (Polynomial.evalRingHom (q : ℤ))).map_finsum_mem _ hE.powerset
    rw [G.chromaticPoly_eq_finsum_powerset, ← Polynomial.coe_evalRingHom, hmap]
    have hbij : BijOn ((↑) : Finset β → Set β) (hE.toFinset.powerset : Set (Finset β))
        (𝒫 E(G)) := by
      refine ⟨fun A hA e he ↦ hE.mem_toFinset.mp (Finset.mem_powerset.mp hA he),
        fun _ _ _ _ h ↦ Finset.coe_inj.mp h, fun B hB ↦ ?_⟩
      have hBfin : B.Finite := hE.subset hB
      refine ⟨hBfin.toFinset, Finset.mem_powerset.mpr fun e he ↦
        hE.mem_toFinset.mpr (hB (hBfin.mem_toFinset.mp he)), hBfin.coe_toFinset⟩
    rw [← finsum_mem_finset_eq_sum]
    exact (finsum_mem_eq_of_bijOn ((↑) : Finset β → Set β) hbij fun A _ ↦ by
      simp [Polynomial.coe_evalRingHom, ncard_coe_finset]).symm
  rw [hpolyEval, hexpand]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [hmonoCount A hA]

/-- If a finite-edge multigraph `G` contains a loop at some vertex, its chromatic polynomial is
`0`. -/
theorem IsLoopAt.chromaticPoly_eq_zero {G : Graph α β} [Finite E(G)] {e : β} {x : α}
    (hl : G.IsLoopAt e x) : G.chromaticPoly = 0 := by
  have hm : G.cycleMatroid.IsLoop e := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hl⟩
  rw [chromaticPoly_def, hm.charPoly_eq_zero, mul_zero]

/-- For any vertex set `V`, the edgeless multigraph `Graph.noEdge V β` has chromatic polynomial
`X ^ V.ncard`. -/
@[simp, grind =]
theorem noEdge_chromaticPoly (V : Set α) (β : Type v) :
    (Graph.noEdge V β).chromaticPoly = Polynomial.X ^ V.ncard := by
  have hempty : (Graph.noEdge V β).cycleMatroid = Matroid.emptyOn β :=
    Matroid.ground_eq_empty_iff.mp (by simp)
  rw [chromaticPoly_def, componentCount_noEdge, hempty, Matroid.emptyOn_charPoly, mul_one]

private lemma eq_of_forall_eval_natCast_eq {p r : Polynomial ℤ}
    (h : ∀ q : ℕ, p.eval (q : ℤ) = r.eval (q : ℤ)) : p = r :=
  Polynomial.eq_of_infinite_eval_eq p r <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono <| by
      rintro _ ⟨q, rfl⟩
      exact h q

/-- **Multigraph Deletion--Contraction Recurrence**: for every finite multigraph `G` and every
non-loop edge `e ∈ E(G)` (including bridges and parallel edges),
$P(G; X) = P(G \setminus \{e\}; X) - P(G / \{e\}; X)$. -/
theorem chromaticPoly_deleteEdges_sub_contractEdges {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} (he : e ∈ E(G)) (_hnl : ¬ G.cycleMatroid.IsLoop e) :
    G.chromaticPoly = (G.deleteEdges {e}).chromaticPoly - (G.contractEdges {e}).chromaticPoly := by
  classical
  have _ : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  have _ : Finite E(G.deleteEdges {e}) :=
    ((Set.toFinite E(G)).subset (by rw [edgeSet_deleteEdges]; exact sdiff_subset)).to_subtype
  have _ : Finite V(G.contractEdges {e}) := by
    rw [vertexSet_contractEdges]
    exact ((Set.toFinite V(G)).image (G.contractProj {e})).to_subtype
  have _ : Finite E(G.contractEdges {e}) :=
    ((Set.toFinite E(G)).subset (by rw [edgeSet_contractEdges]; exact sdiff_subset)).to_subtype
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
  have hu : u ∈ V(G) := huv.left_mem
  have hv : v ∈ V(G) := huv.right_mem
  refine eq_of_forall_eval_natCast_eq fun q ↦ ?_
  rw [Polynomial.eval_sub, G.eval_natCast_chromaticPoly q,
    (G.deleteEdges {e}).eval_natCast_chromaticPoly q,
    (G.contractEdges {e}).eval_natCast_chromaticPoly q]
  suffices hcard : Nat.card ((G.deleteEdges {e}).Coloring (Fin q)) =
      Nat.card (G.Coloring (Fin q)) + Nat.card ((G.contractEdges {e}).Coloring (Fin q)) by
    omega
  let uD : V(G.deleteEdges {e}) := ⟨u, by simpa using hu⟩
  let vD : V(G.deleteEdges {e}) := ⟨v, by simpa using hv⟩
  have hsum := (Equiv.sumCompl
    (fun f : (G.deleteEdges {e}).Coloring (Fin q) ↦ f uD ≠ f vD)).symm
  rw [Nat.card_congr hsum, Nat.card_sum]
  congr 1
  · refine Nat.card_congr
      { toFun := fun ⟨f, hne⟩ ↦
          { toFun := fun x ↦ f ⟨x.val, by simp [x.property]⟩
            ne_of_isLink := fun e' x y hxy hx hy ↦ by
              by_cases he' : e' = e
              · subst he'
                rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hne
                · exact hne.symm
              · exact f.ne_of_isLink (by rw [deleteEdges_isLink]; exact ⟨hxy, he'⟩)
                  (by simpa using hx) (by simpa using hy) }
        invFun := fun g ↦
          ⟨{ toFun := fun x ↦ g ⟨x.val, by simpa using x.property⟩
             ne_of_isLink := fun e' x y hxy hx hy ↦
               g.ne_of_isLink hxy.1 (by simpa using hx) (by simpa using hy) },
            g.ne_of_isLink huv hu hv⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  · have hsame : ∀ (f : (G.deleteEdges {e}).Coloring (Fin q)), f uD = f vD →
        ∀ {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)),
          G.contractProj {e} x = G.contractProj {e} y →
          f ⟨x, by simpa using hx⟩ = f ⟨y, by simpa using hy⟩ := by
      intro f hfuv x y hx hy hproj
      have hr : (G.restrict {e}).Reachable x y :=
        (G.contractProj_eq_iff_reachable_restrict hx).mp hproj
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr hproj
      induction p with
      | nil => rfl
      | @cons a b c e' he' p' ih =>
        have ha : a ∈ V(G) := he'.2.left_mem
        have hb : b ∈ V(G) := he'.2.right_mem
        have hab_eq : f ⟨a, by simpa using ha⟩ = f ⟨b, by simpa using hb⟩ := by
          obtain rfl : e' = e := he'.1
          rcases he'.2.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfuv
          · exact hfuv.symm
        exact hab_eq.trans (ih hb hy)
    refine Nat.card_congr
      { toFun := fun ⟨f, hnotne⟩ ↦
          have hfuv : f uD = f vD := not_ne_iff.mp hnotne
          { toFun := fun z ↦
              have hex : ∃ x ∈ V(G), G.contractProj {e} x = z.val := by simpa using z.property
              f ⟨hex.choose, by simpa using hex.choose_spec.1⟩
            ne_of_isLink := fun e' a b hab ha hb ↦ by
              rw [contractEdges_isLink] at hab
              obtain ⟨x, y, hxy, he', hxa, hyb⟩ := hab
              have hx : x ∈ V(G) := hxy.left_mem
              have hy : y ∈ V(G) := hxy.right_mem
              have hex_a : ∃ w ∈ V(G), G.contractProj {e} w = a := by simpa using ha
              have hex_b : ∃ w ∈ V(G), G.contractProj {e} w = b := by simpa using hb
              have hfa : f ⟨hex_a.choose, by simpa using hex_a.choose_spec.1⟩ =
                  f ⟨x, by simpa using hx⟩ :=
                hsame f hfuv hex_a.choose_spec.1 hx (hex_a.choose_spec.2.trans hxa.symm)
              have hfb : f ⟨hex_b.choose, by simpa using hex_b.choose_spec.1⟩ =
                  f ⟨y, by simpa using hy⟩ :=
                hsame f hfuv hex_b.choose_spec.1 hy (hex_b.choose_spec.2.trans hyb.symm)
              change f ⟨hex_a.choose, by simpa using hex_a.choose_spec.1⟩ ≠
                f ⟨hex_b.choose, by simpa using hex_b.choose_spec.1⟩
              rw [hfa, hfb]
              exact f.ne_of_isLink (by rw [deleteEdges_isLink]; exact ⟨hxy, he'⟩) _ _ }
        invFun := fun g ↦
          ⟨{ toFun := fun x ↦
               g ⟨G.contractProj {e} x.val,
                 by simp [mem_image_of_mem _ (by simpa using x.property : x.val ∈ V(G))]⟩
             ne_of_isLink := fun e' x y hxy hx hy ↦ by
               rw [deleteEdges_isLink] at hxy
               exact g.ne_of_isLink
                 (contractEdges_isLink G {e} e' _ _ |>.mpr ⟨x, y, hxy.1, hxy.2, rfl, rfl⟩) _ _ },
            not_ne_iff.mpr <| by
              have hproj : G.contractProj {e} u = G.contractProj {e} v :=
                (G.contractProj_eq_iff_reachable_restrict hu).mpr
                  (IsLink.reachable (e := e) ⟨rfl, huv⟩)
              exact congr_arg g (Subtype.ext hproj)⟩
        left_inv := fun ⟨f, hnotne⟩ ↦ by
          have hfuv : f uD = f vD := not_ne_iff.mp hnotne
          refine Subtype.ext (DFunLike.ext _ _ fun ⟨x, hx⟩ ↦ ?_)
          have hxG : x ∈ V(G) := by simpa using hx
          have hex : ∃ w ∈ V(G), G.contractProj {e} w = G.contractProj {e} x := ⟨x, hxG, rfl⟩
          exact hsame f hfuv hex.choose_spec.1 hxG hex.choose_spec.2
        right_inv := fun g ↦
          DFunLike.ext _ _ fun z ↦ by
            have hex : ∃ w ∈ V(G), G.contractProj {e} w = z.val := by simpa using z.property
            have hz : (⟨G.contractProj {e} hex.choose,
                by simp [mem_image_of_mem _ hex.choose_spec.1]⟩ :
                  V(G.contractEdges {e})) = z :=
              Subtype.ext hex.choose_spec.2
            exact congr_arg g hz }

/-- **Disjoint-Union Multiplicativity**: for any two finite multigraphs `G₁` and `G₂`,
$P(G_1 \sqcup G_2; X) = P(G_1; X) P(G_2; X)$. -/
@[simp, grind =]
theorem disjointUnion_chromaticPoly {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)] :
    (G₁.disjointUnion G₂).chromaticPoly = G₁.chromaticPoly * G₂.chromaticPoly := by
  have _ : Finite V(G₁.disjointUnion G₂) := by
    rw [vertexSet_disjointUnion]
    exact (((Set.toFinite V(G₁)).image Sum.inl).union
      ((Set.toFinite V(G₂)).image Sum.inr)).to_subtype
  have _ : Finite E(G₁.disjointUnion G₂) := by
    rw [edgeSet_disjointUnion]
    exact (((Set.toFinite E(G₁)).image Sum.inl).union
      ((Set.toFinite E(G₂)).image Sum.inr)).to_subtype
  refine eq_of_forall_eval_natCast_eq fun q ↦ ?_
  rw [Polynomial.eval_mul, (G₁.disjointUnion G₂).eval_natCast_chromaticPoly q,
    G₁.eval_natCast_chromaticPoly q, G₂.eval_natCast_chromaticPoly q, ← Nat.cast_mul,
    ← Nat.card_prod]
  refine congr_arg Nat.cast <| Nat.card_congr
    { toFun := fun f ↦
        ({ toFun := fun u ↦ f ⟨Sum.inl u.val, Or.inl ⟨u.val, u.property, rfl⟩⟩
           ne_of_isLink := fun e₁ x₁ y₁ hxy hx hy ↦
             f.ne_of_isLink (e := Sum.inl e₁)
               (by rw [disjointUnion_isLink_inl]; exact ⟨x₁, y₁, rfl, rfl, hxy⟩)
               (Or.inl ⟨x₁, hx, rfl⟩) (Or.inl ⟨y₁, hy, rfl⟩) },
         { toFun := fun w ↦ f ⟨Sum.inr w.val, Or.inr ⟨w.val, w.property, rfl⟩⟩
           ne_of_isLink := fun e₂ x₂ y₂ hxy hx hy ↦
             f.ne_of_isLink (e := Sum.inr e₂)
               (by rw [disjointUnion_isLink_inr]; exact ⟨x₂, y₂, rfl, rfl, hxy⟩)
               (Or.inr ⟨x₂, hx, rfl⟩) (Or.inr ⟨y₂, hy, rfl⟩) })
      invFun := fun ⟨f₁, f₂⟩ ↦
        { toFun := fun z ↦ match z with
            | ⟨Sum.inl u, hz⟩ => f₁ ⟨u, by
                rcases hz with ⟨u', hu', hEq⟩ | ⟨_, _, hEq⟩
                · exact Sum.inl.inj hEq ▸ hu'
                · cases hEq⟩
            | ⟨Sum.inr w, hz⟩ => f₂ ⟨w, by
                rcases hz with ⟨_, _, hEq⟩ | ⟨w', hw', hEq⟩
                · cases hEq
                · exact Sum.inr.inj hEq ▸ hw'⟩
          ne_of_isLink := fun e x y hxy hx hy ↦ by
            cases e with
            | inl e₁ =>
              rcases (disjointUnion_isLink_inl G₁ G₂ e₁ x y).mp hxy with ⟨u₁, w₁, rfl, rfl, hl₁⟩
              exact f₁.ne_of_isLink hl₁ hl₁.left_mem hl₁.right_mem
            | inr e₂ =>
              rcases (disjointUnion_isLink_inr G₁ G₂ e₂ x y).mp hxy with ⟨u₂, w₂, rfl, rfl, hl₂⟩
              exact f₂.ne_of_isLink hl₂ hl₂.left_mem hl₂.right_mem }
      left_inv := fun f ↦ by
        ext ⟨z, hz⟩
        cases z <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl }

/-- For every simple graph `H` on a finite vertex type `V`, Birkhoff's chromatic polynomial of the
underlying multigraph `Graph.ofSimpleGraph H` coincides with `H.chromaticPolynomial`. -/
theorem chromaticPoly_ofSimpleGraph {V : Type*} [Finite V] (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).chromaticPoly = (PaperLib.Combinatorics.chromaticPolynomial H) := by
  have _ : Finite V(Graph.ofSimpleGraph H) := by
    simp only [Graph.vertexSet_ofSimpleGraph]; infer_instance
  have _ : Finite E(Graph.ofSimpleGraph H) := inferInstance
  refine eq_of_forall_eval_natCast_eq fun q ↦ ?_
  rw [(Graph.ofSimpleGraph H).eval_natCast_chromaticPoly q,
    Nat.card_congr (Graph.ofSimpleGraphColoringEquiv H (Fin q)),
    H.eval_chromaticPolynomial_natCast_eq_natCard q]

end ChromaticPoly

/-! ### 3. Edge-Colouring Polynomials via Line Graphs and Concrete Benchmark -/

section EdgeChromaticPoly

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- The **edge-colouring polynomial** (edge chromatic polynomial)
$P'(G; X) = P(L(G); X) \in \mathbb{Z}[X]$ of a finite-edge multigraph `G : Graph α β`. -/
noncomputable def edgeChromaticPoly (G : Graph α β) [Finite E(G)] : Polynomial ℤ :=
  (PaperLib.Combinatorics.chromaticPolynomial G.lineGraph)

/-- Unfolded definition of `Graph.edgeChromaticPoly`. -/
theorem edgeChromaticPoly_def (G : Graph α β) [Finite E(G)] :
    G.edgeChromaticPoly = (PaperLib.Combinatorics.chromaticPolynomial G.lineGraph) := by rfl

/-- Isomorphic finite-edge multigraphs have equal edge-colouring polynomials. -/
theorem Iso.edgeChromaticPoly_eq {G : Graph α β} {G' : Graph α' β'}
    [Finite E(G)] [Finite E(G')] (φ : G.Iso G') :
    G.edgeChromaticPoly = G'.edgeChromaticPoly :=
  PaperLib.Combinatorics.chromaticPolynomial_eq φ.lineGraph

/-- For any finite-edge multigraph `G` and `q : ℕ`, evaluating `G.edgeChromaticPoly` at `(q : ℤ)`
counts the proper `(Fin q)`-edge-colourings `G.EdgeColoring (Fin q)`. -/
theorem eval_natCast_edgeChromaticPoly (G : Graph α β) [Finite E(G)] (q : ℕ) :
    G.edgeChromaticPoly.eval (q : ℤ) = (Nat.card (G.EdgeColoring (Fin q)) : ℤ) :=
  G.lineGraph.eval_chromaticPolynomial_natCast_eq_natCard q

/-- For a finite-edge multigraph `G`, its line graph `G.lineGraph` is edgeless (`⊥`) if and only if
every vertex `x ∈ V(G)` is incident with at most one edge of `G`. -/
theorem lineGraph_eq_bot_iff (G : Graph α β) [Finite E(G)] :
    G.lineGraph = ⊥ ↔ ∀ x ∈ V(G), (G.incidenceSet x).ncard ≤ 1 := by
  constructor
  · intro hbot x _
    have hfin : (G.incidenceSet x).Finite :=
      (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet x)
    by_contra! hgt
    obtain ⟨e, f, he, hf, hef⟩ := (Set.one_lt_ncard_iff hfin).mp hgt
    have heE : e ∈ E(G) := G.incidenceSet_subset_edgeSet x he
    have hfE : f ∈ E(G) := G.incidenceSet_subset_edgeSet x hf
    have hadj : G.lineGraph.Adj ⟨e, heE⟩ ⟨f, hfE⟩ :=
      lineGraph_adj.mpr ⟨fun h ↦ hef (Subtype.mk.inj h), x,
        (G.mem_incidenceSet x e).mp he, (G.mem_incidenceSet x f).mp hf⟩
    rw [hbot] at hadj
    exact hadj
  · intro hle
    ext e f
    simp only [lineGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
    rintro hef x he hf
    have hx : x ∈ V(G) := he.vertex_mem
    have hfin : (G.incidenceSet x).Finite :=
      (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet x)
    have hsub : ({e.val, f.val} : Set β) ⊆ G.incidenceSet x := by
      rintro z (rfl | rfl)
      · exact (G.mem_incidenceSet x e.val).mpr he
      · exact (G.mem_incidenceSet x f.val).mpr hf
    have hcard : 2 ≤ (G.incidenceSet x).ncard := by
      rw [← Set.ncard_pair (Subtype.coe_ne_coe.mpr hef)]
      exact Set.ncard_le_ncard hsub hfin
    have h1 := hle x hx
    omega

/-- Whenever every vertex of a finite-edge multigraph `G` has at most one incident edge,
`G.edgeChromaticPoly = X ^ E(G).ncard`. -/
theorem edgeChromaticPoly_of_forall_ncard_incidenceSet_le_one {G : Graph α β} [Finite E(G)]
    (h : ∀ x ∈ V(G), (G.incidenceSet x).ncard ≤ 1) :
    G.edgeChromaticPoly = Polynomial.X ^ E(G).ncard := by
  rw [edgeChromaticPoly_def, G.lineGraph_eq_bot_iff.mpr h,
    SimpleGraph.chromaticPolynomial_bot_natCard, Nat.card_coe_set_eq]

/-- Nontrivial multigraph benchmark on the $2$-vertex, $2$-edge parallel digon
`Graph.banana false true Set.univ`: both its vertex chromatic polynomial and its edge-colouring
polynomial equal `X * (X - 1)`. -/
theorem banana_bool_chromaticPoly :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    G.chromaticPoly = Polynomial.X * (Polynomial.X - 1) ∧
      G.edgeChromaticPoly = Polynomial.X * (Polynomial.X - 1) := by
  intro G
  have hnotL : ¬ G.cycleMatroid.IsLoop false := by
    rw [G.cycleMatroid_isLoop_iff_exists_isLoopAt]
    rintro ⟨x, hx⟩
    simp [G] at hx
  have hdel : G.chromaticPoly =
      (G.deleteEdges {false}).chromaticPoly - (G.contractEdges {false}).chromaticPoly :=
    G.chromaticPoly_deleteEdges_sub_contractEdges (by simp [G]) hnotL
  have hf_link : G.IsLink false false true := by simp [G]
  have hproj : G.contractProj {false} false = G.contractProj {false} true :=
    (G.contractProj_eq_iff_reachable_restrict (by simp [G])).mpr
      (IsLink.reachable (e := false) ⟨rfl, hf_link⟩)
  have hcloop : (G.contractEdges {false}).IsLoopAt true (G.contractProj {false} false) := by
    rw [← isLink_self_iff, contractEdges_isLink]
    exact ⟨false, true, by simp [G], by decide, rfl, hproj.symm⟩
  have hcon0 : (G.contractEdges {false}).chromaticPoly = 0 := hcloop.chromaticPoly_eq_zero
  have hisoK2 : (G.deleteEdges {false}).Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph Bool)) :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨v.val, by simp⟩
          invFun := fun v ↦ ⟨v.val, by cases v.val <;> simp [G]⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      edgeEquiv :=
        { toFun := fun _ ↦ ⟨s(false, true), by simp⟩
          invFun := fun _ ↦ ⟨true, by simp [G]⟩
          left_inv := fun ⟨e, he⟩ ↦ by cases e <;> simp [G] at he ⊢
          right_inv := fun ⟨e, he⟩ ↦ by
            obtain ⟨⟨x, y⟩, rfl⟩ := e.exists_rep
            cases x <;> cases y <;> simp at he ⊢ }
      map_isLink_iff := fun ⟨e, he⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        cases e <;> simp [G] at he
        cases x <;> cases y <;> simp [G] }
  have hdelK2 : (G.deleteEdges {false}).chromaticPoly = Polynomial.X * (Polynomial.X - 1) := by
    rw [hisoK2.chromaticPoly_eq, chromaticPoly_ofSimpleGraph,
      SimpleGraph.chromaticPolynomial_top_natCard]
    have hc : Nat.card Bool = 2 := by simp
    rw [hc, descPochhammer_succ_right, descPochhammer_one]
    push_cast
    ring
  refine ⟨by rw [hdel, hcon0, sub_zero, hdelK2], ?_⟩
  rw [edgeChromaticPoly_def, lineGraph_banana, SimpleGraph.chromaticPolynomial_top_natCard]
  have hcE : Nat.card E(G) = 2 := by
    rw [Nat.card_coe_set_eq]
    have hE : E(G) = Set.univ := by simp [G]
    rw [hE, Set.ncard_univ]; simp
  rw [hcE, descPochhammer_succ_right, descPochhammer_one]
  push_cast
  ring

end EdgeChromaticPoly

end Graph
