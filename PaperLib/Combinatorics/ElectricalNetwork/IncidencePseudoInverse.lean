/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.IncidenceRank
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Combinatorics.Graph.Simple

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Moore--Penrose Pseudoinverse of Directed Incidence Matrices and Directed Walk Resistance

This module bridges multigraph isomorphisms and `Graph.ofSimpleGraph` to spanning-tree counts,
weighted Laplacians, and effective resistances, connects `ElectricalNetwork.toMultigraph` to a
canonical parallel-summed `ElectricalNetwork.ResistorNetwork`, establishes the Moore--Penrose
pseudoinverse identities for directed multigraph incidence matrices `A`, and proves the
unconditional signed, directed, and reversed walk formulas for effective resistance in terms of
`A.pinv` under standard Lean axioms.

## Main declarations

- **Isomorphism and `ofSimpleGraph` bridges**: `Graph.Iso.spanningTreeCount_eq`,
  `Graph.ofSimpleGraph_weightedLaplacian`, `Graph.spanningTreeCount_ofSimpleGraph`,
  `Graph.Iso.effectiveResistance_eq`, `Graph.ofSimpleGraph_effectiveResistance_eq`.
- **Directed-multigraph resistor network**: `ElectricalNetwork.toResistorNetwork`,
  `ElectricalNetwork.toResistorNetwork_conductance`,
  `ElectricalNetwork.toResistorNetwork_conductance_self`,
  `ElectricalNetwork.toResistorNetwork_conductance_of_ne`,
  `ElectricalNetwork.toResistorNetwork_connected_iff`,
  `ElectricalNetwork.toResistorNetwork_laplacianMatrix`,
  `ElectricalNetwork.toMultigraph_effectiveResistance_eq_toResistorNetwork`,
  `ElectricalNetwork.toMultigraph_weightedLaplacian_eq_incidence_mul_transpose`.
- **Directed incidence pseudoinverse calculus**:
  `ElectricalNetwork.directedIncidenceMatrix_mul_transpose`,
  `ElectricalNetwork.isHermitian_directedIncidenceMatrix_mul_transpose`,
  `ElectricalNetwork.directedIncidenceMatrix_pinv_eq`,
  `ElectricalNetwork.directedIncidenceMatrix_pinv_eq_transpose_mul_hermitianPseudoInverse`,
  `ElectricalNetwork.directedIncidenceMatrix_mul_pinv`,
  `ElectricalNetwork.directedIncidenceMatrix_mul_pinv_apply`,
  `ElectricalNetwork.sum_directedIncidenceMatrix_mul_pinv_apply`,
  `ElectricalNetwork.sum_directedIncidenceMatrix_pinv_col_of_connected`.
- **Directed walk effective resistance**:
  `ElectricalNetwork.effectiveResistance_eq_sum_pinv_signedWalk`,
  `ElectricalNetwork.effectiveResistance_eq_sum_pinv_directedWalk`,
  `ElectricalNetwork.effectiveResistance_eq_sum_pinv_reversedWalk`,
  `ElectricalNetwork.toMultigraph_effectiveResistance_eq_sum_pinv_signedWalk`,
  `ElectricalNetwork.toMultigraph_effectiveResistance_eq_sum_pinv_directedWalk`,
  `ElectricalNetwork.toMultigraph_effectiveResistance_eq_sum_pinv_reversedWalk`.
- **Non-vacuity witness**: `ElectricalNetwork.triangle_incidence_pinv_witness`.

## References

* Ali Azimi, Mohammad Farrokhi Derakhshandeh Ghouchan, *Explicit formulas for matrices
  associated to ladder, circular ladder, and Mobius ladder graphs*, arXiv:2306.10497 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Graph

open Set
open scoped Graph

/-! ### 1. Graph Isomorphism and `ofSimpleGraph` Bridges -/

section IsoAndSimple

private def Iso.restrictEquiv {α α' β β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (e : G.Iso H) (T : Set β) :
    (G.restrict T).Iso (H.restrict (e.mapEdgeSet T)) where
  vertexEquiv :=
    (Equiv.subtypeEquivRight (by simp : ∀ x, x ∈ V(G.restrict T) ↔ x ∈ V(G))).trans
      (e.vertexEquiv.trans (Equiv.subtypeEquivRight (by simp)))
  edgeEquiv :=
    { toFun := fun a ↦
        ⟨(e.edgeEquiv ⟨a.val, a.property.1⟩).val,
          ⟨(e.edgeEquiv ⟨a.val, a.property.1⟩).property, by simpa using a.property.2⟩⟩
      invFun := fun b ↦
        ⟨(e.edgeEquiv.symm ⟨b.val, b.property.1⟩).val,
          ⟨(e.edgeEquiv.symm ⟨b.val, b.property.1⟩).property,
            (e.mem_mapEdgeSet_iff T ⟨b.val, b.property.1⟩).mp b.property.2⟩⟩
      left_inv := fun a ↦ Subtype.ext <| by simp
      right_inv := fun b ↦ Subtype.ext <| by simp }
  map_isLink_iff a x y := by
    simp only [Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
      restrict_isLink]
    have hmem : (e.edgeEquiv ⟨a.val, a.property.1⟩ : β') ∈ e.mapEdgeSet T ↔ a.val ∈ T := by
      simp [e.mem_mapEdgeSet_iff]
    have hlink :
        H.IsLink (e.edgeEquiv ⟨a.val, a.property.1⟩ : β') (e.vertexEquiv ⟨x.val, x.property⟩ : α')
            (e.vertexEquiv ⟨y.val, y.property⟩ : α') ↔
          G.IsLink a.val x.val y.val :=
      e.map_isLink_iff ⟨a.val, a.property.1⟩ ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
    exact and_congr hmem hlink

private def Iso.spanningTreeSetsEquiv {α α' β β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (e : G.Iso H) : G.spanningTreeSets ≃ H.spanningTreeSets where
  toFun T :=
    ⟨e.mapEdgeSet T.val, e.mapEdgeSet_subset_edgeSet T.val,
      (isSpanningTree_def _ _).mpr
        ⟨H.restrict_isSpanningSubgraph _,
          (e.restrictEquiv T.val).isTree_iff.mp T.property.2.isTree⟩⟩
  invFun S :=
    ⟨e.symm.mapEdgeSet S.val, e.symm.mapEdgeSet_subset_edgeSet S.val,
      (isSpanningTree_def _ _).mpr
        ⟨G.restrict_isSpanningSubgraph _,
          (e.symm.restrictEquiv S.val).isTree_iff.mp S.property.2.isTree⟩⟩
  left_inv T := Subtype.ext (e.symm_mapEdgeSet_mapEdgeSet T.property.1)
  right_inv S := Subtype.ext (by
    have h := e.symm.symm_mapEdgeSet_mapEdgeSet S.property.1
    simpa using h)

/-- Isomorphic multigraphs have the same number of spanning trees. -/
theorem Iso.spanningTreeCount_eq {α α' β β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (e : G.Iso H) : G.spanningTreeCount = H.spanningTreeCount := by
  rw [spanningTreeCount_def, spanningTreeCount_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr e.spanningTreeSetsEquiv

/-- On a finite simple graph `G`, the unit-weight multigraph Laplacian of `Graph.ofSimpleGraph G`
agrees entrywise with `G.lapMatrix ℝ`. -/
theorem ofSimpleGraph_weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V(ofSimpleGraph G)) :
    (ofSimpleGraph G).weightedLaplacian (fun _ ↦ (1 : ℝ)) u v = G.lapMatrix ℝ u.val v.val := by
  classical
  have hEfin : E(ofSimpleGraph G).Finite := Set.toFinite _
  by_cases huv : u = v
  · subst huv
    rw [weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hsum :
        ∑ e ∈ hEfin.toFinset,
          @ite ℝ ((ofSimpleGraph G).IsNonloopAt e u.val) (Classical.propDecidable _) 1 0 =
          ((hEfin.toFinset.filter (fun e ↦ (ofSimpleGraph G).IsNonloopAt e u.val)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    have hcard :
        (hEfin.toFinset.filter (fun e ↦ (ofSimpleGraph G).IsNonloopAt e u.val)).card =
          (G.neighborFinset u.val).card := by
      refine (Finset.card_bij (fun w _ ↦ s(u.val, w)) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun e he ↦ ?_)).symm
      · have hadj : G.Adj u.val w := (G.mem_neighborFinset u.val w).mp hw
        refine Finset.mem_filter.mpr ⟨hEfin.mem_toFinset.mpr ?_, ?_⟩
        · simpa [edgeSet_ofSimpleGraph] using hadj
        · refine ⟨w, hadj.ne.symm, ?_⟩
          simpa [ofSimpleGraph_isLink] using hadj
      · have hne₂ : w₂ ≠ u.val := ((G.mem_neighborFinset u.val w₂).mp hw₂).ne.symm
        rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hbad, _⟩
        · exact hw
        · exact absurd hbad.symm hne₂
      · obtain ⟨_, w, _, hlink⟩ := Finset.mem_filter.mp he
        simp only [ofSimpleGraph_isLink] at hlink
        have hadj : G.Adj u.val w := by
          rw [← SimpleGraph.mem_edgeSet, ← hlink.1]
          exact hlink.2
        exact ⟨w, (G.mem_neighborFinset u.val w).mpr hadj, hlink.1.symm⟩
    rw [hsum, hcard, G.card_neighborFinset_eq_degree, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply]
    simp
  · have huv1 : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    rw [weightedLaplacian_apply_of_ne (ofSimpleGraph G) _ huv,
      finsum_mem_eq_finite_toFinset_sum _ hEfin, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv1, SimpleGraph.adjMatrix_apply,
      zero_sub]
    by_cases hadj : G.Adj u.val v.val
    · have hmem : s(u.val, v.val) ∈ hEfin.toFinset :=
        hEfin.mem_toFinset.mpr (by simpa [edgeSet_ofSimpleGraph] using hadj)
      rw [Finset.sum_eq_single s(u.val, v.val) (fun e _ he ↦ ?_) (fun h ↦ absurd hmem h)]
      · have hlk : (ofSimpleGraph G).IsLink s(u.val, v.val) u.val v.val := by
          simpa [ofSimpleGraph_isLink] using hadj
        simp only [hlk, ↓reduceIte]
        simp [hadj]
      · have hnlk : ¬ (ofSimpleGraph G).IsLink e u.val v.val := fun h ↦ by
          rw [ofSimpleGraph_isLink] at h
          exact he h.1
        simp only [hnlk, ↓reduceIte]
    · have h0 : ∑ e ∈ hEfin.toFinset,
          @ite ℝ ((ofSimpleGraph G).IsLink e u.val v.val) (Classical.propDecidable _) 1 0 = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          have hnlk : ¬ (ofSimpleGraph G).IsLink e u.val v.val := fun h ↦ by
            rw [ofSimpleGraph_isLink] at h
            exact hadj (by rw [← SimpleGraph.mem_edgeSet, ← h.1]; exact h.2)
          simp only [hnlk, ↓reduceIte]
      rw [h0, neg_zero]
      simp [hadj]

private lemma det_updateRow_single_self {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v : n) :
    (A.updateRow v (Pi.single v 1)).det =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).det := by
  let m := Fintype.card {x : n // x ≠ v}
  let e' : Fin m ≃ {x : n // x ≠ v} := (Fintype.equivFin {x : n // x ≠ v}).symm
  let e : Fin (m + 1) ≃ n :=
    ⟨Fin.cases v fun i ↦ (e' i).val,
     fun x ↦ if hx : x = v then 0 else (e'.symm ⟨x, hx⟩).succ,
     fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).property]) i,
     fun x ↦ by by_cases hx : x = v <;> simp [hx]⟩
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (A.updateRow v (Pi.single v 1)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow v (Pi.single v 1))]
  change B.det = _
  rw [Matrix.det_succ_row_zero B]
  have h0 : ∀ j : Fin (m + 1), j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
    have hne : e j ≠ v := fun h ↦ hj (e.injective (h.trans rfl))
    simp [B, show e 0 = v from rfl, hne]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [h0 j hj]) (by simp),
    show B 0 0 = 1 by simp [B, e],
    show B.submatrix Fin.succ (Fin.succAbove 0) =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).submatrix e' e' from
      Matrix.ext fun i j ↦ by simp [B, e, Matrix.updateRow_ne (e' i).property],
    Matrix.det_submatrix_equiv_self e']
  simp

/-- The multigraph spanning-tree count of `Graph.ofSimpleGraph G` equals
`G.spanningTreeCount`. -/
theorem spanningTreeCount_ofSimpleGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    (ofSimpleGraph G).spanningTreeCount = G.spanningTreeCount := by
  classical
  have _instFintype : Fintype V := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    let v₀' : V(ofSimpleGraph G) := ⟨v₀, Set.mem_univ v₀⟩
    have hEfin : Finite E(ofSimpleGraph G) := Set.Finite.to_subtype (Set.toFinite _)
    let eSub : {x : V(ofSimpleGraph G) // x ≠ v₀'} ≃ {x : V // x ≠ v₀} :=
      { toFun := fun x ↦ ⟨x.val.val, fun h ↦ x.property (Subtype.ext h)⟩
        invFun := fun y ↦ ⟨⟨y.val, Set.mem_univ _⟩, fun h ↦ y.property (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub :
        (ofSimpleGraph G).reducedLaplacian (fun _ ↦ (1 : ℝ)) v₀' =
          ((G.lapMatrix ℝ).submatrix (Subtype.val : {x : V // x ≠ v₀} → V) Subtype.val).submatrix
            eSub eSub := by
      ext x y
      simp only [reducedLaplacian_apply, Matrix.submatrix_apply]
      exact ofSimpleGraph_weightedLaplacian G x.val y.val
    have hdet :
        ((ofSimpleGraph G).spanningTreeCount : ℝ) = (G.spanningTreeCount : ℝ) := by
      rw [← (ofSimpleGraph G).det_reducedLaplacian_one (R := ℝ) v₀', hsub,
        Matrix.det_submatrix_equiv_self eSub, ← det_updateRow_single_self (G.lapMatrix ℝ) v₀,
        ← Matrix.adjugate_apply, SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount]
    exact_mod_cast hdet
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hnot : ¬ (ofSimpleGraph G).Connected := fun h ↦ by
      obtain ⟨x, _⟩ := h.nonempty
      exact ‹IsEmpty V›.false x
    rw [spanningTreeCount_def, spanningTreeSets_eq_empty_of_not_connected hnot, Set.ncard_empty,
      G.spanningTreeCount_of_isEmpty]

/-- Isomorphic finite-vertex multigraphs with matching edge conductances have identical effective
resistances. -/
theorem Iso.effectiveResistance_eq {α α' β β' : Type*} {G : Graph α β} {H : Graph α' β'}
    [Fintype V(G)] [Fintype V(H)] (e : G.Iso H) (cG : β → ℝ) (cH : β' → ℝ)
    (hcG : ∀ x ∈ E(G), 0 ≤ cG x) (hcH : ∀ y ∈ E(H), 0 ≤ cH y)
    (hc : ∀ x : E(G), cH (e.edgeEquiv x).val = cG x.val) (u v : V(G)) :
    H.effectiveResistance cH hcH (e.vertexEquiv u) (e.vertexEquiv v) =
      G.effectiveResistance cG hcG u v := by
  classical
  have hnet : H.resistorNetwork cH hcH = (G.resistorNetwork cG hcG).map e.vertexEquiv := by
    ext x y
    rw [ElectricalNetwork.ResistorNetwork.map_conductance]
    by_cases hxy : x = y
    · subst hxy
      simp [resistorNetwork_conductance_self]
    · have hxy' : e.vertexEquiv.symm x ≠ e.vertexEquiv.symm y :=
        fun h ↦ hxy (e.vertexEquiv.symm.injective h)
      rw [resistorNetwork_conductance_of_ne H cH hcH hxy,
        resistorNetwork_conductance_of_ne G cG hcG hxy',
        ← finsum_set_coe_eq_finsum_mem E(H), ← finsum_set_coe_eq_finsum_mem E(G),
        ← finsum_comp_equiv e.edgeEquiv]
      refine finsum_congr fun a ↦ ?_
      have hlink :
          H.IsLink (e.edgeEquiv a : β') x.val y.val ↔
            G.IsLink (a : β) (e.vertexEquiv.symm x : α) (e.vertexEquiv.symm y : α) := by
        have hm := e.map_isLink_iff a (e.vertexEquiv.symm x) (e.vertexEquiv.symm y)
        simpa [e.vertexEquiv.apply_symm_apply] using hm
      by_cases ha : G.IsLink (a : β) (e.vertexEquiv.symm x : α) (e.vertexEquiv.symm y : α)
      · have hb : H.IsLink (e.edgeEquiv a : β') x.val y.val := hlink.mpr ha
        simp only [hb, ha, ↓reduceIte, hc a]
      · have hb : ¬ H.IsLink (e.edgeEquiv a : β') x.val y.val := fun h ↦ ha (hlink.mp h)
        simp only [hb, ha, ↓reduceIte]
  rw [effectiveResistance_def, effectiveResistance_def, hnet,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_map]

/-- Unit-conductance multigraph effective resistance on `Graph.ofSimpleGraph G` coincides with
`G.effectiveResistance 1`. -/
theorem ofSimpleGraph_effectiveResistance_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V(ofSimpleGraph G)) :
    (ofSimpleGraph G).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) u v =
      G.effectiveResistance 1 u.val v.val := by
  classical
  let e : V(ofSimpleGraph G) ≃ V :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnet :
      ((ofSimpleGraph G).resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).map e =
        G.resistorNetwork 1 := by
    ext x y
    rw [ElectricalNetwork.ResistorNetwork.map_conductance, SimpleGraph.resistorNetwork_conductance]
    by_cases hxy : x = y
    · subst hxy
      simp [resistorNetwork_conductance_self]
    · have hxy' : e.symm x ≠ e.symm y := fun h ↦ hxy (e.symm.injective h)
      have hEfin : E(ofSimpleGraph G).Finite := Set.toFinite _
      rw [resistorNetwork_conductance_of_ne (ofSimpleGraph G) _ _ hxy',
        finsum_mem_eq_finite_toFinset_sum _ hEfin]
      change
        (∑ f ∈ hEfin.toFinset,
          @ite ℝ ((ofSimpleGraph G).IsLink f x y) (Classical.propDecidable _) 1 0) =
          @ite ℝ (G.Adj x y ∧ (0 : ℝ) < 1) (Classical.propDecidable _) 1⁻¹ 0
      by_cases hadj : G.Adj x y
      · have hmem : s(x, y) ∈ hEfin.toFinset :=
          hEfin.mem_toFinset.mpr (by simpa [edgeSet_ofSimpleGraph] using hadj)
        rw [Finset.sum_eq_single s(x, y) (fun f _ hf ↦ ?_) (fun h ↦ absurd hmem h)]
        · have hlk : (ofSimpleGraph G).IsLink s(x, y) x y := by
            simpa [ofSimpleGraph_isLink] using hadj
          simp only [hlk, ↓reduceIte]
          simp [hadj]
        · have hnlk : ¬ (ofSimpleGraph G).IsLink f x y := fun h ↦ by
            rw [ofSimpleGraph_isLink] at h
            exact hf h.1
          simp only [hnlk, ↓reduceIte]
      · have h0 :
            ∑ f ∈ hEfin.toFinset,
              @ite ℝ ((ofSimpleGraph G).IsLink f x y) (Classical.propDecidable _) 1 0 = 0 :=
          Finset.sum_eq_zero fun f _ ↦ by
            have hnlk : ¬ (ofSimpleGraph G).IsLink f x y := fun h ↦ by
              rw [ofSimpleGraph_isLink] at h
              exact hadj (by rw [← SimpleGraph.mem_edgeSet, ← h.1]; exact h.2)
            simp only [hnlk, ↓reduceIte]
        rw [h0]
        simp [hadj]
  rw [effectiveResistance_def, SimpleGraph.effectiveResistance_def, ← hnet,
    show u.val = e u from rfl, show v.val = e v from rfl,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_map e]

end IsoAndSimple

end Graph

namespace ElectricalNetwork

open Finset Matrix
open scoped Graph

/-! ### 2. Directed-Multigraph Resistor Network and Laplacian Identification -/

section ResistorNetworkBridge

variable {V E : Type*}

/-- Canonical undirected resistor network on `V` associated with directed edges `fromNode, toNode`,
summing unit conductance `1` over all parallel non-loop edges between each pair of distinct
vertices. -/
noncomputable def toResistorNetwork [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) : ResistorNetwork V where
  conductance u v :=
    if u = v then 0 else
      ∑ e : E,
        if (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) then (1 : ℝ) else 0
  conductance_nonneg u v := by
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  conductance_symm u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      exact Finset.sum_congr rfl fun e _ ↦
        if_congr or_comm rfl rfl
  conductance_self u := by simp

/-- Pointwise evaluation of `(toResistorNetwork fromNode toNode).conductance`. -/
theorem toResistorNetwork_conductance [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (u v : V) :
    (toResistorNetwork fromNode toNode).conductance u v =
      if u = v then 0 else
        ∑ e : E,
          if (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) then
            (1 : ℝ)
          else 0 := by
  rfl

/-- Diagonal entries of `(toResistorNetwork fromNode toNode).conductance` vanish. -/
@[simp, grind =]
theorem toResistorNetwork_conductance_self [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (u : V) :
    (toResistorNetwork fromNode toNode).conductance u u = 0 := by
  simp [toResistorNetwork_conductance]

/-- Off-diagonal conductance formula for `toResistorNetwork fromNode toNode`. -/
theorem toResistorNetwork_conductance_of_ne [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) {u v : V} (huv : u ≠ v) :
    (toResistorNetwork fromNode toNode).conductance u v =
      ∑ e : E,
        if (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) then
          (1 : ℝ)
        else 0 := by
  simp [toResistorNetwork_conductance, huv]

private noncomputable def toMultigraphVertexEquiv (fromNode toNode : E → V) :
    V(toMultigraph fromNode toNode) ≃ V where
  toFun := Subtype.val
  invFun x := ⟨x, Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toMultigraph_resistorNetwork_map_eq [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    ((toMultigraph fromNode toNode).resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).map
        (toMultigraphVertexEquiv fromNode toNode) =
      toResistorNetwork fromNode toNode := by
  ext u v
  rw [ResistorNetwork.map_conductance]
  by_cases huv : u = v
  · subst huv
    rw [Graph.resistorNetwork_conductance_self, toResistorNetwork_conductance_self]
  · have hne :
        (toMultigraphVertexEquiv fromNode toNode).symm u ≠
          (toMultigraphVertexEquiv fromNode toNode).symm v :=
        fun h ↦ huv ((toMultigraphVertexEquiv fromNode toNode).symm.injective h)
    rw [Graph.resistorNetwork_conductance_of_ne (toMultigraph fromNode toNode) _ _ hne,
      toResistorNetwork_conductance_of_ne fromNode toNode huv,
      toMultigraph_edgeSet, finsum_mem_univ, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlk :
        (toMultigraph fromNode toNode).IsLink e
            ((toMultigraphVertexEquiv fromNode toNode).symm u).val
            ((toMultigraphVertexEquiv fromNode toNode).symm v).val ↔
          (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) :=
      Iff.rfl
    by_cases h : (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)
    · have h' :
          (toMultigraph fromNode toNode).IsLink e
            ((toMultigraphVertexEquiv fromNode toNode).symm u).val
            ((toMultigraphVertexEquiv fromNode toNode).symm v).val := hlk.mpr h
      simp only [h', h, ↓reduceIte]
    · have h' :
          ¬ (toMultigraph fromNode toNode).IsLink e
            ((toMultigraphVertexEquiv fromNode toNode).symm u).val
            ((toMultigraphVertexEquiv fromNode toNode).symm v).val := fun h0 ↦ h (hlk.mp h0)
      simp only [h', h, ↓reduceIte]

/-- `toResistorNetwork fromNode toNode` is connected if and only if `toMultigraph fromNode toNode`
is connected. -/
theorem toResistorNetwork_connected_iff [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    (toResistorNetwork fromNode toNode).Connected ↔ (toMultigraph fromNode toNode).Connected := by
  let e := toMultigraphVertexEquiv fromNode toNode
  let N := (toMultigraph fromNode toNode).resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have hmap := toMultigraph_resistorNetwork_map_eq fromNode toNode
  let eIso : N.supportGraph ≃g (toResistorNetwork fromNode toNode).supportGraph :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [ResistorNetwork.supportGraph_adj, ← hmap, ResistorNetwork.map_conductance]
        dsimp only [e]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  rw [ResistorNetwork.connected_iff, ← eIso.connected_iff, ← ResistorNetwork.connected_iff]
  exact Graph.resistorNetwork_connected_iff_of_pos (toMultigraph fromNode toNode)
    (fun _ ↦ 1) (fun _ _ ↦ one_pos)

private lemma incidence_mul_eq_zero_of_ne_of_not_link [DecidableEq V]
    {fromNode toNode : E → V} {u v : V} (huv : u ≠ v) (e : E)
    (h : ¬ ((fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u))) :
    directedIncidenceMatrix fromNode toNode u e *
      directedIncidenceMatrix fromNode toNode v e = 0 := by
  simp only [directedIncidenceMatrix_apply]
  by_cases h1 : u = toNode e
  · subst h1
    by_cases h2 : toNode e = fromNode e
    · simp [← h2]
    · have hv1 : v ≠ toNode e := huv.symm
      have hv2 : v ≠ fromNode e := fun hv2 ↦ h (Or.inr ⟨hv2.symm, rfl⟩)
      simp [hv1, hv2]
  · by_cases h2 : u = fromNode e
    · subst h2
      have hv1 : v ≠ toNode e := fun hv1 ↦ h (Or.inl ⟨rfl, hv1.symm⟩)
      have hv2 : v ≠ fromNode e := huv.symm
      simp [hv1, hv2]
    · simp [h1, h2]

/-- The Laplacian matrix of `toResistorNetwork fromNode toNode` equals `A * Aᵀ`. -/
theorem toResistorNetwork_laplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    (toResistorNetwork fromNode toNode).laplacianMatrix =
      directedIncidenceMatrix fromNode toNode * (directedIncidenceMatrix fromNode toNode)ᵀ := by
  let A := directedIncidenceMatrix fromNode toNode
  ext u v
  rw [ResistorNetwork.laplacianMatrix_apply, Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), toResistorNetwork_conductance_self,
      zero_add]
    have hswap :
        ∑ k ∈ Finset.univ.erase u, (toResistorNetwork fromNode toNode).conductance u k =
          ∑ e : E, ∑ k ∈ Finset.univ.erase u,
            if (fromNode e = u ∧ toNode e = k) ∨ (fromNode e = k ∧ toNode e = u) then
              (1 : ℝ)
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have huk : u ≠ k := (Finset.mem_erase.mp hk).1.symm
      rw [toResistorNetwork_conductance_of_ne fromNode toNode huk]
    rw [hswap]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change
      ∑ k ∈ Finset.univ.erase u,
          (if (fromNode e = u ∧ toNode e = k) ∨ (fromNode e = k ∧ toNode e = u) then
            (1 : ℝ)
          else 0) =
        A u e * A u e
    by_cases hfu : fromNode e = u <;> by_cases htu : toNode e = u
    · have h0 :
          ∑ k ∈ Finset.univ.erase u,
              (if (fromNode e = u ∧ toNode e = k) ∨ (fromNode e = k ∧ toNode e = u) then
                (1 : ℝ)
              else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have huk : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [hfu, htu, huk]
      rw [h0]
      simp [A, directedIncidenceMatrix_apply, hfu, htu]
    · have hmem : toNode e ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (toNode e) (fun k hk hkne ↦ by
          have huk : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [hfu, huk, hkne.symm]) (fun h ↦ absurd hmem h)]
      simp [A, directedIncidenceMatrix_apply, hfu, Ne.symm htu]
    · have hmem : fromNode e ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hfu, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (fromNode e) (fun k hk hkne ↦ by
          have huk : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [htu, huk, hkne.symm]) (fun h ↦ absurd hmem h)]
      simp [A, directedIncidenceMatrix_apply, htu, Ne.symm hfu]
    · have h0 :
          ∑ k ∈ Finset.univ.erase u,
              (if (fromNode e = u ∧ toNode e = k) ∨ (fromNode e = k ∧ toNode e = u) then
                (1 : ℝ)
              else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hfu, htu]
      rw [h0]
      simp [A, directedIncidenceMatrix_apply, Ne.symm hfu, Ne.symm htu]
  · simp only [huv, ↓reduceIte, toResistorNetwork_conductance_of_ne fromNode toNode huv,
      transpose_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change
      -(if (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) then
          (1 : ℝ)
        else 0) =
        A u e * A v e
    by_cases h : (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)
    · simp only [h, ↓reduceIte, A, directedIncidenceMatrix_apply]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [huv, Ne.symm huv, ↓reduceIte] <;> norm_num
    · simp only [h, ↓reduceIte, neg_zero]
      exact (incidence_mul_eq_zero_of_ne_of_not_link huv e h).symm

/-- Effective resistance in `toMultigraph fromNode toNode` with unit edge conductances agrees with
`(toResistorNetwork fromNode toNode).effectiveResistance`. -/
theorem toMultigraph_effectiveResistance_eq_toResistorNetwork [Fintype V] [Fintype E]
    [DecidableEq V] (fromNode toNode : E → V) [Fintype V(toMultigraph fromNode toNode)]
    (u v : V) :
    (toMultigraph fromNode toNode).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
      (toResistorNetwork fromNode toNode).effectiveResistance u v := by
  let N := (toMultigraph fromNode toNode).resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have h := ResistorNetwork.effectiveResistance_map (toMultigraphVertexEquiv fromNode toNode)
    N ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
  rw [Graph.effectiveResistance_def]
  change N.effectiveResistance ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
    (toResistorNetwork fromNode toNode).effectiveResistance u v
  rw [← h, toMultigraph_resistorNetwork_map_eq]
  rfl

/-- Entrywise identification of the unit-weight multigraph Laplacian of `toMultigraph` with
`A * Aᵀ`. -/
theorem toMultigraph_weightedLaplacian_eq_incidence_mul_transpose [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (u v : V) :
    (toMultigraph fromNode toNode).weightedLaplacian (fun _ ↦ (1 : ℝ))
        ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
      (directedIncidenceMatrix fromNode toNode *
        (directedIncidenceMatrix fromNode toNode)ᵀ) u v := by
  rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    rw [Graph.weightedLaplacian_apply_self, toMultigraph_edgeSet, finsum_mem_univ,
      finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hnl :
        (toMultigraph fromNode toNode).IsNonloopAt e u ↔
          (fromNode e = u ∧ toNode e ≠ u) ∨ (toNode e = u ∧ fromNode e ≠ u) := by
      constructor
      · rintro ⟨w, hwu, hlk⟩
        rcases (toMultigraph_isLink fromNode toNode e u w).mp hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hwu⟩
        · exact Or.inr ⟨rfl, hwu⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨toNode e, h2, (toMultigraph_isLink _ _ _ _ _).mpr (Or.inl ⟨h1, rfl⟩)⟩
        · exact ⟨fromNode e, h2, (toMultigraph_isLink _ _ _ _ _).mpr (Or.inr ⟨rfl, h1⟩)⟩
    by_cases h : (toMultigraph fromNode toNode).IsNonloopAt e u
    · simp only [h, ↓reduceIte]
      rcases hnl.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [directedIncidenceMatrix_apply, h1, Ne.symm h2]
      · simp [directedIncidenceMatrix_apply, h1, Ne.symm h2]
    · simp only [h, ↓reduceIte]
      have hn : ¬ ((fromNode e = u ∧ toNode e ≠ u) ∨ (toNode e = u ∧ fromNode e ≠ u)) :=
        fun h' ↦ h (hnl.mpr h')
      simp only [not_or, not_and, not_not] at hn
      by_cases hfu : fromNode e = u
      · have htu : toNode e = u := hn.1 hfu
        simp [directedIncidenceMatrix_apply, hfu, htu]
      · by_cases htu : toNode e = u
        · exact absurd (hn.2 htu) hfu
        · simp [directedIncidenceMatrix_apply, Ne.symm hfu, Ne.symm htu]
  · have hne : (⟨u, Set.mem_univ u⟩ : V(toMultigraph fromNode toNode)) ≠ ⟨v, Set.mem_univ v⟩ :=
      fun h ↦ huv (congrArg Subtype.val h)
    rw [Graph.weightedLaplacian_apply_of_ne (toMultigraph fromNode toNode) _ hne,
      toMultigraph_edgeSet, finsum_mem_univ, finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlk :
        (toMultigraph fromNode toNode).IsLink e u v ↔
          (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) :=
      Iff.rfl
    by_cases h : (toMultigraph fromNode toNode).IsLink e u v
    · simp only [h, ↓reduceIte]
      rcases hlk.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [transpose_apply, directedIncidenceMatrix_apply, huv, Ne.symm huv, ↓reduceIte]
        norm_num
      · simp only [transpose_apply, directedIncidenceMatrix_apply, huv, Ne.symm huv, ↓reduceIte]
        norm_num
    · simp only [h, ↓reduceIte, neg_zero, transpose_apply]
      have hn : ¬ ((fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)) :=
        fun h' ↦ h (hlk.mpr h')
      exact (incidence_mul_eq_zero_of_ne_of_not_link huv e hn).symm

end ResistorNetworkBridge

/-! ### 3. Moore--Penrose Pseudoinverse of Directed Incidence Matrices -/

section IncidencePseudoInverse

variable {V E : Type*}

/-- `A * Aᵀ` equals the unit-susceptance bus Laplacian `busSusceptanceMatrix`. -/
theorem directedIncidenceMatrix_mul_transpose [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) :
    directedIncidenceMatrix fromNode toNode * (directedIncidenceMatrix fromNode toNode)ᵀ =
      busSusceptanceMatrix fromNode toNode (fun _ ↦ (1 : ℝ)) := by
  rw [busSusceptanceMatrix_eq_incidence_mul, Matrix.diagonal_one, Matrix.mul_one]

/-- `A * Aᵀ` is Hermitian (symmetric). -/
theorem isHermitian_directedIncidenceMatrix_mul_transpose [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    (directedIncidenceMatrix fromNode toNode *
      (directedIncidenceMatrix fromNode toNode)ᵀ).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self (directedIncidenceMatrix fromNode toNode)

private lemma matrix_mul_transpose_self_eq_zero {m n : Type*} [Fintype n]
    {B : Matrix m n ℝ} (hB : B * Bᵀ = 0) : B = 0 := by
  have hBt : Bᵀᴴ * Bᵀ = 0 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have hBt0 : Bᵀ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hBt
  simpa using congrArg Matrix.transpose hBt0

private lemma matrix_pinv_eq_transpose_mul_mul_transpose_pinv {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.pinv = Aᵀ * (A * Aᵀ).pinv := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  let L : Matrix m m ℝ := A * Aᵀ
  let P : Matrix m m ℝ := L * L.pinv
  have hL_herm : L.IsHermitian := by
    simpa [L, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self A
  have hLpinv_herm : L.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hL_herm.eq]
  have hP_mul_L : (1 - P) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    change L - (L * L.pinv) * L = 0
    rw [Matrix.mul_pinv_mul_self, sub_self]
  have hBBt : ((1 - P) * A) * ((1 - P) * A)ᵀ = 0 := by
    calc
      ((1 - P) * A) * ((1 - P) * A)ᵀ
          = (1 - P) * (A * Aᵀ) * (1 - P)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = ((1 - P) * L) * (1 - P)ᵀ := rfl
      _ = 0 := by rw [hP_mul_L, Matrix.zero_mul]
  have hPA : P * A = A := by
    have h0 := matrix_mul_transpose_self_eq_zero hBBt
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      A * (Aᵀ * L.pinv) * A = (L * L.pinv) * A := by simp only [L, Matrix.mul_assoc]
      _ = A := hPA
  · calc
      (Aᵀ * L.pinv) * A * (Aᵀ * L.pinv)
          = Aᵀ * (L.pinv * L * L.pinv) := by simp only [L, Matrix.mul_assoc]
      _ = Aᵀ * L.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · change (A * (Aᵀ * L.pinv)).IsHermitian
    rw [← Matrix.mul_assoc]
    exact Matrix.isHermitian_mul_pinv L
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    have hLpT : L.pinvᵀ = L.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hLpinv_herm.eq
    rw [hLpT, Matrix.mul_assoc]

/-- General pseudoinverse identity `A⁺ = Aᵀ * (A * Aᵀ)⁺` for the directed incidence matrix `A`.
-/
theorem directedIncidenceMatrix_pinv_eq [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) :
    (directedIncidenceMatrix fromNode toNode).pinv =
      (directedIncidenceMatrix fromNode toNode)ᵀ *
        (directedIncidenceMatrix fromNode toNode *
          (directedIncidenceMatrix fromNode toNode)ᵀ).pinv :=
  matrix_pinv_eq_transpose_mul_mul_transpose_pinv (directedIncidenceMatrix fromNode toNode)

/-- `A⁺ = Aᵀ * (A * Aᵀ).hermitianPseudoInverse` for the directed incidence matrix `A`. -/
theorem directedIncidenceMatrix_pinv_eq_transpose_mul_hermitianPseudoInverse
    [Fintype V] [Fintype E] [DecidableEq V] (fromNode toNode : E → V) :
    (directedIncidenceMatrix fromNode toNode).pinv =
      (directedIncidenceMatrix fromNode toNode)ᵀ *
        (directedIncidenceMatrix fromNode toNode *
          (directedIncidenceMatrix fromNode toNode)ᵀ).hermitianPseudoInverse := by
  have hH := isHermitian_directedIncidenceMatrix_mul_transpose fromNode toNode
  rw [directedIncidenceMatrix_pinv_eq, hH.pinv_eq_hermitianPseudoInverse]

/-- On a connected multigraph, `A * A⁺ = I - |V|⁻¹ • J`. -/
theorem directedIncidenceMatrix_mul_pinv [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) :
    directedIncidenceMatrix fromNode toNode * (directedIncidenceMatrix fromNode toNode).pinv =
      1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have hNconn : (toResistorNetwork fromNode toNode).Connected :=
    (toResistorNetwork_connected_iff fromNode toNode).mpr hconn
  rw [directedIncidenceMatrix_pinv_eq_transpose_mul_hermitianPseudoInverse,
    ← Matrix.mul_assoc, ← toResistorNetwork_laplacianMatrix, ← Matrix.hermitianRangeProj_def]
  exact eq_sub_iff_add_eq.mpr
    (ResistorNetwork.hermitianRangeProj_laplacianMatrix_add_allOnes hNconn)

/-- Entrywise Azimi--Bapat--Estaji formula `(A * A⁺)_{u, v} = 1_{u = v} - |V|⁻¹`. -/
theorem directedIncidenceMatrix_mul_pinv_apply [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) (u v : V) :
    (directedIncidenceMatrix fromNode toNode *
        (directedIncidenceMatrix fromNode toNode).pinv) u v =
      (if u = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹ := by
  rw [directedIncidenceMatrix_mul_pinv hconn]
  simp [Matrix.sub_apply, Matrix.one_apply, allOnesMatrix_apply]

/-- Expanded inner-product form of `(A * A⁺)_{u, v} = 1_{u = v} - |V|⁻¹`. -/
theorem sum_directedIncidenceMatrix_mul_pinv_apply [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) (u v : V) :
    ∑ e : E,
        directedIncidenceMatrix fromNode toNode u e *
          (directedIncidenceMatrix fromNode toNode).pinv e v =
      (if u = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹ := by
  rw [← Matrix.mul_apply]
  exact directedIncidenceMatrix_mul_pinv_apply hconn u v

/-- On a connected multigraph, every row of `A⁺` (column of `(A⁺)ᵀ`) sums to zero. -/
theorem sum_directedIncidenceMatrix_pinv_col_of_connected [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) (e : E) :
    ∑ v : V, (directedIncidenceMatrix fromNode toNode).pinv e v = 0 := by
  let A := directedIncidenceMatrix fromNode toNode
  let ones : V → ℝ := fun _ ↦ 1
  have : Nonempty V := by
    obtain ⟨v, _⟩ := hconn.nonempty
    exact ⟨v⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAAp : (A * A.pinv) *ᵥ ones = 0 := by
    rw [directedIncidenceMatrix_mul_pinv hconn, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    ext v
    simp only [Pi.sub_apply, Pi.smul_apply, allOnesMatrix_mulVec, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply, ones]
    rw [mul_one, inv_mul_cancel₀ hn_ne, sub_self]
  have hAp : A.pinv *ᵥ ones = 0 := by
    calc
      A.pinv *ᵥ ones = (A.pinv * A * A.pinv) *ᵥ ones := by rw [Matrix.pinv_mul_self_mul_pinv]
      _ = A.pinv *ᵥ ((A * A.pinv) *ᵥ ones) := by
        rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAAp, Matrix.mulVec_zero]
  have he := congrFun hAp e
  simpa [Matrix.mulVec, dotProduct, ones] using he

end IncidencePseudoInverse

/-! ### 4. Directed, Reversed, and Signed Walk Formulas for Effective Resistance -/

section WalkResistance

variable {V E : Type*}

/-- **Signed Walk Resistance Formula**: along any signed walk from `u` to `v` of length `d` in
`toMultigraph fromNode toNode`, the effective resistance equals the signed sum of potential
differences `A⁺_{e_k, v} - A⁺_{e_k, u}`. -/
theorem effectiveResistance_eq_sum_pinv_signedWalk [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected)
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E) (sgns : ℕ → ℝ)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d,
      (sgns k = 1 ∧ fromNode (es k) = vs k ∧ toNode (es k) = vs (k + 1)) ∨
      (sgns k = -1 ∧ toNode (es k) = vs k ∧ fromNode (es k) = vs (k + 1))) :
    (toResistorNetwork fromNode toNode).effectiveResistance u v =
      ∑ k ∈ Finset.range d,
        sgns k *
          ((directedIncidenceMatrix fromNode toNode).pinv (es k) v -
            (directedIncidenceMatrix fromNode toNode).pinv (es k) u) := by
  classical
  let A := directedIncidenceMatrix fromNode toNode
  let N := toResistorNetwork fromNode toNode
  have hNconn : N.Connected := (toResistorNetwork_connected_iff fromNode toNode).mpr hconn
  let w : E → ℝ := ∑ k ∈ Finset.range d, Pi.single (es k) (sgns k)
  have hAw : A *ᵥ w = unitDemand v u := by
    ext x
    simp only [w, Matrix.mulVec_sum]
    rw [Finset.sum_apply]
    have hterm :
        ∀ k ∈ Finset.range d,
          (A *ᵥ Pi.single (es k) (sgns k)) x =
            (if x = vs (k + 1) then (1 : ℝ) else 0) - (if x = vs k then 1 else 0) := by
      intro k hk
      have hk' := hstep k (Finset.mem_range.mp hk)
      have hmul : (A *ᵥ Pi.single (es k) (sgns k)) x = A x (es k) * sgns k := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hmul]
      rcases hk' with ⟨hs, hf, ht⟩ | ⟨hs, ht, hf⟩
      · simp [hs, A, directedIncidenceMatrix_apply, hf, ht]
      · simp [hs, A, directedIncidenceMatrix_apply, hf, ht]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ if x = vs k then (1 : ℝ) else 0),
      hu, hv, unitDemand_def]
    by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp [hxv, hxu]
  have hw_dot :
      w ⬝ᵥ (A.pinv *ᵥ unitDemand v u) =
        ∑ k ∈ Finset.range d, sgns k * (A.pinv (es k) v - A.pinv (es k) u) := by
    have hpinv_uv : ∀ e : E, (A.pinv *ᵥ unitDemand v u) e = A.pinv e v - A.pinv e u := by
      intro e
      rw [unitDemand_eq_single_sub_single, Matrix.mulVec_sub]
      simp [Matrix.mulVec_single]
    simp only [w, dotProduct, Finset.sum_apply, Finset.sum_mul, hpinv_uv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Pi.single_apply]
  have hL :
      w ⬝ᵥ (A.pinv *ᵥ unitDemand v u) = N.effectiveResistance u v := by
    have hLmat : (A * Aᵀ) = N.laplacianMatrix :=
      (toResistorNetwork_laplacianMatrix fromNode toNode).symm
    rw [directedIncidenceMatrix_pinv_eq_transpose_mul_hermitianPseudoInverse, hLmat,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, hAw, unitDemand_symm v u, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg, ← ResistorNetwork.mpEffectiveResistance_def,
      ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn]
  exact hL.symm.trans hw_dot

/-- **Directed Walk Resistance Formula**: along a forward directed walk `vs 0 → vs 1 → ⋯ → vs d`
from `u` to `v`, the effective resistance equals `∑ k, (A⁺_{e_k, v} - A⁺_{e_k, u})`. -/
theorem effectiveResistance_eq_sum_pinv_directedWalk [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected)
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, fromNode (es k) = vs k ∧ toNode (es k) = vs (k + 1)) :
    (toResistorNetwork fromNode toNode).effectiveResistance u v =
      ∑ k ∈ Finset.range d,
        ((directedIncidenceMatrix fromNode toNode).pinv (es k) v -
          (directedIncidenceMatrix fromNode toNode).pinv (es k) u) := by
  simpa using effectiveResistance_eq_sum_pinv_signedWalk hconn d vs es (fun _ ↦ 1) hu hv
    fun k hk ↦ Or.inl ⟨rfl, hstep k hk⟩

/-- **Reversed Directed Walk Resistance Formula**: along a backward directed walk
(`toNode (es k) = vs k ∧ fromNode (es k) = vs (k + 1)`) from `u` to `v`, the effective resistance
equals `∑ k, (A⁺_{e_k, u} - A⁺_{e_k, v})`. -/
theorem effectiveResistance_eq_sum_pinv_reversedWalk [Fintype V] [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected)
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, toNode (es k) = vs k ∧ fromNode (es k) = vs (k + 1)) :
    (toResistorNetwork fromNode toNode).effectiveResistance u v =
      ∑ k ∈ Finset.range d,
        ((directedIncidenceMatrix fromNode toNode).pinv (es k) u -
          (directedIncidenceMatrix fromNode toNode).pinv (es k) v) := by
  have h := effectiveResistance_eq_sum_pinv_signedWalk hconn d vs es (fun _ ↦ -1) hu hv
    fun k hk ↦ Or.inr ⟨rfl, hstep k hk⟩
  simpa [neg_sub] using h

/-- Multigraph version of `effectiveResistance_eq_sum_pinv_signedWalk`. -/
theorem toMultigraph_effectiveResistance_eq_sum_pinv_signedWalk
    [Fintype V] [Fintype E] [DecidableEq V] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected)
    [Fintype V(toMultigraph fromNode toNode)]
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E) (sgns : ℕ → ℝ)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d,
      (sgns k = 1 ∧ fromNode (es k) = vs k ∧ toNode (es k) = vs (k + 1)) ∨
      (sgns k = -1 ∧ toNode (es k) = vs k ∧ fromNode (es k) = vs (k + 1))) :
    (toMultigraph fromNode toNode).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
      ∑ k ∈ Finset.range d,
        sgns k *
          ((directedIncidenceMatrix fromNode toNode).pinv (es k) v -
            (directedIncidenceMatrix fromNode toNode).pinv (es k) u) := by
  rw [toMultigraph_effectiveResistance_eq_toResistorNetwork]
  exact effectiveResistance_eq_sum_pinv_signedWalk hconn d vs es sgns hu hv hstep

/-- Multigraph version of `effectiveResistance_eq_sum_pinv_directedWalk`. -/
theorem toMultigraph_effectiveResistance_eq_sum_pinv_directedWalk
    [Fintype V] [Fintype E] [DecidableEq V] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected)
    [Fintype V(toMultigraph fromNode toNode)]
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, fromNode (es k) = vs k ∧ toNode (es k) = vs (k + 1)) :
    (toMultigraph fromNode toNode).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
      ∑ k ∈ Finset.range d,
        ((directedIncidenceMatrix fromNode toNode).pinv (es k) v -
          (directedIncidenceMatrix fromNode toNode).pinv (es k) u) := by
  rw [toMultigraph_effectiveResistance_eq_toResistorNetwork]
  exact effectiveResistance_eq_sum_pinv_directedWalk hconn d vs es hu hv hstep

/-- Multigraph version of `effectiveResistance_eq_sum_pinv_reversedWalk`. -/
theorem toMultigraph_effectiveResistance_eq_sum_pinv_reversedWalk
    [Fintype V] [Fintype E] [DecidableEq V] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected)
    [Fintype V(toMultigraph fromNode toNode)]
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E)
    (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, toNode (es k) = vs k ∧ fromNode (es k) = vs (k + 1)) :
    (toMultigraph fromNode toNode).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ =
      ∑ k ∈ Finset.range d,
        ((directedIncidenceMatrix fromNode toNode).pinv (es k) u -
          (directedIncidenceMatrix fromNode toNode).pinv (es k) v) := by
  rw [toMultigraph_effectiveResistance_eq_toResistorNetwork]
  exact effectiveResistance_eq_sum_pinv_reversedWalk hconn d vs es hu hv hstep

end WalkResistance

/-! ### 5. Non-Vacuity Witness on the Three-Bus Triangle Multigraph -/

section Witnesses

private lemma connected_of_reachable_base {V E : Type*} (G : Graph V E) (x₀ : V)
    (hx₀ : x₀ ∈ V(G)) (h : ∀ y ∈ V(G), G.Reachable x₀ y) : G.Connected :=
  Graph.connected_iff_forall_reachable.mpr ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ (h x hx).symm.trans (h y hy)⟩

/-- On the directed triangle `0 → 1 → 2 → 0`, the Moore--Penrose pseudoinverse of `A` equals
`(1 / 3 : ℝ) • Aᵀ`, and `R_eff(0, 1) = R_eff(1, 0) = 2 / 3` holds both directly in
`toResistorNetwork` and via `effectiveResistance_eq_sum_pinv_directedWalk` along the length-`1`
step `0 → 1` and the length-`2` directed walk `1 → 2 → 0`. -/
theorem triangle_incidence_pinv_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let A := directedIncidenceMatrix fromNode toNode
    let N := toResistorNetwork fromNode toNode
    let es₁ : ℕ → Fin 3 := fun _ ↦ 0
    let es₂ : ℕ → Fin 3 := fun k ↦ if k = 0 then 1 else 2
    A.pinv = (1 / 3 : ℝ) • Aᵀ ∧
      N.effectiveResistance 0 1 = 2 / 3 ∧
      N.effectiveResistance 1 0 = 2 / 3 ∧
      (∑ k ∈ Finset.range 1, (A.pinv (es₁ k) 1 - A.pinv (es₁ k) 0)) = 2 / 3 ∧
      (∑ k ∈ Finset.range 2, (A.pinv (es₂ k) 0 - A.pinv (es₂ k) 1)) = 2 / 3 := by
  intro fromNode toNode A N es₁ es₂
  have hconn : (toMultigraph fromNode toNode).Connected := by
    refine connected_of_reachable_base (toMultigraph fromNode toNode) (0 : Fin 3) (by simp)
      fun y _ ↦ ?_
    fin_cases y
    · exact Graph.Reachable.refl (by simp)
    · exact Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (1 : Fin 3)) (e := (0 : Fin 3))
        (by simp [fromNode, toNode])
    · exact Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (2 : Fin 3)) (e := (2 : Fin 3))
        (by simp [fromNode, toNode])
  have hpinv : A.pinv = (1 / 3 : ℝ) • Aᵀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, directedIncidenceMatrix_apply, fromNode, toNode, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, directedIncidenceMatrix_apply, fromNode, toNode, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, directedIncidenceMatrix_apply, fromNode, toNode, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, directedIncidenceMatrix_apply, fromNode, toNode, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
  have hpot01 : N.IsUnitPotential 0 1 ![2 / 3, 0, 1 / 3] := by
    intro x
    fin_cases x <;>
      simp [N, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
        toResistorNetwork_conductance, fromNode, toNode, unitDemand_def,
        -Finset.sum_boole] <;> norm_num
  have hReff01 : N.effectiveResistance 0 1 = 2 / 3 := by
    rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hpot01]
    norm_num
  have hReff10 : N.effectiveResistance 1 0 = 2 / 3 := by
    rw [ResistorNetwork.effectiveResistance_symm, hReff01]
  have hwalk1 :
      (∑ k ∈ Finset.range 1, (A.pinv (es₁ k) 1 - A.pinv (es₁ k) 0)) = 2 / 3 := by
    let vs₁ : ℕ → Fin 3 := fun k ↦ if k = 0 then 0 else 1
    have hw := effectiveResistance_eq_sum_pinv_directedWalk hconn 1 vs₁ es₁ rfl rfl
      (fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        simp [vs₁, es₁, fromNode, toNode])
    simpa [vs₁] using hw.symm.trans hReff01
  have hwalk2 :
      (∑ k ∈ Finset.range 2, (A.pinv (es₂ k) 0 - A.pinv (es₂ k) 1)) = 2 / 3 := by
    let vs₂ : ℕ → Fin 3 := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else 0
    have hw := effectiveResistance_eq_sum_pinv_directedWalk hconn 2 vs₂ es₂ rfl rfl
      (fun k hk ↦ by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
          simp [vs₂, es₂, fromNode, toNode])
    simpa [vs₂] using hw.symm.trans hReff10
  exact ⟨hpinv, hReff01, hReff10, hwalk1, hwalk2⟩

end Witnesses

end ElectricalNetwork
