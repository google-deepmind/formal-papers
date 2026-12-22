/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

/-!
# Recoloring Graphs and Chromatic Numbers of Unions and Joins

This module develops structural decompositions of vertex recoloring graphs
(`SimpleGraph.recoloringGraph`) and chromatic numbers under binary graph sums, indexed disjoint
unions, connected-component decompositions, and complete joins. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `SimpleGraph.recoloringGraphSumIso`: canonical graph isomorphism
  `(G ⊕g H).recoloringGraph α ≃g G.recoloringGraph α □ H.recoloringGraph α`.
* `SimpleGraph.recoloringGraphDisjointUnionIso`: canonical graph isomorphism
  `(disjointUnion G).recoloringGraph α ≃g piBoxProd (fun i ↦ (G i).recoloringGraph α)`.
* `SimpleGraph.disjointUnionConnectedComponentIso`: canonical graph isomorphism between `G` and
  the indexed disjoint union of its connected components `c.toSimpleGraph`.

## Main results

* `SimpleGraph.recoloringGraphSumIso_apply`, `SimpleGraph.recoloringGraphSumIso_symm_apply`:
  evaluation formulas for `SimpleGraph.recoloringGraphSumIso` and its inverse.
* `SimpleGraph.recoloringGraphDisjointUnionIso_apply`,
  `SimpleGraph.recoloringGraphDisjointUnionIso_symm_apply`: evaluation formulas for
  `SimpleGraph.recoloringGraphDisjointUnionIso` and its inverse.
* `SimpleGraph.disjointUnionConnectedComponentIso_apply`,
  `SimpleGraph.disjointUnionConnectedComponentIso_symm_apply`: evaluation formulas for
  `SimpleGraph.disjointUnionConnectedComponentIso` and its inverse.
* `SimpleGraph.chromaticNumber_disjointUnion`:
  `(disjointUnion G).chromaticNumber = ⨆ i, (G i).chromaticNumber`.
* `SimpleGraph.chromaticNumber_eq_iSup_connectedComponent`:
  `G.chromaticNumber = ⨆ c : G.ConnectedComponent, c.toSimpleGraph.chromaticNumber`.
* `SimpleGraph.chromaticNumber_completeJoin`:
  `(G.completeJoin H).chromaticNumber = G.chromaticNumber + H.chromaticNumber`.

## References

* L. Cereceda, J. van den Heuvel, and M. Johnson, *Mixing 3-colourings in bipartite graphs*,
  European Journal of Combinatorics **30** (2009), no. 7, 1593–1606,
  `doi:10.1016/j.ejc.2009.03.011`.
* G. Sabidussi, *Graph multiplication*, Mathematische Zeitschrift **72** (1959), no. 1, 446–457,
  `doi:10.1007/bf01162967`.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press, 2011,
  ISBN 9780429130595, `doi:10.1201/b10959`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  ISBN 9780429438868, `doi:10.1201/9780429438868`.
* Shamil Asgarli, Sara Krehbiel, Howard W. Levinson, *Coloring graphs as complete graph
  invariants*, arXiv:2504.20978 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section RecoloringProduct

variable {V W α : Type*} {ι : Type*} {U : ι → Type*}

/-- Canonical graph isomorphism between the `α`-recoloring graph of a binary disjoint union
`G ⊕g H` and the Cartesian box product of the `α`-recoloring graphs of `G` and `H`. -/
@[expose] def recoloringGraphSumIso (G : SimpleGraph V) (H : SimpleGraph W) (α : Type*) :
    (G ⊕g H).recoloringGraph α ≃g G.recoloringGraph α □ H.recoloringGraph α where
  toEquiv := Coloring.sumEquiv
  map_rel_iff' {c₁ c₂} := by
    simp only [boxProd_adj, recoloringGraph_adj_iff_existsUnique]
    constructor
    · rintro (⟨⟨v, hv, huniq⟩, hR⟩ | ⟨⟨w, hw, huniq⟩, hL⟩)
      · refine ⟨.inl v, hv, ?_⟩
        rintro (v' | w') hne
        · exact congrArg Sum.inl (huniq v' hne)
        · exact False.elim (hne (DFunLike.congr_fun hR w'))
      · refine ⟨.inr w, hw, ?_⟩
        rintro (v' | w') hne
        · exact False.elim (hne (DFunLike.congr_fun hL v'))
        · exact congrArg Sum.inr (huniq w' hne)
    · rintro ⟨x | y, hx, huniq⟩
      · refine Or.inl ⟨⟨x, hx, fun v' hv' ↦ Sum.inl.inj (huniq (.inl v') hv')⟩, ?_⟩
        ext w'
        by_contra hne
        exact absurd (huniq (.inr w') hne) (by simp)
      · refine Or.inr ⟨⟨y, hx, fun w' hw' ↦ Sum.inr.inj (huniq (.inr w') hw')⟩, ?_⟩
        ext v'
        by_contra hne
        exact absurd (huniq (.inl v') hne) (by simp)

/-- Evaluation of `SimpleGraph.recoloringGraphSumIso`. -/
@[simp]
theorem recoloringGraphSumIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (α : Type*)
    (c : (G ⊕g H).Coloring α) :
    recoloringGraphSumIso G H α c = (c.sumLeft, c.sumRight) := rfl

/-- Evaluation of the inverse of `SimpleGraph.recoloringGraphSumIso`. -/
@[simp]
theorem recoloringGraphSumIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (α : Type*)
    (p : G.Coloring α × H.Coloring α) :
    (recoloringGraphSumIso G H α).symm p = p.1.sum p.2 := rfl

/-- Canonical graph isomorphism between the `α`-recoloring graph of `disjointUnion G` and the
indexed Cartesian box product `piBoxProd (fun i ↦ (G i).recoloringGraph α)`. -/
@[expose] def recoloringGraphDisjointUnionIso (G : ∀ i, SimpleGraph (U i)) (α : Type*) :
    (disjointUnion G).recoloringGraph α ≃g piBoxProd (fun i ↦ (G i).recoloringGraph α) where
  toEquiv :=
    { toFun := fun c i ↦ c.comp ⟨Sigma.mk i, fun {u v} hadj ↦ ⟨rfl, hadj⟩⟩
      invFun := fun f ↦ Coloring.mk (fun x ↦ f x.1 x.2) fun {x y} ⟨h, hadj⟩ ↦ by
        cases x; cases y; dsimp only at h hadj; subst h; exact (f _).valid hadj
      left_inv := fun c ↦ by ext ⟨i, u⟩; rfl
      right_inv := fun f ↦ by funext i; ext u; rfl }
  map_rel_iff' {c₁ c₂} := by
    simp only [piBoxProd_adj, recoloringGraph_adj_iff_existsUnique]
    constructor
    · rintro ⟨i, ⟨v, hv, huniq⟩, hother⟩
      refine ⟨⟨i, v⟩, hv, ?_⟩
      rintro ⟨j, w⟩ hne
      by_cases hij : j = i
      · subst hij
        exact congrArg (Sigma.mk j) (huniq w hne)
      · exact False.elim (hne (DFunLike.congr_fun (hother j hij) w))
    · rintro ⟨⟨i, v⟩, hv, huniq⟩
      refine ⟨i, ⟨v, hv, fun w hw ↦ ?_⟩, fun j hij ↦ ?_⟩
      · have h := huniq ⟨i, w⟩ hw
        cases h; rfl
      · ext w
        by_contra hne
        have h := huniq ⟨j, w⟩ hne
        exact hij (congrArg Sigma.fst h)

/-- Evaluation of `SimpleGraph.recoloringGraphDisjointUnionIso`. -/
@[simp]
theorem recoloringGraphDisjointUnionIso_apply (G : ∀ i, SimpleGraph (U i)) (α : Type*)
    (c : (disjointUnion G).Coloring α) (i : ι) (u : U i) :
    recoloringGraphDisjointUnionIso G α c i u = c ⟨i, u⟩ := rfl

/-- Evaluation of the inverse of `SimpleGraph.recoloringGraphDisjointUnionIso`. -/
@[simp]
theorem recoloringGraphDisjointUnionIso_symm_apply (G : ∀ i, SimpleGraph (U i)) (α : Type*)
    (f : ∀ i : ι, (G i).Coloring α) (x : Σ i, U i) :
    (recoloringGraphDisjointUnionIso G α).symm f x = f x.1 x.2 := rfl

/-- Canonical isomorphism between a simple graph `G` and the indexed disjoint union of its
connected components `c.toSimpleGraph`. -/
@[expose] def disjointUnionConnectedComponentIso (G : SimpleGraph V) :
    G ≃g disjointUnion (fun c : G.ConnectedComponent ↦ c.toSimpleGraph) where
  toEquiv := verticesEquivSigmaConnectedComponent G
  map_rel_iff' {u v} := by
    have hval : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (x : c₂),
        ((h ▸ x : c₁) : V) = x.val := by
      rintro c₁ _ rfl x; rfl
    have heq : ∀ w : V,
        G.verticesEquivSigmaConnectedComponent w = ⟨G.connectedComponentMk w, ⟨w, rfl⟩⟩ :=
      fun _ ↦ rfl
    change (disjointUnion _).Adj (G.verticesEquivSigmaConnectedComponent u)
        (G.verticesEquivSigmaConnectedComponent v) ↔ G.Adj u v
    rw [heq u, heq v]
    simp only [disjointUnion_adj, ConnectedComponent.toSimpleGraph, induce_adj]
    constructor
    · rintro ⟨h, hadj⟩
      rwa [hval h] at hadj
    · intro hadj
      have h : G.connectedComponentMk u = G.connectedComponentMk v :=
        ConnectedComponent.sound (Adj.reachable hadj)
      exact ⟨h, by rw [hval h]; exact hadj⟩

/-- Evaluation of `SimpleGraph.disjointUnionConnectedComponentIso`. -/
@[simp]
theorem disjointUnionConnectedComponentIso_apply (G : SimpleGraph V) (v : V) :
    disjointUnionConnectedComponentIso G v = ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩ := rfl

/-- Evaluation of the inverse of `SimpleGraph.disjointUnionConnectedComponentIso`. -/
@[simp]
theorem disjointUnionConnectedComponentIso_symm_apply (G : SimpleGraph V)
    (x : Σ c : G.ConnectedComponent, c) :
    (disjointUnionConnectedComponentIso G).symm x = x.2.val :=
  verticesEquivSigmaConnectedComponent_symm_apply G x

end RecoloringProduct

section ChromaticNumbers

variable {V W : Type*} {ι : Type*} {U : ι → Type*}

/-- The chromatic number of an indexed disjoint union equals the supremum of the component
chromatic numbers. -/
theorem chromaticNumber_disjointUnion (G : ∀ i, SimpleGraph (U i)) :
    (disjointUnion G).chromaticNumber = ⨆ i : ι, (G i).chromaticNumber := by
  refine le_antisymm ?_ ?_
  · cases hsup : (⨆ i : ι, (G i).chromaticNumber) with
    | top => exact le_top
    | coe n =>
      have hcol : ∀ i, (G i).Colorable n := fun i ↦
        chromaticNumber_le_iff_colorable.mp (hsup ▸ le_iSup (fun j ↦ (G j).chromaticNumber) i)
      refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
        (fun x ↦ (hcol x.1).some x.2) ?_⟩
      rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
      dsimp only at h hadj; subst h
      exact (hcol i).some.valid hadj
  · refine iSup_le fun i ↦ chromaticNumber_mono_of_hom ?_
    exact ⟨Sigma.mk i, fun {u v} hadj ↦ ⟨rfl, hadj⟩⟩

/-- The chromatic number of any simple graph equals the supremum of the chromatic numbers of its
connected components. -/
theorem chromaticNumber_eq_iSup_connectedComponent (G : SimpleGraph V) :
    G.chromaticNumber = ⨆ c : G.ConnectedComponent, c.toSimpleGraph.chromaticNumber :=
  (chromaticNumber_congr (disjointUnionConnectedComponentIso G)).trans
    (chromaticNumber_disjointUnion _)

/-- The chromatic number of a complete join `G.completeJoin H` equals
`G.chromaticNumber + H.chromaticNumber`. -/
theorem chromaticNumber_completeJoin (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.completeJoin H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · cases hG : G.chromaticNumber with
    | top => simp
    | coe n =>
      cases hH : H.chromaticNumber with
      | top => simp
      | coe m =>
        have hcG := (chromaticNumber_le_iff_colorable.mp hG.le).some
        have hcH := (chromaticNumber_le_iff_colorable.mp hH.le).some
        refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
          (Sum.elim (Fin.castAdd m ∘ hcG) (Fin.natAdd n ∘ hcH)) ?_⟩
        rintro (u | u) (v | v) hadj
        · intro h
          simp only [Sum.elim_inl, Function.comp_apply] at h
          exact hcG.valid ((completeJoin_adj_inl G H u v).mp hadj)
            (Fin.castAdd_injective n m h)
        · intro h
          have hlt := congrArg Fin.val h
          simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.val_castAdd,
            Fin.val_natAdd] at hlt
          omega
        · intro h
          have hlt := congrArg Fin.val h
          simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.val_castAdd,
            Fin.val_natAdd] at hlt
          omega
        · intro h
          simp only [Sum.elim_inr, Function.comp_apply] at h
          exact hcH.valid ((completeJoin_adj_inr G H u v).mp hadj)
            (Fin.natAdd_injective m n h)
  · classical
    cases hJ : (G.completeJoin H).chromaticNumber with
    | top => exact le_top
    | coe k =>
      let c := (chromaticNumber_le_iff_colorable.mp hJ.le).some
      let sG : Finset (Fin k) := Finset.univ.filter fun a ↦ ∃ v : V, c (.inl v) = a
      let sH : Finset (Fin k) := Finset.univ.filter fun a ↦ ∃ w : W, c (.inr w) = a
      have hdisj : Disjoint sG sH := by
        refine Finset.disjoint_left.mpr fun a haG haH ↦ ?_
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp haG).2
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp haH).2
        exact c.valid (completeJoin_adj_inl_inr G H v w) (hv.trans hw.symm)
      have hcG : G.Coloring sG := Coloring.mk
        (fun v ↦ ⟨c (.inl v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩)
        fun {u v} hadj h ↦
          c.valid ((completeJoin_adj_inl G H u v).mpr hadj) (congrArg Subtype.val h)
      have hcH : H.Coloring sH := Coloring.mk
        (fun w ↦ ⟨c (.inr w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, rfl⟩⟩)
        fun {u v} hadj h ↦
          c.valid ((completeJoin_adj_inr G H u v).mpr hadj) (congrArg Subtype.val h)
      have hleG : G.chromaticNumber ≤ (sG.card : ℕ∞) := by
        simpa [Fintype.card_coe] using hcG.colorable.chromaticNumber_le
      have hleH : H.chromaticNumber ≤ (sH.card : ℕ∞) := by
        simpa [Fintype.card_coe] using hcH.colorable.chromaticNumber_le
      have hcard : sG.card + sH.card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      exact (add_le_add hleG hleH).trans (by exact_mod_cast hcard)

end ChromaticNumbers

end SimpleGraph
