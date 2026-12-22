/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.BiasMatroid

import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.SignedGraph.Cactus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Determinantal and Minor-GCD Identities for Signed Pseudo-Forests

This module establishes Zaslavsky's maximal-minor determinant and rectangular minor-GCD formulas
for finite signed trees, halfedge trees, loop trees, signed pseudo-trees, and general finite signed
pseudo-forests of a signed bidirected graph `SignedBidirectedGraph V E` under standard Lean axioms:

1. **Tree, halfedge-tree, and loop-tree determinants and minor GCDs**: maximal minor determinants
   and transpose minor GCDs for halfedge trees (`isHalfedgeTree_natAbs_det`,
   `isHalfedgeTree_minorGcd_transpose`), signed trees (`isSignedTree_minorGcd_transpose`), and loop
   trees (`isLoopTree_natAbs_det`, `isLoopTree_minorGcd_transpose`).
2. **Signed pseudo-tree determinants and minor GCDs**: vertex-switching reduction of an unbalanced
   unicyclic component to a single negative link over a positive spanning tree, showing every
   square reindexing of its incidence matrix has determinant `±2` (`isSignedPseudoTree_natAbs_det`)
   and transpose minor GCD `±2` (`isSignedPseudoTree_minorGcd_transpose`).
3. **General signed pseudo-forest minor-GCD formula**: block-diagonal factorization over connected
   components proving `|(B(Γ|_F, τ))ᵀ.minorGcd| = 2 ^ (pseudoTreeCompCount + loopTreeCompCount)`
   and linear independence over `ℚ` and `ℝ` (`pseudoForest_minorGcd_natAbs`).

## Main declarations

- **Component determinants and minor GCDs**:
  `SignedGraph.SignedBidirectedGraph.isHalfedgeTree_natAbs_det`,
  `SignedGraph.SignedBidirectedGraph.isHalfedgeTree_minorGcd_transpose`,
  `SignedGraph.SignedBidirectedGraph.isSignedTree_minorGcd_transpose`,
  `SignedGraph.SignedBidirectedGraph.isLoopTree_natAbs_det`,
  `SignedGraph.SignedBidirectedGraph.isLoopTree_minorGcd_transpose`,
  `SignedGraph.SignedBidirectedGraph.isSignedPseudoTree_natAbs_det`,
  `SignedGraph.SignedBidirectedGraph.isSignedPseudoTree_minorGcd_transpose`.
- **Signed pseudo-forest minor GCD and column independence**:
  `SignedGraph.SignedBidirectedGraph.pseudoForest_minorGcd_natAbs`.

## References

* Eleon Bach, Matthias Beck, Sophie Rehberg, *Acyclotopes and Tocyclotopes*, arXiv:2409.15227
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function Finset
open scoped Graph Matrix BigOperators

namespace SignedGraph

namespace SignedBidirectedGraph

/-! ### 1. Component Determinantal and Minor-GCD Identities -/

section ComponentDeterminants

private lemma isLooplessLinks_of_isForest {V E : Type*} {Γ : SignedBidirectedGraph V E}
    (hfor : Γ.toLinkGraph.IsForest) : IsLooplessLinks Γ where
  ne_of_link e u v h heq := by
    subst heq
    have hlink : Γ.toLinkGraph.IsLink e u u := by
      rw [toLinkGraph_isLink]
      rcases h with h | h <;> simp [h]
    exact hfor.loopless.not_isLoopAt e u (Graph.isLink_self_iff.mp hlink)

private lemma incidenceCol_eq_of_edge_eq {V E₁ E₂ : Type*} [DecidableEq V]
    {Γ₁ : SignedBidirectedGraph V E₁} {Γ₂ : SignedBidirectedGraph V E₂}
    {τ₁ : E₁ → Bool} {τ₂ : E₂ → Bool} {e₁ : E₁} {e₂ : E₂}
    (hed : Γ₁.edge e₁ = Γ₂.edge e₂) (hτ : τ₁ e₁ = τ₂ e₂) (x : V) :
    Γ₁.incidenceCol τ₁ e₁ x = Γ₂.incidenceCol τ₂ e₂ x := by
  cases h : Γ₂.edge e₂ <;>
    first
    | (rw [incidenceCol_posLink _ _ (hed.trans h), incidenceCol_posLink _ _ h, hτ])
    | (rw [incidenceCol_negLink _ _ (hed.trans h), incidenceCol_negLink _ _ h, hτ])
    | (rw [incidenceCol_negLoop _ _ (hed.trans h), incidenceCol_negLoop _ _ h, hτ])
    | (rw [incidenceCol_halfedge _ _ (hed.trans h), incidenceCol_halfedge _ _ h, hτ])

private def splitSingletonEquiv {α : Type*} [DecidableEq α] (u : α) :
    Unit ⊕ {x : α // x ≠ u} ≃ α where
  toFun
    | .inl () => u
    | .inr x => x.val
  invFun x := if h : x = u then .inl () else .inr ⟨x, h⟩
  left_inv
    | .inl () => by simp
    | .inr ⟨x, hx⟩ => by simp [hx]
  right_inv x := by by_cases h : x = u <;> simp [h]

private lemma card_subtype_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    Fintype.card {x : α // x ≠ u} + 1 = Fintype.card α := by
  have h := Fintype.card_congr (splitSingletonEquiv u)
  rw [Fintype.card_sum, Fintype.card_unit] at h
  omega

private lemma natAbs_det_submatrix_of_row_unique {V E : Type*}
    [Fintype V] [DecidableEq V]
    (A : Matrix V E ℤ) (u : V) (e₀ : E)
    (hrow : ∀ e : E, e ≠ e₀ → A u e = 0) (f : V ≃ E) :
    ∃ g : {x : V // x ≠ u} ≃ {e : E // e ≠ e₀},
      (A.submatrix id f).det.natAbs =
        (A u e₀).natAbs * ((A.submatrix Subtype.val Subtype.val).submatrix id g).det.natAbs := by
  classical
  let f₁ : V ≃ E := f.trans (Equiv.swap (f u) e₀)
  have hf₁u : f₁ u = e₀ := by simp [f₁]
  have hperm : (A.submatrix id f₁).det.natAbs = (A.submatrix id f).det.natAbs := by
    let π : Equiv.Perm V := f₁.trans f.symm
    have hsub : A.submatrix id f₁ = (A.submatrix id f).submatrix id π := by
      ext x y; simp [π]
    rw [hsub, Matrix.det_permute', Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  let g : {x : V // x ≠ u} ≃ {e : E // e ≠ e₀} :=
    { toFun := fun x ↦ ⟨f₁ x.val, fun heq ↦ x.property (f₁.injective (heq.trans hf₁u.symm))⟩
      invFun := fun e ↦ ⟨f₁.symm e.val, fun heq ↦ e.property <| by
        calc e.val = f₁ (f₁.symm e.val) := (f₁.apply_symm_apply e.val).symm
          _ = f₁ u := congrArg f₁ heq
          _ = e₀ := hf₁u⟩
      left_inv := fun x ↦ Subtype.ext (f₁.symm_apply_apply x.val)
      right_inv := fun e ↦ Subtype.ext (f₁.apply_symm_apply e.val) }
  refine ⟨g, ?_⟩
  rw [← hperm]
  let r := splitSingletonEquiv u
  have hreind : (A.submatrix id f₁).det = ((A.submatrix id f₁).submatrix r r).det :=
    (Matrix.det_reindex_self r.symm (A.submatrix id f₁)).symm
  have hblk : (A.submatrix id f₁).submatrix r r =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ A u e₀) 0
        (Matrix.of fun (x : {x : V // x ≠ u}) (_ : Unit) ↦ A x.val e₀)
        ((A.submatrix Subtype.val Subtype.val).submatrix id g) := by
    ext i j
    rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y
    · simp [r, splitSingletonEquiv, hf₁u]
    · simp only [Matrix.submatrix_apply, id_eq, r, splitSingletonEquiv,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hrow (g y).val (g y).property
    · simp [r, splitSingletonEquiv, hf₁u]
    · rfl
  rw [hreind, hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Int.natAbs_mul]
  rfl

private lemma minorGcd_transpose_of_card_eq_of_natAbs_det {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : Matrix V E ℤ) (hcard : Fintype.card E = Fintype.card V) (d : ℕ)
    (hdet : ∀ e : V ≃ E, (A.submatrix id e).det.natAbs = d) :
    Aᵀ.minorGcd.natAbs = d := by
  have hsub_det : ∀ g : E ≃ V,
      (Aᵀ.submatrix id g.toEmbedding).det = (A.submatrix id g.symm).det := by
    intro g
    have hreind : Aᵀ.submatrix id g.toEmbedding = ((A.submatrix id g.symm)ᵀ).submatrix g g := by
      ext a b; simp
    rw [hreind]
    exact (Matrix.det_reindex_self g.symm (A.submatrix id g.symm)ᵀ).trans
      (Matrix.det_transpose (A.submatrix id g.symm))
  have hdvd1 : (d : ℤ) ∣ Aᵀ.minorGcd := by
    refine Matrix.dvd_minorGcd_iff.mpr fun ι ↦ ?_
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr ⟨ι.injective, hcard⟩
    let g : E ≃ V := Equiv.ofBijective ι hbij
    have hι : (Aᵀ.submatrix id ι).det = (Aᵀ.submatrix id g.toEmbedding).det := rfl
    rw [hι, hsub_det g, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hdet g.symm]
  let e₀ : V ≃ E := Fintype.equivOfCardEq hcard.symm
  have hdvd2 : Aᵀ.minorGcd ∣ (Aᵀ.submatrix id e₀.symm.toEmbedding).det :=
    Matrix.minorGcd_dvd Aᵀ e₀.symm.toEmbedding
  rw [hsub_det e₀.symm, Equiv.symm_symm] at hdvd2
  exact Nat.dvd_antisymm
    ((Int.natAbs_dvd_natAbs.mpr hdvd2).trans (by rw [hdet e₀]))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd1)

private def peelLeafGraph {V E : Type*} (Γ : SignedBidirectedGraph V E) (u : V) (e₀ : E)
    (hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀) :
    SignedBidirectedGraph {x : V // x ≠ u} {e : E // e ≠ e₀} where
  edge e :=
    match h : Γ.edge e.val with
    | .posLink a b =>
      .posLink ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; exact Or.inl rfl))⟩
        ⟨b, fun hbu ↦ e.property (hinc e.val (by rw [h, hbu]; exact Or.inr rfl))⟩
    | .negLink a b =>
      .negLink ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; exact Or.inl rfl))⟩
        ⟨b, fun hbu ↦ e.property (hinc e.val (by rw [h, hbu]; exact Or.inr rfl))⟩
    | .negLoop a =>
      .negLoop ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; rfl))⟩
    | .halfedge a =>
      .halfedge ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; rfl))⟩

private lemma peelLeafGraph_edge_spec {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (u : V) (e₀ : E) (hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀)
    (e : {e : E // e ≠ e₀}) :
    ((peelLeafGraph Γ u e₀ hinc).edge e).isHalfedge = (Γ.edge e.val).isHalfedge ∧
      ((peelLeafGraph Γ u e₀ hinc).edge e).isNegLoop = (Γ.edge e.val).isNegLoop ∧
      ((peelLeafGraph Γ u e₀ hinc).edge e).isNegLink = (Γ.edge e.val).isNegLink ∧
      ((peelLeafGraph Γ u e₀ hinc).edge e).isLink = (Γ.edge e.val).isLink := by
  dsimp [peelLeafGraph]
  split <;> rename_i h <;> exact ⟨(congrArg SignedEdgeSpec.isHalfedge h).symm,
    (congrArg SignedEdgeSpec.isNegLoop h).symm,
    (congrArg SignedEdgeSpec.isNegLink h).symm,
    (congrArg SignedEdgeSpec.isLink h).symm⟩

private lemma peelLeafGraph_incidenceCol {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (u : V) (e₀ : E)
    (hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀) (τ : E → Bool)
    (e : {e : E // e ≠ e₀}) (x : {x : V // x ≠ u}) :
    (peelLeafGraph Γ u e₀ hinc).incidenceCol (fun f ↦ τ f.val) e x =
        Γ.incidenceCol τ e.val x.val := by
  have hed : (peelLeafGraph Γ u e₀ hinc).edge e =
      match h : Γ.edge e.val with
      | .posLink a b =>
        .posLink ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; exact Or.inl rfl))⟩
          ⟨b, fun hbu ↦ e.property (hinc e.val (by rw [h, hbu]; exact Or.inr rfl))⟩
      | .negLink a b =>
        .negLink ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; exact Or.inl rfl))⟩
          ⟨b, fun hbu ↦ e.property (hinc e.val (by rw [h, hbu]; exact Or.inr rfl))⟩
      | .negLoop a =>
        .negLoop ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; rfl))⟩
      | .halfedge a =>
        .halfedge ⟨a, fun hau ↦ e.property (hinc e.val (by rw [h, hau]; rfl))⟩ := rfl
  split at hed <;> rename_i h
  · rw [incidenceCol_posLink _ _ hed, incidenceCol_posLink _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_negLink _ _ hed, incidenceCol_negLink _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_negLoop _ _ hed, incidenceCol_negLoop _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_halfedge _ _ hed, incidenceCol_halfedge _ _ h]; simp [Subtype.ext_iff]

private lemma peelLeafGraph_isLink_iff {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (u : V) (e₀ : E) (hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀)
    (e : {e : E // e ≠ e₀}) (x y : {x : V // x ≠ u}) :
    (peelLeafGraph Γ u e₀ hinc).toLinkGraph.IsLink e x y ↔
        Γ.toLinkGraph.IsLink e.val x.val y.val := by
  simp only [toLinkGraph_isLink]
  dsimp [peelLeafGraph]
  split <;> simp_all [Subtype.ext_iff]

private lemma peelLeafGraph_isTree {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (u : V) (e₀ : E) (hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀)
    (htree : Γ.toLinkGraph.IsTree) (hleaf : Γ.toLinkGraph.IsLeaf u)
    (he₀ : Γ.toLinkGraph.Inc e₀ u) (hne : ∃ v : V, v ≠ u) :
    (peelLeafGraph Γ u e₀ hinc).toLinkGraph.IsTree := by
  let Γ' := peelLeafGraph Γ u e₀ hinc
  have hdel : (Γ.toLinkGraph.deleteVerts {u}).IsTree :=
    htree.isTree_deleteVerts_singleton_of_isLeaf hleaf
      (let ⟨v, hvu⟩ := hne; ⟨v, Set.mem_univ v, hvu⟩)
  obtain ⟨w₀, hw₀⟩ := he₀
  have hdel_link : ∀ (e : E) (x y : {x : V // x ≠ u}),
      (Γ.toLinkGraph.deleteVerts {u}).IsLink e x.val y.val ↔
        ∃ hne_e : e ≠ e₀, Γ'.toLinkGraph.IsLink ⟨e, hne_e⟩ x y := by
    intro e x y
    rw [Graph.deleteVerts_isLink]
    simp only [Set.mem_singleton_iff, x.property, y.property, not_false_eq_true, and_true]
    refine ⟨fun h ↦ ?_, fun ⟨hne_e, h⟩ ↦ (peelLeafGraph_isLink_iff Γ u e₀ hinc _ x y).mp h⟩
    have hne_e : e ≠ e₀ := by
      rintro rfl
      rcases Γ.toLinkGraph.eq_or_eq_of_isLink_of_isLink hw₀ h with hx | hy
      · exact x.property hx.symm
      · exact y.property hy.symm
    exact ⟨hne_e, (peelLeafGraph_isLink_iff Γ u e₀ hinc ⟨e, hne_e⟩ x y).mpr h⟩
  refine (Graph.isTree_def _).mpr ⟨?_, Graph.isForest_def.mpr fun a p hp ↦ ?_⟩
  · rw [toLinkGraph_connected_iff]
    obtain ⟨v₀, hv₀⟩ := hne
    refine ⟨⟨⟨v₀, hv₀⟩⟩, fun x y ↦ ?_⟩
    have hr := hdel.connected.reachable
      (show x.val ∈ V(Γ.toLinkGraph.deleteVerts {u}) by simp [x.property])
      (show y.val ∈ V(Γ.toLinkGraph.deleteVerts {u}) by simp [y.property])
    obtain ⟨_, ⟨q⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b : V} (q : (Γ.toLinkGraph.deleteVerts {u}).Walk a b)
        (ha : a ≠ u) (hb : b ≠ u), Γ'.toLinkGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha _; exact Graph.Reachable.refl (Set.mem_univ _)
      | @cons a c b f hfc q' ih =>
        intro ha hb
        have hc : c ≠ u := by
          have hcmem := hfc.right_mem
          rw [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff] at hcmem
          exact hcmem.2
        obtain ⟨hne_f, hf'⟩ := (hdel_link f ⟨a, ha⟩ ⟨c, hc⟩).mp hfc
        exact hf'.reachable.trans (ih hc hb)
    exact hwalk q x.property y.property
  · let liftW : ∀ {x y : {x : V // x ≠ u}}, Γ'.toLinkGraph.Walk x y →
        (Γ.toLinkGraph.deleteVerts {u}).Walk x.val y.val := by
      intro x y w
      induction w with
      | nil => exact .nil
      | @cons x z y f hxz w' ih =>
        exact .cons f.val ((hdel_link f.val x z).mpr ⟨f.property, hxz⟩) ih
    have hed : ∀ {x y : {x : V // x ≠ u}} (w : Γ'.toLinkGraph.Walk x y),
        (liftW w).edges = w.edges.map Subtype.val := by
      intro x y w; induction w <;> simp [liftW, *]
    have hsup : ∀ {x y : {x : V // x ≠ u}} (w : Γ'.toLinkGraph.Walk x y),
        (liftW w).support = w.support.map Subtype.val := by
      intro x y w; induction w <;> simp [liftW, *]
    have hnil : liftW p = .nil ↔ p = .nil := by cases p <;> simp [liftW]
    have hcyc : (liftW p).IsCycle := by
      rw [Graph.Walk.isCycle_def] at hp ⊢
      simp only [ne_eq, hnil, hed, hsup, ← List.map_tail]
      exact ⟨hp.1, hp.2.1.map Subtype.val_injective, hp.2.2.map Subtype.val_injective⟩
    exact Graph.isForest_def.mp hdel.isForest (liftW p) hcyc

private lemma natAbs_incidenceCol_of_isLink {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    {e : E} {u w : V} (hlink : Γ.toLinkGraph.IsLink e u w) :
    (Γ.incidenceCol τ e u).natAbs = 1 := by
  have hor : (orientSign (τ e)).natAbs = 1 := by cases τ e <;> rfl
  rw [toLinkGraph_isLink] at hlink
  rcases hlink with (h | h) | (h | h)
  · have hne := Γ.ne_of_posLink h
    rw [incidenceCol_posLink _ _ h]; simp [hne, hor]
  · have hne := (Γ.ne_of_posLink h).symm
    rw [incidenceCol_posLink _ _ h]; simp [hne, hor]
  · have hne := Γ.ne_of_negLink h
    rw [incidenceCol_negLink _ _ h]; simp [hne, hor]
  · have hne := (Γ.ne_of_negLink h).symm
    rw [incidenceCol_negLink _ _ h]; simp [hne, hor]

private lemma isHalfedgeTree_natAbs_det_aux :
    ∀ (n : ℕ) {V E : Type*} [Fintype V] [DecidableEq V]
      {Γ : SignedBidirectedGraph V E},
      Fintype.card V = n → Γ.IsHalfedgeTree → ∀ (τ : E → Bool) (f : V ≃ E),
        ((Γ.incidenceMatrix τ).submatrix id f).det.natAbs = 1
  | 0, V, _, _, _, Γ, hn, hH, _, _ => by
    obtain ⟨v₀, _⟩ := hH.1.nonempty
    exact absurd (Fintype.card_pos_iff.mpr ⟨v₀⟩) (by omega)
  | 1, V, E, _, _, Γ, hn, hH, τ, f => by
    obtain ⟨_, _, ⟨e_h, he_h, huniq_h⟩, _⟩ := hH
    obtain ⟨uV⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hn
    let _ : Unique V := uV
    let _ : Fintype E := Fintype.ofEquiv V f
    have hcardE : Fintype.card E = 1 := by rw [← Fintype.card_congr f, hn]
    obtain ⟨uE⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcardE
    let _ : Unique E := uE
    have hf : f default = e_h := Subsingleton.elim _ _
    cases hh : Γ.edge e_h with
    | posLink _ _ | negLink _ _ | negLoop _ => rw [hh] at he_h; cases he_h
    | halfedge v_h =>
      have hv : v_h = default := Subsingleton.elim _ _
      subst hv
      rw [Matrix.det_unique]
      simp only [Matrix.submatrix_apply, id_eq, hf, incidenceMatrix_apply,
        incidenceCol_halfedge _ _ hh, ↓reduceIte]
      cases τ e_h <;> rfl
  | n + 2, V, E, _, _, Γ, hn, hH, τ, f => by
    obtain ⟨hconn, hfor, ⟨e_h, he_h, huniq_h⟩, hnoL⟩ := hH
    let _ : IsLooplessLinks Γ := isLooplessLinks_of_isForest hfor
    have htree : Γ.toLinkGraph.IsTree := (Graph.isTree_def _).mpr ⟨hconn, hfor⟩
    have hVcard : 2 ≤ V(Γ.toLinkGraph).ncard := by
      rw [vertexSet_toLinkGraph, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    obtain ⟨u₁, u₂, hu₁₂, hleaf₁, hleaf₂⟩ := htree.exists_ne_isLeaf hVcard
    cases hh : Γ.edge e_h with
    | posLink _ _ | negLink _ _ | negLoop _ => rw [hh] at he_h; cases he_h
    | halfedge v_h =>
      obtain ⟨u, hleaf, huv⟩ : ∃ u : V, Γ.toLinkGraph.IsLeaf u ∧ u ≠ v_h := by
        by_cases h1 : u₁ = v_h
        · exact ⟨u₂, hleaf₂, fun h2 ↦ hu₁₂ (h1.trans h2.symm)⟩
        · exact ⟨u₁, hleaf₁, h1⟩
      obtain ⟨⟨e₀, he₀_inc, he₀_uniq⟩, _⟩ :=
        Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hleaf
      have hinc : ∀ e : E, (Γ.edge e).IsIncident u → e = e₀ := by
        intro e heu
        cases he : Γ.edge e with
        | posLink a b =>
          rw [he] at heu
          refine he₀_uniq e ?_
          rcases (heu : u = a ∨ u = b) with rfl | rfl
          · exact ⟨b, by rw [toLinkGraph_isLink, he]; tauto⟩
          · exact ⟨a, by rw [toLinkGraph_isLink, he]; tauto⟩
        | negLink a b =>
          rw [he] at heu
          refine he₀_uniq e ?_
          rcases (heu : u = a ∨ u = b) with rfl | rfl
          · exact ⟨b, by rw [toLinkGraph_isLink, he]; tauto⟩
          · exact ⟨a, by rw [toLinkGraph_isLink, he]; tauto⟩
        | negLoop a => exact False.elim (hnoL ⟨e, by rw [he]; rfl⟩)
        | halfedge a =>
          have hee : e = e_h := huniq_h e (by dsimp only; rw [he]; rfl)
          subst hee; rw [hh] at he; cases he; rw [hh] at heu
          exact False.elim (huv heu)
      have hrow : ∀ e : E, e ≠ e₀ → Γ.incidenceMatrix τ u e = 0 := fun e hne_e ↦
        Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hi ↦ hne_e (hinc e hi)
      have he₀_inc' := he₀_inc
      obtain ⟨w₀, hw₀⟩ := he₀_inc'
      have hentry : (Γ.incidenceMatrix τ u e₀).natAbs = 1 :=
        natAbs_incidenceCol_of_isLink Γ τ hw₀
      obtain ⟨g, hg⟩ := natAbs_det_submatrix_of_row_unique (Γ.incidenceMatrix τ) u e₀ hrow f
      let Γ' := peelLeafGraph Γ u e₀ hinc
      have hmat : (Γ.incidenceMatrix τ).submatrix Subtype.val Subtype.val =
          Γ'.incidenceMatrix (fun e ↦ τ e.val) := by
        ext x e; exact (peelLeafGraph_incidenceCol Γ u e₀ hinc τ e x).symm
      have he_h_ne : e_h ≠ e₀ := by
        rintro rfl
        rw [toLinkGraph_isLink, hh] at hw₀
        rcases hw₀ with (h | h) | (h | h) <;> cases h
      have hH' : Γ'.IsHalfedgeTree := by
        have htree' := peelLeafGraph_isTree Γ u e₀ hinc htree hleaf he₀_inc ⟨v_h, huv.symm⟩
        refine ⟨htree'.connected, htree'.isForest, ⟨⟨e_h, he_h_ne⟩, ?_, ?_⟩, ?_⟩
        · change (Γ'.edge ⟨e_h, he_h_ne⟩).isHalfedge = true
          rw [(peelLeafGraph_edge_spec Γ u e₀ hinc ⟨e_h, he_h_ne⟩).1, hh]; rfl
        · intro ⟨e, he_ne⟩ he'
          change (Γ'.edge ⟨e, he_ne⟩).isHalfedge = true at he'
          rw [(peelLeafGraph_edge_spec Γ u e₀ hinc ⟨e, he_ne⟩).1] at he'
          exact Subtype.ext (huniq_h e he')
        · rintro ⟨⟨e, he_ne⟩, he'⟩
          rw [(peelLeafGraph_edge_spec Γ u e₀ hinc ⟨e, he_ne⟩).2.1] at he'
          exact hnoL ⟨e, he'⟩
      have hcard' : Fintype.card {x : V // x ≠ u} = n + 1 := by
        have hc := card_subtype_ne_add_one u; omega
      rw [hg, hentry, one_mul, hmat]
      exact isHalfedgeTree_natAbs_det_aux (n + 1) hcard' hH' (fun e ↦ τ e.val) g

/-- Every square reindexing of the incidence matrix of a finite halfedge tree has determinant
`±1` (`natAbs = 1`). -/
theorem isHalfedgeTree_natAbs_det {V E : Type*} [Fintype V] [DecidableEq V]
    {Γ : SignedBidirectedGraph V E} (hH : Γ.IsHalfedgeTree) (τ : E → Bool) (e : V ≃ E) :
    ((Γ.incidenceMatrix τ).submatrix id e).det.natAbs = 1 :=
  isHalfedgeTree_natAbs_det_aux (Fintype.card V) rfl hH τ e

/-- A finite halfedge tree satisfies `|E| = |V|` and `(Γ.incidenceMatrix τ)ᵀ.minorGcd = 1`. -/
theorem isHalfedgeTree_minorGcd_transpose {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    (hH : Γ.IsHalfedgeTree) (τ : E → Bool) :
    Fintype.card E = Fintype.card V ∧ (Γ.incidenceMatrix τ)ᵀ.minorGcd = 1 := by
  obtain ⟨e₀, he₀, hu⟩ := hH.2.2.1
  have htree : Γ.toLinkGraph.IsTree := (Graph.isTree_def _).mpr ⟨hH.1, hH.2.1⟩
  have hcard_link := htree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hE : E(Γ.toLinkGraph) = ({e₀}ᶜ : Set E) := by
    ext e
    simp only [edgeSet_toLinkGraph, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hfl hfe ↦ ?_, fun hne ↦ ?_⟩
    · subst hfe; cases h : Γ.edge e <;> rw [h] at he₀ hfl <;> cases he₀; cases hfl
    · cases h : Γ.edge e with
      | posLink _ _ | negLink _ _ => rfl
      | negLoop _ => exact False.elim (hH.2.2.2 ⟨e, by rw [h]; rfl⟩)
      | halfedge _ => exact absurd (hu e (by dsimp only; rw [h]; rfl)) hne
  rw [vertexSet_toLinkGraph, hE, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_link
  have hs := Set.ncard_compl_add_ncard ({e₀} : Set E)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hs
  have hcard : Fintype.card E = Fintype.card V := by omega
  have hnat := minorGcd_transpose_of_card_eq_of_natAbs_det (Γ.incidenceMatrix τ) hcard 1
    (isHalfedgeTree_natAbs_det hH τ)
  have hnn := Matrix.minorGcd_nonneg (Γ.incidenceMatrix τ)ᵀ
  exact ⟨hcard, by omega⟩

private def projOptionWalk {V E : Type*} {Γ : SignedBidirectedGraph V E} {v₀ : V}
    (Γ_h : SignedBidirectedGraph V (Option E))
    (hlink : ∀ (e : E) (x y : V),
      Γ_h.toLinkGraph.IsLink (some e) x y ↔ Γ.toLinkGraph.IsLink e x y)
    (hnone : ∀ x y : V, ¬ Γ_h.toLinkGraph.IsLink none x y) :
    ∀ {a b : V}, Γ_h.toLinkGraph.Walk a b → Γ.toLinkGraph.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons none hoc _ => False.elim (hnone _ _ hoc)
  | _, _, .cons (some e) hoc w' =>
    .cons e ((hlink e _ _).mp hoc) (projOptionWalk (v₀ := v₀) Γ_h hlink hnone w')

/-- For any finite signed tree `Γ`, `(Γ.incidenceMatrix τ)ᵀ.minorGcd = 1`, and its incidence
columns are linearly independent over both `ℚ` and `ℝ`. -/
theorem isSignedTree_minorGcd_transpose {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    (hT : Γ.IsSignedTree) (τ : E → Bool) :
    (Γ.incidenceMatrix τ)ᵀ.minorGcd = 1 ∧
      LinearIndependent ℚ (fun e : E ↦ fun v : V ↦ (Γ.incidenceCol τ e v : ℚ)) ∧
      LinearIndependent ℝ (fun e : E ↦ fun v : V ↦ (Γ.incidenceCol τ e v : ℝ)) := by
  obtain ⟨hconn, hfor, hnoH, hnoL⟩ := hT
  obtain ⟨v₀, _⟩ := hconn.nonempty
  let Γ_h : SignedBidirectedGraph V (Option E) :=
    ⟨fun o ↦ Option.casesOn o (.halfedge v₀) Γ.edge⟩
  let τ' : Option E → Bool := fun o ↦ Option.casesOn o true τ
  have hlink_iff : ∀ (e : E) (x y : V),
      Γ_h.toLinkGraph.IsLink (some e) x y ↔ Γ.toLinkGraph.IsLink e x y := by
    intro e x y; simp [Γ_h]
  have hnone_link : ∀ x y : V, ¬ Γ_h.toLinkGraph.IsLink none x y := by
    intro x y; simp [Γ_h]
  have hH : Γ_h.IsHalfedgeTree := by
    refine ⟨?_, ?_, ⟨none, rfl, ?_⟩, ?_⟩
    · rw [toLinkGraph_connected_iff] at hconn ⊢
      refine ⟨hconn.1, fun x y ↦ ?_⟩
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.2 x y)
      clear hconn
      induction p with
      | nil => exact Graph.Reachable.refl (Set.mem_univ _)
      | cons e h _ ih => exact ((hlink_iff e _ _).mpr h).reachable.trans (ih (Set.mem_univ _))
    · refine Graph.isForest_def.mpr fun u p hp ↦ ?_
      have hed : ∀ {a b : V} (w : Γ_h.toLinkGraph.Walk a b),
          w.edges = (projOptionWalk (v₀ := v₀) Γ_h hlink_iff hnone_link w).edges.map some := by
        intro a b w
        induction w with
        | nil => simp [projOptionWalk]
        | @cons a c b o hoc w' ih =>
          cases o with
          | none => exact False.elim (hnone_link a c hoc)
          | some e => simp [projOptionWalk, ih]
      have hsup : ∀ {a b : V} (w : Γ_h.toLinkGraph.Walk a b),
          (projOptionWalk (v₀ := v₀) Γ_h hlink_iff hnone_link w).support = w.support := by
        intro a b w
        induction w with
        | nil => simp [projOptionWalk]
        | @cons a c b o hoc w' ih =>
          cases o with
          | none => exact False.elim (hnone_link a c hoc)
          | some e => simp [projOptionWalk, ih]
      have hnil : projOptionWalk (v₀ := v₀) Γ_h hlink_iff hnone_link p = .nil ↔ p = .nil := by
        cases p with
        | nil => simp [projOptionWalk]
        | @cons _ c _ o hoc _ =>
          cases o with
          | none => exact False.elim (hnone_link u c hoc)
          | some _ => simp [projOptionWalk]
      have hcyc : (projOptionWalk (v₀ := v₀) Γ_h hlink_iff hnone_link p).IsCycle := by
        rw [Graph.Walk.isCycle_def] at hp ⊢
        refine ⟨fun h ↦ hp.1 (hnil.mp h), ?_, by rw [hsup]; exact hp.2.2⟩
        have hnd := hp.2.1; rw [hed] at hnd; exact hnd.of_map some
      exact Graph.isForest_def.mp hfor _ hcyc
    · intro o ho; cases o with
      | none => rfl
      | some e => exact False.elim (hnoH ⟨e, ho⟩)
    · rintro ⟨o, ho⟩; cases o with
      | none => cases ho
      | some e => exact hnoL ⟨e, ho⟩
  obtain ⟨hcard_opt, _⟩ := isHalfedgeTree_minorGcd_transpose hH τ'
  have hcard_sub : Fintype.card {x : V // x ≠ v₀} = Fintype.card E := by
    have hc := card_subtype_ne_add_one v₀
    rw [Fintype.card_option] at hcard_opt
    omega
  let g₀ : {x : V // x ≠ v₀} ≃ E := Fintype.equivOfCardEq hcard_sub
  let f' : V ≃ Option E :=
    { toFun := fun v ↦ if h : v = v₀ then none else some (g₀ ⟨v, h⟩)
      invFun := fun o ↦ Option.casesOn o v₀ (fun e ↦ (g₀.symm e).val)
      left_inv := fun v ↦ by by_cases h : v = v₀ <;> simp [h]
      right_inv := fun o ↦ by cases o with
        | none => simp
        | some e => simp [(g₀.symm e).property] }
  have hdet_h := isHalfedgeTree_natAbs_det hH τ' f'
  let r := splitSingletonEquiv v₀
  have hreind : ((Γ_h.incidenceMatrix τ').submatrix id f').det =
      (((Γ_h.incidenceMatrix τ').submatrix id f').submatrix r r).det :=
    (Matrix.det_reindex_self r.symm ((Γ_h.incidenceMatrix τ').submatrix id f')).symm
  have hnone_ed : Γ_h.edge none = .halfedge v₀ := rfl
  have hblk : ((Γ_h.incidenceMatrix τ').submatrix id f').submatrix r r =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (1 : ℤ))
        (Matrix.of fun (_ : Unit) (x : {x : V // x ≠ v₀}) ↦ Γ.incidenceCol τ (g₀ x) v₀)
        0
        ((Γ.incidenceMatrix τ).submatrix Subtype.val g₀) := by
    ext i j
    rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y
    · simp [r, splitSingletonEquiv, f', τ', incidenceCol_halfedge _ _ hnone_ed]
    · have hr_inl : r (Sum.inl ()) = v₀ := rfl
      have hr_inr : r (Sum.inr y) = y.val := rfl
      have hf'y : f' y.val = some (g₀ y) := by simp [f', y.property]
      simp only [Matrix.submatrix_apply, id_eq, hr_inl, hr_inr,
        incidenceMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hf'y]
      exact incidenceCol_eq_of_edge_eq (Γ₁ := Γ_h) (Γ₂ := Γ) rfl rfl v₀
    · simp [r, splitSingletonEquiv, f', x.property, τ', incidenceCol_halfedge _ _ hnone_ed]
    · have hr_x : r (Sum.inr x) = x.val := rfl
      have hr_y : r (Sum.inr y) = y.val := rfl
      have hf'y : f' y.val = some (g₀ y) := by simp [f', y.property]
      simp only [Matrix.submatrix_apply, id_eq, hr_x, hr_y,
        incidenceMatrix_apply, Matrix.fromBlocks_apply₂₂, hf'y]
      exact incidenceCol_eq_of_edge_eq (Γ₁ := Γ_h) (Γ₂ := Γ) rfl rfl x.val
  have hdet_u : (Matrix.of fun (_ _ : Unit) ↦ (1 : ℤ)).det = 1 := by
    rw [Matrix.det_unique]; rfl
  rw [hreind, hblk, Matrix.det_fromBlocks_zero₂₁, hdet_u, one_mul] at hdet_h
  let ι : E ↪ V := g₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hminor : ((Γ.incidenceMatrix τ)ᵀ.submatrix id ι).det.natAbs = 1 := by
    have hsub : (Γ.incidenceMatrix τ)ᵀ.submatrix id ι =
        (((Γ.incidenceMatrix τ).submatrix Subtype.val g₀)ᵀ).submatrix g₀.symm g₀.symm := by
      ext e₁ e₂; simp [ι]
    have hre : (((Γ.incidenceMatrix τ).submatrix Subtype.val g₀)ᵀ.submatrix g₀.symm g₀.symm).det =
        ((Γ.incidenceMatrix τ).submatrix Subtype.val g₀).det :=
      (Matrix.det_reindex_self g₀ ((Γ.incidenceMatrix τ).submatrix Subtype.val g₀)ᵀ).trans
        (Matrix.det_transpose _)
    rw [hsub, hre]
    exact hdet_h
  have hdvd := Int.natAbs_dvd_natAbs.mpr (Matrix.minorGcd_dvd (Γ.incidenceMatrix τ)ᵀ ι)
  rw [hminor] at hdvd
  have hnat1 : (Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 1 := Nat.eq_one_of_dvd_one hdvd
  have hnn := Matrix.minorGcd_nonneg (Γ.incidenceMatrix τ)ᵀ
  have hmgcd : (Γ.incidenceMatrix τ)ᵀ.minorGcd = 1 := by omega
  have hliZ : LinearIndependent ℤ (Γ.incidenceMatrix τ)ᵀ.row :=
    Matrix.minorGcd_pos_iff.mp (by omega)
  have hliQ : LinearIndependent ℚ (((Γ.incidenceMatrix τ)ᵀ).map (algebraMap ℤ ℚ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  have hliR : LinearIndependent ℝ (((Γ.incidenceMatrix τ)ᵀ).map (algebraMap ℤ ℝ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  exact ⟨hmgcd, hliQ, hliR⟩

/-- Every square reindexing of the incidence matrix of a finite loop tree has determinant `±2`
(`natAbs = 2`). -/
theorem isLoopTree_natAbs_det {V E : Type*} [Fintype V] [DecidableEq V]
    {Γ : SignedBidirectedGraph V E} (hL : Γ.IsLoopTree) (τ : E → Bool) (e : V ≃ E) :
    ((Γ.incidenceMatrix τ).submatrix id e).det.natAbs = 2 := by
  classical
  obtain ⟨hconn, hfor, hnoH, ⟨e_l, he_l, huniq_l⟩⟩ := hL
  cases hl : Γ.edge e_l with
  | posLink _ _ | negLink _ _ | halfedge _ => rw [hl] at he_l; cases he_l
  | negLoop v_l =>
    let Γ_h : SignedBidirectedGraph V E :=
      ⟨fun f ↦ if f = e_l then .halfedge v_l else Γ.edge f⟩
    have hlink_eq : Γ_h.toLinkGraph = Γ.toLinkGraph := by
      refine Graph.ext rfl fun f x y ↦ ?_
      simp only [toLinkGraph_isLink, Γ_h]
      by_cases hf : f = e_l
      · subst hf; simp [hl]
      · simp [hf]
    have hH : Γ_h.IsHalfedgeTree := by
      refine ⟨hlink_eq.symm ▸ hconn, hlink_eq.symm ▸ hfor,
        ⟨e_l, by simp [Γ_h], fun f hf ↦ ?_⟩, ?_⟩
      · by_cases hfe : f = e_l
        · exact hfe
        · simp only [Γ_h, hfe, ↓reduceIte] at hf
          exact False.elim (hnoH ⟨f, hf⟩)
      · rintro ⟨f, hf⟩
        by_cases hfe : f = e_l
        · subst hfe
          have hgh : Γ_h.edge f = .halfedge v_l := by simp [Γ_h]
          rw [hgh] at hf; cases hf
        · simp only [Γ_h, hfe, ↓reduceIte] at hf
          exact hfe (huniq_l f hf)
    have hscale : (Γ.incidenceMatrix τ).submatrix id e =
        (Γ_h.incidenceMatrix τ).submatrix id e *
          Matrix.diagonal (fun v : V ↦ if e v = e_l then (2 : ℤ) else 1) := by
      ext x y
      rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq,
        incidenceMatrix_apply, incidenceMatrix_apply]
      split_ifs with hy
      · rw [hy, incidenceCol_negLoop _ _ hl]
        have hh : Γ_h.edge e_l = .halfedge v_l := by simp [Γ_h]
        rw [incidenceCol_halfedge _ _ hh]
        split_ifs <;> ring
      · rw [mul_one]
        exact incidenceCol_eq_of_edge_eq (Γ₁ := Γ) (Γ₂ := Γ_h) (by simp [Γ_h, hy]) rfl x
    have hprod : (∏ v : V, if e v = e_l then (2 : ℤ) else 1) = 2 := by
      rw [Finset.prod_eq_single (e.symm e_l)]
      · simp
      · intro v _ hv
        have : e v ≠ e_l := fun h ↦ hv (e.injective (h.trans (e.apply_symm_apply e_l).symm))
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hscale, Matrix.det_mul, Matrix.det_diagonal, hprod, Int.natAbs_mul,
      isHalfedgeTree_natAbs_det hH τ e]
    rfl

/-- A finite loop tree satisfies `|E| = |V|` and `(Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 2`. -/
theorem isLoopTree_minorGcd_transpose {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E}
    (hL : Γ.IsLoopTree) (τ : E → Bool) :
    Fintype.card E = Fintype.card V ∧ (Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 2 := by
  obtain ⟨e₀, he₀, hu⟩ := hL.2.2.2
  have htree : Γ.toLinkGraph.IsTree := (Graph.isTree_def _).mpr ⟨hL.1, hL.2.1⟩
  have hcard_link := htree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hE : E(Γ.toLinkGraph) = ({e₀}ᶜ : Set E) := by
    ext e
    simp only [edgeSet_toLinkGraph, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hfl hfe ↦ ?_, fun hne ↦ ?_⟩
    · subst hfe; cases h : Γ.edge e <;> rw [h] at he₀ hfl <;> cases he₀; cases hfl
    · cases h : Γ.edge e with
      | posLink _ _ | negLink _ _ => rfl
      | halfedge _ => exact False.elim (hL.2.2.1 ⟨e, by rw [h]; rfl⟩)
      | negLoop _ => exact absurd (hu e (by dsimp only; rw [h]; rfl)) hne
  rw [vertexSet_toLinkGraph, hE, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_link
  have hs := Set.ncard_compl_add_ncard ({e₀} : Set E)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hs
  have hcard : Fintype.card E = Fintype.card V := by omega
  exact ⟨hcard, minorGcd_transpose_of_card_eq_of_natAbs_det (Γ.incidenceMatrix τ) hcard 2
    (isLoopTree_natAbs_det hL τ)⟩

private lemma det_natAbs_submatrix_congr_orient {V E : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ₁ τ₂ : E → Bool) (f : V ≃ E) :
    ((Γ.incidenceMatrix τ₁).submatrix id f).det.natAbs =
      ((Γ.incidenceMatrix τ₂).submatrix id f).det.natAbs := by
  let d : V → ℤ := fun v ↦ if τ₁ (f v) = τ₂ (f v) then 1 else -1
  have hcol : ∀ (e : E) (x : V),
      Γ.incidenceCol τ₁ e x =
        Γ.incidenceCol τ₂ e x * (if τ₁ e = τ₂ e then 1 else -1) := fun e x ↦ by
    cases h : Γ.edge e with
    | posLink a b =>
      rw [incidenceCol_posLink _ _ h, incidenceCol_posLink _ _ h]
      cases τ₁ e <;> cases τ₂ e <;>
        simp only [orientSign_true, orientSign_false, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false] <;> split_ifs <;> ring
    | negLink a b =>
      rw [incidenceCol_negLink _ _ h, incidenceCol_negLink _ _ h]
      cases τ₁ e <;> cases τ₂ e <;>
        simp only [orientSign_true, orientSign_false, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false] <;> split_ifs <;> ring
    | negLoop a =>
      rw [incidenceCol_negLoop _ _ h, incidenceCol_negLoop _ _ h]
      cases τ₁ e <;> cases τ₂ e <;> by_cases hxa : x = a <;>
        simp [orientSign_true, orientSign_false, hxa]
    | halfedge a =>
      rw [incidenceCol_halfedge _ _ h, incidenceCol_halfedge _ _ h]
      cases τ₁ e <;> cases τ₂ e <;> by_cases hxa : x = a <;>
        simp [orientSign_true, orientSign_false, hxa]
  have hmul : (Γ.incidenceMatrix τ₁).submatrix id f =
      (Γ.incidenceMatrix τ₂).submatrix id f * Matrix.diagonal d := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq,
      incidenceMatrix_apply, incidenceMatrix_apply]
    exact hcol (f y) x
  have hd : (Matrix.diagonal d).det.natAbs = 1 := by
    rw [Matrix.det_diagonal, Int.natAbs_prod]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    dsimp [d]; split_ifs <;> rfl
  rw [hmul, Matrix.det_mul, Int.natAbs_mul, hd, mul_one]

private lemma det_natAbs_submatrix_switchVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (S : Set V) (τ : E → Bool) (f : V ≃ E) :
    (((Γ.switchVertices S).incidenceMatrix τ).submatrix id f).det.natAbs =
      ((Γ.incidenceMatrix τ).submatrix id f).det.natAbs := by
  have hsub : ((Γ.switchVertices S).incidenceMatrix τ).submatrix id f =
      diagSign S * ((Γ.incidenceMatrix (Γ.switchOrient S τ)).submatrix id f) := by
    rw [Γ.incidenceMatrix_switchVertices S τ]
    ext x y; simp [Matrix.mul_apply]
  have hdiag : (diagSign S).det.natAbs = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (abs_det_diagSign S) with h | h <;> simp [h]
  rw [hsub, Matrix.det_mul, Int.natAbs_mul, hdiag, one_mul]
  exact det_natAbs_submatrix_congr_orient Γ (Γ.switchOrient S τ) τ f

private def projDelWalk {V E : Type*} (Γ : SignedBidirectedGraph V E) (e₀ : E) :
    ∀ {a b : V}, (Γ.toLinkGraph.deleteEdges {e₀}).Walk a b →
      (Γ.restrictEdges ({e₀}ᶜ : Set E)).toLinkGraph.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons f hf w =>
    have hfl : Γ.toLinkGraph.IsLink f _ _ ∧ f ≠ e₀ := by
      simpa [Graph.deleteEdges_isLink] using hf
    .cons ⟨f, hfl.2⟩ ((Γ.toLinkGraph_restrictEdges_isLink ({e₀}ᶜ : Set E) ⟨f, hfl.2⟩ _ _).mpr hfl.1)
      (projDelWalk Γ e₀ w)

private lemma deleteEdges_singleton_isTree_of_restrictEdges_compl {V E : Type*}
    (Γ : SignedBidirectedGraph V E) (e₀ : E)
    (hT : (Γ.restrictEdges ({e₀}ᶜ : Set E)).toLinkGraph.IsTree) :
    (Γ.toLinkGraph.deleteEdges {e₀}).IsTree := by
  refine (Graph.isTree_def _).mpr ⟨?_, Graph.isForest_def.mpr fun u p hp ↦ ?_⟩
  · have hc := hT.connected
    rw [toLinkGraph_restrictEdges_connected_iff] at hc
    have heq : Γ.toLinkGraph.restrict ({e₀}ᶜ : Set E) = Γ.toLinkGraph.deleteEdges {e₀} := by
      ext <;> simp [and_comm]
    rwa [← heq]
  · have hed : ∀ {a b : V} (w : (Γ.toLinkGraph.deleteEdges {e₀}).Walk a b),
        (projDelWalk Γ e₀ w).edges.map Subtype.val = w.edges := by
      intro a b w; induction w <;> simp [projDelWalk, *]
    have hsup : ∀ {a b : V} (w : (Γ.toLinkGraph.deleteEdges {e₀}).Walk a b),
        (projDelWalk Γ e₀ w).support = w.support := by
      intro a b w; induction w <;> simp [projDelWalk, *]
    have hnil : projDelWalk Γ e₀ p = .nil ↔ p = .nil := by cases p <;> simp [projDelWalk]
    have hcyc : (projDelWalk Γ e₀ p).IsCycle := by
      rw [Graph.Walk.isCycle_def] at hp ⊢
      refine ⟨fun h ↦ hp.1 (hnil.mp h), ?_, by rw [hsup]; exact hp.2.2⟩
      have hnd := hp.2.1; rw [← hed] at hnd; exact hnd.of_map Subtype.val
    exact Graph.isForest_def.mp hT.isForest _ hcyc

private lemma exists_posLink_walk_comb {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ' : SignedBidirectedGraph V E} {e₀ : E}
    (hpos : ∀ e : E, e ≠ e₀ → (Γ'.edge e).isPosLink = true) :
    ∀ {a b : V}, (Γ'.toLinkGraph.deleteEdges {e₀}).Walk a b →
      ∃ c : {e : E // e ≠ e₀} → ℤ, ∀ x : V,
        ∑ g : {e : E // e ≠ e₀}, c g * Γ'.incidenceCol (fun _ ↦ true) g.val x =
          (if x = b then 1 else 0) - (if x = a then 1 else 0)
  | _, _, .nil => ⟨0, fun x ↦ by simp⟩
  | a, b, @Graph.Walk.cons _ _ _ _ y _ f hf w' => by
    obtain ⟨hfl, hf_ne⟩ : Γ'.toLinkGraph.IsLink f a y ∧ f ≠ e₀ := by
      simpa [Graph.deleteEdges_isLink] using hf
    obtain ⟨c', hc'⟩ := exists_posLink_walk_comb hpos w'
    have hpf := hpos f hf_ne
    rw [toLinkGraph_isLink] at hfl
    rcases hfl with (h | h) | (h | h)
    · refine ⟨fun g ↦ c' g + if g = ⟨f, hf_ne⟩ then -1 else 0, fun x ↦ ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hc' x, incidenceCol_posLink _ _ h, orientSign_true]
      ring
    · refine ⟨fun g ↦ c' g + if g = ⟨f, hf_ne⟩ then 1 else 0, fun x ↦ ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hc' x, incidenceCol_posLink _ _ h, orientSign_true]
      ring
    · rw [h] at hpf; cases hpf
    · rw [h] at hpf; cases hpf

/-- Every square reindexing of the incidence matrix of a finite signed pseudo-tree has determinant
`±2` (`natAbs = 2`). -/
theorem isSignedPseudoTree_natAbs_det {V E : Type*} [Fintype V] [DecidableEq V]
    {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    (hP : Γ.IsSignedPseudoTree) (τ : E → Bool) (e : V ≃ E) :
    ((Γ.incidenceMatrix τ).submatrix id e).det.natAbs = 2 := by
  classical
  let _ : Fintype E := Fintype.ofEquiv V e
  obtain ⟨hnoH, hnoL, C, hCu, htree⟩ :=
    (isSignedPseudoTree_iff_exists_circle_deleteEdges_isTree Γ).mp hP
  obtain ⟨e₀, he₀C⟩ := hCu.1.nonempty
  let Γ₀ := Γ.restrictEdges ({e₀}ᶜ : Set E)
  have hT₀ : Γ₀.toLinkGraph.IsTree := htree e₀ he₀C
  have hbal₀ : Γ₀.IsBalanced := by
    rw [isBalanced_def]
    refine ⟨fun ⟨f, hf⟩ ↦ hnoH ⟨f.val, hf⟩, fun ⟨f, hf⟩ ↦ hnoL ⟨f.val, hf⟩, fun C' hC' ↦ ?_⟩
    obtain ⟨u, _, p, hp, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hC'
    exact False.elim (Graph.isForest_def.mp hT₀.isForest p hp)
  obtain ⟨S, hS⟩ := (isBalanced_iff_exists_switchVertices_isPosLink Γ₀).mp hbal₀
  let Γ' := Γ.switchVertices S
  have hpos : ∀ f : E, f ≠ e₀ → (Γ'.edge f).isPosLink = true :=
    fun f hf ↦ hS ⟨f, hf⟩
  have hnoH' : ¬ Γ'.HasHalfedge := (Γ.hasHalfedge_switchVertices S).not.mpr hnoH
  have hnoL' : ¬ Γ'.HasNegLoop := (Γ.hasNegLoop_switchVertices S).not.mpr hnoL
  have hCu' : Γ'.IsUnbalancedCircle C := by
    rw [isUnbalancedCircle_iff_not_isBalancedCircle] at hCu ⊢
    rw [toLinkGraph_switchVertices, isBalancedCircle_switchVertices]
    exact hCu
  have he₀_neg : (Γ'.edge e₀).isNegLink = true := by
    obtain ⟨_, hodd⟩ := (isUnbalancedCircle_def Γ' C).mp hCu'
    have hpos_ncard : 0 < {f ∈ C | (Γ'.edge f).isNegLink = true}.ncard := Odd.pos hodd
    obtain ⟨e₁, _, he₁_neg⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos_ncard)
    by_cases h1 : e₁ = e₀
    · exact h1 ▸ he₁_neg
    · have hp1 := hpos e₁ h1
      cases hh : Γ'.edge e₁ <;> rw [hh] at hp1 he₁_neg <;> cases hp1; cases he₁_neg
  cases he₀_ed : Γ'.edge e₀ with
  | posLink _ _ | negLoop _ | halfedge _ => rw [he₀_ed] at he₀_neg; cases he₀_neg
  | negLink u₀ v₀ =>
    let τ₁ : E → Bool := fun _ ↦ true
    have hsw : ((Γ.incidenceMatrix τ).submatrix id e).det.natAbs =
        ((Γ'.incidenceMatrix τ₁).submatrix id e).det.natAbs :=
      (det_natAbs_submatrix_switchVertices Γ S τ e).symm.trans
        (det_natAbs_submatrix_congr_orient Γ' τ τ₁ e)
    have hdel_tree : (Γ'.toLinkGraph.deleteEdges {e₀}).IsTree := by
      rw [Γ.toLinkGraph_switchVertices S]
      exact deleteEdges_singleton_isTree_of_restrictEdges_compl Γ e₀ hT₀
    have hr_uv := hdel_tree.connected.reachable
      (show u₀ ∈ V(Γ'.toLinkGraph.deleteEdges {e₀}) by simp)
      (show v₀ ∈ V(Γ'.toLinkGraph.deleteEdges {e₀}) by simp)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr_uv
    obtain ⟨c, hc⟩ := exists_posLink_walk_comb hpos w
    let Γ_loop : SignedBidirectedGraph V E :=
      ⟨fun f ↦ if f = e₀ then .negLoop v₀ else Γ'.edge f⟩
    have hloop_link : Γ_loop.toLinkGraph = Γ'.toLinkGraph.deleteEdges {e₀} := by
      refine Graph.ext rfl fun f x y ↦ ?_
      rw [Graph.deleteEdges_isLink, Set.mem_singleton_iff]
      simp only [toLinkGraph_isLink, Γ_loop]
      by_cases hf : f = e₀
      · subst hf; simp
      · simp [hf]
    have hLoop : Γ_loop.IsLoopTree := by
      refine ⟨hloop_link.symm ▸ hdel_tree.connected, hloop_link.symm ▸ hdel_tree.isForest,
        ?_, ⟨e₀, by simp [Γ_loop], fun f hf ↦ ?_⟩⟩
      · rintro ⟨f, hf⟩
        by_cases hfe : f = e₀
        · subst hfe
          have hed0 : Γ_loop.edge f = .negLoop v₀ := by simp [Γ_loop]
          rw [hed0] at hf; cases hf
        · simp only [Γ_loop, hfe, ↓reduceIte] at hf
          exact hnoH' ⟨f, hf⟩
      · by_cases hfe : f = e₀
        · exact hfe
        · simp only [Γ_loop, hfe, ↓reduceIte] at hf
          exact False.elim (hnoL' ⟨f, hf⟩)
    let u_col : V := e.symm e₀
    have he_u : e u_col = e₀ := e.apply_symm_apply e₀
    let g_sub : {w : V // w ≠ u_col} ≃ {f : E // f ≠ e₀} :=
      { toFun := fun w ↦ ⟨e w.val, fun h ↦ w.property (e.injective (h.trans he_u.symm))⟩
        invFun := fun f ↦ ⟨e.symm f.val, fun h ↦ f.property <| by
          calc f.val = e (e.symm f.val) := (e.apply_symm_apply f.val).symm
            _ = e u_col := congrArg e h
            _ = e₀ := he_u⟩
        left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.val)
        right_inv := fun f ↦ Subtype.ext (e.apply_symm_apply f.val) }
    let U : Matrix V V ℤ := Matrix.of fun w y ↦
      (if w = y then 1 else 0) +
        if y = u_col then (if hw : w ≠ u_col then c (g_sub ⟨w, hw⟩) else 0) else 0
    have hmat_mul : (Γ_loop.incidenceMatrix τ₁).submatrix id e =
        (Γ'.incidenceMatrix τ₁).submatrix id e * U := by
      ext x y
      rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, incidenceMatrix_apply]
      by_cases hy : y = u_col
      · subst hy
        have hloop_ed : Γ_loop.edge (e u_col) = .negLoop v₀ := by simp [Γ_loop, he_u]
        rw [incidenceCol_negLoop _ _ hloop_ed]
        have hlhs : (if x = v₀ then 2 * orientSign (τ₁ (e u_col)) else 0) =
            (if x = u₀ then 1 else 0) + (if x = v₀ then 1 else 0) +
              ((if x = v₀ then 1 else 0) - (if x = u₀ then 1 else 0)) := by
          simp only [τ₁, orientSign_true, mul_one]; split_ifs <;> omega
        rw [hlhs, ← hc x]
        have hsum_eq : (∑ g : {f : E // f ≠ e₀}, c g * Γ'.incidenceCol τ₁ g.val x) =
            ∑ w : {w : V // w ≠ u_col}, c (g_sub w) * Γ'.incidenceCol τ₁ (e w.val) x := by
          rw [← Equiv.sum_comp g_sub]
          rfl
        rw [hsum_eq]
        have he0_col : Γ'.incidenceCol τ₁ (e u_col) x =
            (if x = u₀ then 1 else 0) + (if x = v₀ then 1 else 0) := by
          rw [he_u, incidenceCol_negLink _ _ he₀_ed, orientSign_true]
        rw [← he0_col]
        let r := splitSingletonEquiv u_col
        rw [← Equiv.sum_comp r]
        have hr0 : r (Sum.inl ()) = u_col := rfl
        simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, Matrix.submatrix_apply, id_eq, incidenceMatrix_apply, U,
          Matrix.of_apply, hr0, ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte, add_zero,
          mul_one]
        refine congrArg (Γ'.incidenceCol τ₁ (e u_col) x + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
        have hrw : r (Sum.inr w) = w.val := rfl
        simp only [hrw, w.property, not_false_eq_true, ↓reduceDIte, ↓reduceIte, zero_add]
        ring
      · have he_ne : e y ≠ e₀ := fun h ↦ hy (e.injective (h.trans he_u.symm))
        have hsum : (∑ w : V, ((Γ'.incidenceMatrix τ₁).submatrix id e) x w * U w y) =
            Γ'.incidenceCol τ₁ (e y) x := by
          simp only [Matrix.submatrix_apply, id_eq, incidenceMatrix_apply, U, Matrix.of_apply,
            hy, ↓reduceIte, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ]
        rw [hsum]
        exact incidenceCol_eq_of_edge_eq (Γ₁ := Γ_loop) (Γ₂ := Γ') (by simp [Γ_loop, he_ne]) rfl x
    have hdetU : U.det = 1 := by
      let r := splitSingletonEquiv u_col
      have hreindU : U.det = (U.submatrix r r).det :=
        (Matrix.det_reindex_self r.symm U).symm
      have hblk : U.submatrix r r =
          Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0
            (Matrix.of fun (w : {w : V // w ≠ u_col}) (_ : Unit) ↦ c (g_sub w))
            (1 : Matrix {w : V // w ≠ u_col} {w : V // w ≠ u_col} ℤ) := by
        ext i j
        rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y
        · simp [r, splitSingletonEquiv, U]
        · simp [r, splitSingletonEquiv, U, y.property, y.property.symm]
        · simp [r, splitSingletonEquiv, U, x.property]
        · simp [r, splitSingletonEquiv, U, y.property, Subtype.ext_iff, Matrix.one_apply]
      rw [hreindU, hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hdet_loop := isLoopTree_natAbs_det hLoop τ₁ e
    rw [hmat_mul, Matrix.det_mul, hdetU, mul_one] at hdet_loop
    exact hsw.trans hdet_loop

/-- A finite signed pseudo-tree satisfies `|E| = |V|`, `(Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 2`,
and linear independence of its incidence columns over both `ℚ` and `ℝ`. -/
theorem isSignedPseudoTree_minorGcd_transpose {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ]
    (hP : Γ.IsSignedPseudoTree) (τ : E → Bool) :
    Fintype.card E = Fintype.card V ∧
      (Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 2 ∧
      LinearIndependent ℚ (fun e : E ↦ fun v : V ↦ (Γ.incidenceCol τ e v : ℚ)) ∧
      LinearIndependent ℝ (fun e : E ↦ fun v : V ↦ (Γ.incidenceCol τ e v : ℝ)) := by
  obtain ⟨hnoH, hnoL, C, hCu, htree⟩ :=
    (isSignedPseudoTree_iff_exists_circle_deleteEdges_isTree Γ).mp hP
  obtain ⟨e₀, he₀C⟩ := hCu.1.nonempty
  have hT₀ := htree e₀ he₀C
  have hcard_link := hT₀.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hE₀ : E((Γ.restrictEdges ({e₀}ᶜ : Set E)).toLinkGraph) = Set.univ := by
    ext f
    simp only [edgeSet_toLinkGraph, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases hf : (Γ.restrictEdges ({e₀}ᶜ : Set E)).edge f with
    | posLink _ _ | negLink _ _ => rfl
    | negLoop _ => exact False.elim (hnoL ⟨f.val, by rw [← restrictEdges_edge, hf]; rfl⟩)
    | halfedge _ => exact False.elim (hnoH ⟨f.val, by rw [← restrictEdges_edge, hf]; rfl⟩)
  rw [vertexSet_toLinkGraph, hE₀, Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hcard_link
  have hEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hsub : Fintype.card (({e₀}ᶜ : Set E)) + 1 = Fintype.card E := by
    rw [Fintype.card_compl_set]; simp; omega
  have hcard : Fintype.card E = Fintype.card V := by omega
  have hmgcd : (Γ.incidenceMatrix τ)ᵀ.minorGcd.natAbs = 2 :=
    minorGcd_transpose_of_card_eq_of_natAbs_det (Γ.incidenceMatrix τ) hcard 2
      (isSignedPseudoTree_natAbs_det hP τ)
  have hnn := Matrix.minorGcd_nonneg (Γ.incidenceMatrix τ)ᵀ
  have hliZ : LinearIndependent ℤ (Γ.incidenceMatrix τ)ᵀ.row :=
    Matrix.minorGcd_pos_iff.mp (by omega)
  have hliQ : LinearIndependent ℚ (((Γ.incidenceMatrix τ)ᵀ).map (algebraMap ℤ ℚ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  have hliR : LinearIndependent ℝ (((Γ.incidenceMatrix τ)ᵀ).map (algebraMap ℤ ℝ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  exact ⟨hcard, hmgcd, hliQ, hliR⟩

private lemma induceComponent_incidenceCol {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (K : Γ.toLinkGraph.ConnectedComponent)
    (τ : E → Bool) (e : Γ.compEdges K) (x : V(K.val)) :
    (Γ.induceComponent K).incidenceCol (fun f ↦ τ f.val) e x = Γ.incidenceCol τ e.val x.val := by
  have hed : (Γ.induceComponent K).edge e =
      match h : Γ.edge e.val with
      | .posLink u v => .posLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
      | .negLink u v => .negLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
      | .negLoop v => .negLoop ⟨v, e.property v (by rw [h]; rfl)⟩
      | .halfedge v => .halfedge ⟨v, e.property v (by rw [h]; rfl)⟩ := rfl
  split at hed <;> rename_i h
  · rw [incidenceCol_posLink _ _ hed, incidenceCol_posLink _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_negLink _ _ hed, incidenceCol_negLink _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_negLoop _ _ hed, incidenceCol_negLoop _ _ h]; simp [Subtype.ext_iff]
  · rw [incidenceCol_halfedge _ _ hed, incidenceCol_halfedge _ _ h]; simp [Subtype.ext_iff]

/-- **Signed Pseudo-Forest Minor-GCD and Linear Independence Formula**: for any finite edge subset
`F : Finset E` whose restriction `Γ.restrictEdges F` is a signed pseudo-forest, the transpose
incidence minor GCD has absolute value
`2 ^ (pseudoTreeCompCount (Γ.restrictEdges F) + loopTreeCompCount (Γ.restrictEdges F))`, and the
incidence columns of `F` are linearly independent over both `ℚ` and `ℝ`. -/
theorem pseudoForest_minorGcd_natAbs {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ] (F : Finset E)
    (hPF : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest) (τ : E → Bool) :
    (((Γ.restrictEdges (F : Set E)).incidenceMatrix (fun e ↦ τ e.val))ᵀ).minorGcd.natAbs =
      2 ^ (pseudoTreeCompCount (Γ.restrictEdges (F : Set E)) +
        loopTreeCompCount (Γ.restrictEdges (F : Set E))) ∧
      LinearIndependent ℚ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℚ)) ∧
      LinearIndependent ℝ (fun e : F ↦ fun v : V ↦ (Γ.incidenceCol τ e.val v : ℝ)) := by
  classical
  let Γ' := Γ.restrictEdges (F : Set E)
  let τ' : ↥(F : Set E) → Bool := fun e ↦ τ e.val
  let _ : Fintype Γ'.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  let M : Matrix (Σ K : Γ'.toLinkGraph.ConnectedComponent, Γ'.compEdges K)
      (Σ K : Γ'.toLinkGraph.ConnectedComponent, V(K.val)) ℤ :=
    ((Γ'.incidenceMatrix τ')ᵀ).submatrix Γ'.compEdgeSigmaEquiv Γ'.compVertexSigmaEquiv
  have hM_eq : (((Γ'.incidenceMatrix τ')ᵀ).minorGcd).natAbs = M.minorGcd.natAbs := by
    rw [Matrix.minorGcd_submatrix_equiv]
  have hblock : ∀ ⦃K₁ K₂ : Γ'.toLinkGraph.ConnectedComponent⦄
      (a : Γ'.compEdges K₁) (b : V(K₂.val)), K₁ ≠ K₂ → M ⟨K₁, a⟩ ⟨K₂, b⟩ = 0 := by
    intro K₁ K₂ a b hne
    change Γ'.incidenceCol τ' a.val b.val = 0
    refine Γ'.incidenceCol_eq_zero_of_not_isIncident τ' fun hinc ↦ hne ?_
    exact Graph.ConnectedComponent.eq_of_mem_of_mem (a.property b.val hinc) b.property
  have hprod := Matrix.natAbs_minorGcd_sigma_block M hblock
  have hdiag : ∀ K : Γ'.toLinkGraph.ConnectedComponent,
      (M.submatrix (fun a ↦ ⟨K, a⟩) (fun b ↦ ⟨K, b⟩)).minorGcd.natAbs =
        2 ^ ((if (Γ'.induceComponent K).IsSignedPseudoTree then 1 else 0) +
          (if (Γ'.induceComponent K).IsLoopTree then 1 else 0)) := fun K ↦ by
    have hsubK : M.submatrix (fun a ↦ ⟨K, a⟩) (fun b ↦ ⟨K, b⟩) =
        ((Γ'.induceComponent K).incidenceMatrix (fun a ↦ τ' a.val))ᵀ := by
      ext a b
      exact (induceComponent_incidenceCol Γ' K τ' a b).symm
    rw [hsubK]
    rcases (isSignedPseudoForest_def Γ').mp hPF K with hT | hH | hL | hP
    · have hm := (isSignedTree_minorGcd_transpose hT (fun a ↦ τ' a.val)).1
      have hnP : ¬ (Γ'.induceComponent K).IsSignedPseudoTree := fun hp ↦ by
        obtain ⟨C, hC, _⟩ := hp.2.2.2.1
        obtain ⟨u, _, p, hpC, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
        exact Graph.isForest_def.mp hT.2.1 p hpC
      have hnL : ¬ (Γ'.induceComponent K).IsLoopTree := fun hl ↦ by
        obtain ⟨e₀, he₀, _⟩ := hl.2.2.2
        exact hT.2.2.2 ⟨e₀, he₀⟩
      simp [hm, hnP, hnL]
    · have hm := (isHalfedgeTree_minorGcd_transpose hH (fun a ↦ τ' a.val)).2
      have hnP : ¬ (Γ'.induceComponent K).IsSignedPseudoTree := fun hp ↦ by
        obtain ⟨e₀, he₀, _⟩ := hH.2.2.1
        exact hp.2.1 ⟨e₀, he₀⟩
      have hnL : ¬ (Γ'.induceComponent K).IsLoopTree := fun hl ↦ by
        obtain ⟨e₀, he₀, _⟩ := hl.2.2.2
        exact hH.2.2.2 ⟨e₀, he₀⟩
      simp [hm, hnP, hnL]
    · have hm := (isLoopTree_minorGcd_transpose hL (fun a ↦ τ' a.val)).2
      have hnP : ¬ (Γ'.induceComponent K).IsSignedPseudoTree := fun hp ↦ by
        obtain ⟨e₀, he₀, _⟩ := hL.2.2.2
        exact hp.2.2.1 ⟨e₀, he₀⟩
      simp [hm, hL, hnP]
    · have hm := (isSignedPseudoTree_minorGcd_transpose hP (fun a ↦ τ' a.val)).2.1
      have hnL : ¬ (Γ'.induceComponent K).IsLoopTree := fun hl ↦ by
        obtain ⟨e₀, he₀, _⟩ := hl.2.2.2
        exact hP.2.2.1 ⟨e₀, he₀⟩
      simp [hm, hP, hnL]
  have hprod_eval : (∏ K : Γ'.toLinkGraph.ConnectedComponent,
      (M.submatrix (fun a ↦ ⟨K, a⟩) (fun b ↦ ⟨K, b⟩)).minorGcd.natAbs) =
        2 ^ (pseudoTreeCompCount Γ' + loopTreeCompCount Γ') := by
    simp_rw [hdiag, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    have hc1 : (∑ K : Γ'.toLinkGraph.ConnectedComponent,
        if (Γ'.induceComponent K).IsSignedPseudoTree then 1 else 0) = pseudoTreeCompCount Γ' := by
      change _ = {K : Γ'.toLinkGraph.ConnectedComponent |
        (Γ'.induceComponent K).IsSignedPseudoTree}.ncard
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Set.ncard_def]
      rfl
    have hc2 : (∑ K : Γ'.toLinkGraph.ConnectedComponent,
        if (Γ'.induceComponent K).IsLoopTree then 1 else 0) = loopTreeCompCount Γ' := by
      change _ = {K : Γ'.toLinkGraph.ConnectedComponent |
        (Γ'.induceComponent K).IsLoopTree}.ncard
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Set.ncard_def]
      rfl
    rw [hc1, hc2]
  have hmgcd : (((Γ'.incidenceMatrix τ')ᵀ).minorGcd).natAbs =
      2 ^ (pseudoTreeCompCount Γ' + loopTreeCompCount Γ') :=
    hM_eq.trans (hprod.trans hprod_eval)
  have hpos_pow : 0 < 2 ^ (pseudoTreeCompCount Γ' + loopTreeCompCount Γ') := by positivity
  have hnn := Matrix.minorGcd_nonneg (Γ'.incidenceMatrix τ')ᵀ
  have hliZ : LinearIndependent ℤ (Γ'.incidenceMatrix τ')ᵀ.row :=
    Matrix.minorGcd_pos_iff.mp (by omega)
  have hcol_eq : ∀ (e : ↥(F : Set E)) (v : V), Γ'.incidenceCol τ' e v = Γ.incidenceCol τ e.val v :=
    fun e v ↦ incidenceCol_eq_of_edge_eq (Γ₁ := Γ') (Γ₂ := Γ) rfl rfl v
  have hliQ : LinearIndependent ℚ (((Γ'.incidenceMatrix τ')ᵀ).map (algebraMap ℤ ℚ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  have hliR : LinearIndependent ℝ (((Γ'.incidenceMatrix τ')ᵀ).map (algebraMap ℤ ℝ)).row :=
    Matrix.linearIndependent_map_algebraMap_row_iff.mpr hliZ
  refine ⟨hmgcd, ?_, ?_⟩
  · convert hliQ using 1
    ext e v
    exact (hcol_eq e v ▸ rfl : (Γ.incidenceCol τ e.val v : ℚ) = (Γ'.incidenceCol τ' e v : ℚ))
  · convert hliR using 1
    ext e v
    exact (hcol_eq e v ▸ rfl : (Γ.incidenceCol τ e.val v : ℝ) = (Γ'.incidenceCol τ' e v : ℝ))

end ComponentDeterminants

end SignedBidirectedGraph

end SignedGraph
