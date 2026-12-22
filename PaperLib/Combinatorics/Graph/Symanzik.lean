/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spanning 2-Forests and Symanzik Graph Polynomials

This module develops spanning 2-forests, complementary vertex cuts, cut-flow sums, and the
evaluated and multivariate first and second Symanzik graph polynomials on multigraphs
(`Graph α β`) under standard Lean axioms.

## Main declarations

- `Graph.twoForestSets`, `Graph.twoForestOtherVerts`, `Graph.twoForestCutFlow`:
  spanning 2-forest edge subsets, complementary component vertex sets, and cut-flow sums.
- `Graph.Connected.mem_twoForestSets_iff_exists_sdiff_singleton`,
  `Graph.exists_two_components_of_mem_twoForestSets`,
  `Graph.norm_twoForestCutFlow_eq_of_mem_component`,
  `Graph.norm_twoForestCutFlow_sq_eq_twoForestOtherVerts`: deletion characterization of spanning
  2-forests, component partitions, and cut-flow norm invariance under conserved vertex flows.
- `Graph.firstSymanzikPoly`, `Graph.firstSymanzikMvPoly`, `Graph.secondSymanzikPoly`,
  `Graph.secondSymanzikMvPoly`: evaluated and multivariate first and second Symanzik polynomials.
- `Graph.firstSymanzikPoly_one_eq_spanningTreeCount`, `Graph.firstSymanzikPoly_smul`,
  `Graph.firstSymanzikPoly_nonneg`, `Graph.firstSymanzikPoly_pos`,
  `Graph.eval_firstSymanzikMvPoly`, `Graph.coeff_firstSymanzikMvPoly`,
  `Graph.support_firstSymanzikMvPoly`, `Graph.eval_secondSymanzikMvPoly`,
  `Graph.secondSymanzikPoly_eq_twoForestOtherVerts`: tree-count, homogeneity, positivity,
  coefficient/support, and cut-flow properties of the Symanzik polynomials.
- `Graph.exists_mem_twoForestSets_banana`: concrete non-vacuity witness on the 2-edge
  banana multigraph.

## References

* Michael Borinsky, Mathijs Fraaije, *Tropical sampling from Feynman measures*, arXiv:2504.09613
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

universe u v w

namespace Graph

/-! ### 1. Spanning 2-Forests and Cut Flows -/

section SpanningTwoForests

variable {α : Type u} {β : Type v} {G : Graph α β} {F : Set β}

/-- The set of spanning 2-forest edge subsets `F ⊆ E(G)` of a multigraph `G`, defined as acyclic
edge subsets whose restriction has exactly `2` connected components. -/
def twoForestSets (G : Graph α β) : Set (Set β) :=
  {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = 2}

/-- Unfolding characterization of `Graph.twoForestSets`. -/
theorem twoForestSets_def (G : Graph α β) :
    G.twoForestSets =
      {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = 2} := by
  rw [twoForestSets]

/-- Membership characterization for `Graph.twoForestSets`. -/
@[simp, grind =]
theorem mem_twoForestSets_iff :
    F ∈ G.twoForestSets ↔
      F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = 2 := by
  rw [twoForestSets_def]; rfl

/-- When `E(G)` is finite, `G.twoForestSets` is finite. -/
theorem finite_twoForestSets (G : Graph α β) [Finite E(G)] :
    G.twoForestSets.Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ hF ↦ (mem_twoForestSets_iff.mp hF).1

private lemma restrict_sdiff_singleton_eq_deleteEdges (G : Graph α β) (T : Set β) (e : β) :
    G.restrict (T \ {e}) = (G.restrict T).deleteEdges {e} := by
  refine Graph.ext (by simp) fun f x y ↦ ?_
  simp only [restrict_isLink, deleteEdges_isLink, mem_sdiff, mem_singleton_iff]; tauto

/-- On a finite connected multigraph `G`, the spanning 2-forests are precisely the edge sets
`T \ {e}` obtained by deleting one edge `e ∈ T` from a spanning tree `T ∈ G.spanningTreeSets`. -/
theorem Connected.mem_twoForestSets_iff_exists_sdiff_singleton [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) :
    F ∈ G.twoForestSets ↔ ∃ T ∈ G.spanningTreeSets, ∃ e ∈ T, F = T \ {e} := by
  refine ⟨fun hF ↦ ?_, fun ⟨T, hT, e, heT, hFT⟩ ↦ ?_⟩
  · obtain ⟨hFE, hFfor, hFcnt⟩ := mem_twoForestSets_iff.mp hF
    obtain ⟨T, hFT, hmax⟩ := G.exists_maximal_isForest_restrict hFE hFfor
    obtain ⟨hTE, hSF⟩ := maximal_isForest_restrict_iff_isSpanningForest.mp hmax
    have hST : T ∈ G.spanningTreeSets :=
      ⟨hTE, isSpanningTree_iff_isSpanningForest_and_connected.mpr ⟨hSF, hG⟩⟩
    have _ : Finite V(G.restrict F) := ‹Finite V(G)›
    have hV_F := hFfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hFE, hFcnt] at hV_F
    have hV_T := (G.mem_spanningTreeSets_iff_connected_and_ncard.mp hST).2.2
    have hsdiff := ncard_sdiff_add_ncard_of_subset hFT ((Set.toFinite E(G)).subset hTE)
    obtain ⟨e, heq⟩ := Set.ncard_eq_one.mp (by omega : (T \ F).ncard = 1)
    have hmem : ∀ x, x ∈ T \ F ↔ x = e := by simp [heq]
    exact ⟨T, hST, e, ((hmem e).mpr rfl).1,
      Set.ext fun x ↦ by simp only [mem_sdiff, mem_singleton_iff, ← hmem x]; tauto⟩
  · subst hFT; have hTree := hT.2.isTree; have _ : Finite V(G.restrict T) := ‹Finite V(G)›
    have hbr := hTree.isForest.isBridge (by rw [edgeSet_restrict]; exact ⟨hT.1 heT, heT⟩)
    rw [mem_twoForestSets_iff, restrict_sdiff_singleton_eq_deleteEdges]
    refine ⟨sdiff_subset.trans hT.1, hTree.isForest.anti deleteEdges_le, ?_⟩
    rw [hbr.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hTree.connected]

private lemma twoForest_finite_connectedComponent (hF : F ∈ G.twoForestSets) :
    Finite (G.restrict F).ConnectedComponent :=
  Nat.finite_of_card_ne_zero <| by
    rw [← componentCount_def, (mem_twoForestSets_iff.mp hF).2.2]; decide

private lemma twoForest_card_connectedComponent (hF : F ∈ G.twoForestSets)
    [Fintype (G.restrict F).ConnectedComponent] :
    Fintype.card (G.restrict F).ConnectedComponent = 2 := by
  rw [← Nat.card_eq_fintype_card, ← componentCount_def, (mem_twoForestSets_iff.mp hF).2.2]

private lemma twoForest_components_partition (hF : F ∈ G.twoForestSets)
    {K₁ K₂ : (G.restrict F).ConnectedComponent} (hKne : K₁ ≠ K₂) :
    V(K₁.val) ∪ V(K₂.val) = V(G) ∧ Disjoint V(K₁.val) V(K₂.val) := by
  classical
  let _ : Finite (G.restrict F).ConnectedComponent := twoForest_finite_connectedComponent hF
  let _ : Fintype (G.restrict F).ConnectedComponent := Fintype.ofFinite _
  have hcard := twoForest_card_connectedComponent hF
  have hcov : ∀ c : (G.restrict F).ConnectedComponent, c = K₁ ∨ c = K₂ := fun c ↦ by
    by_contra hnot; push Not at hnot
    have hle : ({K₁, K₂, c} : Finset _).card ≤ Fintype.card (G.restrict F).ConnectedComponent :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hKne, hnot.1.symm]),
      Finset.card_insert_of_notMem (by simp [hnot.2.symm]), Finset.card_singleton] at hle; omega
  refine ⟨ext fun x ↦ ⟨fun hx ↦ hx.elim (fun h ↦ K₁.property.le.vertexSet_mono h)
      (fun h ↦ K₂.property.le.vertexSet_mono h), fun hx ↦ ?_⟩,
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hKne (ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂)⟩
  have hxH : x ∈ V(G.restrict F) := by simpa using hx
  have hmem := (G.restrict F).mem_vertexSet_connectedComponentOf_self hxH
  rcases hcov ((G.restrict F).connectedComponentOf x hxH) with heq | heq <;>
    [left; right] <;> rwa [← heq]

/-- Every spanning 2-forest `F ∈ G.twoForestSets` partitions `V(G)` into two disjoint
nonempty reachability components of `G.restrict F`. -/
theorem exists_two_components_of_mem_twoForestSets (hF : F ∈ G.twoForestSets) :
    ∃ C₁ C₂ : Set α,
      C₁ ∪ C₂ = V(G) ∧ Disjoint C₁ C₂ ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, (G.restrict F).Reachable x y) ∧
      (∀ x ∈ C₂, ∀ y ∈ C₂, (G.restrict F).Reachable x y) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₂, ¬ (G.restrict F).Reachable x y) := by
  let H := G.restrict F
  let _ : Finite H.ConnectedComponent := twoForest_finite_connectedComponent hF
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨K₁, K₂, hKne⟩ := Fintype.one_lt_card_iff.mp
    (by rw [twoForest_card_connectedComponent hF]; omega : 1 < Fintype.card H.ConnectedComponent)
  obtain ⟨hunion, hdisj⟩ := twoForest_components_partition hF hKne
  have hcomp : ∀ K : H.ConnectedComponent, ∀ x ∈ V(K.val), ∀ y ∈ V(K.val), H.Reachable x y :=
    fun K x hx y hy ↦ by
      rwa [← H.mem_vertexSet_connectedComponentOf_iff (K.property.le.vertexSet_mono hx),
        ← ConnectedComponent.eq_connectedComponentOf hx]
  refine ⟨V(K₁.val), V(K₂.val), hunion, hdisj, K₁.property.nonempty, K₂.property.nonempty,
    hcomp K₁, hcomp K₂, fun x hx y hy hr ↦ hKne (ConnectedComponent.eq_of_mem_of_mem ?_ hy)⟩
  rwa [ConnectedComponent.eq_connectedComponentOf hx,
    H.mem_vertexSet_connectedComponentOf_iff (K₁.property.le.vertexSet_mono hx)]

/-- The vertex subset of `V(G)` lying in the connected component of `G.restrict F` that does not
contain `v₀`. -/
def twoForestOtherVerts (G : Graph α β) (F : Set β) (v₀ : V(G)) : Set α :=
  {v ∈ V(G) | ¬ (G.restrict F).Reachable v₀.val v}

/-- Unfolding characterization of `Graph.twoForestOtherVerts`. -/
theorem twoForestOtherVerts_def (G : Graph α β) (F : Set β) (v₀ : V(G)) :
    G.twoForestOtherVerts F v₀ = {v ∈ V(G) | ¬ (G.restrict F).Reachable v₀.val v} := by
  rw [twoForestOtherVerts]

/-- Membership characterization for `Graph.twoForestOtherVerts`. -/
@[simp, grind =]
theorem mem_twoForestOtherVerts_iff {v₀ : V(G)} {v : α} :
    v ∈ G.twoForestOtherVerts F v₀ ↔ v ∈ V(G) ∧ ¬ (G.restrict F).Reachable v₀.val v := by
  rw [twoForestOtherVerts_def]; rfl

private lemma twoForest_reachable_iff_iff (hF : F ∈ G.twoForestSets) (v₀ : V(G))
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (G.restrict F).Reachable x y ↔
      ((G.restrict F).Reachable v₀.val x ↔ (G.restrict F).Reachable v₀.val y) := by
  refine ⟨fun hr ↦ ⟨fun h ↦ h.trans hr, fun h ↦ h.trans hr.symm⟩, fun hiff ↦ ?_⟩
  by_cases hrx : (G.restrict F).Reachable v₀.val x
  · exact hrx.symm.trans (hiff.mp hrx)
  · have hry : ¬ (G.restrict F).Reachable v₀.val y := fun h ↦ hrx (hiff.mpr h)
    obtain ⟨C₁, C₂, hunion, _, _, _, hr₁, hr₂, _⟩ :=
      exists_two_components_of_mem_twoForestSets hF
    have hv₀ : v₀.val ∈ C₁ ∪ C₂ := by rw [hunion]; exact v₀.property
    have hx' : x ∈ C₁ ∪ C₂ := by rw [hunion]; exact hx
    have hy' : y ∈ C₁ ∪ C₂ := by rw [hunion]; exact hy
    rcases hv₀ with hv₁ | hv₂
    · exact hr₂ x (hx'.resolve_left fun h ↦ hrx (hr₁ v₀.val hv₁ x h))
        y (hy'.resolve_left fun h ↦ hry (hr₁ v₀.val hv₁ y h))
    · exact hr₁ x (hx'.resolve_right fun h ↦ hrx (hr₂ v₀.val hv₂ x h))
        y (hy'.resolve_right fun h ↦ hry (hr₂ v₀.val hv₂ y h))

/-- The sum of a vertex-valued quantity `P : α → M` over one connected component of `G.restrict F`
(chosen canonically via `Nonempty (G.restrict F).ConnectedComponent`, or `0` if empty). -/
noncomputable def twoForestCutFlow {M : Type*} [AddCommMonoid M] (G : Graph α β) (F : Set β)
    (P : α → M) : M :=
  @dite M (Nonempty (G.restrict F).ConnectedComponent) (Classical.propDecidable _)
    (fun h ↦ ∑ᶠ v ∈ V(h.some.val), P v) (fun _ ↦ 0)

/-- Unfolding characterization of `Graph.twoForestCutFlow`. -/
theorem twoForestCutFlow_def {M : Type*} [AddCommMonoid M] (G : Graph α β) (F : Set β)
    (P : α → M) :
    G.twoForestCutFlow F P =
      @dite M (Nonempty (G.restrict F).ConnectedComponent) (Classical.propDecidable _)
        (fun h ↦ ∑ᶠ v ∈ V(h.some.val), P v) (fun _ ↦ 0) := by
  rw [twoForestCutFlow]

/-- When `F` is a spanning 2-forest and `∑ᶠ v ∈ V(G), P v = 0`, the norm of
`G.twoForestCutFlow F P` equals the norm of the sum of `P` over any connected component `C` of
`G.restrict F`. -/
theorem norm_twoForestCutFlow_eq_of_mem_component [Finite V(G)] {M : Type*}
    [NormedAddCommGroup M] (hF : F ∈ G.twoForestSets) {P : α → M}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) (C : (G.restrict F).ConnectedComponent) :
    ‖G.twoForestCutFlow F P‖ = ‖∑ᶠ v ∈ V(C.val), P v‖ := by
  rw [twoForestCutFlow_def]; split_ifs with hne
  · set K := hne.some
    by_cases hCK : K = C
    · rw [hCK]
    · obtain ⟨hunion, hdisj⟩ := twoForest_components_partition hF hCK
      have hfinK : V(K.val).Finite := (Set.toFinite V(G)).subset fun _ h ↦
        K.property.le.vertexSet_mono h
      have hfinC : V(C.val).Finite := (Set.toFinite V(G)).subset fun _ h ↦
        C.property.le.vertexSet_mono h
      have hsum : (∑ᶠ v ∈ V(K.val), P v) + ∑ᶠ v ∈ V(C.val), P v = 0 := by
        rw [← finsum_mem_union hdisj hfinK hfinC, hunion, hP]
      rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
  · exact False.elim (hne ⟨C⟩)

/-- For any spanning 2-forest `F` and conserved vertex flow `P`, the squared norm of
`G.twoForestCutFlow F P` equals `‖∑ᶠ v ∈ G.twoForestOtherVerts F v₀, P v‖ ^ 2`. -/
theorem norm_twoForestCutFlow_sq_eq_twoForestOtherVerts [Finite V(G)] {M : Type*}
    [NormedAddCommGroup M] (hF : F ∈ G.twoForestSets) {P : α → M}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) (v₀ : V(G)) :
    ‖G.twoForestCutFlow F P‖ ^ 2 = ‖∑ᶠ v ∈ G.twoForestOtherVerts F v₀, P v‖ ^ 2 := by
  let H := G.restrict F
  let _ : Finite H.ConnectedComponent := twoForest_finite_connectedComponent hF
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have _ : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [twoForest_card_connectedComponent hF]; omega)
  have hv₀H : v₀.val ∈ V(H) := by simp [H]
  let C₀ := H.connectedComponentOf v₀.val hv₀H
  obtain ⟨C₁, hne⟩ := exists_ne C₀
  obtain ⟨hunion, hdisj⟩ := twoForest_components_partition hF hne.symm
  have hV_eq : V(C₁.val) = G.twoForestOtherVerts F v₀ := by
    ext v; rw [mem_twoForestOtherVerts_iff]
    refine ⟨fun hv ↦ ⟨C₁.property.le.vertexSet_mono hv, fun hr ↦ (Set.disjoint_left.mp hdisj)
      ((H.mem_vertexSet_connectedComponentOf_iff hv₀H).mpr hr) hv⟩, fun ⟨hvG, hnr⟩ ↦
      (hunion ▸ hvG : v ∈ V(C₀.val) ∪ V(C₁.val)).resolve_left fun hvC₀ ↦
        hnr ((H.mem_vertexSet_connectedComponentOf_iff hv₀H).mp hvC₀)⟩
  rw [norm_twoForestCutFlow_eq_of_mem_component hF hP C₁, hV_eq]

end SpanningTwoForests

/-! ### 2. First and Second Symanzik Polynomials -/

section SymanzikPolys

variable {α : Type u} {β : Type v} {R : Type w} {G : Graph α β}

/-- The evaluated first Symanzik polynomial `U_G(x) = ∑_{T ∈ T(G)} ∏_{e ∈ E(G) \ T} x_e`. -/
noncomputable def firstSymanzikPoly [CommSemiring R] (G : Graph α β) (x : β → R) : R :=
  ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T, x e

/-- Unfolding characterization of `Graph.firstSymanzikPoly`. -/
theorem firstSymanzikPoly_def [CommSemiring R] (G : Graph α β) (x : β → R) :
    G.firstSymanzikPoly x = ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T, x e := by
  rw [firstSymanzikPoly]

/-- Evaluating the first Symanzik polynomial at all ones yields `G.spanningTreeCount`. -/
theorem firstSymanzikPoly_one_eq_spanningTreeCount [CommSemiring R] (G : Graph α β)
    [Finite E(G)] :
    G.firstSymanzikPoly (fun _ ↦ (1 : R)) = (G.spanningTreeCount : R) := by
  rw [firstSymanzikPoly_def, spanningTreeCount_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
  simp [Set.ncard_eq_toFinset_card _ G.finite_spanningTreeSets]

/-- The first Symanzik polynomial is homogeneous of degree `G.cyclomaticNumber`. -/
theorem firstSymanzikPoly_smul [CommSemiring R] [Finite V(G)] [Finite E(G)] (c : R) (x : β → R) :
    G.firstSymanzikPoly (fun e ↦ c * x e) = c ^ G.cyclomaticNumber * G.firstSymanzikPoly x := by
  classical
  rw [firstSymanzikPoly_def, firstSymanzikPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTG := G.finite_spanningTreeSets.mem_toFinset.mp hT
  have hsfin := (Set.toFinite E(G)).sdiff (t := T)
  rw [finprod_mem_eq_finite_toFinset_prod _ hsfin, finprod_mem_eq_finite_toFinset_prod _ hsfin,
    Finset.prod_mul_distrib, Finset.prod_const, ← Set.ncard_eq_toFinset_card _ hsfin]
  have hV_T := (G.mem_spanningTreeSets_iff_connected_and_ncard.mp hTG).2.2
  have hcnt := componentCount_eq_one_iff.mpr hTG.2.connected
  have hE := G.ncard_vertexSet_add_cyclomaticNumber
  have hsdiff := ncard_sdiff_add_ncard_of_subset hTG.1 (Set.toFinite E(G))
  rw [show (E(G) \ T).ncard = G.cyclomaticNumber by omega]

/-- On `ℝ`, the first Symanzik polynomial is nonnegative for nonnegative edge parameters. -/
theorem firstSymanzikPoly_nonneg (G : Graph α β) [Finite E(G)] {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 ≤ x e) : 0 ≤ G.firstSymanzikPoly x := by
  rw [firstSymanzikPoly_def, finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
  refine Finset.sum_nonneg fun T _ ↦ ?_
  have hsfin := (Set.toFinite E(G)).sdiff (t := T)
  rw [finprod_mem_eq_finite_toFinset_prod _ hsfin]
  exact Finset.prod_nonneg fun e he ↦ hx e (hsfin.mem_toFinset.mp he).1

/-- On a connected finite multigraph, the first Symanzik polynomial is strictly positive for
strictly positive edge parameters. -/
theorem firstSymanzikPoly_pos [Finite E(G)] (hG : G.Connected) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) : 0 < G.firstSymanzikPoly x := by
  rw [firstSymanzikPoly_def, finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets]
  obtain ⟨T, hT⟩ := Finset.card_pos.mp <| by
    rw [← Set.ncard_eq_toFinset_card _ G.finite_spanningTreeSets, ← spanningTreeCount_def]
    exact hG.spanningTreeCount_pos
  have hsfin := (Set.toFinite E(G)).sdiff (t := T)
  refine Finset.sum_pos' (fun T' _ ↦ ?_) ⟨T, hT, ?_⟩
  · have hf := (Set.toFinite E(G)).sdiff (t := T')
    rw [finprod_mem_eq_finite_toFinset_prod _ hf]
    exact Finset.prod_nonneg fun e he ↦ (hx e (hf.mem_toFinset.mp he).1).le
  · rw [finprod_mem_eq_finite_toFinset_prod _ hsfin]
    exact Finset.prod_pos fun e he ↦ hx e (hsfin.mem_toFinset.mp he).1

/-- The multivariate first Symanzik polynomial in `MvPolynomial β R`. -/
noncomputable def firstSymanzikMvPoly [CommSemiring R] (G : Graph α β) : MvPolynomial β R :=
  ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T, MvPolynomial.X e

/-- Unfolding characterization of `Graph.firstSymanzikMvPoly`. -/
theorem firstSymanzikMvPoly_def [CommSemiring R] (G : Graph α β) :
    (G.firstSymanzikMvPoly : MvPolynomial β R) =
      ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ E(G) \ T, MvPolynomial.X e := by
  rw [firstSymanzikMvPoly]

/-- Evaluating `Graph.firstSymanzikMvPoly` at `x` recovers `Graph.firstSymanzikPoly`. -/
@[simp]
theorem eval_firstSymanzikMvPoly [CommSemiring R] (G : Graph α β) [Finite E(G)] (x : β → R) :
    MvPolynomial.eval x (G.firstSymanzikMvPoly : MvPolynomial β R) = G.firstSymanzikPoly x := by
  rw [firstSymanzikMvPoly_def, firstSymanzikPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsfin := (Set.toFinite E(G)).sdiff (t := T)
  rw [finprod_mem_eq_finite_toFinset_prod _ hsfin, finprod_mem_eq_finite_toFinset_prod _ hsfin,
    map_prod]; simp

private lemma finset_prod_X_eq_monomial [CommSemiring R] (s : Finset β) :
    ∏ e ∈ s, (MvPolynomial.X e : MvPolynomial β R) =
      MvPolynomial.monomial (∑ e ∈ s, Finsupp.single e 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      ← pow_one (MvPolynomial.X a : MvPolynomial β R), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_finsupp_single_one_injOn (E : Set β) (hE : E.Finite) :
    Set.InjOn (fun T : Set β ↦ ∑ᶠ e ∈ E \ T, Finsupp.single e 1) {T | T ⊆ E} := by
  classical
  intro T₁ hT₁ T₂ hT₂ heq
  have hS₁ := hE.sdiff (t := T₁); have hS₂ := hE.sdiff (t := T₂)
  have hset : E \ T₁ = E \ T₂ := by
    ext e; have h₁ := DFunLike.congr_fun heq e; dsimp only at h₁
    rw [finsum_mem_eq_finite_toFinset_sum _ hS₁, finsum_mem_eq_finite_toFinset_sum _ hS₂,
      sum_apply, sum_apply] at h₁
    have hsum : ∀ S : Finset β,
        ∑ x ∈ S, (Finsupp.single x (1 : ℕ)) e = if e ∈ S then 1 else 0 :=
      fun S ↦ by simp [Finsupp.single_apply]
    rw [hsum, hsum] at h₁
    by_cases he₁ : e ∈ E \ T₁ <;> by_cases he₂ : e ∈ E \ T₂ <;> simp_all
  ext e; exact ⟨fun he ↦ by_contra fun h ↦ (hset ▸ ⟨hT₁ he, h⟩ : e ∈ E \ T₁).2 he,
    fun he ↦ by_contra fun h ↦ (hset.symm ▸ ⟨hT₂ he, h⟩ : e ∈ E \ T₂).2 he⟩

/-- Every monomial in `Graph.firstSymanzikMvPoly` corresponds to a unique spanning tree complement
and has coefficient `1`. -/
theorem coeff_firstSymanzikMvPoly [CommSemiring R] (G : Graph α β) [Finite E(G)]
    (m : β →₀ ℕ) :
    (G.firstSymanzikMvPoly : MvPolynomial β R).coeff m =
      @ite R (∃ T ∈ G.spanningTreeSets, m = ∑ᶠ e ∈ E(G) \ T, Finsupp.single e 1)
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [firstSymanzikMvPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, MvPolynomial.coeff_sum]
  have hterm : ∀ T ∈ G.finite_spanningTreeSets.toFinset,
      (∏ᶠ e ∈ E(G) \ T, (MvPolynomial.X e : MvPolynomial β R)).coeff m =
        if m = ∑ᶠ e ∈ E(G) \ T, Finsupp.single e 1 then 1 else 0 := fun T _ ↦ by
    have hsfin := (Set.toFinite E(G)).sdiff (t := T)
    rw [finprod_mem_eq_finite_toFinset_prod _ hsfin, finset_prod_X_eq_monomial,
      MvPolynomial.coeff_monomial, finsum_mem_eq_finite_toFinset_sum _ hsfin]
  rw [Finset.sum_congr rfl hterm]; split_ifs with h
  · obtain ⟨T, hT, rfl⟩ := h
    refine (Finset.sum_eq_single T (fun T' hT' hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (sum_finsupp_single_one_injOn E(G) (Set.toFinite E(G))
          (G.finite_spanningTreeSets.mem_toFinset.mp hT').1 hT.1 heq.symm) hne)
      (fun habs ↦ absurd (G.finite_spanningTreeSets.mem_toFinset.mpr hT) habs)).trans (by simp)
  · exact Finset.sum_eq_zero fun T hT ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd ⟨T, G.finite_spanningTreeSets.mem_toFinset.mp hT, heq⟩ h

/-- The support of `Graph.firstSymanzikMvPoly` over a nontrivial commutative semiring. -/
theorem support_firstSymanzikMvPoly [CommSemiring R] [Nontrivial R] (G : Graph α β)
    [Finite E(G)] :
    (G.firstSymanzikMvPoly : MvPolynomial β R).support =
      {m : β →₀ ℕ | ∃ T ∈ G.spanningTreeSets, m = ∑ᶠ e ∈ E(G) \ T, Finsupp.single e 1} := by
  ext m; rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_firstSymanzikMvPoly]
  simp only [mem_ofPred_eq]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun hm ↦ (h hm).elim⟩

/-- The evaluated second Symanzik polynomial
`F_G(x) = ∑_{F ∈ T₂(G)} ‖P(F)‖² ∏_{e ∈ E(G) \ F} x_e + U_G(x) ∑_{e ∈ E(G)} x_e m_e²`. -/
noncomputable def secondSymanzikPoly (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (mSq : β → ℝ) (x : β → ℝ) : ℝ :=
  (∑ᶠ F ∈ G.twoForestSets,
    ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ e ∈ E(G) \ F, x e) +
    G.firstSymanzikPoly x * ∑ᶠ e ∈ E(G), x e * mSq e

/-- Unfolding characterization of `Graph.secondSymanzikPoly`. -/
theorem secondSymanzikPoly_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (mSq : β → ℝ) (x : β → ℝ) :
    G.secondSymanzikPoly D P mSq x =
      (∑ᶠ F ∈ G.twoForestSets,
        ‖G.twoForestCutFlow F P‖ ^ 2 * ∏ᶠ e ∈ E(G) \ F, x e) +
        G.firstSymanzikPoly x * ∑ᶠ e ∈ E(G), x e * mSq e := by
  rw [secondSymanzikPoly]

/-- The multivariate second Symanzik polynomial in `MvPolynomial β ℝ`. -/
noncomputable def secondSymanzikMvPoly (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (mSq : β → ℝ) : MvPolynomial β ℝ :=
  (∑ᶠ F ∈ G.twoForestSets,
    MvPolynomial.C (‖G.twoForestCutFlow F P‖ ^ 2) * ∏ᶠ e ∈ E(G) \ F, MvPolynomial.X e) +
    G.firstSymanzikMvPoly * ∑ᶠ e ∈ E(G), MvPolynomial.C (mSq e) * MvPolynomial.X e

/-- Unfolding characterization of `Graph.secondSymanzikMvPoly`. -/
theorem secondSymanzikMvPoly_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (mSq : β → ℝ) :
    G.secondSymanzikMvPoly D P mSq =
      (∑ᶠ F ∈ G.twoForestSets,
        MvPolynomial.C (‖G.twoForestCutFlow F P‖ ^ 2) * ∏ᶠ e ∈ E(G) \ F, MvPolynomial.X e) +
        G.firstSymanzikMvPoly * ∑ᶠ e ∈ E(G), MvPolynomial.C (mSq e) * MvPolynomial.X e := by
  rw [secondSymanzikMvPoly]

/-- Evaluating `Graph.secondSymanzikMvPoly` at `x` recovers `Graph.secondSymanzikPoly`. -/
@[simp]
theorem eval_secondSymanzikMvPoly (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (mSq : β → ℝ) (x : β → ℝ) :
    MvPolynomial.eval x (G.secondSymanzikMvPoly D P mSq) =
      G.secondSymanzikPoly D P mSq x := by
  rw [secondSymanzikMvPoly_def, secondSymanzikPoly_def, map_add, map_mul,
    eval_firstSymanzikMvPoly,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hsfin := (Set.toFinite E(G)).sdiff (t := F)
    rw [map_mul, MvPolynomial.eval_C, finprod_mem_eq_finite_toFinset_prod _ hsfin,
      finprod_mem_eq_finite_toFinset_prod _ hsfin, map_prod]; simp
  · exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ by
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm])

/-- When `∑ᶠ v ∈ V(G), P v = 0`, `Graph.secondSymanzikPoly` expresses each 2-forest cut flow
canonically via `Graph.twoForestOtherVerts F v₀` for any choice of root `v₀ : V(G)`. -/
theorem secondSymanzikPoly_eq_twoForestOtherVerts (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    (mSq : β → ℝ) (x : β → ℝ) (v₀ : V(G)) :
    G.secondSymanzikPoly D P mSq x =
      (∑ᶠ F ∈ G.twoForestSets,
        ‖∑ᶠ v ∈ G.twoForestOtherVerts F v₀, P v‖ ^ 2 * ∏ᶠ e ∈ E(G) \ F, x e) +
        G.firstSymanzikPoly x * ∑ᶠ e ∈ E(G), x e * mSq e := by
  rw [secondSymanzikPoly_def, finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets]
  refine congrArg (· + _) (Finset.sum_congr rfl fun F hF ↦ ?_)
  rw [norm_twoForestCutFlow_sq_eq_twoForestOtherVerts
    (G.finite_twoForestSets.mem_toFinset.mp hF) hP v₀]

end SymanzikPolys

/-! ### 3. Concrete Witnesses -/

section Witnesses

private lemma spanningTreeSets_banana_univ_fin2 :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).spanningTreeSets = {{false}, {true}} := by
  let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
  have hVcard : V(G).ncard = 2 := by
    rw [show V(G) = {(0 : Fin 2), 1} from by ext x; simp [G]]
    exact Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
    cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana (0 : Fin 2) 1 {c} :=
      fun c ↦ by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G],
      htr _ ▸ componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty _)),
      by rw [Set.ncard_singleton, hVcard]⟩

/-- Non-vacuity witness on the 2-edge banana graph on `Fin 2`: `∅` is a spanning 2-forest and
the first Symanzik polynomial at weight `2` evaluates to `4`. -/
theorem exists_mem_twoForestSets_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    ∅ ∈ G.twoForestSets ∧ G.firstSymanzikPoly (fun _ ↦ (2 : ℝ)) = 4 := by
  intro G
  have hV : V(G) = {(0 : Fin 2), 1} := by ext x; simp [G]
  have hE : E(G) = Set.univ := by ext b; simp [G]
  refine ⟨?_, ?_⟩
  · rw [mem_twoForestSets_iff,
      show G.restrict ∅ = Graph.noEdge V(G) Bool by ext <;> simp]
    exact ⟨empty_subset _, isForest_noEdge _, by rw [componentCount_noEdge, hV,
      Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)]⟩
  · rw [firstSymanzikPoly_def, spanningTreeSets_banana_univ_fin2,
      finsum_mem_pair (fun h ↦ by have := Set.ext_iff.mp h false; simp at this),
      show E(G) \ ({false} : Set Bool) = {true} from by ext b; cases b <;> simp [hE],
      show E(G) \ ({true} : Set Bool) = {false} from by ext b; cases b <;> simp [hE],
      finprod_mem_singleton, finprod_mem_singleton]; norm_num

end Witnesses

end Graph
