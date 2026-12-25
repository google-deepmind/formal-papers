/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Multigraph Weighted Laplacians, Kirchhoff's Matrix–Tree Theorem, and Vertex Contraction

Over an arbitrary commutative ring `R`, this module develops the weighted Laplacian
`Graph.weightedLapMatrix` of a finite multigraph `G : Graph α β` (allowing parallel edges and
loops, which contribute zero to `weightedLapMatrix`), proves the oriented incidence
factorization `Graph.Orientation.incidenceMatrix_mul_diagonal_mul_transpose`, builds the finite
spanning-tree collection `Graph.spanningTreeFinset` and generating sum `Graph.spanningTreeSum`,
proves Kirchhoff's Multigraph Matrix–Tree Theorem via Cauchy–Binet
(`TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular`) and reduced-incidence unimodularity
(`PaperLib.Combinatorics.Graph.TreePacking`), and establishes the general minor–contraction
theorem for vertex-subset contraction `Graph.contractVerts`.

## Main declarations

* `Graph.weightedLapMatrix`: weighted combinatorial Laplacian of a finite multigraph over
  `[CommRing R]`.
* `Graph.Orientation.incidenceMatrix_mul_diagonal_mul_transpose`: factorization
  `B * D(x) * Bᵀ = G.weightedLapMatrix x`.
* `Graph.finite_isSpanningTree`, `Graph.spanningTreeFinset`, `Graph.spanningTreeSum`:
  finite spanning-tree collection and weighted spanning-tree generating sum, with loop and
  isomorphism invariance (`Graph.spanningTreeSum_eq_of_nonloop_eq`, `Graph.spanningTreeSum_iso`).
* `Graph.det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum`,
  `Graph.principalMinor_compl_singleton_weightedLapMatrix_eq_spanningTreeSum`:
  Kirchhoff's Weighted Matrix–Tree Theorem for multigraphs over `[CommRing R]`.
* `Graph.contractVerts`,
  `Graph.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts`:
  vertex-subset contraction `G / W` and the principal-minor contraction theorem.
* `Graph.witness_banana_loop_matrixTree_int`, `Graph.witness_banana_loop_matrixTree_zmod3`,
  `Graph.witness_triangle_parallel_loop_matrixTree_int`,
  `Graph.witness_triangle_parallel_loop_matrixTree_zmod3`: concrete multigraph witnesses over `ℤ`
  and `ZMod 3`.

## References

* Ilyas Kalimullin, Eduard Lerner, *The $α$-representation for Tait coloring and sums over
  spanning trees*, arXiv:2510.10213 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function Matrix
open scoped BigOperators Graph

universe u v w

namespace Graph

/-! ### Weighted Laplacian of a Finite Multigraph -/

section WeightedLaplacian

variable {α : Type u} {β : Type v} {R : Type w} {S : Type*}

/-- The weighted combinatorial Laplacian `L_G(x) : Matrix V(G) V(G) R` of an edge-finite
multigraph `G` with edge weights `x : β → R`. Diagonal entry `(u, u)` sums `x e` over non-loop
edges `e` incident to `u`, and off-diagonal entry `(u, v)` (`u ≠ v`) is `-∑ e, x e` over edges
linking `u` and `v`. Loops contribute zero to every entry. -/
noncomputable def weightedLapMatrix (G : Graph α β) [Fintype E(G)]
    [CommRing R] (x : β → R) : Matrix V(G) V(G) R :=
  Matrix.of fun u v ↦
    @ite R (u = v) (Classical.propDecidable _)
      (∑ e : E(G), @ite R (G.IsNonloopAt e.val u.val) (Classical.propDecidable _) (x e.val) 0)
      (-(∑ e : E(G), @ite R (G.IsLink e.val u.val v.val) (Classical.propDecidable _) (x e.val) 0))

/-- Definitional expansion of `Graph.weightedLapMatrix`. -/
theorem weightedLapMatrix_def (G : Graph α β) [Fintype E(G)] [CommRing R] (x : β → R) :
    G.weightedLapMatrix x = Matrix.of fun u v ↦
      @ite R (u = v) (Classical.propDecidable _)
        (∑ e : E(G), @ite R (G.IsNonloopAt e.val u.val) (Classical.propDecidable _) (x e.val) 0)
        (-(∑ e : E(G),
          @ite R (G.IsLink e.val u.val v.val) (Classical.propDecidable _) (x e.val) 0)) := by
  rw [weightedLapMatrix]

/-- Diagonal entry `(u, u)` of `G.weightedLapMatrix x`. -/
@[simp, grind =]
theorem weightedLapMatrix_apply_same (G : Graph α β) [Fintype E(G)] [CommRing R] (x : β → R)
    (u : V(G)) :
    G.weightedLapMatrix x u u =
      ∑ e : E(G), @ite R (G.IsNonloopAt e.val u.val) (Classical.propDecidable _) (x e.val) 0 := by
  rw [weightedLapMatrix_def, Matrix.of_apply]
  split_ifs with h <;> [rfl; exact absurd rfl h]

/-- Off-diagonal entry `(u, v)` (`u ≠ v`) of `G.weightedLapMatrix x`. -/
theorem weightedLapMatrix_apply_of_ne (G : Graph α β) [Fintype E(G)] [CommRing R] (x : β → R)
    {u v : V(G)} (huv : u ≠ v) :
    G.weightedLapMatrix x u v =
      -(∑ e : E(G), @ite R (G.IsLink e.val u.val v.val) (Classical.propDecidable _)
          (x e.val) 0) := by
  rw [weightedLapMatrix_def, Matrix.of_apply]
  split_ifs with h <;> [exact absurd h huv; rfl]

/-- Loop invariance of `Graph.weightedLapMatrix`: if edge weights `x` and `y` agree on all
non-loop edges of `G`, then `G.weightedLapMatrix x = G.weightedLapMatrix y`. -/
theorem weightedLapMatrix_eq_of_nonloop_eq (G : Graph α β) [Fintype E(G)] [CommRing R]
    {x y : β → R} (hxy : ∀ ⦃e u⦄, G.IsNonloopAt e u → x e = y e) :
    G.weightedLapMatrix x = G.weightedLapMatrix y := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [weightedLapMatrix_apply_same]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs with h <;> [exact hxy h; rfl]
  · simp only [weightedLapMatrix_apply_of_ne G _ huv]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · exact hxy ⟨v.val, fun heq ↦ huv (Subtype.ext heq.symm), h⟩
    · rfl

/-- The weighted Laplacian matrix of an edge-finite multigraph is symmetric. -/
theorem isSymm_weightedLapMatrix (G : Graph α β) [Fintype E(G)] [CommRing R] (x : β → R) :
    (G.weightedLapMatrix x).IsSymm := by
  classical
  ext u v
  rw [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [weightedLapMatrix_apply_of_ne G x (Ne.symm huv),
      weightedLapMatrix_apply_of_ne G x huv]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ if_congr G.isLink_comm rfl rfl

/-- Functoriality of `Graph.weightedLapMatrix` along ring homomorphisms. -/
@[simp]
theorem weightedLapMatrix_map (G : Graph α β) [Fintype E(G)] [CommRing R] [CommRing S]
    (f : R →+* S) (x : β → R) :
    (G.weightedLapMatrix x).map f = G.weightedLapMatrix (f ∘ x) := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.map_apply, weightedLapMatrix_apply_same, map_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  · simp only [Matrix.map_apply, weightedLapMatrix_apply_of_ne G _ huv, map_neg, map_sum,
      Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

namespace Orientation

/-- **Oriented Incidence Factorization**: for any orientation `o : G.Orientation` and edge weights
`x : β → R`, `o.incidenceMatrix R * Matrix.diagonal (fun e : E(G) ↦ x e.1) * (o.incidenceMatrix R)ᵀ`
equals `G.weightedLapMatrix x`. -/
theorem incidenceMatrix_mul_diagonal_mul_transpose {G : Graph α β} [Fintype E(G)]
    [DecidableEq E(G)] [CommRing R] (o : G.Orientation) (x : β → R) :
    o.incidenceMatrix R * Matrix.diagonal (fun e : E(G) ↦ x e.val) * (o.incidenceMatrix R)ᵀ =
      G.weightedLapMatrix x := by
  classical
  ext u v
  have hmul : (o.incidenceMatrix R * Matrix.diagonal (fun e : E(G) ↦ x e.val) *
        (o.incidenceMatrix R)ᵀ) u v =
      ∑ e : E(G), o.incidenceMatrix R u e * x e.val * o.incidenceMatrix R v e := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hmul]
  by_cases huv : u = v
  · subst huv
    rw [weightedLapMatrix_apply_same]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlink := o.isLink e
    by_cases hloop : o.tail e = o.head e
    · have hnl : ¬ G.IsNonloopAt e.val u.val :=
        ((o.tail_eq_head_iff_isLoopAt e).mp hloop).not_isNonloopAt u.val
      simp [o.incidenceMatrix_apply_of_tail_eq_head hloop u, hnl]
    · have hnl : G.IsNonloopAt e.val u.val ↔ u = o.tail e ∨ u = o.head e := by
        constructor
        · rintro ⟨w, hwu, huw⟩
          rcases huw.eq_and_eq_or_eq_and_eq hlink with ⟨hu, _⟩ | ⟨hu, _⟩
          · exact Or.inl (Subtype.ext hu)
          · exact Or.inr (Subtype.ext hu)
        · rintro (rfl | rfl)
          · exact ⟨(o.head e).val, fun h ↦ hloop (Subtype.ext h.symm), hlink⟩
          · exact ⟨(o.tail e).val, fun h ↦ hloop (Subtype.ext h), hlink.symm⟩
      by_cases hu1 : u = o.tail e
      · subst hu1; simp [o.incidenceMatrix_apply_tail_of_ne hloop, hnl]
      · by_cases hu2 : u = o.head e
        · subst hu2; simp [o.incidenceMatrix_apply_head_of_ne hloop, hnl]
        · have hnot : ¬ G.IsNonloopAt e.val u.val := fun h ↦ (hnl.mp h).elim hu1 hu2
          simp [o.incidenceMatrix_apply_of_ne (Ne.symm hu1) (Ne.symm hu2), hnot]
  · rw [weightedLapMatrix_apply_of_ne G x huv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlink := o.isLink e
    have hliff : G.IsLink e.val u.val v.val ↔
        (u = o.tail e ∧ v = o.head e) ∨ (u = o.head e ∧ v = o.tail e) := by
      constructor
      · intro h
        rcases h.eq_and_eq_or_eq_and_eq hlink with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩
        · exact Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hlink; exact hlink.symm]
    by_cases hloop : o.tail e = o.head e
    · have hnot : ¬ G.IsLink e.val u.val v.val := fun h ↦ by
        rcases hliff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv hloop; exact huv hloop.symm]
      simp [o.incidenceMatrix_apply_of_tail_eq_head hloop u, hnot]
    · by_cases h1 : u = o.tail e ∧ v = o.head e
      · rcases h1 with ⟨rfl, rfl⟩
        have hlk : G.IsLink e.val (o.tail e).val (o.head e).val := hliff.mpr (Or.inl ⟨rfl, rfl⟩)
        simp [o.incidenceMatrix_apply_tail_of_ne hloop, o.incidenceMatrix_apply_head_of_ne hloop,
          hlk]
      · by_cases h2 : u = o.head e ∧ v = o.tail e
        · rcases h2 with ⟨rfl, rfl⟩
          have hlk : G.IsLink e.val (o.head e).val (o.tail e).val := hliff.mpr (Or.inr ⟨rfl, rfl⟩)
          simp [o.incidenceMatrix_apply_head_of_ne hloop, o.incidenceMatrix_apply_tail_of_ne hloop,
            hlk]
        · have hnot : ¬ G.IsLink e.val u.val v.val := fun h ↦ (hliff.mp h).elim h1 h2
          have hzero : o.incidenceMatrix R u e = 0 ∨ o.incidenceMatrix R v e = 0 := by
            by_cases hu : u = o.tail e ∨ u = o.head e
            · refine Or.inr (o.incidenceMatrix_apply_of_ne ?_ ?_)
              · exact fun hv ↦ hu.elim (fun h ↦ huv (h.trans hv)) (fun h ↦ h2 ⟨h, hv.symm⟩)
              · exact fun hv ↦ hu.elim (fun h ↦ h1 ⟨h, hv.symm⟩) (fun h ↦ huv (h.trans hv))
            · obtain ⟨hut, huh⟩ := not_or.mp hu
              exact Or.inl (o.incidenceMatrix_apply_of_ne (Ne.symm hut) (Ne.symm huh))
          rcases hzero with h0 | h0 <;> simp [hnot, h0]

end Orientation

/-- Every column of `G.weightedLapMatrix x` sums to zero. -/
@[simp]
theorem sum_col_weightedLapMatrix_eq_zero (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [CommRing R] (x : β → R) (v : V(G)) :
    ∑ u : V(G), G.weightedLapMatrix x u v = 0 := by
  classical
  let o : G.Orientation := Orientation.ofEdgeEnds G
  rw [← o.incidenceMatrix_mul_diagonal_mul_transpose x]
  have hterm : ∀ u : V(G),
      (o.incidenceMatrix R * Matrix.diagonal (fun e : E(G) ↦ x e.val) *
          (o.incidenceMatrix R)ᵀ) u v =
        ∑ e : E(G), (x e.val * o.incidenceMatrix R v e) * o.incidenceMatrix R u e := fun u ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.mul_sum, o.sum_incidenceMatrix_col, mul_zero]

/-- Every row of `G.weightedLapMatrix x` sums to zero. -/
@[simp]
theorem sum_row_weightedLapMatrix_eq_zero (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [CommRing R] (x : β → R) (u : V(G)) :
    ∑ v : V(G), G.weightedLapMatrix x u v = 0 := by
  have hsymm := G.isSymm_weightedLapMatrix x
  calc
    ∑ v : V(G), G.weightedLapMatrix x u v
        = ∑ v : V(G), (G.weightedLapMatrix x)ᵀ u v := by rw [hsymm.eq]
    _ = ∑ v : V(G), G.weightedLapMatrix x v u := rfl
    _ = 0 := G.sum_col_weightedLapMatrix_eq_zero x u

/-- The determinant of the full weighted Laplacian `G.weightedLapMatrix x` on any nonempty finite
multigraph vanishes. -/
@[simp]
theorem det_weightedLapMatrix_eq_zero (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)]
    [Fintype E(G)] [CommRing R] [Nonempty V(G)] (x : β → R) :
    (G.weightedLapMatrix x).det = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V(G)›
  have hsum : ∑ u : V(G), (1 : R) • (G.weightedLapMatrix x) u = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    exact G.sum_col_weightedLapMatrix_eq_zero x j
  have hdet := Matrix.det_updateRow_sum (G.weightedLapMatrix x) v₀ (fun _ ↦ (1 : R))
  rw [hsum, Matrix.det_eq_zero_of_row_eq_zero v₀ (fun _ ↦ by simp), one_smul] at hdet
  exact hdet.symm

end WeightedLaplacian

/-! ### Spanning-Tree Finset and Generating Sum -/

section SpanningTreeSum

variable {α : Type u} {β : Type v} {R : Type w} {S : Type*}

private def setCastEquiv {γ : Type*} {s t : Set γ} (h : s = t) : s ≃ t where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem restrict_edgeSet_eq_of_isSpanningSubgraph {G T : Graph α β} (hT : T ≤s G) :
    G.restrict E(T) = T := by
  refine Graph.ext (by rw [vertexSet_restrict, hT.vertexSet_eq]) fun e x y ↦ ?_
  rw [restrict_isLink]
  exact ⟨fun ⟨he, hxy⟩ ↦ (hT.le.isLink_iff he).mpr hxy, fun hxy ↦ ⟨hxy.edge_mem, hxy.mono hT.le⟩⟩

/-- Any multigraph with finitely many edges has only finitely many spanning trees. -/
theorem finite_isSpanningTree (G : Graph α β) [Finite E(G)] :
    {T : Graph α β | T.IsSpanningTree G}.Finite := by
  have hpow : (𝒫 E(G)).Finite := (Set.toFinite E(G)).powerset
  have himg : ((fun T : Graph α β ↦ E(T)) '' {T | T.IsSpanningTree G}).Finite :=
    hpow.subset fun _ ⟨_, hT, hEq⟩ ↦ hEq ▸ hT.le.edgeSet_mono
  refine himg.of_finite_image fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_
  dsimp only at hEq
  rw [← restrict_edgeSet_eq_of_isSpanningSubgraph hT₁.isSpanningSubgraph,
    ← restrict_edgeSet_eq_of_isSpanningSubgraph hT₂.isSpanningSubgraph, hEq]

/-- The finite set of all spanning trees of a multigraph `G` with finitely many edges. -/
noncomputable def spanningTreeFinset (G : Graph α β) [Finite E(G)] : Finset (Graph α β) :=
  (G.finite_isSpanningTree).toFinset

/-- Definitional expansion of `Graph.spanningTreeFinset`. -/
theorem spanningTreeFinset_def (G : Graph α β) [Finite E(G)] :
    G.spanningTreeFinset = (G.finite_isSpanningTree).toFinset := by
  rw [spanningTreeFinset]

/-- Membership characterization for `Graph.spanningTreeFinset`. -/
@[simp, grind =]
theorem mem_spanningTreeFinset (G : Graph α β) [Finite E(G)] {T : Graph α β} :
    T ∈ G.spanningTreeFinset ↔ T.IsSpanningTree G :=
  Set.Finite.mem_toFinset _

/-- The spanning-tree generating sum `∑ T ∈ G.spanningTreeFinset, ∏ e ∈ E(T), x e` of a
multigraph `G` with finitely many edges and edge weights `x : β → R`. -/
noncomputable def spanningTreeSum (G : Graph α β) [Finite E(G)] [CommRing R] (x : β → R) : R :=
  ∑ T ∈ G.spanningTreeFinset, ∏ᶠ e ∈ E(T), x e

/-- Definitional expansion of `Graph.spanningTreeSum`. -/
theorem spanningTreeSum_def (G : Graph α β) [Finite E(G)] [CommRing R] (x : β → R) :
    G.spanningTreeSum x = ∑ T ∈ G.spanningTreeFinset, ∏ᶠ e ∈ E(T), x e := by
  rw [spanningTreeSum]

/-- If `G` is not connected, then `G.spanningTreeSum x = 0`. -/
theorem spanningTreeSum_of_not_connected {G : Graph α β} [Finite E(G)] [CommRing R]
    (hG : ¬ G.Connected) (x : β → R) : G.spanningTreeSum x = 0 := by
  have hempty : G.spanningTreeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    exact hG ((G.mem_spanningTreeFinset.mp hT).connected)
  rw [spanningTreeSum_def, hempty, Finset.sum_empty]

/-- For unit weights `fun _ ↦ 1`, `G.spanningTreeSum` counts the spanning trees of `G`. -/
@[simp]
theorem spanningTreeSum_one (G : Graph α β) [Finite E(G)] [CommRing R] :
    G.spanningTreeSum (fun _ ↦ (1 : R)) = (G.spanningTreeFinset.card : R) := by
  simp [spanningTreeSum_def]

/-- Functoriality of `Graph.spanningTreeSum` along ring homomorphisms. -/
@[simp]
theorem spanningTreeSum_map (G : Graph α β) [Finite E(G)] [CommRing R] [CommRing S]
    (f : R →+* S) (x : β → R) :
    f (G.spanningTreeSum x) = G.spanningTreeSum (f ∘ x) := by
  rw [spanningTreeSum_def, spanningTreeSum_def, map_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hET : E(T).Finite :=
    (Set.toFinite E(G)).subset (G.mem_spanningTreeFinset.mp hT).le.edgeSet_mono
  exact (f : R →* S).map_finprod_mem x hET

/-- Loop invariance of `Graph.spanningTreeSum`: changing weights on loops does not affect the
spanning-tree sum, since spanning trees are loopless. -/
theorem spanningTreeSum_eq_of_nonloop_eq (G : Graph α β) [Finite E(G)] [CommRing R]
    {x y : β → R} (hxy : ∀ ⦃e u⦄, G.IsNonloopAt e u → x e = y e) :
    G.spanningTreeSum x = G.spanningTreeSum y := by
  rw [spanningTreeSum_def, spanningTreeSum_def]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTst : T.IsSpanningTree G := G.mem_spanningTreeFinset.mp hT
  have _ : T.Loopless := hTst.isTree.loopless
  refine finprod_mem_congr rfl fun e he ↦ ?_
  obtain ⟨u, _, huv⟩ := T.exists_isLink_of_mem_edgeSet he
  exact hxy (huv.inc_left.isNonloopAt.mono hTst.le)

private def isoRestrictSpanningTree {α' : Type*} {β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : Iso G H) (T : Graph α β) : Graph α' β' :=
  H.restrict (Φ.mapEdgeSet E(T))

private theorem edgeSet_isoRestrictSpanningTree {α' : Type*} {β' : Type*}
    {G : Graph α β} {H : Graph α' β'} (Φ : Iso G H) (T : Graph α β) :
    E(isoRestrictSpanningTree Φ T) = Φ.mapEdgeSet E(T) := by
  rw [isoRestrictSpanningTree, edgeSet_restrict,
    inter_eq_right.mpr (Φ.mapEdgeSet_subset_edgeSet E(T))]

private theorem isoRestrictSpanningTree_isSpanningTree {α' : Type*} {β' : Type*}
    {G : Graph α β} {H : Graph α' β'} (Φ : Iso G H) {T : Graph α β}
    (hT : T.IsSpanningTree G) : (isoRestrictSpanningTree Φ T).IsSpanningTree H := by
  let T' : Graph α' β' := isoRestrictSpanningTree Φ T
  have hT's : T' ≤s H := H.restrict_isSpanningSubgraph (Φ.mapEdgeSet E(T))
  have hV : V(T) = V(G) := hT.vertexSet_eq
  have hET_sub : E(T) ⊆ E(G) := hT.le.edgeSet_mono
  have hET' : E(T') = Φ.mapEdgeSet E(T) := edgeSet_isoRestrictSpanningTree Φ T
  let vEquiv : V(T) ≃ V(T') :=
    (setCastEquiv hV).trans (Φ.vertexEquiv.trans (setCastEquiv hT's.vertexSet_eq.symm))
  let eEquiv : E(T) ≃ E(T') :=
    { toFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.val, hET_sub e.property⟩).val, by
        rw [hET', Φ.mem_mapEdgeSet_iff]; simp [e.property]⟩
      invFun := fun e' ↦ ⟨(Φ.edgeEquiv.symm ⟨e'.val, hT's.le.edgeSet_mono e'.property⟩).val, by
        rw [← Φ.mem_mapEdgeSet_iff E(T) ⟨e'.val, hT's.le.edgeSet_mono e'.property⟩, ← hET']
        exact e'.property⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  let Ψ : Iso T T' :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := fun e x y ↦ by
        rw [hT's.le.isLink_iff (eEquiv e).property, hT.le.isLink_iff e.property]
        exact Φ.map_isLink_iff ⟨e.val, hET_sub e.property⟩ ⟨x.val, hV ▸ x.property⟩ ⟨y.val, hV ▸
            y.property⟩ }
  exact (isSpanningTree_def _ _).mpr ⟨hT's, (Ψ.isTree_iff).mp hT.isTree⟩

/-- Invariance of `Graph.spanningTreeSum` under multigraph isomorphism `Φ : Iso G H`. -/
theorem spanningTreeSum_iso {α' : Type*} {β' : Type*} {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] [CommRing R] (Φ : Iso G H) {x : β → R} {y : β' → R}
    (hxy : ∀ e : E(G), x e.val = y (Φ.edgeEquiv e).val) :
    G.spanningTreeSum x = H.spanningTreeSum y := by
  rw [spanningTreeSum_def, spanningTreeSum_def]
  refine Finset.sum_bij (fun T _ ↦ isoRestrictSpanningTree Φ T) ?_ ?_ ?_ ?_
  · intro T hT
    exact (H.mem_spanningTreeFinset).mpr
      (isoRestrictSpanningTree_isSpanningTree Φ (G.mem_spanningTreeFinset.mp hT))
  · intro T₁ hT₁ T₂ hT₂ hEq
    have h1 := G.mem_spanningTreeFinset.mp hT₁
    have h2 := G.mem_spanningTreeFinset.mp hT₂
    have hmap : Φ.mapEdgeSet E(T₁) = Φ.mapEdgeSet E(T₂) :=
      (edgeSet_isoRestrictSpanningTree Φ T₁).symm.trans
        ((congrArg edgeSet hEq).trans (edgeSet_isoRestrictSpanningTree Φ T₂))
    have hEeq : E(T₁) = E(T₂) := by
      rw [← Φ.symm_mapEdgeSet_mapEdgeSet h1.le.edgeSet_mono, hmap,
        Φ.symm_mapEdgeSet_mapEdgeSet h2.le.edgeSet_mono]
    rw [← restrict_edgeSet_eq_of_isSpanningSubgraph h1.isSpanningSubgraph,
      ← restrict_edgeSet_eq_of_isSpanningSubgraph h2.isSpanningSubgraph, hEeq]
  · intro T' hT'
    have hT'st := H.mem_spanningTreeFinset.mp hT'
    refine ⟨isoRestrictSpanningTree Φ.symm T', (G.mem_spanningTreeFinset).mpr
      (isoRestrictSpanningTree_isSpanningTree Φ.symm hT'st), ?_⟩
    have hBack : Φ.mapEdgeSet (Φ.symm.mapEdgeSet E(T')) = E(T') := by
      have hs := Φ.symm.symm_mapEdgeSet_mapEdgeSet hT'st.le.edgeSet_mono
      rwa [Φ.symm_symm] at hs
    rw [isoRestrictSpanningTree, edgeSet_isoRestrictSpanningTree Φ.symm T', hBack]
    exact restrict_edgeSet_eq_of_isSpanningSubgraph hT'st.isSpanningSubgraph
  · intro T hT
    have hTst := G.mem_spanningTreeFinset.mp hT
    rw [edgeSet_isoRestrictSpanningTree Φ T]
    let f : E(G) → β' := fun e ↦ (Φ.edgeEquiv e).val
    have hf_inj : Function.Injective f := fun _ _ hab ↦ Φ.edgeEquiv.injective (Subtype.ext hab)
    have hIm : Φ.mapEdgeSet E(T) = f '' {e : E(G) | e.val ∈ E(T)} := by
      ext b; constructor
      · intro hb; have hbH := Φ.mapEdgeSet_subset_edgeSet E(T) hb
        exact ⟨Φ.edgeEquiv.symm ⟨b, hbH⟩, (Φ.mem_mapEdgeSet_iff E(T) ⟨b, hbH⟩).mp hb, by simp [f]⟩
      · rintro ⟨e, he, rfl⟩; rw [Φ.mem_mapEdgeSet_iff]; simpa [f] using he
    have hPre : E(T) = Subtype.val '' {e : E(G) | e.val ∈ E(T)} := by
      ext e
      exact ⟨fun he ↦ ⟨⟨e, hTst.le.edgeSet_mono he⟩, he, rfl⟩, by rintro ⟨_, he, rfl⟩; exact he⟩
    rw [hIm, finprod_mem_image hf_inj.injOn]
    conv_lhs => rw [hPre, finprod_mem_image Subtype.val_injective.injOn]
    exact finprod_mem_congr rfl fun e _ ↦ hxy e

end SpanningTreeSum

/-! ### Multigraph Kirchhoff Matrix–Tree Theorem -/

section KirchhoffMatrixTree

variable {α : Type u} {β : Type v} {R : Type w}

private theorem det_mul_diagonal_mul_transpose {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [CommRing R] (A : Matrix ι m R) (w : m → R) :
    (A * Matrix.diagonal w * Aᵀ).det =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card ι),
        if hs : s.card = Fintype.card ι then
          let φ : ι ≃ s := Fintype.equivOfCardEq (by simp [hs])
          (∏ x ∈ s, w x) * ((A.submatrix id (fun i ↦ (φ i).val)).det) ^ 2
        else 0 := by
  classical
  rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix,
    ← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) fun f _ hf ↦ by
      have hni : ¬ Function.Injective f := by simpa using hf
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨i, j, hfeq, hij⟩ := hni
      rw [Matrix.det_zero_of_row_eq hij (by ext k; simp [hfeq]), mul_zero]]
  have hmaps : ∀ f ∈ Finset.univ.filter (Function.Injective : (ι → m) → Prop),
      Finset.univ.image f ∈ (Finset.univ : Finset m).powersetCard (Fintype.card ι) := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hscard : s.card = Fintype.card ι := (Finset.mem_powersetCard.mp hs).2
  simp only [hscard, ↓reduceDIte]
  let φ : ι ≃ s := Fintype.equivOfCardEq (by simp [hscard])
  let e : ι → m := fun i ↦ (φ i).val
  have hsum_eq :
      (∑ f ∈ (Finset.univ.filter (Function.Injective : (ι → m) → Prop)).filter
          (fun f ↦ Finset.univ.image f = s),
          (∏ i : ι, (A * Matrix.diagonal w) i (f i)) * (Aᵀ.submatrix f id).det) =
        ∑ σ : Equiv.Perm ι,
          (∏ i : ι, (A * Matrix.diagonal w) i (e (σ i))) * (Aᵀ.submatrix (e ∘ σ) id).det := by
    symm
    refine Finset.sum_bij (fun σ _ ↦ e ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro σ _
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, (Subtype.val_injective.comp φ.injective).comp σ.injective⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e]
      exact ⟨by rintro ⟨i, rfl⟩; exact (φ (σ i)).property,
        fun hx ↦ ⟨σ.symm (φ.symm ⟨x, hx⟩), by simp⟩⟩
    · intro σ₁ _ σ₂ _ h
      ext i
      exact φ.injective (Subtype.ext (congrFun h i))
    · intro f hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      let g : ι → ι := fun i ↦ φ.symm ⟨f i, hf.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hginj : Function.Injective g := fun _ _ h ↦
        hf.1.2 (congrArg Subtype.val (φ.symm.injective h))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _,
        funext fun i ↦ by simp [e, g]⟩
  rw [hsum_eq]
  have hterm : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, (A * Matrix.diagonal w) i (e (σ i))) * (Aᵀ.submatrix (e ∘ σ) id).det =
        (∏ x ∈ s, w x) * (A.submatrix id e).det *
          (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, A i (e (σ i))) := fun σ ↦ by
    simp_rw [Matrix.mul_diagonal, Finset.prod_mul_distrib]
    have hw : (∏ i : ι, w (e (σ i))) = ∏ x ∈ s, w x := by
      rw [Equiv.prod_comp σ (fun i ↦ w (e i)), Equiv.prod_comp φ (fun x : s ↦ w x.val),
        Finset.prod_coe_sort]
    have hdetA : (Aᵀ.submatrix (e ∘ σ) id).det =
        ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix id e).det := by
      rw [show Aᵀ.submatrix (e ∘ σ) id = (A.submatrix id e)ᵀ.submatrix σ id from rfl,
        Matrix.det_permute σ (A.submatrix id e)ᵀ, Matrix.det_transpose]
    rw [hw, hdetA]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hdetA : (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, A i (e (σ i))) =
      (A.submatrix id e).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdetA]
  ring

private theorem det_reducedIncidence_eq_zero_of_not_connected {G : Graph α β} [Fintype V(G)]
    [DecidableEq V(G)] [CommRing R] (o : G.Orientation) (v₀ : V(G))
    {s : Finset E(G)} (φ : {v : V(G) // v ≠ v₀} ≃ s)
    (hnc : ¬ (G.restrict (Subtype.val '' (s : Set E(G)))).Connected) :
    ((o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val)).det = 0 := by
  classical
  let S : Set β := Subtype.val '' (s : Set E(G))
  let T : Graph α β := G.restrict S
  have hv₀T : v₀.val ∈ V(T) := by rw [vertexSet_restrict]; exact v₀.property
  have hex : ∃ u₀ : V(G), ¬ T.Reachable v₀.val u₀.val := by
    by_contra hall
    push Not at hall
    apply hnc
    rw [connected_iff_forall_reachable]
    refine ⟨⟨v₀.val, hv₀T⟩, fun x y hx hy ↦ ?_⟩
    have hx' : x ∈ V(G) := by simpa [T] using hx
    have hy' : y ∈ V(G) := by simpa [T] using hy
    exact (hall ⟨x, hx'⟩).symm.trans (hall ⟨y, hy'⟩)
  obtain ⟨u₀, hu₀⟩ := hex
  have hu₀T : u₀.val ∈ V(T) := by rw [vertexSet_restrict]; exact u₀.property
  have hu₀_ne : u₀ ≠ v₀ := fun h ↦ hu₀ (by rw [h]; exact Reachable.refl hv₀T)
  let u₀' : {v : V(G) // v ≠ v₀} := ⟨u₀, hu₀_ne⟩
  let c : {v : V(G) // v ≠ v₀} → R := fun v ↦ if T.Reachable u₀.val v.val.val then 1 else 0
  have hcu₀ : c u₀' = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Reachable.refl hu₀T) h
  let M : Matrix {v : V(G) // v ≠ v₀} {v : V(G) // v ≠ v₀} R :=
    (o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val)
  have hrow0 : ∀ j : {v : V(G) // v ≠ v₀}, (∑ v, c v • M v) j = 0 := fun j ↦ by
    let e : E(G) := (φ j).val
    have heS : e.val ∈ S := ⟨e, (φ j).property, rfl⟩
    have heLink : T.IsLink e.val (o.tail e).val (o.head e).val := ⟨heS, o.isLink e⟩
    have hreach_eq : T.Reachable u₀.val (o.tail e).val ↔ T.Reachable u₀.val (o.head e).val :=
      ⟨fun h ↦ h.trans heLink.reachable, fun h ↦ h.trans heLink.symm.reachable⟩
    have hsum_ind : ∀ w : V(G),
        (∑ v : {v : V(G) // v ≠ v₀}, if w = v.val then c v else 0) =
          if T.Reachable u₀.val w.val then (1 : R) else 0 := fun w ↦ by
      by_cases hwv : w = v₀
      · have hnot : ¬ T.Reachable u₀.val w.val := fun h ↦ hu₀ (hwv ▸ h.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        exact Finset.sum_eq_zero fun v _ ↦ by
          have hne : w ≠ v.val := fun h ↦ v.property (hwv ▸ h.symm)
          simp [hne]
      · let w' : {v : V(G) // v ≠ v₀} := ⟨w, hwv⟩
        rw [Finset.sum_eq_single w'
          (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hv)
          (fun hm ↦ absurd (Finset.mem_univ w') hm)]
        simp [w', c]
    have hcol_sum : ∑ v : {v : V(G) // v ≠ v₀}, c v * o.incidenceMatrix R v.val e =
        (∑ v : {v : V(G) // v ≠ v₀}, if o.tail e = v.val then c v else 0) -
          ∑ v : {v : V(G) // v ≠ v₀}, if o.head e = v.val then c v else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [o.incidenceMatrix_apply]
      by_cases ht : o.tail e = v.val <;> by_cases hh : o.head e = v.val <;> simp [ht, hh]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.submatrix_apply, id_eq,
      Orientation.reducedIncidenceMatrix_apply]
    rw [hcol_sum, hsum_ind (o.tail e), hsum_ind (o.head e), if_congr hreach_eq rfl rfl, sub_self]
  have hdet := Matrix.det_updateRow_sum M u₀' c
  have hupd : M.updateRow u₀' (∑ v, c v • M v) = M.updateRow u₀' 0 := by
    ext i j
    by_cases hi : i = u₀'
    · subst hi; simp [hrow0 j]
    · simp [Matrix.updateRow_ne hi]
  rw [hupd, Matrix.det_eq_zero_of_row_eq_zero u₀' (fun _ ↦ by simp), hcu₀, one_smul] at hdet
  exact hdet.symm

/-- **Kirchhoff's Multigraph Matrix–Tree Theorem** (deleted-row/column form): for any finite
multigraph `G`, commutative ring `R`, edge weights `x : β → R`, and root vertex `v₀ : V(G)`, the
determinant of the `(v₀, v₀)`-deleted principal submatrix of `G.weightedLapMatrix x` equals
`G.spanningTreeSum x`. -/
theorem det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum
    (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)] [CommRing R]
    (x : β → R) (v₀ : V(G)) :
    ((G.weightedLapMatrix x).submatrix
        (Subtype.val : {v : V(G) // v ≠ v₀} → V(G)) Subtype.val).det =
      G.spanningTreeSum x := by
  classical
  let o : G.Orientation := Orientation.ofEdgeEnds G
  have hsub_eq :
      (G.weightedLapMatrix x).submatrix (Subtype.val : {v : V(G) // v ≠ v₀} → V(G)) Subtype.val =
        o.reducedIncidenceMatrix v₀ R * Matrix.diagonal (fun e : E(G) ↦ x e.val) *
          (o.reducedIncidenceMatrix v₀ R)ᵀ := by
    rw [← o.incidenceMatrix_mul_diagonal_mul_transpose x]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Orientation.reducedIncidenceMatrix_apply]
  rw [hsub_eq, det_mul_diagonal_mul_transpose]
  let k : ℕ := Fintype.card {v : V(G) // v ≠ v₀}
  have hk : k = Fintype.card V(G) - 1 := by
    rw [show k = Fintype.card {v : V(G) // v ≠ v₀} from rfl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hstep :
      (∑ s ∈ (Finset.univ : Finset E(G)).powersetCard k,
        if hs : s.card = k then
          let φ : {v : V(G) // v ≠ v₀} ≃ s := Fintype.equivOfCardEq (by simp [hs, k])
          (∏ e ∈ s, x e.val) *
            (((o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val)).det) ^ 2
        else 0) =
      ∑ s ∈ ((Finset.univ : Finset E(G)).powersetCard k).filter
          (fun s : Finset E(G) ↦ (G.restrict (Subtype.val '' (s : Set E(G)))).IsTree),
        ∏ e ∈ s, x e.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    simp only [hscard, ↓reduceDIte]
    let φ : {v : V(G) // v ≠ v₀} ≃ s := Fintype.equivOfCardEq (by simp [hscard, k])
    let S : Set β := Subtype.val '' (s : Set E(G))
    let T : Graph α β := G.restrict S
    have hSsub : S ⊆ E(G) := by rintro _ ⟨e, _, rfl⟩; exact e.property
    have hTE : E(T) = S := by rw [edgeSet_restrict, inter_eq_right.mpr hSsub]
    have hTV : V(T) = V(G) := vertexSet_restrict G S
    have _ : Finite V(T) := by rw [hTV]; infer_instance
    have _ : Finite E(T) := by rw [hTE]; exact (Set.Finite.image _ s.finite_toSet).to_subtype
    let _ : Fintype V(T) := Fintype.ofFinite V(T)
    by_cases hTree : T.IsTree
    · let rootT : V(T) := ⟨v₀.val, by rw [hTV]; exact v₀.property⟩
      let vEquiv : {v : V(G) // v ≠ v₀} ≃ {v : V(T) // v ≠ rootT} :=
        { toFun := fun v ↦
            ⟨⟨v.val.val, by rw [hTV]; exact v.val.property⟩,
              fun h ↦ v.property (Subtype.ext (congrArg Subtype.val h))⟩
          invFun := fun v ↦
            ⟨⟨v.val.val, by rw [← hTV]; exact v.val.property⟩,
              fun h ↦ v.property (Subtype.ext (congrArg Subtype.val h))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eT : {v : V(T) // v ≠ rootT} ≃ E(T) :=
        { toFun := fun v ↦
            ⟨(φ (vEquiv.symm v)).val.val, by
              rw [hTE]
              exact ⟨(φ (vEquiv.symm v)).val, (φ (vEquiv.symm v)).property, rfl⟩⟩
          invFun := fun f ↦
            vEquiv (φ.symm ⟨⟨f.val, hSsub (hTE ▸ f.property)⟩, by
              obtain ⟨e', he', heq⟩ := show f.val ∈ S from hTE ▸ f.property
              exact (Subtype.ext heq.symm : (⟨f.val, hSsub (hTE ▸ f.property)⟩ : E(G)) = e') ▸ he'⟩)
          left_inv := fun v ↦ by
            dsimp only
            have heq : (⟨⟨(φ (vEquiv.symm v)).val.val, _⟩, _⟩ : s) = φ (vEquiv.symm v) :=
              Subtype.ext (Subtype.ext rfl)
            rw [heq, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          right_inv := fun f ↦ Subtype.ext (by simp) }
      have hsub_mat :
          (o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val) =
            (((o.restrict restrict_le).reducedIncidenceMatrix rootT R).submatrix id eT).submatrix
              vEquiv vEquiv := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq,
          o.reducedIncidenceMatrix_restrict_apply restrict_le rootT]
        rfl
      have hdet_eq :
          ((o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val)).det =
            (((o.restrict restrict_le).reducedIncidenceMatrix rootT R).submatrix id eT).det := by
        rw [hsub_mat]
        exact Matrix.det_submatrix_equiv_self vEquiv _
      have hpm := (o.restrict restrict_le).det_reducedIncidenceMatrix_eq_one_or_neg_one
        (R := R) hTree rootT eT
      have hsq :
          (((o.reducedIncidenceMatrix v₀ R).submatrix id (fun i ↦ (φ i).val)).det) ^ 2 = 1 := by
        rw [hdet_eq]
        rcases hpm with h1 | h1 <;> simp [h1]
      rw [hsq, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd hTree h]
    · have hnc : ¬ T.Connected := fun hconn ↦ by
        apply hTree
        rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
        refine ⟨hconn, ?_⟩
        rw [hTV, hTE, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
          hscard, hk, Set.ncard_eq_toFinset_card' V(G), Set.toFinset_card]
        have hpos : 0 < Fintype.card V(G) := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hzero := det_reducedIncidence_eq_zero_of_not_connected (R := R) o v₀ φ hnc
      rw [hzero, sq, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hTree]
  rw [hstep, spanningTreeSum_def]
  refine Finset.sum_bij (fun s _ ↦ G.restrict (Subtype.val '' (s : Set E(G)))) ?_ ?_ ?_ ?_
  · intro s hs
    exact (G.mem_spanningTreeFinset).mpr
      ((isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, (Finset.mem_filter.mp hs).2⟩)
  · intro s₁ _ s₂ _ hEq
    have hE : ∀ t : Finset E(G),
        E(G.restrict (Subtype.val '' (t : Set E(G)))) = Subtype.val '' (t : Set E(G)) := fun t ↦ by
      rw [edgeSet_restrict, inter_eq_right.mpr (by rintro _ ⟨e, _, rfl⟩; exact e.property)]
    have hIm : (Subtype.val '' (s₁ : Set E(G))) = Subtype.val '' (s₂ : Set E(G)) :=
      (hE s₁).symm.trans ((congrArg edgeSet hEq).trans (hE s₂))
    ext e
    simpa [Subtype.val_injective] using
      show e.val ∈ Subtype.val '' (s₁ : Set E(G)) ↔
          e.val ∈ Subtype.val '' (s₂ : Set E(G)) by rw [hIm]
  · intro T hT
    have hTst := G.mem_spanningTreeFinset.mp hT
    let s : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(T)
    have hIm : Subtype.val '' (s : Set E(G)) = E(T) := by
      ext e
      exact ⟨by rintro ⟨_, he', rfl⟩; exact (Finset.mem_filter.mp he').2,
        fun he ↦ ⟨⟨e, hTst.le.edgeSet_mono he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩⟩
    have _ : Finite V(T) := by rw [hTst.vertexSet_eq]; infer_instance
    have hcard_eq := hTst.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    have hscard : s.card = k := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, hIm]
      rw [hTst.vertexSet_eq, Set.ncard_eq_toFinset_card' V(G), Set.toFinset_card] at hcard_eq
      omega
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩, by
      rw [hIm, restrict_edgeSet_eq_of_isSpanningSubgraph hTst.isSpanningSubgraph]
      exact hTst.isTree⟩, ?_⟩
    rw [hIm]
    exact restrict_edgeSet_eq_of_isSpanningSubgraph hTst.isSpanningSubgraph
  · intro s _
    have hS : Subtype.val '' (s : Set E(G)) ⊆ E(G) := by rintro _ ⟨e, _, rfl⟩; exact e.property
    rw [edgeSet_restrict, inter_eq_right.mpr hS, finprod_mem_image Subtype.val_injective.injOn,
      finprod_mem_coe_finset]

/-- **Kirchhoff's Multigraph Matrix–Tree Theorem** (principal-minor form): deleting any single
vertex `v₀ : V(G)` from `G.weightedLapMatrix x` gives `G.spanningTreeSum x`. -/
theorem principalMinor_compl_singleton_weightedLapMatrix_eq_spanningTreeSum
    (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)] [CommRing R]
    (x : β → R) (v₀ : V(G)) :
    (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) = G.spanningTreeSum x := by
  rw [Matrix.principalMinor_def]
  let e : ↥({v₀}ᶜ : Finset V(G)) ≃ {v : V(G) // v ≠ v₀} :=
    { toFun := fun v ↦ ⟨v.val, Finset.notMem_singleton.mp (Finset.mem_compl.mp v.property)⟩
      invFun := fun v ↦ ⟨v.val, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr v.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum G x v₀,
    ← Matrix.det_submatrix_equiv_self e.symm, Matrix.submatrix_submatrix]
  rfl

end KirchhoffMatrixTree

/-! ### Vertex-Subset Contraction and Minor–Contraction Identity -/

section ContractVerts

variable {α : Type u} {β : Type v} {R : Type w}

/-- Contract a vertex subset `W : Set α` in `G : Graph α β` to a single vertex `none : Option α`,
preserving `E(G)` and mapping each `v ∉ W` injectively to `some v`. -/
noncomputable def contractVerts (G : Graph α β) (W : Set α) : Graph (Option α) β :=
  G.map fun v ↦ @ite (Option α) (v ∈ W) (Classical.propDecidable _) none (some v)

/-- Definitional expansion of `Graph.contractVerts`. -/
theorem contractVerts_def (G : Graph α β) (W : Set α) :
    G.contractVerts W =
      G.map fun v ↦ @ite (Option α) (v ∈ W) (Classical.propDecidable _) none (some v) := by
  rw [contractVerts]

/-- The vertex set of `G.contractVerts W`. -/
theorem vertexSet_contractVerts (G : Graph α β) (W : Set α) :
    V(G.contractVerts W) =
      (fun v ↦ @ite (Option α) (v ∈ W) (Classical.propDecidable _) none (some v)) '' V(G) := by
  rw [contractVerts_def, vertexSet_map]

/-- The edge set of `G.contractVerts W` coincides with `E(G)`. -/
@[simp]
theorem edgeSet_contractVerts (G : Graph α β) (W : Set α) : E(G.contractVerts W) = E(G) := by
  rw [contractVerts_def, edgeSet_map]

/-- Finiteness of `V(G.contractVerts W)` inherited from `Finite V(G)`. -/
instance instFiniteVertexSetContractVerts (G : Graph α β) (W : Set α) [Finite V(G)] :
    Finite V(G.contractVerts W) := by
  rw [vertexSet_contractVerts]
  exact (Set.toFinite V(G)).image _

/-- Finiteness of `E(G.contractVerts W)` inherited from `Finite E(G)`. -/
instance instFiniteEdgeSetContractVerts (G : Graph α β) (W : Set α) [Finite E(G)] :
    Finite E(G.contractVerts W) := by
  rw [edgeSet_contractVerts]
  infer_instance

/-- The collapsed vertex `none` lies in `V(G.contractVerts W)` iff `V(G) ∩ W` is nonempty. -/
@[simp]
theorem none_mem_vertexSet_contractVerts_iff (G : Graph α β) (W : Set α) :
    none ∈ V(G.contractVerts W) ↔ (V(G) ∩ W).Nonempty := by
  classical
  rw [vertexSet_contractVerts]
  constructor
  · rintro ⟨v, hvG, hv⟩
    by_cases hvW : v ∈ W <;> [exact ⟨v, hvG, hvW⟩; simp [hvW] at hv]
  · rintro ⟨v, hvG, hvW⟩
    exact ⟨v, hvG, by simp [hvW]⟩

/-- An uncontracted vertex `some v` lies in `V(G.contractVerts W)` iff `v ∈ V(G)` and `v ∉ W`. -/
@[simp]
theorem some_mem_vertexSet_contractVerts_iff (G : Graph α β) (W : Set α) (v : α) :
    some v ∈ V(G.contractVerts W) ↔ v ∈ V(G) ∧ v ∉ W := by
  classical
  rw [vertexSet_contractVerts]
  constructor
  · rintro ⟨x, hxG, hx⟩
    by_cases hxW : x ∈ W
    · simp [hxW] at hx
    · simp only [hxW, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      exact ⟨hxG, hxW⟩
  · rintro ⟨hvG, hvW⟩
    exact ⟨v, hvG, by simp [hvW]⟩

/-- Incidence characterization for `G.contractVerts W`. -/
theorem contractVerts_isLink (G : Graph α β) (W : Set α) (e : β) (u v : Option α) :
    (G.contractVerts W).IsLink e u v ↔
      ∃ x y, G.IsLink e x y ∧
        @ite (Option α) (x ∈ W) (Classical.propDecidable _) none (some x) = u ∧
        @ite (Option α) (y ∈ W) (Classical.propDecidable _) none (some y) = v := by
  rw [contractVerts_def, map_isLink]
  rfl

/-- Links between two uncontracted vertices `some x` and `some y` in `G.contractVerts W`. -/
@[simp]
theorem contractVerts_isLink_some_some (G : Graph α β) (W : Set α) (e : β) (x y : α) :
    (G.contractVerts W).IsLink e (some x) (some y) ↔ x ∉ W ∧ y ∉ W ∧ G.IsLink e x y := by
  classical
  rw [contractVerts_isLink]
  refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by
    by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;> simp_all,
    fun ⟨hx, hy, hxy⟩ ↦ ⟨x, y, hxy, by simp [hx], by simp [hy]⟩⟩

/-- Links between an uncontracted vertex `some x` and the collapsed vertex `none`. -/
@[simp]
theorem contractVerts_isLink_some_none (G : Graph α β) (W : Set α) (e : β) (x : α) :
    (G.contractVerts W).IsLink e (some x) none ↔ x ∉ W ∧ ∃ y ∈ W, G.IsLink e x y := by
  classical
  rw [contractVerts_isLink]
  refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_,
    fun ⟨hx, y, hyW, hxy⟩ ↦ ⟨x, y, hxy, by simp [hx], by simp [hyW]⟩⟩
  by_cases haW : a ∈ W
  · simp [haW] at ha
  · simp only [haW, ↓reduceIte, Option.some.injEq] at ha; subst ha
    by_cases hbW : b ∈ W <;> [exact ⟨haW, b, hbW, hab⟩; simp [hbW] at hb]

/-- Links forming loops at the collapsed vertex `none` in `G.contractVerts W`. -/
theorem contractVerts_isLink_none_none (G : Graph α β) (W : Set α) (e : β) :
    (G.contractVerts W).IsLink e none none ↔ ∃ x ∈ W, ∃ y ∈ W, G.IsLink e x y := by
  classical
  rw [contractVerts_isLink]
  refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_,
    fun ⟨x, hxW, y, hyW, hxy⟩ ↦ ⟨x, y, hxy, by simp [hxW], by simp [hyW]⟩⟩
  by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;>
    first | exact ⟨a, haW, b, hbW, hab⟩ | simp_all

/-- Vertex-subset contraction preserves connectedness. -/
theorem Connected.contractVerts {G : Graph α β} (hG : G.Connected) (W : Set α) :
    (G.contractVerts W).Connected := by
  classical
  let f : α → Option α := fun v ↦ @ite (Option α) (v ∈ W) (Classical.propDecidable _) none (some v)
  have hmap : G.contractVerts W = G.map f := contractVerts_def G W
  have hwalk : ∀ {a b : α}, G.Walk a b → a ∈ V(G) → (G.map f).Reachable (f a) (f b) := by
    intro a b p ha
    induction p with
    | nil => exact Reachable.refl (by rw [vertexSet_map]; exact ⟨_, ha, rfl⟩)
    | @cons x y z e hxy p' ih => exact (IsLink.map f hxy).reachable.trans (ih hxy.right_mem)
  rw [hmap, connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  refine ⟨⟨f x₀, by rw [vertexSet_map]; exact ⟨x₀, hx₀, rfl⟩⟩, fun u v hu hv ↦ ?_⟩
  rw [vertexSet_map] at hu hv
  rcases hu with ⟨a, ha, rfl⟩
  rcases hv with ⟨b, hb, rfl⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable ha hb)
  exact hwalk p ha

/-- Contracting the empty vertex set yields a multigraph isomorphic to `G`. -/
@[nolint defsWithUnderscore]
noncomputable def contractVerts_empty_iso (G : Graph α β) : Iso (G.contractVerts ∅) G where
  vertexEquiv :=
    { toFun := fun u ↦ match hu : u.val with
        | some a => ⟨a, by
            have h := u.property; rw [hu, some_mem_vertexSet_contractVerts_iff] at h; exact h.1⟩
        | none => False.elim (by have h := u.property; simp [hu] at h)
      invFun := fun v ↦ ⟨some v.val, by simp [v.property]⟩
      left_inv := fun ⟨u, hu⟩ ↦ by rcases u with _ | a <;> [simp at hu; rfl]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv := setCastEquiv (G.edgeSet_contractVerts ∅)
  map_isLink_iff := fun e x y ↦ by
    rcases x with ⟨_ | a, ha⟩ <;> [simp at ha;
      rcases y with ⟨_ | b, hb⟩ <;> [simp at hb; simp [setCastEquiv]]]

/-- `Graph.contractVerts_empty_iso` preserves underlying edge labels. -/
@[simp]
theorem contractVerts_empty_iso_edgeEquiv_val (G : Graph α β) (e : E(G.contractVerts ∅)) :
    (G.contractVerts_empty_iso.edgeEquiv e : β) = (e : β) := by rfl

/-- Contracting a singleton vertex set `{v₀}` yields a multigraph isomorphic to `G`. -/
@[nolint defsWithUnderscore]
noncomputable def contractVerts_singleton_iso (G : Graph α β) (v₀ : α) :
    Iso (G.contractVerts {v₀}) G where
  vertexEquiv :=
    { toFun := fun u ↦ ⟨Option.getD u.val v₀, by
        rcases u with ⟨_ | a, ha⟩
        · simp only [none_mem_vertexSet_contractVerts_iff] at ha
          rcases ha with ⟨x, hx, rfl⟩; exact hx
        · simp only [some_mem_vertexSet_contractVerts_iff] at ha; exact ha.1⟩
      invFun := fun v ↦ ⟨@ite (Option α) (v.val =
          v₀) (Classical.propDecidable _) none (some v.val), by
        classical
        by_cases hv : v.val = v₀
        · simp only [hv, ↓reduceIte, none_mem_vertexSet_contractVerts_iff, inter_singleton_nonempty]
          exact hv ▸ v.property
        · simp [hv, v.property]⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        classical
        rcases u with _ | a
        · simp
        · simp only [some_mem_vertexSet_contractVerts_iff, mem_singleton_iff] at hu
          simp [hu.2]
      right_inv := fun ⟨v, _⟩ ↦ by classical by_cases hv : v = v₀ <;> simp [hv] }
  edgeEquiv := setCastEquiv (G.edgeSet_contractVerts {v₀})
  map_isLink_iff := fun e x y ↦ by
    rcases x with ⟨_ | a, ha⟩ <;> rcases y with ⟨_ | b, hb⟩
    · simp only [Equiv.coe_fn_mk, Option.getD_none, setCastEquiv,
        contractVerts_isLink_none_none, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨v₀, rfl, v₀, rfl, h⟩, by rintro ⟨_, rfl, _, rfl, h⟩; exact h⟩
    · simp only [some_mem_vertexSet_contractVerts_iff, mem_singleton_iff] at hb
      simp only [Equiv.coe_fn_mk, Option.getD_none, Option.getD_some, setCastEquiv]
      rw [G.isLink_comm]
      conv_rhs => rw [isLink_comm, contractVerts_isLink_some_none]
      simp only [mem_singleton_iff, and_iff_right hb.2]
      exact ⟨fun h ↦ ⟨v₀, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
    · simp only [some_mem_vertexSet_contractVerts_iff, mem_singleton_iff] at ha
      simp only [Equiv.coe_fn_mk, Option.getD_some, Option.getD_none, setCastEquiv,
        contractVerts_isLink_some_none, mem_singleton_iff, exists_eq_left, and_iff_right ha.2]
    · simp only [some_mem_vertexSet_contractVerts_iff, mem_singleton_iff] at ha hb
      simp [ha.2, hb.2, setCastEquiv]

/-- `Graph.contractVerts_singleton_iso` preserves underlying edge labels. -/
@[simp]
theorem contractVerts_singleton_iso_edgeEquiv_val (G : Graph α β) (v₀ : α)
    (e : E(G.contractVerts {v₀})) :
    ((G.contractVerts_singleton_iso v₀).edgeEquiv e : β) = (e : β) := by rfl

/-- Contracting the empty vertex set does not change the spanning-tree sum. -/
@[simp]
theorem spanningTreeSum_contractVerts_empty (G : Graph α β) [Finite E(G)] [CommRing R]
    (x : β → R) : (G.contractVerts ∅).spanningTreeSum x = G.spanningTreeSum x :=
  spanningTreeSum_iso (G.contractVerts_empty_iso) fun _ ↦ rfl

/-- Contracting a singleton vertex set does not change the spanning-tree sum. -/
@[simp]
theorem spanningTreeSum_contractVerts_singleton (G : Graph α β) [Finite E(G)] [CommRing R]
    (v₀ : α) (x : β → R) : (G.contractVerts {v₀}).spanningTreeSum x = G.spanningTreeSum x :=
  spanningTreeSum_iso (G.contractVerts_singleton_iso v₀) fun _ ↦ rfl

/-- If `W` is disjoint from `V(G)`, then `G.contractVerts W` has the same number of vertices as
`G`. -/
theorem ncard_vertexSet_contractVerts_of_disjoint {G : Graph α β} {W : Set α}
    (hdisj : Disjoint V(G) W) : V(G.contractVerts W).ncard = V(G).ncard := by
  classical
  have hEq : V(G.contractVerts W) = Option.some '' V(G) := by
    rw [vertexSet_contractVerts]
    refine image_congr fun v hv ↦ ?_
    simp [disjoint_left.mp hdisj hv]
  rw [hEq, Set.ncard_image_of_injective _ (Option.some_injective α)]

/-- If `V(G) ∩ W` is nonempty and `V(G)` is finite, then `G.contractVerts W` has
`(V(G) \ W).ncard + 1` vertices. -/
theorem ncard_vertexSet_contractVerts_of_inter_nonempty {G : Graph α β} [Finite V(G)] {W : Set α}
    (hne : (V(G) ∩ W).Nonempty) :
    V(G.contractVerts W).ncard = (V(G) \ W).ncard + 1 := by
  rcases hne with ⟨x₀, hx₀G, hx₀W⟩
  have hEq : V(G.contractVerts W) = insert none (Option.some '' (V(G) \ W)) := by
    ext u
    rcases u with _ | a
    · exact iff_of_true ((G.none_mem_vertexSet_contractVerts_iff W).mpr ⟨x₀, hx₀G, hx₀W⟩)
        (mem_insert _ _)
    · simp
  have hnot : (none : Option α) ∉ Option.some '' (V(G) \ W) := by rintro ⟨_, -, h⟩; cases h
  have hfin : (Option.some '' (V(G) \ W)).Finite := ((Set.toFinite V(G)).sdiff).image _
  rw [hEq, Set.ncard_insert_of_notMem hnot hfin,
    Set.ncard_image_of_injective _ (Option.some_injective α)]

/-- **Principal-Minor Contraction Theorem**: for any finite multigraph `G`, commutative ring `R`,
edge weights `x : β → R`, and nonempty vertex subset `W : Finset V(G)`, the principal minor of
`G.weightedLapMatrix x` on `Wᶜ` equals the spanning-tree sum of the contracted multigraph
`G.contractVerts (Subtype.val '' (W : Set V(G)))`. -/
theorem principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts
    (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)] [CommRing R]
    (x : β → R) {W : Finset V(G)} (hW : W.Nonempty) :
    (G.weightedLapMatrix x).principalMinor Wᶜ =
      (G.contractVerts (Subtype.val '' (W : Set V(G)))).spanningTreeSum x := by
  classical
  let W₀ : Set α := Subtype.val '' (W : Set V(G))
  let H : Graph (Option α) β := G.contractVerts W₀
  obtain ⟨w₀, hw₀⟩ := hW
  have hnone : none ∈ V(H) :=
    (G.none_mem_vertexSet_contractVerts_iff W₀).mpr ⟨w₀.val, w₀.property, ⟨w₀, hw₀, rfl⟩⟩
  let v₀ : V(H) := ⟨none, hnone⟩
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  have hkirch := det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum H x v₀
  rw [← hkirch, Matrix.principalMinor_def]
  have hmem_iff : ∀ u : V(G), u.val ∈ W₀ ↔ u ∈ W := fun u ↦
    ⟨by rintro ⟨w, hw, heq⟩; exact (Subtype.ext heq) ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  let ψ : ↥Wᶜ ≃ {u : V(H) // u ≠ v₀} :=
    { toFun := fun u ↦
        ⟨⟨some u.val.val, (some_mem_vertexSet_contractVerts_iff G W₀ u.val.val).mpr
          ⟨u.val.property, fun hu ↦ (Finset.mem_compl.mp u.property) ((hmem_iff u.val).mp hu)⟩⟩,
         fun h ↦ by cases (congrArg Subtype.val h)⟩
      invFun := fun z ↦ match hz : z.val.val with
        | none => False.elim (z.property (Subtype.ext hz))
        | some a =>
          have ha : a ∈ V(G) ∧ a ∉ W₀ := by
            have hz' := z.val.property
            rw [hz, some_mem_vertexSet_contractVerts_iff] at hz'
            exact hz'
          ⟨⟨a, ha.1⟩, Finset.mem_compl.mpr fun hm ↦ ha.2 ⟨⟨a, ha.1⟩, hm, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun z ↦ by
        rcases z with ⟨⟨_ | a, ha⟩, hne⟩
        · exact False.elim (hne (Subtype.ext rfl))
        · rfl }
  let heEquiv : E(G) ≃ E(H) :=
    { toFun := fun e ↦ ⟨e.val, by rw [G.edgeSet_contractVerts]; exact e.property⟩
      invFun := fun e ↦ ⟨e.val, by rw [← G.edgeSet_contractVerts W₀]; exact e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmat :
      (G.weightedLapMatrix x).submatrix (Subtype.val : ↥Wᶜ → V(G)) Subtype.val =
        ((H.weightedLapMatrix x).submatrix
            (Subtype.val : {u : V(H) // u ≠ v₀} → V(H)) Subtype.val).submatrix ψ ψ := by
    ext u v
    simp only [Matrix.submatrix_apply]
    have hψu : (ψ u).val.val = some u.val.val := rfl
    have hψv : (ψ v).val.val = some v.val.val := rfl
    have huW : u.val.val ∉ W₀ := fun hm ↦ (Finset.mem_compl.mp u.property) ((hmem_iff u.val).mp hm)
    have hvW : v.val.val ∉ W₀ := fun hm ↦ (Finset.mem_compl.mp v.property) ((hmem_iff v.val).mp hm)
    by_cases huv : u = v
    · subst huv
      rw [G.weightedLapMatrix_apply_same x u.val, H.weightedLapMatrix_apply_same x (ψ u).val]
      refine Fintype.sum_equiv heEquiv _ _ fun e ↦ ?_
      have heval : (heEquiv e).val = e.val := rfl
      rw [heval]
      refine if_congr ?_ rfl rfl
      rw [hψu]
      constructor
      · rintro ⟨w, hwu, hlink⟩
        refine ⟨if w ∈ W₀ then none else some w, ?_, ?_⟩
        · by_cases hwW : w ∈ W₀ <;> simp [hwW, hwu]
        · rw [contractVerts_isLink]
          exact ⟨u.val.val, w, hlink, ite_eq_right_iff.mpr fun h ↦ absurd h huW, rfl⟩
      · rintro ⟨z, hzu, hlink⟩
        rw [contractVerts_isLink] at hlink
        rcases hlink with ⟨a, b, hab, ha, hb⟩
        by_cases haW : a ∈ W₀
        · simp [haW] at ha
        · simp only [haW, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          refine ⟨b, fun hba ↦ hzu ?_, hab⟩
          rw [← hb, hba, ite_eq_right_iff.mpr fun h ↦ absurd h huW]
    · have huv' : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
      have hψne : (ψ u).val ≠ (ψ v).val := fun h ↦
        huv' (Subtype.ext (Option.some.inj (congrArg Subtype.val h)))
      rw [G.weightedLapMatrix_apply_of_ne x huv', H.weightedLapMatrix_apply_of_ne x hψne]
      congr 1
      refine Fintype.sum_equiv heEquiv _ _ fun e ↦ ?_
      have heval : (heEquiv e).val = e.val := rfl
      rw [heval]
      refine if_congr ?_ rfl rfl
      rw [hψu, hψv]
      exact Iff.trans (Iff.intro (fun h ↦ ⟨huW, hvW, h⟩) fun ⟨_, _, h⟩ ↦ h)
        (contractVerts_isLink_some_some G W₀ e.val u.val.val v.val.val).symm
  rw [hmat, Matrix.det_submatrix_equiv_self ψ]

end ContractVerts

/-! ### Concrete Multigraph Witnesses over `ℤ` and `ZMod 3` -/

section Witnesses

private def bananaLoopGraph : Graph (Fin 2) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => x = 0 ∧ y = 0
  isLink_symm e _ := ⟨fun _ _ h ↦ by fin_cases e <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    fin_cases e <;> first | exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, 0, ⟨rfl, rfl⟩⟩,
    fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private theorem bananaLoop_vertexSet : V(bananaLoopGraph) = Set.univ := by rw [bananaLoopGraph]

private theorem bananaLoop_edgeSet : E(bananaLoopGraph) = Set.univ := by rw [bananaLoopGraph]

private theorem bananaLoop_mem_v (x : Fin 2) : x ∈ V(bananaLoopGraph) :=
  bananaLoop_vertexSet ▸ Set.mem_univ x

private theorem bananaLoop_mem_e (e : Fin 3) : e ∈ E(bananaLoopGraph) :=
  bananaLoop_edgeSet ▸ Set.mem_univ e

private instance : Fintype V(bananaLoopGraph) :=
  Fintype.ofEquiv (Fin 2)
    ((Equiv.Set.univ (Fin 2)).symm.trans (setCastEquiv bananaLoop_vertexSet.symm))

private instance : Fintype E(bananaLoopGraph) :=
  Fintype.ofEquiv (Fin 3)
    ((Equiv.Set.univ (Fin 3)).symm.trans (setCastEquiv bananaLoop_edgeSet.symm))

private def bananaEdgeEquiv : E(bananaLoopGraph) ≃ Fin 3 :=
  (setCastEquiv bananaLoop_edgeSet).trans (Equiv.Set.univ (Fin 3))

private theorem bananaLoop_sum_edges {R : Type*} [CommRing R] (f : Fin 3 → R) :
    (∑ e : E(bananaLoopGraph), f e.val) = f 0 + f 1 + f 2 := by
  rw [Fintype.sum_equiv bananaEdgeEquiv (fun e ↦ f e.val) f fun _ ↦ rfl, Fin.sum_univ_three]

private theorem bananaLoop_isNonloopAt_two (u : Fin 2) : ¬ bananaLoopGraph.IsNonloopAt 2 u := by
  rintro ⟨w, hwu, h⟩; exact hwu (h.2.trans h.1.symm)

private theorem bananaLoop_isNonloopAt_one (e : Fin 3) :
    bananaLoopGraph.IsNonloopAt e 1 ↔ e = 0 ∨ e = 1 := by
  fin_cases e
  · exact iff_of_true ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inl rfl)
  · exact iff_of_true ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inr rfl)
  · exact iff_of_false (bananaLoop_isNonloopAt_two 1) (by decide)

private theorem bananaLoop_minor_0 {R : Type*} [CommRing R] (x : Fin 3 → R) :
    let v₀ : V(bananaLoopGraph) := ⟨0, bananaLoop_mem_v 0⟩
    (bananaLoopGraph.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(bananaLoopGraph)) =
      x 0 + x 1 := by
  classical
  intro v₀
  let huniq : Unique ↥({v₀}ᶜ : Finset V(bananaLoopGraph)) :=
    { default := ⟨⟨1, bananaLoop_mem_v 1⟩,
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (by decide))⟩
      uniq := fun ⟨⟨a, _⟩, ha⟩ ↦ by
        fin_cases a
        · exact False.elim (Finset.mem_compl.mp ha (Finset.mem_singleton_self v₀))
        · rfl }
  rw [Matrix.principalMinor_def, @Matrix.det_unique _ _ _ huniq]
  simp only [Matrix.submatrix_apply]
  change bananaLoopGraph.weightedLapMatrix x ⟨1, bananaLoop_mem_v 1⟩
      ⟨1, bananaLoop_mem_v 1⟩ = _
  rw [weightedLapMatrix_apply_same]; dsimp only
  rw [bananaLoop_sum_edges (fun e ↦
    @ite R (bananaLoopGraph.IsNonloopAt e 1) (Classical.propDecidable _) (x e) 0)]
  simp [bananaLoop_isNonloopAt_one]

/-- Concrete matrix–tree and vertex-contraction witness on the 2-vertex banana with two parallel
edges and one loop over `ℤ`, verifying `principalMinor Wᶜ = spanningTreeSum (G / W)` for
`W = {0}` and `W = {0, 1} = Finset.univ`, together with loop invariance. -/
theorem witness_banana_loop_matrixTree_int (w₀ w₁ c₁ c₂ : ℤ) :
    ∃ (G : Graph (Fin 2) (Fin 3)) (_ : Fintype V(G)) (_ : DecidableEq V(G)) (_ : Fintype E(G))
      (v₀ v₁ : V(G)),
      v₀ ≠ v₁ ∧ (∃ e ∈ E(G), G.IsLoopAt e v₀.val) ∧
      let x : Fin 3 → ℤ := ![w₀, w₁, c₁]
      let y : Fin 3 → ℤ := ![w₀, w₁, c₂]
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) = w₀ + w₁ ∧
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' (({v₀} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' ((Finset.univ : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) = 1 ∧
      G.spanningTreeSum x = G.spanningTreeSum y := by
  let G := bananaLoopGraph
  let v₀ : V(G) := ⟨0, bananaLoop_mem_v 0⟩
  let v₁ : V(G) := ⟨1, bananaLoop_mem_v 1⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, v₀, v₁, by decide,
    ⟨2, bananaLoop_mem_e 2, ⟨rfl, rfl⟩⟩, ?_⟩
  dsimp only
  exact ⟨bananaLoop_minor_0 ![w₀, w₁, c₁],
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts
      ![w₀, w₁, c₁] (Finset.singleton_nonempty v₀),
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts
      ![w₀, w₁, c₁] ⟨v₀, Finset.mem_univ v₀⟩,
    by rw [Finset.compl_univ, Matrix.principalMinor_empty],
    G.spanningTreeSum_eq_of_nonloop_eq fun e u hu ↦ by
      fin_cases e <;> first | rfl | exact absurd hu (bananaLoop_isNonloopAt_two u)⟩

/-- Concrete matrix–tree and vertex-contraction witness on the 2-vertex banana with two parallel
edges and one loop over `ZMod 3`. -/
theorem witness_banana_loop_matrixTree_zmod3 :
    ∃ (G : Graph (Fin 2) (Fin 3)) (_ : Fintype V(G)) (_ : DecidableEq V(G)) (_ : Fintype E(G))
      (v₀ : V(G)),
      V(G).Nontrivial ∧ (∃ e ∈ E(G), G.IsLoopAt e v₀.val) ∧
      let x : Fin 3 → ZMod 3 := ![2, 2, 1]
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) = 1 ∧
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' (({v₀} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' ((Finset.univ : Finset V(G)) : Set V(G)))).spanningTreeSum x := by
  let G := bananaLoopGraph
  let v₀ : V(G) := ⟨0, bananaLoop_mem_v 0⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, v₀,
    ⟨0, bananaLoop_mem_v 0, 1, bananaLoop_mem_v 1, by decide⟩,
    ⟨2, bananaLoop_mem_e 2, ⟨rfl, rfl⟩⟩, ?_⟩
  dsimp only
  exact ⟨by rw [bananaLoop_minor_0]; decide,
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts
      (![2, 2, 1] : Fin 3 → ZMod 3) (Finset.singleton_nonempty v₀),
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts
      (![2, 2, 1] : Fin 3 → ZMod 3) ⟨v₀, Finset.mem_univ v₀⟩⟩

private def triangleParallelLoopGraph : Graph (Fin 3) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 3 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
    | 4 => x = 1 ∧ y = 1
  isLink_symm e _ := ⟨fun _ _ h ↦ by fin_cases e <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    fin_cases e <;> first
      | exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, 1, ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private theorem triangleParallelLoop_vertexSet :
    V(triangleParallelLoopGraph) = Set.univ := by rw [triangleParallelLoopGraph]

private theorem triangleParallelLoop_edgeSet :
    E(triangleParallelLoopGraph) = Set.univ := by rw [triangleParallelLoopGraph]

private theorem triangleParallelLoop_mem_v (x : Fin 3) : x ∈ V(triangleParallelLoopGraph) :=
  triangleParallelLoop_vertexSet ▸ Set.mem_univ x

private theorem triangleParallelLoop_mem_e (e : Fin 5) : e ∈ E(triangleParallelLoopGraph) :=
  triangleParallelLoop_edgeSet ▸ Set.mem_univ e

private instance : Fintype V(triangleParallelLoopGraph) :=
  Fintype.ofEquiv (Fin 3)
    ((Equiv.Set.univ (Fin 3)).symm.trans (setCastEquiv triangleParallelLoop_vertexSet.symm))

private instance : Fintype E(triangleParallelLoopGraph) :=
  Fintype.ofEquiv (Fin 5)
    ((Equiv.Set.univ (Fin 5)).symm.trans (setCastEquiv triangleParallelLoop_edgeSet.symm))

private def triangleEdgeEquiv : E(triangleParallelLoopGraph) ≃ Fin 5 :=
  (setCastEquiv triangleParallelLoop_edgeSet).trans (Equiv.Set.univ (Fin 5))

private theorem triangleLoop_sum_edges {R : Type*} [CommRing R] (f : Fin 5 → R) :
    (∑ e : E(triangleParallelLoopGraph), f e.val) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fintype.sum_equiv triangleEdgeEquiv (fun e ↦ f e.val) f fun _ ↦ rfl, Fin.sum_univ_five]

private theorem triangleParallelLoop_isNonloopAt_four (u : Fin 3) :
    ¬ triangleParallelLoopGraph.IsNonloopAt 4 u := by
  rintro ⟨w, hwu, h⟩; exact hwu (h.2.trans h.1.symm)

private theorem triangleParallelLoop_isNonloopAt_one (e : Fin 5) :
    triangleParallelLoopGraph.IsNonloopAt e 1 ↔ e = 0 ∨ e = 1 ∨ e = 2 := by
  fin_cases e
  · exact iff_of_true ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inl rfl)
  · exact iff_of_true ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inr (Or.inl rfl))
  · exact iff_of_true ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩ (Or.inr (Or.inr rfl))
  · exact iff_of_false (by rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> exact absurd h (by decide))
      (by decide)
  · exact iff_of_false (triangleParallelLoop_isNonloopAt_four 1) (by decide)

private theorem triangleParallelLoop_isNonloopAt_two (e : Fin 5) :
    triangleParallelLoopGraph.IsNonloopAt e 2 ↔ e = 2 ∨ e = 3 := by
  fin_cases e
  · exact iff_of_false (by rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> exact absurd h (by decide))
      (by decide)
  · exact iff_of_false (by rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> exact absurd h (by decide))
      (by decide)
  · exact iff_of_true ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inl rfl)
  · exact iff_of_true ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ (Or.inr rfl)
  · exact iff_of_false (triangleParallelLoop_isNonloopAt_four 2) (by decide)

private theorem triangleParallelLoop_isLink_1_2 (e : Fin 5) :
    triangleParallelLoopGraph.IsLink e 1 2 ↔ e = 2 := by
  fin_cases e <;> simp [triangleParallelLoopGraph]

private theorem triangleParallelLoop_laplacian_entries {R : Type*} [CommRing R] (x : Fin 5 → R) :
    let v₁ : V(triangleParallelLoopGraph) := ⟨1, triangleParallelLoop_mem_v 1⟩
    let v₂ : V(triangleParallelLoopGraph) := ⟨2, triangleParallelLoop_mem_v 2⟩
    triangleParallelLoopGraph.weightedLapMatrix x v₁ v₁ = x 0 + x 1 + x 2 ∧
    triangleParallelLoopGraph.weightedLapMatrix x v₁ v₂ = -x 2 ∧
    triangleParallelLoopGraph.weightedLapMatrix x v₂ v₁ = -x 2 ∧
    triangleParallelLoopGraph.weightedLapMatrix x v₂ v₂ = x 2 + x 3 := by
  classical
  intro v₁ v₂
  have h11 : triangleParallelLoopGraph.weightedLapMatrix x v₁ v₁ = x 0 + x 1 + x 2 := by
    rw [weightedLapMatrix_apply_same]; dsimp only [v₁]
    rw [triangleLoop_sum_edges (fun e ↦
      @ite R (triangleParallelLoopGraph.IsNonloopAt e 1) (Classical.propDecidable _) (x e) 0)]
    simp [triangleParallelLoop_isNonloopAt_one]
  have h12 : triangleParallelLoopGraph.weightedLapMatrix x v₁ v₂ = -x 2 := by
    rw [weightedLapMatrix_apply_of_ne _ x (by decide : v₁ ≠ v₂)]; dsimp only [v₁, v₂]
    rw [triangleLoop_sum_edges (fun e ↦
      @ite R (triangleParallelLoopGraph.IsLink e 1 2) (Classical.propDecidable _) (x e) 0)]
    simp [triangleParallelLoop_isLink_1_2]
  have h21 : triangleParallelLoopGraph.weightedLapMatrix x v₂ v₁ = -x 2 := by
    rw [show triangleParallelLoopGraph.weightedLapMatrix x v₂ v₁ =
        (triangleParallelLoopGraph.weightedLapMatrix x)ᵀ v₁ v₂ from rfl,
      (triangleParallelLoopGraph.isSymm_weightedLapMatrix x).eq]
    exact h12
  have h22 : triangleParallelLoopGraph.weightedLapMatrix x v₂ v₂ = x 2 + x 3 := by
    rw [weightedLapMatrix_apply_same]; dsimp only [v₂]
    rw [triangleLoop_sum_edges (fun e ↦
      @ite R (triangleParallelLoopGraph.IsNonloopAt e 2) (Classical.propDecidable _) (x e) 0)]
    simp [triangleParallelLoop_isNonloopAt_two]
  exact ⟨h11, h12, h21, h22⟩

private theorem triangleParallelLoop_minor_0 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    let v₀ : V(triangleParallelLoopGraph) := ⟨0, triangleParallelLoop_mem_v 0⟩
    (triangleParallelLoopGraph.weightedLapMatrix x).principalMinor
        ({v₀}ᶜ : Finset V(triangleParallelLoopGraph)) =
      (x 0 + x 1) * (x 2 + x 3) + x 2 * x 3 := by
  intro v₀
  let v₁ : V(triangleParallelLoopGraph) := ⟨1, triangleParallelLoop_mem_v 1⟩
  let v₂ : V(triangleParallelLoopGraph) := ⟨2, triangleParallelLoop_mem_v 2⟩
  let φ : Fin 2 ≃ ↥({v₀}ᶜ : Finset V(triangleParallelLoopGraph)) :=
    { toFun := fun i ↦ if i = 0 then
          ⟨v₁, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (by decide))⟩
        else ⟨v₂, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (by decide))⟩
      invFun := fun v ↦ if v.val.val = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, _⟩, ha⟩ ↦ by
        fin_cases a
        · exact False.elim (Finset.mem_compl.mp ha (Finset.mem_singleton_self v₀))
        · rfl
        · rfl }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self φ, Matrix.det_fin_two]
  obtain ⟨h11, h12, h21, h22⟩ := triangleParallelLoop_laplacian_entries x
  simp only [Matrix.submatrix_apply, Fin.isValue]
  change triangleParallelLoopGraph.weightedLapMatrix x v₁ v₁ *
      triangleParallelLoopGraph.weightedLapMatrix x v₂ v₂ -
    triangleParallelLoopGraph.weightedLapMatrix x v₁ v₂ *
      triangleParallelLoopGraph.weightedLapMatrix x v₂ v₁ = _
  rw [h11, h12, h21, h22]; ring

private theorem triangleParallelLoop_minor_01 {R : Type*} [CommRing R] (x : Fin 5 → R) :
    let v₀ : V(triangleParallelLoopGraph) := ⟨0, triangleParallelLoop_mem_v 0⟩
    let v₁ : V(triangleParallelLoopGraph) := ⟨1, triangleParallelLoop_mem_v 1⟩
    (triangleParallelLoopGraph.weightedLapMatrix x).principalMinor
        (({v₀, v₁} : Finset V(triangleParallelLoopGraph))ᶜ) = x 2 + x 3 := by
  intro v₀ v₁
  let huniq : Unique ↥(({v₀, v₁} : Finset V(triangleParallelLoopGraph))ᶜ) :=
    { default := ⟨⟨2, triangleParallelLoop_mem_v 2⟩, Finset.mem_compl.mpr (by decide)⟩
      uniq := fun ⟨⟨a, _⟩, ha⟩ ↦ by
        fin_cases a
        · exact False.elim (Finset.mem_compl.mp ha (Finset.mem_insert_self v₀ _))
        · exact False.elim (Finset.mem_compl.mp ha
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)))
        · rfl }
  rw [Matrix.principalMinor_def, @Matrix.det_unique _ _ _ huniq]
  exact (triangleParallelLoop_laplacian_entries x).2.2.2

/-- Concrete matrix–tree and vertex-contraction witness on the 3-vertex triangle with one parallel
edge and one loop over `ℤ`, verifying `principalMinor Wᶜ = spanningTreeSum (G / W)` for
`W = {0}`, `W = {0, 1}`, and `W = Finset.univ`, together with explicit closed-form minors and loop
invariance. -/
theorem witness_triangle_parallel_loop_matrixTree_int (w₀ w₁ w₂ w₃ c₁ c₂ : ℤ) :
    ∃ (G : Graph (Fin 3) (Fin 5)) (_ : Fintype V(G)) (_ : DecidableEq V(G)) (_ : Fintype E(G))
      (v₀ v₁ : V(G)),
      v₀ ≠ v₁ ∧ (∃ e ∈ E(G), G.IsLoopAt e v₁.val) ∧
      let x : Fin 5 → ℤ := ![w₀, w₁, w₂, w₃, c₁]
      let y : Fin 5 → ℤ := ![w₀, w₁, w₂, w₃, c₂]
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) =
        (w₀ + w₁) * (w₂ + w₃) + w₂ * w₃ ∧
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' (({v₀} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (({v₀, v₁} : Finset V(G))ᶜ) = w₂ + w₃ ∧
      (G.weightedLapMatrix x).principalMinor (({v₀, v₁} : Finset V(G))ᶜ) =
        (G.contractVerts
          (Subtype.val '' (({v₀, v₁} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' ((Finset.univ : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      G.spanningTreeSum x = G.spanningTreeSum y := by
  let G := triangleParallelLoopGraph
  let v₀ : V(G) := ⟨0, triangleParallelLoop_mem_v 0⟩
  let v₁ : V(G) := ⟨1, triangleParallelLoop_mem_v 1⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, v₀, v₁, by decide,
    ⟨4, triangleParallelLoop_mem_e 4, ⟨rfl, rfl⟩⟩, ?_⟩
  dsimp only
  let x : Fin 5 → ℤ := ![w₀, w₁, w₂, w₃, c₁]
  exact ⟨triangleParallelLoop_minor_0 x,
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      (Finset.singleton_nonempty v₀),
    triangleParallelLoop_minor_01 x,
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      (Finset.insert_nonempty v₀ {v₁}),
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      ⟨v₀, Finset.mem_univ v₀⟩,
    G.spanningTreeSum_eq_of_nonloop_eq fun e u hu ↦ by
      fin_cases e <;> first | rfl | exact absurd hu (triangleParallelLoop_isNonloopAt_four u)⟩

/-- Concrete matrix–tree and vertex-contraction witness on the 3-vertex triangle with one parallel
edge and one loop over `ZMod 3`, illustrating non-vanishing `{0}`-minor (`2`) and modular
vanishing of the `{0, 1}`-contracted minor (`2 + 1 = 0`). -/
theorem witness_triangle_parallel_loop_matrixTree_zmod3 :
    ∃ (G : Graph (Fin 3) (Fin 5)) (_ : Fintype V(G)) (_ : DecidableEq V(G)) (_ : Fintype E(G))
      (v₀ v₁ : V(G)),
      v₀ ≠ v₁ ∧ (∃ e ∈ E(G), G.IsLoopAt e v₁.val) ∧
      let x : Fin 5 → ZMod 3 := ![1, 1, 2, 1, 2]
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) = 2 ∧
      (G.weightedLapMatrix x).principalMinor ({v₀}ᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' (({v₀} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (({v₀, v₁} : Finset V(G))ᶜ) = 0 ∧
      (G.weightedLapMatrix x).principalMinor (({v₀, v₁} : Finset V(G))ᶜ) =
        (G.contractVerts
          (Subtype.val '' (({v₀, v₁} : Finset V(G)) : Set V(G)))).spanningTreeSum x ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) = 1 ∧
      (G.weightedLapMatrix x).principalMinor (Finset.univᶜ : Finset V(G)) =
        (G.contractVerts
          (Subtype.val '' ((Finset.univ : Finset V(G)) : Set V(G)))).spanningTreeSum x := by
  let G := triangleParallelLoopGraph
  let v₀ : V(G) := ⟨0, triangleParallelLoop_mem_v 0⟩
  let v₁ : V(G) := ⟨1, triangleParallelLoop_mem_v 1⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, v₀, v₁, by decide,
    ⟨4, triangleParallelLoop_mem_e 4, ⟨rfl, rfl⟩⟩, ?_⟩
  dsimp only
  let x : Fin 5 → ZMod 3 := ![1, 1, 2, 1, 2]
  exact ⟨by rw [triangleParallelLoop_minor_0 x]; decide,
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      (Finset.singleton_nonempty v₀),
    by rw [triangleParallelLoop_minor_01 x]; decide,
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      (Finset.insert_nonempty v₀ {v₁}),
    by rw [Finset.compl_univ, Matrix.principalMinor_empty],
    G.principalMinor_compl_weightedLapMatrix_eq_spanningTreeSum_contractVerts x
      ⟨v₀, Finset.mem_univ v₀⟩⟩

end Witnesses

end Graph
