/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.PendantPaths
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Distance Matrix Determinants, Cut-Vertex Gluing, and Pendant Recurrences

This module develops the determinant theory of graph distance matrices `SimpleGraph.distanceMatrix`
under cut-vertex wedge gluings, bridge-to-pendant reductions, pendant-vertex attachments,
pendant-path recurrences, and four-row linear relations.

## Main declarations

- **Cut-vertex wedge gluing (`SimpleGraph`)**: `wedgeGraph`, `wedgeGraph_def`,
  `wedgeGraph_adj_inl_inl`, `wedgeGraph_adj_inr_inr`, `wedgeGraph_adj_inl_inr`,
  `wedgeGraph_adj_inr_inl`, `instDecidableRelWedgeGraphAdj`, `wedgeGraphInlEmb`,
  `wedgeGraphInlEmb_apply`, `wedgeGraphInrEmb`, `wedgeGraphInrEmb_apply_self`,
  `wedgeGraphInrEmb_apply_ne`, `Connected.wedgeGraph`, `card_edgeFinset_wedgeGraph`,
  `Connected.dist_wedgeGraph_inl_inl`, `Connected.dist_wedgeGraph_inr_inr`,
  `Connected.dist_wedgeGraph_inl_inr`, `Connected.dist_wedgeGraph_inr_inl`.
- **Bridge-join connectedness and distances (`SimpleGraph`)**: `Connected.bridgeJoin`,
  `card_edgeFinset_bridgeJoin`, `Connected.dist_bridgeJoin_inl_inl`,
  `Connected.dist_bridgeJoin_inr_inr`, `Connected.dist_bridgeJoin_inl_inr`,
  `Connected.dist_bridgeJoin_inr_inl`.
- **Distance-matrix determinant transformations (`SimpleGraph`)**:
  `Iso.det_distanceMatrix_eq`, `det_distanceMatrix_attachPendantPaths_one_eq`,
  `det_distanceMatrix_attachPendantPaths_one_indep`, `det_distanceMatrix_bridgeJoin_eq`,
  `det_distanceMatrix_attachPendantPaths_add_two`, `det_fromBlocks_wedge_zero`,
  `det_fromBlocks_wedge_pendant`, `det_eq_zero_of_four_rows_relation`.

## References

* Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu, *On the determinant of the distance matrix of a
  bicyclic graph*, arXiv:1308.2281 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 0. Shared Lipschitz Distance Lower-Bound Helper -/

section DistHelpers

private lemma natAbs_sub_le_walk_length' {W : Type*} {H : SimpleGraph W} (f : W → ℤ)
    (hf : ∀ a b, H.Adj a b → (f a - f b).natAbs ≤ 1) :
    ∀ {x y : W} (w : H.Walk x y), (f x - f y).natAbs ≤ w.length
  | _, _, .nil => by simp
  | x, z, @Walk.cons _ _ _ y _ hxy rest => by
      have h1 := hf x y hxy
      have h2 := natAbs_sub_le_walk_length' f hf rest
      have htri : (f x - f z).natAbs ≤ (f x - f y).natAbs + (f y - f z).natAbs := by
        have hsum : f x - f z = (f x - f y) + (f y - f z) := by ring
        rw [hsum]
        exact Int.natAbs_add_le _ _
      simp only [Walk.length_cons]
      omega

private lemma natAbs_sub_le_dist' {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (f : W → ℤ)
    (hf : ∀ a b, H.Adj a b → (f a - f b).natAbs ≤ 1) (x y : W) :
    (f x - f y).natAbs ≤ H.dist x y := by
  obtain ⟨w, hw⟩ := hH.exists_walk_length_eq_dist x y
  rw [← hw]
  exact natAbs_sub_le_walk_length' f hf w

end DistHelpers

/-! ### 1. Cut-Vertex Wedge Gluing and Metric Decomposition -/

section WedgeGraph

variable {V₁ V₂ : Type*}

/-- The cut-vertex wedge graph `G₁ ∨_{(v₁, v₂)} G₂` on `V₁ ⊕ {w : V₂ // w ≠ v₂}` obtained by
identifying `v₁ : V₁` with `v₂ : V₂`. -/
def wedgeGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ v₂}) where
  Adj
  | .inl a₁, .inl a₂ => G₁.Adj a₁ a₂
  | .inr b₁, .inr b₂ => G₂.Adj b₁.val b₂.val
  | .inl a, .inr b => a = v₁ ∧ G₂.Adj v₂ b.val
  | .inr b, .inl a => a = v₁ ∧ G₂.Adj v₂ b.val
  symm := ⟨by
    rintro (a₁ | b₁) (a₂ | b₂) h <;> simp_all [G₁.adj_comm, G₂.adj_comm]⟩
  loopless := ⟨by rintro (a | b) h <;> simp_all⟩

theorem wedgeGraph_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    (wedgeGraph G₁ G₂ v₁ v₂).Adj = fun
      | .inl a₁, .inl a₂ => G₁.Adj a₁ a₂
      | .inr b₁, .inr b₂ => G₂.Adj b₁.val b₂.val
      | .inl a, .inr b => a = v₁ ∧ G₂.Adj v₂ b.val
      | .inr b, .inl a => a = v₁ ∧ G₂.Adj v₂ b.val := rfl

@[simp, grind =] theorem wedgeGraph_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (wedgeGraph G₁ G₂ v₁ v₂).Adj (.inl a₁) (.inl a₂) ↔ G₁.Adj a₁ a₂ := Iff.rfl

@[simp, grind =] theorem wedgeGraph_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b₁ b₂ : {w : V₂ // w ≠ v₂}) :
    (wedgeGraph G₁ G₂ v₁ v₂).Adj (.inr b₁) (.inr b₂) ↔ G₂.Adj b₁.val b₂.val := Iff.rfl

@[simp, grind =] theorem wedgeGraph_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) (b : {w : V₂ // w ≠ v₂}) :
    (wedgeGraph G₁ G₂ v₁ v₂).Adj (.inl a) (.inr b) ↔ a = v₁ ∧ G₂.Adj v₂ b.val := Iff.rfl

@[simp, grind =] theorem wedgeGraph_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : {w : V₂ // w ≠ v₂}) (a : V₁) :
    (wedgeGraph G₁ G₂ v₁ v₂).Adj (.inr b) (.inl a) ↔ a = v₁ ∧ G₂.Adj v₂ b.val := Iff.rfl

/-- Decidability of adjacency in `wedgeGraph G₁ G₂ v₁ v₂`. -/
instance instDecidableRelWedgeGraphAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableEq V₁] :
    DecidableRel (wedgeGraph G₁ G₂ v₁ v₂).Adj
  | .inl a₁, .inl a₂ => inferInstanceAs (Decidable (G₁.Adj a₁ a₂))
  | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (G₂.Adj b₁.val b₂.val))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = v₁ ∧ G₂.Adj v₂ b.val))
  | .inr b, .inl a => inferInstanceAs (Decidable (a = v₁ ∧ G₂.Adj v₂ b.val))

/-- Canonical induced embedding of `G₁` into `wedgeGraph G₁ G₂ v₁ v₂`. -/
def wedgeGraphInlEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁ ↪g wedgeGraph G₁ G₂ v₁ v₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp] theorem wedgeGraphInlEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    wedgeGraphInlEmb G₁ G₂ v₁ v₂ a = .inl a := rfl

/-- Canonical induced embedding of `G₂` into `wedgeGraph G₁ G₂ v₁ v₂`, sending `v₂` to `.inl v₁`.
-/
def wedgeGraphInrEmb [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) : G₂ ↪g wedgeGraph G₁ G₂ v₁ v₂ where
  toFun b := if h : b = v₂ then .inl v₁ else .inr ⟨b, h⟩
  inj' x y h := by
    dsimp only at h
    by_cases hx : x = v₂ <;> by_cases hy : y = v₂
    · exact hx.trans hy.symm
    · simp [hx, hy] at h
    · simp [hx, hy] at h
    · simp only [hx, hy, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h; exact h
  map_rel_iff' {x y} := by
    by_cases hx : x = v₂ <;> by_cases hy : y = v₂ <;> simp [hx, hy, G₂.adj_comm]

@[simp] theorem wedgeGraphInrEmb_apply_self [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    wedgeGraphInrEmb G₁ G₂ v₁ v₂ v₂ = .inl v₁ := dite_eq_left rfl

@[simp] theorem wedgeGraphInrEmb_apply_ne [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) (b : {w : V₂ // w ≠ v₂}) :
    wedgeGraphInrEmb G₁ G₂ v₁ v₂ b.val = .inr b := by
  exact (dite_eq_right b.property).trans rfl

/-- Wedging two connected graphs at single vertices yields a connected graph. -/
theorem Connected.wedgeGraph {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) :
    (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Connected := by
  classical
  have : Nonempty (V₁ ⊕ {w : V₂ // w ≠ v₂}) := ⟨.inl v₁⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z, (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Reachable (.inl v₁) z := by
    rintro (a | b)
    · exact (h₁ v₁ a).map (wedgeGraphInlEmb G₁ G₂ v₁ v₂).toHom
    · have hr := (h₂ v₂ b.val).map (wedgeGraphInrEmb G₁ G₂ v₁ v₂).toHom
      simpa using hr
  exact (hreach x).symm.trans (hreach y)

/-- Edge count of `wedgeGraph G₁ G₂ v₁ v₂`. -/
theorem card_edgeFinset_wedgeGraph [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) :
    (wedgeGraph G₁ G₂ v₁ v₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  classical
  have h1 := (wedgeGraph G₁ G₂ v₁ v₂).sum_degrees_eq_twice_card_edges
  have hG₁ := G₁.sum_degrees_eq_twice_card_edges
  have hG₂ := G₂.sum_degrees_eq_twice_card_edges
  let W := wedgeGraph G₁ G₂ v₁ v₂
  have hdeg_inl : ∀ a : V₁,
      W.degree (.inl a) = G₁.degree a + if a = v₁ then G₂.degree v₂ else 0 := fun a ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    by_cases hav : a = v₁
    · subst hav; simp only [↓reduceIte]
      have hset : W.neighborFinset (.inl a) =
          (G₁.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ((G₂.neighborFinset v₂).attach.map
            ⟨fun x ↦ Sum.inr ⟨x.val, (G₂.ne_of_adj
                ((G₂.mem_neighborFinset v₂ x.val).mp x.property)).symm⟩,
              fun x y h ↦ Subtype.ext (congrArg
                (fun z : V₁ ⊕ {w : V₂ // w ≠ v₂} ↦ match z with | .inl _ => v₂ | .inr w => w.val)
                h)⟩) := by
        ext (x | y)
        · simp [W, mem_neighborFinset]
        · simp only [W, mem_neighborFinset, wedgeGraph_adj_inl_inr, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            Finset.mem_attach, Subtype.exists, false_or]
          exact ⟨fun h ↦ ⟨y.val, h, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ by cases hzy; exact hz⟩
      rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
        Finset.card_attach, ← card_neighborFinset_eq_degree]
      rw [Finset.disjoint_left]; simp
    · simp only [hav, ↓reduceIte, add_zero]
      have hset : W.neighborFinset (.inl a) =
          (G₁.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (x | y) <;> simp [W, mem_neighborFinset, hav]
      rw [hset, Finset.card_map]
  have hdeg_inr : ∀ b : {w : V₂ // w ≠ v₂},
      W.degree (.inr b) = G₂.degree b.val := fun b ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun x _ ↦ match x with | .inl _ => v₂ | .inr y => y.val)
      (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_) (fun z hz ↦ ?_)
    · rcases x with a | y
      · simp only [W, mem_neighborFinset, wedgeGraph_adj_inr_inl] at hx
        exact (G₂.mem_neighborFinset _ _).mpr hx.2.symm
      · simp only [W, mem_neighborFinset, wedgeGraph_adj_inr_inr] at hx
        exact (G₂.mem_neighborFinset _ _).mpr hx
    · rcases x with a₁ | y₁ <;> rcases y with a₂ | y₂ <;>
        simp only [W, mem_neighborFinset, wedgeGraph_adj_inr_inl, wedgeGraph_adj_inr_inr] at hx hy
      · rw [hx.1, hy.1]
      · exfalso; exact y₂.property h.symm
      · exfalso; exact y₁.property h
      · exact congrArg Sum.inr (Subtype.ext h)
    · rw [mem_neighborFinset] at hz
      by_cases hzv : z = v₂
      · subst hzv; exact ⟨.inl v₁, by simp [W, mem_neighborFinset, hz.symm], rfl⟩
      · exact ⟨.inr ⟨z, hzv⟩, by simp [W, mem_neighborFinset, hz], rfl⟩
  rw [Fintype.sum_sum_type] at h1
  have hs1 : (∑ a : V₁, W.degree (.inl a)) = (∑ a : V₁, G₁.degree a) + G₂.degree v₂ := by
    simp_rw [hdeg_inl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs2 : (∑ b : {w : V₂ // w ≠ v₂}, W.degree (.inr b)) =
      ∑ w ∈ Finset.univ.erase v₂, G₂.degree w := by
    simp_rw [hdeg_inr]
    exact (Finset.sum_subtype (Finset.univ.erase v₂) (fun w ↦ by simp)
      (fun w ↦ G₂.degree w)).symm
  have hsG₂ : G₂.degree v₂ + ∑ w ∈ Finset.univ.erase v₂, G₂.degree w = ∑ w : V₂, G₂.degree w :=
    Finset.add_sum_erase Finset.univ (fun w ↦ G₂.degree w) (Finset.mem_univ v₂)
  dsimp only [W] at hs1 hs2
  omega

/-- Shortest-path distance between two left vertices in `wedgeGraph G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_wedgeGraph_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist (.inl a₁) (.inl a₂) = G₁.dist a₁ a₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := h₁.exists_walk_length_eq_dist a₁ a₂
    have hle := (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist_le
      (w.map (wedgeGraphInlEmb G₁ G₂ v₁ v₂).toHom)
    rw [Walk.length_map, hw] at hle
    exact hle
  · let f : V₁ ⊕ {w : V₂ // w ≠ v₂} → ℤ
      | .inl a => (G₁.dist a₁ a : ℤ)
      | .inr _ => (G₁.dist a₁ v₁ : ℤ)
    have hlip : ∀ x y, (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [wedgeGraph_adj_inl_inl, wedgeGraph_adj_inr_inr,
        wedgeGraph_adj_inl_inr, wedgeGraph_adj_inr_inl] at h
      · have d1 := h₁.dist_triangle (u := a₁) (v := x₂) (w := x₁)
        have d2 := h₁.dist_triangle (u := a₁) (v := x₁) (w := x₂)
        have e1 : G₁.dist x₁ x₂ = 1 := G₁.dist_eq_one_iff_adj.mpr h
        have e2 : G₁.dist x₂ x₁ = 1 := G₁.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
      · obtain ⟨rfl, _⟩ := h; dsimp only [f]; omega
      · obtain ⟨rfl, _⟩ := h; dsimp only [f]; omega
      · dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.wedgeGraph h₂ v₁ v₂) f hlip (.inl a₁) (.inl a₂)
    dsimp only [f] at hlb; rw [G₁.dist_self] at hlb; omega

/-- Shortest-path distance between two right vertices in `wedgeGraph G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_wedgeGraph_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂)
    (b₁ b₂ : {w : V₂ // w ≠ v₂}) :
    (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist (.inr b₁) (.inr b₂) = G₂.dist b₁.val b₂.val := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := h₂.exists_walk_length_eq_dist b₁.val b₂.val
    have hle := (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist_le
      ((w.map (wedgeGraphInrEmb G₁ G₂ v₁ v₂).toHom).copy
        (wedgeGraphInrEmb_apply_ne G₁ G₂ v₁ v₂ b₁)
        (wedgeGraphInrEmb_apply_ne G₁ G₂ v₁ v₂ b₂))
    rw [Walk.length_copy, Walk.length_map, hw] at hle
    exact hle
  · let f : V₁ ⊕ {w : V₂ // w ≠ v₂} → ℤ
      | .inl _ => (G₂.dist b₁.val v₂ : ℤ)
      | .inr b => (G₂.dist b₁.val b.val : ℤ)
    have hlip : ∀ x y, (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [wedgeGraph_adj_inl_inl, wedgeGraph_adj_inr_inr,
        wedgeGraph_adj_inl_inr, wedgeGraph_adj_inr_inl] at h
      · dsimp only [f]; omega
      · obtain ⟨rfl, hvb⟩ := h
        have d1 := h₂.dist_triangle (u := b₁.val) (v := y₂.val) (w := v₂)
        have d2 := h₂.dist_triangle (u := b₁.val) (v := v₂) (w := y₂.val)
        have e1 : G₂.dist v₂ y₂.val = 1 := G₂.dist_eq_one_iff_adj.mpr hvb
        have e2 : G₂.dist y₂.val v₂ = 1 := G₂.dist_eq_one_iff_adj.mpr hvb.symm
        dsimp only [f]; omega
      · obtain ⟨rfl, hvb⟩ := h
        have d1 := h₂.dist_triangle (u := b₁.val) (v := y₁.val) (w := v₂)
        have d2 := h₂.dist_triangle (u := b₁.val) (v := v₂) (w := y₁.val)
        have e1 : G₂.dist v₂ y₁.val = 1 := G₂.dist_eq_one_iff_adj.mpr hvb
        have e2 : G₂.dist y₁.val v₂ = 1 := G₂.dist_eq_one_iff_adj.mpr hvb.symm
        dsimp only [f]; omega
      · have d1 := h₂.dist_triangle (u := b₁.val) (v := y₂.val) (w := y₁.val)
        have d2 := h₂.dist_triangle (u := b₁.val) (v := y₁.val) (w := y₂.val)
        have e1 : G₂.dist y₁.val y₂.val = 1 := G₂.dist_eq_one_iff_adj.mpr h
        have e2 : G₂.dist y₂.val y₁.val = 1 := G₂.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.wedgeGraph h₂ v₁ v₂) f hlip (.inr b₁) (.inr b₂)
    dsimp only [f] at hlb; rw [G₂.dist_self] at hlb; omega

/-- Shortest-path distance between a left vertex and a right vertex in `wedgeGraph G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_wedgeGraph_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂)
    (a : V₁) (b : {w : V₂ // w ≠ v₂}) :
    (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist (.inl a) (.inr b) =
      G₁.dist a v₁ + G₂.dist v₂ b.val := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨w₁, hw₁⟩ := h₁.exists_walk_length_eq_dist a v₁
    obtain ⟨w₂, hw₂⟩ := h₂.exists_walk_length_eq_dist v₂ b.val
    let p₁ : (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Walk (.inl a) (.inl v₁) :=
      w₁.map (wedgeGraphInlEmb G₁ G₂ v₁ v₂).toHom
    let p₂ : (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Walk (.inl v₁) (.inr b) :=
      (w₂.map (wedgeGraphInrEmb G₁ G₂ v₁ v₂).toHom).copy
        (wedgeGraphInrEmb_apply_self G₁ G₂ v₁ v₂)
        (wedgeGraphInrEmb_apply_ne G₁ G₂ v₁ v₂ b)
    have hp₁ : p₁.length = G₁.dist a v₁ := (Walk.length_map _ _).trans hw₁
    have hp₂ : p₂.length = G₂.dist v₂ b.val := by
      dsimp only [p₂]; rw [Walk.length_copy, Walk.length_map, hw₂]
    have hle := (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist_le (p₁.append p₂)
    rw [Walk.length_append, hp₁, hp₂] at hle
    exact hle
  · let f : V₁ ⊕ {w : V₂ // w ≠ v₂} → ℤ
      | .inl x => -(G₁.dist x v₁ : ℤ)
      | .inr y => (G₂.dist v₂ y.val : ℤ)
    have hlip : ∀ x y, (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [wedgeGraph_adj_inl_inl, wedgeGraph_adj_inr_inr,
        wedgeGraph_adj_inl_inr, wedgeGraph_adj_inr_inl] at h
      · have d1 := h₁.dist_triangle (u := x₁) (v := x₂) (w := v₁)
        have d2 := h₁.dist_triangle (u := x₂) (v := x₁) (w := v₁)
        have e1 : G₁.dist x₁ x₂ = 1 := G₁.dist_eq_one_iff_adj.mpr h
        have e2 : G₁.dist x₂ x₁ = 1 := G₁.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
      · obtain ⟨rfl, hvb⟩ := h
        have e1 : G₂.dist v₂ y₂.val = 1 := G₂.dist_eq_one_iff_adj.mpr hvb
        dsimp only [f]; rw [G₁.dist_self, e1]; omega
      · obtain ⟨rfl, hvb⟩ := h
        have e1 : G₂.dist v₂ y₁.val = 1 := G₂.dist_eq_one_iff_adj.mpr hvb
        dsimp only [f]; rw [G₁.dist_self, e1]; omega
      · have d1 := h₂.dist_triangle (u := v₂) (v := y₂.val) (w := y₁.val)
        have d2 := h₂.dist_triangle (u := v₂) (v := y₁.val) (w := y₂.val)
        have e1 : G₂.dist y₁.val y₂.val = 1 := G₂.dist_eq_one_iff_adj.mpr h
        have e2 : G₂.dist y₂.val y₁.val = 1 := G₂.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.wedgeGraph h₂ v₁ v₂) f hlip (.inl a) (.inr b)
    dsimp only [f] at hlb; omega

/-- Shortest-path distance between a right vertex and a left vertex in `wedgeGraph G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_wedgeGraph_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂)
    (b : {w : V₂ // w ≠ v₂}) (a : V₁) :
    (SimpleGraph.wedgeGraph G₁ G₂ v₁ v₂).dist (.inr b) (.inl a) =
      G₁.dist a v₁ + G₂.dist v₂ b.val := by
  rw [SimpleGraph.dist_comm, h₁.dist_wedgeGraph_inl_inr h₂ v₁ v₂ a b]

end WedgeGraph

/-! ### 2. Bridge-Join Connectedness, Edge Count, and Metric Decomposition -/

section BridgeJoinMetric

variable {V₁ V₂ : Type*}

/-- Bridge-joining two connected graphs produces a connected graph. -/
theorem Connected.bridgeJoin {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) :
    (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Connected := by
  rw [bridgeJoin_def]
  exact h₁.sum_sup_edge h₂

/-- Edge count of `bridgeJoin G₁ G₂ v₁ v₂`. -/
theorem card_edgeFinset_bridgeJoin [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) :
    (bridgeJoin G₁ G₂ v₁ v₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card + 1 := by
  have h := (bridgeJoin G₁ G₂ v₁ v₂).sum_degrees_eq_twice_card_edges
  have h1 := G₁.sum_degrees_eq_twice_card_edges
  have h2 := G₂.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp_rw [degree_bridgeJoin_inl, degree_bridgeJoin_inr] at h
  have hs1 : (∑ x : V₁, if x = v₁ then G₁.degree x + 1 else G₁.degree x) =
      (∑ x : V₁, G₁.degree x) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁)]
    have heq : ∑ x ∈ Finset.univ.erase v₁,
        (if x = v₁ then G₁.degree x + 1 else G₁.degree x) =
        ∑ x ∈ Finset.univ.erase v₁, G₁.degree x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    simp only [↓reduceIte, heq]
    have hsum := Finset.add_sum_erase Finset.univ (fun x ↦ G₁.degree x) (Finset.mem_univ v₁)
    omega
  have hs2 : (∑ x : V₂, if x = v₂ then G₂.degree x + 1 else G₂.degree x) =
      (∑ x : V₂, G₂.degree x) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₂)]
    have heq : ∑ x ∈ Finset.univ.erase v₂,
        (if x = v₂ then G₂.degree x + 1 else G₂.degree x) =
        ∑ x ∈ Finset.univ.erase v₂, G₂.degree x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    simp only [↓reduceIte, heq]
    have hsum := Finset.add_sum_erase Finset.univ (fun x ↦ G₂.degree x) (Finset.mem_univ v₂)
    omega
  change (∑ x : V₁, (if x = v₁ then G₁.degree x + 1 else G₁.degree x)) +
      (∑ x : V₂, (if x = v₂ then G₂.degree x + 1 else G₂.degree x)) =
      2 * (bridgeJoin G₁ G₂ v₁ v₂).edgeFinset.card at h
  omega

private def bridgeJoinInlHom (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁ →g bridgeJoin G₁ G₂ v₁ v₂ :=
  ⟨Sum.inl, fun h ↦ (bridgeJoin_adj_inl_inl G₁ G₂ v₁ v₂ _ _).mpr h⟩

@[simp] private lemma bridgeJoinInlHom_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) : bridgeJoinInlHom G₁ G₂ v₁ v₂ a = .inl a := rfl

private def bridgeJoinInrHom (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₂ →g bridgeJoin G₁ G₂ v₁ v₂ :=
  ⟨Sum.inr, fun h ↦ (bridgeJoin_adj_inr_inr G₁ G₂ v₁ v₂ _ _).mpr h⟩

@[simp] private lemma bridgeJoinInrHom_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : V₂) : bridgeJoinInrHom G₁ G₂ v₁ v₂ b = .inr b := rfl

/-- Shortest-path distance between two left vertices in `bridgeJoin G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_bridgeJoin_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist (.inl a₁) (.inl a₂) = G₁.dist a₁ a₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := h₁.exists_walk_length_eq_dist a₁ a₂
    have hle := (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist_le (w.map (bridgeJoinInlHom G₁ G₂ v₁ v₂))
    rw [Walk.length_map, hw] at hle
    exact hle
  · let f : V₁ ⊕ V₂ → ℤ | .inl a => (G₁.dist a₁ a : ℤ) | .inr _ => (G₁.dist a₁ v₁ : ℤ)
    have hlip : ∀ x y, (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [bridgeJoin_adj_inl_inl, bridgeJoin_adj_inr_inr,
        bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl] at h
      · have d1 := h₁.dist_triangle (u := a₁) (v := x₂) (w := x₁)
        have d2 := h₁.dist_triangle (u := a₁) (v := x₁) (w := x₂)
        have e1 : G₁.dist x₁ x₂ = 1 := G₁.dist_eq_one_iff_adj.mpr h
        have e2 : G₁.dist x₂ x₁ = 1 := G₁.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; omega
      · dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.bridgeJoin h₂ v₁ v₂) f hlip (.inl a₁) (.inl a₂)
    dsimp only [f] at hlb; rw [G₁.dist_self] at hlb; omega

/-- Shortest-path distance between two right vertices in `bridgeJoin G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_bridgeJoin_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (b₁ b₂ : V₂) :
    (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist (.inr b₁) (.inr b₂) = G₂.dist b₁ b₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := h₂.exists_walk_length_eq_dist b₁ b₂
    have hle := (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist_le (w.map (bridgeJoinInrHom G₁ G₂ v₁ v₂))
    rw [Walk.length_map, hw] at hle
    exact hle
  · let f : V₁ ⊕ V₂ → ℤ | .inl _ => (G₂.dist b₁ v₂ : ℤ) | .inr b => (G₂.dist b₁ b : ℤ)
    have hlip : ∀ x y, (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [bridgeJoin_adj_inl_inl, bridgeJoin_adj_inr_inr,
        bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl] at h
      · dsimp only [f]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; omega
      · have d1 := h₂.dist_triangle (u := b₁) (v := y₂) (w := y₁)
        have d2 := h₂.dist_triangle (u := b₁) (v := y₁) (w := y₂)
        have e1 : G₂.dist y₁ y₂ = 1 := G₂.dist_eq_one_iff_adj.mpr h
        have e2 : G₂.dist y₂ y₁ = 1 := G₂.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.bridgeJoin h₂ v₁ v₂) f hlip (.inr b₁) (.inr b₂)
    dsimp only [f] at hlb; rw [G₂.dist_self] at hlb; omega

/-- Shortest-path distance between a left vertex and a right vertex in `bridgeJoin G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_bridgeJoin_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (a : V₁) (b : V₂) :
    (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist (.inl a) (.inr b) =
      G₁.dist a v₁ + 1 + G₂.dist v₂ b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w₁, hw₁⟩ := h₁.exists_walk_length_eq_dist a v₁
    obtain ⟨w₂, hw₂⟩ := h₂.exists_walk_length_eq_dist v₂ b
    have hbr : (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Adj (.inl v₁) (.inr v₂) := by simp
    let p₁ : (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Walk (.inl a) (.inl v₁) :=
      w₁.map (bridgeJoinInlHom G₁ G₂ v₁ v₂)
    let q₂ : (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Walk (.inr v₂) (.inr b) :=
      w₂.map (bridgeJoinInrHom G₁ G₂ v₁ v₂)
    let p₂ : (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Walk (.inl v₁) (.inr b) := Walk.cons hbr q₂
    have hp₁ : p₁.length = G₁.dist a v₁ := (Walk.length_map _ _).trans hw₁
    have hq₂ : q₂.length = G₂.dist v₂ b := (Walk.length_map _ _).trans hw₂
    have hp₂ : p₂.length = 1 + G₂.dist v₂ b := by
      dsimp only [p₂]; rw [Walk.length_cons, hq₂, add_comm]
    have hle := (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist_le (p₁.append p₂)
    rw [Walk.length_append, hp₁, hp₂] at hle
    omega
  · let f : V₁ ⊕ V₂ → ℤ
      | .inl x => -(G₁.dist x v₁ : ℤ)
      | .inr y => 1 + (G₂.dist v₂ y : ℤ)
    have hlip : ∀ x y, (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).Adj x y → (f x - f y).natAbs ≤ 1 := by
      rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [bridgeJoin_adj_inl_inl, bridgeJoin_adj_inr_inr,
        bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl] at h
      · have d1 := h₁.dist_triangle (u := x₁) (v := x₂) (w := v₁)
        have d2 := h₁.dist_triangle (u := x₂) (v := x₁) (w := v₁)
        have e1 : G₁.dist x₁ x₂ = 1 := G₁.dist_eq_one_iff_adj.mpr h
        have e2 : G₁.dist x₂ x₁ = 1 := G₁.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; rw [G₁.dist_self, G₂.dist_self]; omega
      · obtain ⟨rfl, rfl⟩ := h; dsimp only [f]; rw [G₁.dist_self, G₂.dist_self]; omega
      · have d1 := h₂.dist_triangle (u := v₂) (v := y₂) (w := y₁)
        have d2 := h₂.dist_triangle (u := v₂) (v := y₁) (w := y₂)
        have e1 : G₂.dist y₁ y₂ = 1 := G₂.dist_eq_one_iff_adj.mpr h
        have e2 : G₂.dist y₂ y₁ = 1 := G₂.dist_eq_one_iff_adj.mpr h.symm
        dsimp only [f]; omega
    have hlb := natAbs_sub_le_dist' (h₁.bridgeJoin h₂ v₁ v₂) f hlip (.inl a) (.inr b)
    dsimp only [f] at hlb; omega

/-- Shortest-path distance between a right vertex and a left vertex in `bridgeJoin G₁ G₂ v₁ v₂`. -/
@[simp] theorem Connected.dist_bridgeJoin_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (b : V₂) (a : V₁) :
    (SimpleGraph.bridgeJoin G₁ G₂ v₁ v₂).dist (.inr b) (.inl a) =
      G₁.dist a v₁ + 1 + G₂.dist v₂ b := by
  rw [SimpleGraph.dist_comm, h₁.dist_bridgeJoin_inl_inr h₂ v₁ v₂ a b]

end BridgeJoinMetric

/-! ### 3. Distance-Matrix Determinant Transformations -/

section DeterminantTransformations

/-- Graph isomorphisms preserve the determinant of `distanceMatrix R`. -/
theorem Iso.det_distanceMatrix_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (H.distanceMatrix R).det := by
  rw [← e.reindex_distanceMatrix R, Matrix.det_reindex_self]

private lemma det_congr_unitriangular_left {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (L_top : Matrix α α R) (hL : L_top.det = 1) (B : Matrix α β R)
    (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (Matrix.fromBlocks L_top B 0 (1 : Matrix β β R) * M *
      (Matrix.fromBlocks L_top B 0 (1 : Matrix β β R))ᵀ).det = M.det := by
  let P : Matrix (α ⊕ β) (α ⊕ β) R := Matrix.fromBlocks L_top B 0 1
  have hP : P.det = 1 := by
    dsimp only [P]
    rw [Matrix.det_fromBlocks_zero₂₁, hL, Matrix.det_one, mul_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one]

/-- Distance-matrix determinant of attaching a single pendant vertex to a connected graph `G`
at `u : V`, expressed as a bordered matrix independent of `u`. -/
theorem det_distanceMatrix_attachPendantPaths_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) (R : Type*) [CommRing R] :
    ((G.attachPendantPaths u 1 0).distanceMatrix R).det =
      (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R))
        (Matrix.of fun (_ : Unit) (_ : V) ↦ (1 : R))
        (Matrix.of fun (_ : V) (_ : Unit) ↦ (1 : R))
        (G.distanceMatrix R)).det := by
  classical
  let e : Unit ⊕ V ≃ V ⊕ Fin 1 ⊕ Fin 0 :=
    { toFun := Sum.elim (fun _ ↦ .inr (.inl 0)) Sum.inl
      invFun := Sum.elim Sum.inr (Sum.elim (fun _ ↦ .inl ()) Fin.elim0)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by
        rintro (v | ⟨i, hi⟩ | j)
        · rfl
        · obtain rfl : i = 0 := by omega
          rfl
        · exact Fin.elim0 j }
  let M : Matrix (Unit ⊕ V) (Unit ⊕ V) R :=
    ((G.attachPendantPaths u 1 0).distanceMatrix R).reindex e.symm e.symm
  have hM : M.det = ((G.attachPendantPaths u 1 0).distanceMatrix R).det :=
    Matrix.det_reindex_self _ _
  rw [← hM]
  let B : Matrix Unit V R := Matrix.of fun _ v ↦ if v = u then (-1 : R) else 0
  let P : Matrix (Unit ⊕ V) (Unit ⊕ V) R := Matrix.fromBlocks 1 B 0 1
  rw [← det_congr_unitriangular_left (1 : Matrix Unit Unit R) Matrix.det_one B M]
  have hM_blocks : M = Matrix.fromBlocks
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (0 : R))
      (Matrix.of fun (_ : Unit) v ↦ (G.dist v u : R) + 1)
      (Matrix.of fun v (_ : Unit) ↦ (G.dist v u : R) + 1)
      (G.distanceMatrix R) := by
    ext (x₁ | v₁) (x₂ | v₂)
    · simp [M, e]
    · simp [M, e, hG.dist_attachPendantPaths_inr_inl_inl]
    · simp [M, e, hG.dist_attachPendantPaths_inl_inr_inl]
    · simp [M, e, hG.dist_attachPendantPaths_inl_inl]
  change (P * M * Pᵀ).det = _
  rw [hM_blocks]
  have hPM : P * Matrix.fromBlocks
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (0 : R))
      (Matrix.of fun (_ : Unit) v ↦ (G.dist v u : R) + 1)
      (Matrix.of fun v (_ : Unit) ↦ (G.dist v u : R) + 1)
      (G.distanceMatrix R) =
      Matrix.fromBlocks
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : R))
        (Matrix.of fun (_ : Unit) (v : V) ↦ (1 : R))
        (Matrix.of fun v (_ : Unit) ↦ (G.dist v u : R) + 1)
        (G.distanceMatrix R) := by
    dsimp only [P]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> ext x y <;> simp [B, Matrix.mul_apply, G.dist_comm]
  have hPt : Pᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 Bᵀ 1 := by
    dsimp only [P]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_one]
  rw [hPM, hPt, Matrix.fromBlocks_multiply]
  congr 1
  congr 1 <;> ext x y <;> simp [B, Matrix.mul_apply, G.dist_comm]
  ring

/-- **Pendant-attachment vertex independence**: for any connected finite graph `G`
and any two vertices `u₁, u₂ : V`, attaching a single pendant vertex at `u₁` or `u₂` produces
distance matrices with the same determinant. -/
theorem det_distanceMatrix_attachPendantPaths_one_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u₁ u₂ : V) (R : Type*) [CommRing R] :
    ((G.attachPendantPaths u₁ 1 0).distanceMatrix R).det =
      ((G.attachPendantPaths u₂ 1 0).distanceMatrix R).det := by
  rw [det_distanceMatrix_attachPendantPaths_one_eq hG u₁ R,
    det_distanceMatrix_attachPendantPaths_one_eq hG u₂ R]

/-- **Bridge-to-wedge determinant identity**: bridging two connected finite graphs
`G₁` and `G₂` along an edge `v₁ ~ v₂` yields the same distance-matrix determinant as wedging `G₁`
and `G₂` at `(v₁, v₂)` and attaching one pendant vertex at the identified vertex `.inl v₁`. -/
theorem det_distanceMatrix_bridgeJoin_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (R : Type*) [CommRing R] :
    ((G₁.bridgeJoin G₂ v₁ v₂).distanceMatrix R).det =
      (((G₁.wedgeGraph G₂ v₁ v₂).attachPendantPaths (.inl v₁) 1 0).distanceMatrix R).det := by
  classical
  let γ := {a : V₁ // a ≠ v₁} ⊕ {b : V₂ // b ≠ v₂}
  let α := (Unit ⊕ Unit) ⊕ γ
  let e₁ : α ≃ V₁ ⊕ V₂ :=
    { toFun
      | .inl (.inl _) => .inl v₁
      | .inl (.inr _) => .inr v₂
      | .inr (.inl a) => .inl a.val
      | .inr (.inr b) => .inr b.val
      invFun
      | .inl a => if h : a = v₁ then .inl (.inl ()) else .inr (.inl ⟨a, h⟩)
      | .inr b => if h : b = v₂ then .inl (.inr ()) else .inr (.inr ⟨b, h⟩)
      left_inv := by
        rintro ((_ | _) | (a | b))
        · simp
        · simp
        · simp [a.property]
        · simp [b.property]
      right_inv := by
        rintro (a | b)
        · by_cases h : a = v₁ <;> simp [h]
        · by_cases h : b = v₂ <;> simp [h] }
  let e₂ : α ≃ (V₁ ⊕ {w : V₂ // w ≠ v₂}) ⊕ Fin 1 ⊕ Fin 0 :=
    { toFun
      | .inl (.inl _) => .inl (.inl v₁)
      | .inl (.inr _) => .inr (.inl 0)
      | .inr (.inl a) => .inl (.inl a.val)
      | .inr (.inr b) => .inl (.inr b)
      invFun
      | .inl (.inl a) => if h : a = v₁ then .inl (.inl ()) else .inr (.inl ⟨a, h⟩)
      | .inl (.inr b) => .inr (.inr b)
      | .inr (.inl _) => .inl (.inr ())
      | .inr (.inr j) => Fin.elim0 j
      left_inv := by
        rintro ((_ | _) | (a | b))
        · simp
        · rfl
        · simp [a.property]
        · rfl
      right_inv := by
        rintro ((a | b) | ⟨i, hi⟩ | j)
        · by_cases h : a = v₁ <;> simp [h]
        · rfl
        · obtain rfl : i = 0 := by omega
          rfl
        · exact Fin.elim0 j }
  let M₁ : Matrix α α R := ((G₁.bridgeJoin G₂ v₁ v₂).distanceMatrix R).reindex e₁.symm e₁.symm
  let M₂ : Matrix α α R :=
    (((G₁.wedgeGraph G₂ v₁ v₂).attachPendantPaths (.inl v₁) 1 0).distanceMatrix R).reindex
      e₂.symm e₂.symm
  rw [← Matrix.det_reindex_self e₁.symm, ← Matrix.det_reindex_self e₂.symm]
  change M₁.det = M₂.det
  let B₁ : Matrix γ (Unit ⊕ Unit) R := Matrix.of fun
    | .inl _, .inl _ => -1
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => -1
  let B₂ : Matrix γ (Unit ⊕ Unit) R := Matrix.of fun
    | .inl _, .inl _ => -1
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => -1
    | .inr _, .inr _ => 0
  let P₁ : Matrix α α R := Matrix.fromBlocks 1 0 B₁ 1
  let P₂ : Matrix α α R := Matrix.fromBlocks 1 0 B₂ 1
  have hP₁ : P₁.det = 1 := by
    dsimp only [P₁]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hP₂ : P₂.det = 1 := by
    dsimp only [P₂]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  suffices hmat : P₁ * M₁ * P₁ᵀ = P₂ * M₂ * P₂ᵀ by
    have hdet := congrArg Matrix.det hmat
    simp only [Matrix.det_mul, Matrix.det_transpose, hP₁, hP₂, one_mul, mul_one] at hdet
    exact hdet
  have hW : (G₁.wedgeGraph G₂ v₁ v₂).Connected := h₁.wedgeGraph h₂ v₁ v₂
  let d₁ : {a : V₁ // a ≠ v₁} → R := fun a ↦ (G₁.dist a.val v₁ : R)
  let d₂ : {b : V₂ // b ≠ v₂} → R := fun b ↦ (G₂.dist b.val v₂ : R)
  let A_t : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := Matrix.of fun
    | .inl _, .inl _ => 0
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 0
  let A_tr : Matrix (Unit ⊕ Unit) γ R := Matrix.of fun
    | .inl _, .inl a => d₁ a
    | .inl _, .inr b => d₂ b + 1
    | .inr _, .inl a => d₁ a + 1
    | .inr _, .inr b => d₂ b
  let A_br : Matrix γ γ R := Matrix.of fun
    | .inl a₁, .inl a₂ => (G₁.dist a₁.val a₂.val : R)
    | .inl a, .inr b => d₁ a + d₂ b + 1
    | .inr b, .inl a => d₁ a + d₂ b + 1
    | .inr b₁, .inr b₂ => (G₂.dist b₁.val b₂.val : R)
  have hM₁_blocks : M₁ = Matrix.fromBlocks A_t A_tr A_trᵀ A_br := by
    ext (x₁ | y₁) (x₂ | y₂)
    · rcases x₁ with _ | _ <;> rcases x₂ with _ | _
      · simp [M₁, A_t, e₁]
      · simp [M₁, A_t, e₁, h₁.dist_bridgeJoin_inl_inr h₂]
      · simp [M₁, A_t, e₁, h₁.dist_bridgeJoin_inr_inl h₂]
      · simp [M₁, A_t, e₁]
    · rcases x₁ with _ | _ <;> rcases y₂ with a | b
      · simp [M₁, A_tr, d₁, e₁, h₁.dist_bridgeJoin_inl_inl h₂, G₁.dist_comm]
      · simp [M₁, A_tr, d₂, e₁, h₁.dist_bridgeJoin_inl_inr h₂, G₂.dist_comm, add_comm]
      · simp [M₁, A_tr, d₁, e₁, h₁.dist_bridgeJoin_inr_inl h₂, G₁.dist_comm, add_comm]
      · simp [M₁, A_tr, d₂, e₁, h₁.dist_bridgeJoin_inr_inr h₂, G₂.dist_comm]
    · rcases y₁ with a | b <;> rcases x₂ with _ | _
      · simp [M₁, A_tr, d₁, e₁, h₁.dist_bridgeJoin_inl_inl h₂]
      · simp [M₁, A_tr, d₁, e₁, h₁.dist_bridgeJoin_inl_inr h₂, add_comm]
      · simp [M₁, A_tr, d₂, e₁, h₁.dist_bridgeJoin_inr_inl h₂, G₂.dist_comm, add_comm]
      · simp [M₁, A_tr, d₂, e₁, h₁.dist_bridgeJoin_inr_inr h₂]
    · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
      · simp [M₁, A_br, e₁, h₁.dist_bridgeJoin_inl_inl h₂]
      · simp [M₁, A_br, d₁, d₂, e₁, h₁.dist_bridgeJoin_inl_inr h₂, G₂.dist_comm]; ring
      · simp [M₁, A_br, d₁, d₂, e₁, h₁.dist_bridgeJoin_inr_inl h₂, G₂.dist_comm]; ring
      · simp [M₁, A_br, e₁, h₁.dist_bridgeJoin_inr_inr h₂]
  let C_tr : Matrix (Unit ⊕ Unit) γ R := Matrix.of fun
    | .inl _, .inl a => d₁ a
    | .inl _, .inr b => d₂ b
    | .inr _, .inl a => d₁ a + 1
    | .inr _, .inr b => d₂ b + 1
  let C_br : Matrix γ γ R := Matrix.of fun
    | .inl a₁, .inl a₂ => (G₁.dist a₁.val a₂.val : R)
    | .inl a, .inr b => d₁ a + d₂ b
    | .inr b, .inl a => d₁ a + d₂ b
    | .inr b₁, .inr b₂ => (G₂.dist b₁.val b₂.val : R)
  have hM₂_blocks : M₂ = Matrix.fromBlocks A_t C_tr C_trᵀ C_br := by
    ext (x₁ | y₁) (x₂ | y₂)
    · rcases x₁ with _ | _ <;> rcases x₂ with _ | _
      · simp [M₂, A_t, e₂]
      · simp [M₂, A_t, e₂, hW.dist_attachPendantPaths_inl_inr_inl]
      · simp [M₂, A_t, e₂, hW.dist_attachPendantPaths_inr_inl_inl]
      · simp [M₂, A_t, e₂]
    · rcases x₁ with _ | _ <;> rcases y₂ with a | b
      · simp [M₂, C_tr, d₁, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inl_inl h₂, G₁.dist_comm]
      · simp [M₂, C_tr, d₂, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inl_inr h₂, G₂.dist_comm]
      · simp [M₂, C_tr, d₁, e₂, hW.dist_attachPendantPaths_inr_inl_inl,
          h₁.dist_wedgeGraph_inl_inl h₂, G₁.dist_comm]
      · simp [M₂, C_tr, d₂, e₂, hW.dist_attachPendantPaths_inr_inl_inl,
          h₁.dist_wedgeGraph_inr_inl h₂, G₂.dist_comm]
    · rcases y₁ with a | b <;> rcases x₂ with _ | _
      · simp [M₂, C_tr, d₁, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inl_inl h₂]
      · simp [M₂, C_tr, d₁, e₂, hW.dist_attachPendantPaths_inl_inr_inl,
          h₁.dist_wedgeGraph_inl_inl h₂]
      · simp [M₂, C_tr, d₂, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inr_inl h₂, G₂.dist_comm]
      · simp [M₂, C_tr, d₂, e₂, hW.dist_attachPendantPaths_inl_inr_inl,
          h₁.dist_wedgeGraph_inr_inl h₂, G₂.dist_comm]
    · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
      · simp [M₂, C_br, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inl_inl h₂]
      · simp [M₂, C_br, d₁, d₂, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inl_inr h₂, G₂.dist_comm]
      · simp [M₂, C_br, d₁, d₂, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inr_inl h₂, G₂.dist_comm]
      · simp [M₂, C_br, e₂, hW.dist_attachPendantPaths_inl_inl,
          h₁.dist_wedgeGraph_inr_inr h₂]
  have hPt₁ : P₁ᵀ = Matrix.fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R) B₁ᵀ 0 1 := by
    dsimp only [P₁]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_one]
  have hPt₂ : P₂ᵀ = Matrix.fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R) B₂ᵀ 0 1 := by
    dsimp only [P₂]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_one]
  dsimp only [P₁, P₂]
  rw [hM₁_blocks, hM₂_blocks, hPt₁, hPt₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero]
  have h1 : B₁ * A_t + A_trᵀ = B₂ * A_t + C_trᵀ := by
    ext (a | b) (_ | _) <;>
      simp [B₁, B₂, A_t, A_tr, C_tr, Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 : A_t * B₁ᵀ + A_tr = A_t * B₂ᵀ + C_tr := by
    ext (_ | _) (a | b) <;>
      simp [B₁, B₂, A_t, A_tr, C_tr, Matrix.mul_apply, Fintype.sum_sum_type]
  have h3 : (B₁ * A_t + A_trᵀ) * B₁ᵀ + (B₁ * A_tr + A_br) =
      (B₂ * A_t + C_trᵀ) * B₂ᵀ + (B₂ * C_tr + C_br) := by
    ext (a₁ | b₁) (a₂ | b₂) <;>
      simp [B₁, B₂, A_t, A_tr, A_br, C_tr, C_br, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring
  rw [h3, h1, h2]

private def pendantTip {V : Type*} (u : V) : (n : ℕ) → V ⊕ Fin n ⊕ Fin 0
  | 0 => .inl u
  | m + 1 => .inr (.inl ⟨m, Nat.lt_succ_self m⟩)

private lemma dist_attachPendantPaths_tip_aux {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) {n k m d : ℕ} (hn : n ≤ k) (hm : m < k) (hd : 1 ≤ d)
    (hmd : m + 1 = n + d) (x : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u k 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl (Fin.castLE hn i))) Fin.elim0) x)
      (.inr (.inl ⟨m, hm⟩)) =
    (G.attachPendantPaths u n 0).dist x (pendantTip u n) + d := by
  cases n with
  | zero =>
      rcases x with v | i | j
      · simp [pendantTip, hG.dist_attachPendantPaths_inl_inr_inl,
          hG.dist_attachPendantPaths_inl_inl]; omega
      · exact Fin.elim0 i
      · exact Fin.elim0 j
  | succ r =>
      rcases x with v | ⟨i, hi⟩ | j
      · simp [pendantTip, hG.dist_attachPendantPaths_inl_inr_inl]; omega
      · simp only [Sum.elim_inr, Sum.elim_inl, Fin.val_castLE,
          hG.dist_attachPendantPaths_inr_inl_inr_inl, pendantTip]
        omega
      · exact Fin.elim0 j

private lemma dist_attachPendantPaths_add_one_tip {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (n : ℕ) (x : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u (n + 1) 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc)) Fin.elim0) x)
      (.inr (.inl (Fin.last n))) =
    (G.attachPendantPaths u n 0).dist x (pendantTip u n) + 1 :=
  dist_attachPendantPaths_tip_aux hG u (Nat.le_succ n) (Nat.lt_succ_self n) le_rfl rfl x

private lemma dist_attachPendantPaths_add_two_tip_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (n : ℕ) (x : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u (n + 2) 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc.castSucc)) Fin.elim0) x)
      (.inr (.inl ⟨n + 1, by omega⟩)) =
    (G.attachPendantPaths u n 0).dist x (pendantTip u n) + 2 :=
  dist_attachPendantPaths_tip_aux hG u (by omega) (by omega) (by omega) (by omega) x

private lemma dist_attachPendantPaths_add_two_tip_one {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (n : ℕ) (x : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u (n + 2) 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc.castSucc)) Fin.elim0) x)
      (.inr (.inl ⟨n, by omega⟩)) =
    (G.attachPendantPaths u n 0).dist x (pendantTip u n) + 1 :=
  dist_attachPendantPaths_tip_aux hG u (by omega) (by omega) le_rfl rfl x

private lemma dist_attachPendantPaths_add_two_base {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (n : ℕ) (x y : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u (n + 2) 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc.castSucc)) Fin.elim0) x)
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc.castSucc)) Fin.elim0) y) =
    (G.attachPendantPaths u n 0).dist x y := by
  rcases x with v₁ | i₁ | j₁ <;> rcases y with v₂ | i₂ | j₂ <;>
    first | exact Fin.elim0 j₁ | exact Fin.elim0 j₂ |
      simp [hG.dist_attachPendantPaths_inl_inl, hG.dist_attachPendantPaths_inl_inr_inl,
        hG.dist_attachPendantPaths_inr_inl_inl, hG.dist_attachPendantPaths_inr_inl_inr_inl]

private lemma dist_attachPendantPaths_add_one_base {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (n : ℕ) (x y : V ⊕ Fin n ⊕ Fin 0) :
    (G.attachPendantPaths u (n + 1) 0).dist
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc)) Fin.elim0) x)
      (Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc)) Fin.elim0) y) =
    (G.attachPendantPaths u n 0).dist x y := by
  rcases x with v₁ | i₁ | j₁ <;> rcases y with v₂ | i₂ | j₂ <;>
    first | exact Fin.elim0 j₁ | exact Fin.elim0 j₂ |
      simp [hG.dist_attachPendantPaths_inl_inl, hG.dist_attachPendantPaths_inl_inr_inl,
        hG.dist_attachPendantPaths_inr_inl_inl, hG.dist_attachPendantPaths_inr_inl_inr_inl]

/-- **Second-order pendant-path determinant recurrence**: for any finite connected
graph `G`, vertex `u : V`, and `n : ℕ`,
`det D(G_{n+2,0}) = -4 det D(G_{n+1,0}) - 4 det D(G_{n,0})`. -/
theorem det_distanceMatrix_attachPendantPaths_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) (n : ℕ) (R : Type*) [CommRing R] :
    ((G.attachPendantPaths u (n + 2) 0).distanceMatrix R).det =
      -4 * ((G.attachPendantPaths u (n + 1) 0).distanceMatrix R).det -
        4 * ((G.attachPendantPaths u n 0).distanceMatrix R).det := by
  classical
  let Vn := V ⊕ Fin n ⊕ Fin 0
  let Gn := G.attachPendantPaths u n 0
  let e₂ : Fin 2 ⊕ Vn ≃ V ⊕ Fin (n + 2) ⊕ Fin 0 :=
    { toFun
      | .inl 0 => .inr (.inl ⟨n + 1, by omega⟩)
      | .inl 1 => .inr (.inl ⟨n, by omega⟩)
      | .inr (.inl v) => .inl v
      | .inr (.inr (.inl i)) => .inr (.inl i.castSucc.castSucc)
      | .inr (.inr (.inr j)) => Fin.elim0 j
      invFun
      | .inl v => .inr (.inl v)
      | .inr (.inl ⟨k, hk⟩) =>
          if h₁ : k = n + 1 then .inl 0
          else if h₂ : k = n then .inl 1
          else .inr (.inr (.inl ⟨k, by omega⟩))
      | .inr (.inr j) => Fin.elim0 j
      left_inv := by
        rintro (i | (v | i | j))
        · fin_cases i <;> simp
        · rfl
        · simp [show i.val ≠ n + 1 by omega, show i.val ≠ n by omega]
        · exact Fin.elim0 j
      right_inv := by
        rintro (v | ⟨k, hk⟩ | j)
        · rfl
        · by_cases h₁ : k = n + 1
          · subst h₁; simp
          · by_cases h₂ : k = n
            · subst h₂; simp
            · simp [h₁, h₂]
        · exact Fin.elim0 j }
  let e₁ : Unit ⊕ Vn ≃ V ⊕ Fin (n + 1) ⊕ Fin 0 :=
    { toFun
      | .inl _ => .inr (.inl (Fin.last n))
      | .inr (.inl v) => .inl v
      | .inr (.inr (.inl i)) => .inr (.inl i.castSucc)
      | .inr (.inr (.inr j)) => Fin.elim0 j
      invFun
      | .inl v => .inr (.inl v)
      | .inr (.inl ⟨k, hk⟩) =>
          if h : k = n then .inl () else .inr (.inr (.inl ⟨k, by omega⟩))
      | .inr (.inr j) => Fin.elim0 j
      left_inv := by
        rintro (_ | (v | i | j))
        · simp [Fin.last]
        · rfl
        · simp [show i.val ≠ n by omega]
        · exact Fin.elim0 j
      right_inv := by
        rintro (v | ⟨k, hk⟩ | j)
        · rfl
        · by_cases h : k = n
          · subst h; simp [Fin.last]
          · simp [h]
        · exact Fin.elim0 j }
  let M₂ : Matrix (Fin 2 ⊕ Vn) (Fin 2 ⊕ Vn) R :=
    ((G.attachPendantPaths u (n + 2) 0).distanceMatrix R).reindex e₂.symm e₂.symm
  let M₁ : Matrix (Unit ⊕ Vn) (Unit ⊕ Vn) R :=
    ((G.attachPendantPaths u (n + 1) 0).distanceMatrix R).reindex e₁.symm e₁.symm
  let L_top : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 then -2 else 0
  have hL_top : L_top.det = 1 := by simp [L_top, Matrix.det_fin_two]
  let B₂ : Matrix (Fin 2) Vn R := Matrix.of fun i x ↦
    if x = pendantTip u n then (if i = 0 then 1 else -1) else 0
  let B₁ : Matrix Unit Vn R := Matrix.of fun _ x ↦ if x = pendantTip u n then -1 else 0
  let P₂ : Matrix (Fin 2 ⊕ Vn) (Fin 2 ⊕ Vn) R := Matrix.fromBlocks L_top B₂ 0 1
  let P₁ : Matrix (Unit ⊕ Vn) (Unit ⊕ Vn) R := Matrix.fromBlocks 1 B₁ 0 1
  have hM₂ : ((G.attachPendantPaths u (n + 2) 0).distanceMatrix R).det = (P₂ * M₂ * P₂ᵀ).det := by
    rw [← Matrix.det_reindex_self e₂.symm]
    exact (det_congr_unitriangular_left L_top hL_top B₂ M₂).symm
  have hM₁ : ((G.attachPendantPaths u (n + 1) 0).distanceMatrix R).det = (P₁ * M₁ * P₁ᵀ).det := by
    rw [← Matrix.det_reindex_self e₁.symm]
    exact (det_congr_unitriangular_left 1 Matrix.det_one B₁ M₁).symm
  let dVec : Vn → R := fun x ↦ (Gn.distanceMatrix R) x (pendantTip u n)
  let R₂ : Matrix (Fin 2) Vn R := Matrix.of fun i x ↦ dVec x + if i = 0 then 2 else 1
  let R₁ : Matrix Unit Vn R := Matrix.of fun (_ : Unit) x ↦ dVec x + 1
  let M₂_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  let φ₂ : Vn → V ⊕ Fin (n + 2) ⊕ Fin 0 :=
    Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc.castSucc)) Fin.elim0)
  have he₂_inr : ∀ x : Vn, e₂ (.inr x) = φ₂ x := by
    rintro (v | i | j) <;> rfl
  have hM₂_blocks : M₂ = Matrix.fromBlocks M₂_tl R₂ R₂ᵀ (Gn.distanceMatrix R) := by
    ext (i₁ | x₁) (i₂ | x₂)
    · fin_cases i₁ <;> fin_cases i₂ <;>
        simp [M₂, M₂_tl, e₂, hG.dist_attachPendantPaths_inr_inl_inr_inl]
    · have hm : M₂ (.inl i₁) (.inr x₂) =
          (((G.attachPendantPaths u (n + 2) 0).distanceMatrix R) (e₂ (.inl i₁)) (φ₂ x₂)) := by
        simp [M₂, he₂_inr]
      rw [hm]; fin_cases i₁
      · simpa [R₂, dVec, e₂, φ₂, Gn, SimpleGraph.dist_comm] using
          congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_two_tip_zero hG u n x₂)
      · simpa [R₂, dVec, e₂, φ₂, Gn, SimpleGraph.dist_comm] using
          congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_two_tip_one hG u n x₂)
    · have hm : M₂ (.inr x₁) (.inl i₂) =
          (((G.attachPendantPaths u (n + 2) 0).distanceMatrix R) (φ₂ x₁) (e₂ (.inl i₂))) := by
        simp [M₂, he₂_inr]
      rw [hm]; fin_cases i₂
      · simpa [R₂, dVec, e₂, φ₂, Gn, Function.swap] using
          congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_two_tip_zero hG u n x₁)
      · simpa [R₂, dVec, e₂, φ₂, Gn, Function.swap] using
          congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_two_tip_one hG u n x₁)
    · have hm : M₂ (.inr x₁) (.inr x₂) =
          (((G.attachPendantPaths u (n + 2) 0).distanceMatrix R) (φ₂ x₁) (φ₂ x₂)) := by
        simp [M₂, he₂_inr]
      rw [hm]
      simpa [φ₂, Gn] using
        congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_two_base hG u n x₁ x₂)
  let φ₁ : Vn → V ⊕ Fin (n + 1) ⊕ Fin 0 :=
    Sum.elim Sum.inl (Sum.elim (fun i : Fin n ↦ .inr (.inl i.castSucc)) Fin.elim0)
  have he₁_inr : ∀ x : Vn, e₁ (.inr x) = φ₁ x := by
    rintro (v | i | j) <;> rfl
  have hM₁_blocks : M₁ = Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (0 : R))
      R₁ R₁ᵀ (Gn.distanceMatrix R) := by
    ext (_ | x₁) (_ | x₂)
    · simp [M₁, e₁]
    · have hm : M₁ (.inl ()) (.inr x₂) =
          (((G.attachPendantPaths u (n + 1) 0).distanceMatrix R) (e₁ (.inl ())) (φ₁ x₂)) := by
        simp [M₁, he₁_inr]
      rw [hm]
      simpa [R₁, dVec, e₁, φ₁, Gn, SimpleGraph.dist_comm] using
        congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_one_tip hG u n x₂)
    · have hm : M₁ (.inr x₁) (.inl ()) =
          (((G.attachPendantPaths u (n + 1) 0).distanceMatrix R) (φ₁ x₁) (e₁ (.inl ()))) := by
        simp [M₁, he₁_inr]
      rw [hm]
      simpa [R₁, dVec, e₁, φ₁, Gn] using
        congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_one_tip hG u n x₁)
    · have hm : M₁ (.inr x₁) (.inr x₂) =
          (((G.attachPendantPaths u (n + 1) 0).distanceMatrix R) (φ₁ x₁) (φ₁ x₂)) := by
        simp [M₁, he₁_inr]
      rw [hm]
      simpa [φ₁, Gn] using
        congrArg (Nat.cast (R := R)) (dist_attachPendantPaths_add_one_base hG u n x₁ x₂)
  let C_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (-4 : R) else if i = 1 ∧ j = 1 then -2 else 2
  let C : Matrix (Fin 2 ⊕ Vn) (Fin 2 ⊕ Vn) R :=
    Matrix.fromBlocks C_tl (Matrix.of fun i _ ↦ if i = 0 then 0 else 1)
      (Matrix.of fun _ j ↦ if j = 0 then 0 else 1) (Gn.distanceMatrix R)
  have hPt₂ : P₂ᵀ = Matrix.fromBlocks L_topᵀ 0 B₂ᵀ 1 := by
    dsimp only [P₂]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]
  have hPt₁ : P₁ᵀ = Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 B₁ᵀ 1 := by
    dsimp only [P₁]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_one]
  have hN₂_eq : P₂ * M₂ * P₂ᵀ = C := by
    dsimp only [P₂]
    rw [hM₂_blocks, hPt₂, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
    let M₂'_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (0 : R) else 2) else -1
    have h11 : L_top * M₂_tl + B₂ * R₂ᵀ = M₂'_tl := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L_top, M₂_tl, M₂'_tl, B₂, R₂, dVec, Matrix.mul_apply, Fin.sum_univ_two,
          Function.swap] <;> ring
    have h12 : L_top * R₂ + B₂ * Gn.distanceMatrix R =
        Matrix.of fun i (_ : Vn) ↦ if i = 0 then 0 else 1 := by
      ext i x; fin_cases i <;>
        simp [L_top, B₂, R₂, dVec, Matrix.mul_apply, Fin.sum_univ_two, SimpleGraph.dist_comm]; ring
    have h21 : R₂ᵀ * L_topᵀ + Gn.distanceMatrix R * B₂ᵀ =
        Matrix.of fun (_ : Vn) j ↦ if j = 0 then 0 else 1 := by
      ext x j; fin_cases j <;>
        simp [L_top, B₂, R₂, dVec, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; ring
    rw [h11, h12, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    have h11' : M₂'_tl * L_topᵀ +
        (Matrix.of fun i (_ : Vn) ↦ if i = 0 then (0 : R) else 1) * B₂ᵀ = C_tl := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C_tl, M₂'_tl, L_top, B₂, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> ring
    rw [h11', h21]
  have hN₁_eq : P₁ * M₁ * P₁ᵀ =
      Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R))
        (Matrix.of fun (_ : Unit) (_ : Vn) ↦ (1 : R))
        (Matrix.of fun (_ : Vn) (_ : Unit) ↦ (1 : R))
        (Gn.distanceMatrix R) := by
    dsimp only [P₁]
    rw [hM₁_blocks, hPt₁, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
    have h11 : B₁ * R₁ᵀ = Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : R) := by
      ext _ _; simp [B₁, R₁, dVec, Matrix.mul_apply]
    have h12 : R₁ + B₁ * Gn.distanceMatrix R = Matrix.of fun (_ : Unit) (_ : Vn) ↦ (1 : R) := by
      ext _ x; simp [B₁, R₁, dVec, Matrix.mul_apply, SimpleGraph.dist_comm]
    rw [h11, h12, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · ext _ _; simp [B₁, Matrix.mul_apply]; ring
    · ext x _; simp [B₁, R₁, dVec, Matrix.mul_apply]
  rw [hM₂, hN₂_eq, hM₁, hN₁_eq]
  let f : Fin 2 ⊕ Vn ≃ Unit ⊕ (Unit ⊕ Vn) :=
    { toFun
      | .inl 0 => .inl ()
      | .inl 1 => .inr (.inl ())
      | .inr x => .inr (.inr x)
      invFun
      | .inl () => .inl 0
      | .inr (.inl ()) => .inl 1
      | .inr (.inr x) => .inr x
      left_inv := by
        rintro (i | x)
        · fin_cases i <;> rfl
        · rfl
      right_inv := by rintro (_ | (_ | x)) <;> rfl }
  let D : Matrix (Unit ⊕ (Unit ⊕ Vn)) (Unit ⊕ (Unit ⊕ Vn)) R := C.reindex f f
  rw [← Matrix.det_reindex_self f]
  change D.det = _
  let v₁ : Unit ⊕ (Unit ⊕ Vn) → R
    | .inl () => (-4 : R)
    | .inr _ => 0
  let v₂ : Unit ⊕ (Unit ⊕ Vn) → R
    | .inr (.inl ()) => (2 : R)
    | _ => 0
  let D₁ : Matrix (Unit ⊕ (Unit ⊕ Vn)) (Unit ⊕ (Unit ⊕ Vn)) R := D.updateRow (.inl ()) v₁
  let D₂ : Matrix (Unit ⊕ (Unit ⊕ Vn)) (Unit ⊕ (Unit ⊕ Vn)) R := D.updateRow (.inl ()) v₂
  have hrow : D (.inl ()) = v₁ + v₂ := by
    ext (x | (y | z)) <;> simp [D, v₁, v₂, C, C_tl, f]
  have hdet_split : D.det = D₁.det + D₂.det := by
    have := Matrix.det_updateRow_add D (.inl ()) v₁ v₂
    rw [← hrow, Matrix.updateRow_eq_self] at this
    exact this
  have hD₁ : D₁.det = -4 *
      (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R))
        (Matrix.of fun (_ : Unit) (_ : Vn) ↦ (1 : R))
        (Matrix.of fun (_ : Vn) (_ : Unit) ↦ (1 : R))
        (Gn.distanceMatrix R)).det := by
    have hD₁_eq : D₁ = Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-4 : R)) 0
        (Matrix.of fun (x : Unit ⊕ Vn) (_ : Unit) ↦ match x with | .inl _ => 2 | .inr _ => 0)
        (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R))
          (Matrix.of fun (_ : Unit) (_ : Vn) ↦ (1 : R))
          (Matrix.of fun (_ : Vn) (_ : Unit) ↦ (1 : R))
          (Gn.distanceMatrix R)) := by
      ext (x₁ | (y₁ | z₁)) (x₂ | (y₂ | z₂)) <;> simp [D₁, D, v₁, C, C_tl, f]
    rw [hD₁_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  have hD₂ : D₂.det = -4 * (Gn.distanceMatrix R).det := by
    let g : Unit ⊕ (Unit ⊕ Vn) ≃ Fin 2 ⊕ Vn := f.symm
    let D₂' : Matrix (Fin 2 ⊕ Vn) (Fin 2 ⊕ Vn) R := D₂.reindex g g
    have hD₂' : D₂'.det = D₂.det := Matrix.det_reindex_self g D₂
    let J : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = j then 0 else if i = 0 then 1 else -1
    have hJ : J.det = 1 := by simp [J, Matrix.det_fin_two]
    let Q : Matrix (Fin 2 ⊕ Vn) (Fin 2 ⊕ Vn) R := Matrix.fromBlocks J 0 0 1
    have hQ : Q.det = 1 := by
      dsimp only [Q]; rw [Matrix.det_fromBlocks_zero₁₂, hJ, Matrix.det_one, mul_one]
    let D₂_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then -2 else 2
    have hD₂'_blocks : D₂' = Matrix.fromBlocks D₂_tl
        (Matrix.of fun i _ ↦ if i = 0 then (0 : R) else 1)
        (Matrix.of fun _ j ↦ if j = 0 then (0 : R) else 1)
        (Gn.distanceMatrix R) := by
      ext (i₁ | x₁) (i₂ | x₂)
      · fin_cases i₁ <;> fin_cases i₂ <;> simp [D₂', D₂_tl, D₂, D, v₂, C, C_tl, f, g]
      · fin_cases i₁ <;> simp [D₂', D₂, D, v₂, C, f, g]
      · fin_cases i₂ <;> simp [D₂', D₂, D, v₂, C, f, g]
      · simp [D₂', D₂, D, v₂, C, f, g]
    let QD₂_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 0 else -2
    have hQD₂ : Q * D₂' = Matrix.fromBlocks QD₂_tl
        (Matrix.of fun i _ ↦ if i = 0 then (1 : R) else 0)
        (Matrix.of fun _ j ↦ if j = 0 then (0 : R) else 1)
        (Gn.distanceMatrix R) := by
      dsimp only [Q]
      rw [hD₂'_blocks, Matrix.fromBlocks_multiply]
      congr 1
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, D₂_tl, QD₂_tl, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i x; fin_cases i <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
      · ext x j; fin_cases j <;> simp
      · ext x y; simp
    let E : Matrix (Unit ⊕ (Unit ⊕ Vn)) (Unit ⊕ (Unit ⊕ Vn)) R := (Q * D₂').reindex f f
    have hE : E.det = D₂.det := by
      rw [Matrix.det_reindex_self, Matrix.det_mul, hQ, one_mul, hD₂']
    have hE_eq : E = Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (2 : R))
        (Matrix.of fun (_ : Unit) (y : Unit ⊕ Vn) ↦ match y with | .inl _ => -2 | .inr _ => 1)
        0
        (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R)) 0
          (Matrix.of fun (_ : Vn) (_ : Unit) ↦ (1 : R))
          (Gn.distanceMatrix R)) := by
      rw [show E = (Q * D₂').reindex f f from rfl, hQD₂]
      ext (x₁ | (y₁ | z₁)) (x₂ | (y₂ | z₂)) <;> simp [QD₂_tl, f]
    rw [← hE, hE_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique, Matrix.det_unique]
    simp; ring
  rw [hdet_split, hD₁, hD₂]; ring

/-- Block-wedge zero-border determinant identity:
`det [[0, d₁ᵀ, d₂ᵀ], [d₁, M₁, 0], [d₂, 0, M₂]] =
  det [[0, d₁ᵀ], [d₁, M₁]] * det M₂ + det [[0, d₂ᵀ], [d₂, M₂]] * det M₁`. -/
theorem det_fromBlocks_wedge_zero {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (M₁ : Matrix α α R) (M₂ : Matrix β β R) (d₁ : α → R) (d₂ : β → R) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit R)
      (Matrix.of fun _ x ↦ Sum.elim d₁ d₂ x)
      (Matrix.of fun x _ ↦ Sum.elim d₁ d₂ x)
      (Matrix.fromBlocks M₁ 0 0 M₂)).det =
      (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ a ↦ d₁ a)
        (Matrix.of fun a _ ↦ d₁ a) M₁).det * M₂.det +
      (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ b ↦ d₂ b)
        (Matrix.of fun b _ ↦ d₂ b) M₂).det * M₁.det := by
  classical
  let W := Matrix.fromBlocks (0 : Matrix Unit Unit R)
    (Matrix.of fun _ x ↦ Sum.elim d₁ d₂ x)
    (Matrix.of fun x _ ↦ Sum.elim d₁ d₂ x)
    (Matrix.fromBlocks M₁ 0 0 M₂)
  let r₁ : Unit ⊕ (α ⊕ β) → R := Sum.elim (fun _ ↦ 0) (Sum.elim d₁ (fun _ ↦ 0))
  let r₂ : Unit ⊕ (α ⊕ β) → R := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) d₂)
  let W₁ : Matrix (Unit ⊕ (α ⊕ β)) (Unit ⊕ (α ⊕ β)) R := W.updateRow (.inl ()) r₁
  let W₂ : Matrix (Unit ⊕ (α ⊕ β)) (Unit ⊕ (α ⊕ β)) R := W.updateRow (.inl ()) r₂
  have hrow : W (.inl ()) = r₁ + r₂ := by
    ext (_ | (a | b)) <;> simp [W, r₁, r₂]
  have hsplit : W.det = W₁.det + W₂.det := by
    have := Matrix.det_updateRow_add W (.inl ()) r₁ r₂
    rw [← hrow, Matrix.updateRow_eq_self] at this
    exact this
  let e₁ : Unit ⊕ (α ⊕ β) ≃ (Unit ⊕ α) ⊕ β :=
    { toFun
      | .inl () => .inl (.inl ())
      | .inr (.inl a) => .inl (.inr a)
      | .inr (.inr b) => .inr b
      invFun
      | .inl (.inl ()) => .inl ()
      | .inl (.inr a) => .inr (.inl a)
      | .inr b => .inr (.inr b)
      left_inv := by rintro (_ | (_ | _)) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  let e₂ : Unit ⊕ (α ⊕ β) ≃ (Unit ⊕ β) ⊕ α :=
    { toFun
      | .inl () => .inl (.inl ())
      | .inr (.inl a) => .inr a
      | .inr (.inr b) => .inl (.inr b)
      invFun
      | .inl (.inl ()) => .inl ()
      | .inl (.inr b) => .inr (.inr b)
      | .inr a => .inr (.inl a)
      left_inv := by rintro (_ | (_ | _)) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  have hW₁ : W₁.det = (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ a ↦ d₁ a)
      (Matrix.of fun a _ ↦ d₁ a) M₁).det * M₂.det := by
    rw [← Matrix.det_reindex_self e₁]
    have hmat : W₁.reindex e₁ e₁ = Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ a ↦ d₁ a)
          (Matrix.of fun a _ ↦ d₁ a) M₁) 0
        (Matrix.of fun b x ↦ match x with | .inl _ => d₂ b | .inr _ => 0) M₂ := by
      ext ((_ | a₁) | b₁) ((_ | a₂) | b₂) <;> simp [W₁, W, r₁, e₁]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂]
  have hW₂ : W₂.det = (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ b ↦ d₂ b)
      (Matrix.of fun b _ ↦ d₂ b) M₂).det * M₁.det := by
    rw [← Matrix.det_reindex_self e₂]
    have hmat : W₂.reindex e₂ e₂ = Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ b ↦ d₂ b)
          (Matrix.of fun b _ ↦ d₂ b) M₂) 0
        (Matrix.of fun a x ↦ match x with | .inl _ => d₁ a | .inr _ => 0) M₁ := by
      ext ((_ | b₁) | a₁) ((_ | b₂) | a₂) <;> simp [W₂, W, r₂, e₂]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂]
  rw [hsplit, hW₁, hW₂]

/-- Block-wedge determinant identity with an additional pendant vertex bordered by `1` at the hub
and `-2` on the diagonal. -/
theorem det_fromBlocks_wedge_pendant {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (M₁ : Matrix α α R) (M₂ : Matrix β β R) (d₁ : α → R) (d₂ : β → R) :
    (Matrix.fromBlocks
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : R) else -2) else 1)
      (Matrix.of fun i x ↦ if i = 0 then Sum.elim d₁ d₂ x else 0)
      (Matrix.of fun x j ↦ if j = 0 then Sum.elim d₁ d₂ x else 0)
      (Matrix.fromBlocks M₁ 0 0 M₂)).det =
      -2 * (Matrix.fromBlocks (0 : Matrix Unit Unit R)
        (Matrix.of fun _ x ↦ Sum.elim d₁ d₂ x)
        (Matrix.of fun x _ ↦ Sum.elim d₁ d₂ x)
        (Matrix.fromBlocks M₁ 0 0 M₂)).det - M₁.det * M₂.det := by
  classical
  let W_tl : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (0 : R) else -2) else 1
  let W₁ := Matrix.fromBlocks
    W_tl
    (Matrix.of fun i x ↦ if i = 0 then Sum.elim d₁ d₂ x else 0)
    (Matrix.of fun x j ↦ if j = 0 then Sum.elim d₁ d₂ x else 0)
    (Matrix.fromBlocks M₁ 0 0 M₂)
  let rA : Fin 2 ⊕ (α ⊕ β) → R
    | .inl 1 => -2
    | _ => 0
  let rB : Fin 2 ⊕ (α ⊕ β) → R
    | .inl 0 => 1
    | _ => 0
  let A : Matrix (Fin 2 ⊕ (α ⊕ β)) (Fin 2 ⊕ (α ⊕ β)) R := W₁.updateRow (.inl 1) rA
  let B : Matrix (Fin 2 ⊕ (α ⊕ β)) (Fin 2 ⊕ (α ⊕ β)) R := W₁.updateRow (.inl 1) rB
  have hrow : W₁ (.inl 1) = rA + rB := by
    ext (i | x)
    · fin_cases i <;> simp [W₁, W_tl, rA, rB]
    · simp [W₁, rA, rB]
  have hsplit : W₁.det = A.det + B.det := by
    have := Matrix.det_updateRow_add W₁ (.inl 1) rA rB
    rw [← hrow, Matrix.updateRow_eq_self] at this
    exact this
  have hA : A.det = -2 * (Matrix.fromBlocks (0 : Matrix Unit Unit R)
      (Matrix.of fun _ x ↦ Sum.elim d₁ d₂ x)
      (Matrix.of fun x _ ↦ Sum.elim d₁ d₂ x)
      (Matrix.fromBlocks M₁ 0 0 M₂)).det := by
    let e : Fin 2 ⊕ (α ⊕ β) ≃ Unit ⊕ (Unit ⊕ (α ⊕ β)) :=
      { toFun
        | .inl 0 => .inr (.inl ())
        | .inl 1 => .inl ()
        | .inr x => .inr (.inr x)
        invFun
        | .inl () => .inl 1
        | .inr (.inl ()) => .inl 0
        | .inr (.inr x) => .inr x
        left_inv := by
          rintro (i | x)
          · fin_cases i <;> rfl
          · rfl
        right_inv := by rintro (_ | (_ | x)) <;> rfl }
    rw [← Matrix.det_reindex_self e]
    have hmat : A.reindex e e = Matrix.fromBlocks
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-2 : R))
        0
        (Matrix.of fun x _ ↦ match x with | .inl () => (1 : R) | .inr _ => 0)
        (Matrix.fromBlocks (0 : Matrix Unit Unit R)
          (Matrix.of fun _ x ↦ Sum.elim d₁ d₂ x)
          (Matrix.of fun x _ ↦ Sum.elim d₁ d₂ x)
          (Matrix.fromBlocks M₁ 0 0 M₂)) := by
      ext (_ | (_ | (a₁ | b₁))) (_ | (_ | (a₂ | b₂))) <;> simp [A, rA, W₁, W_tl, e]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  have hB : B.det = - M₁.det * M₂.det := by
    let J : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = j then 0 else if i = 0 then 1 else -1
    have hJ : J.det = 1 := by simp [J, Matrix.det_fin_two]
    let Q : Matrix (Fin 2 ⊕ (α ⊕ β)) (Fin 2 ⊕ (α ⊕ β)) R := Matrix.fromBlocks J 0 0 1
    have hQ : Q.det = 1 := by
      dsimp only [Q]; rw [Matrix.det_fromBlocks_zero₁₂, hJ, Matrix.det_one, mul_one]
    let e : Fin 2 ⊕ (α ⊕ β) ≃ Unit ⊕ (Unit ⊕ (α ⊕ β)) :=
      { toFun
        | .inl 0 => .inl ()
        | .inl 1 => .inr (.inl ())
        | .inr x => .inr (.inr x)
        invFun
        | .inl () => .inl 0
        | .inr (.inl ()) => .inl 1
        | .inr (.inr x) => .inr x
        left_inv := by
          rintro (i | x)
          · fin_cases i <;> rfl
          · rfl
        right_inv := by rintro (_ | (_ | x)) <;> rfl }
    let B_tl : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
    have hB_blocks : B = Matrix.fromBlocks
        B_tl
        (Matrix.of fun i x ↦ if i = 0 then Sum.elim d₁ d₂ x else 0)
        (Matrix.of fun x j ↦ if j = 0 then Sum.elim d₁ d₂ x else 0)
        (Matrix.fromBlocks M₁ 0 0 M₂) := by
      ext (i₁ | x₁) (i₂ | x₂)
      · fin_cases i₁ <;> fin_cases i₂ <;> simp [B, B_tl, rB, W₁, W_tl]
      · fin_cases i₁ <;> simp [B, rB, W₁]
      · fin_cases i₂ <;> simp [B, rB, W₁]
      · simp [B, rB, W₁]
    let QB_tl : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : R) else -1) else 0
    have hQB_blocks : Q * B = Matrix.fromBlocks
        QB_tl
        (Matrix.of fun i x ↦ if i = 0 then 0 else -Sum.elim d₁ d₂ x)
        (Matrix.of fun x j ↦ if j = 0 then Sum.elim d₁ d₂ x else 0)
        (Matrix.fromBlocks M₁ 0 0 M₂) := by
      dsimp only [Q]
      rw [hB_blocks, Matrix.fromBlocks_multiply]
      congr 1
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, B_tl, QB_tl, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i x; fin_cases i <;> simp [J, Matrix.mul_apply]
      · ext x j; fin_cases j <;> simp
      · ext x y; simp
    let K : Matrix (α ⊕ β) (Fin 2) R :=
      Matrix.of fun x j ↦ if j = 0 then -Sum.elim d₁ d₂ x else 0
    let R_op : Matrix (Fin 2 ⊕ (α ⊕ β)) (Fin 2 ⊕ (α ⊕ β)) R := Matrix.fromBlocks 1 0 K 1
    have hR_op : R_op.det = 1 := by
      dsimp only [R_op]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hdet_eq : B.det = ((R_op * (Q * B)).reindex e e).det := by
      rw [Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_mul, hR_op, hQ, one_mul, one_mul]
    have hRQB : R_op * (Q * B) = Matrix.fromBlocks
        QB_tl
        (Matrix.of fun i x ↦ if i = 0 then 0 else -Sum.elim d₁ d₂ x)
        0
        (Matrix.fromBlocks M₁ 0 0 M₂) := by
      dsimp only [R_op]
      rw [hQB_blocks, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp
      · ext x j; fin_cases j <;> simp [K, QB_tl, Matrix.mul_apply]
      · ext x y; simp [K, Matrix.mul_apply, Fin.sum_univ_two]
    have hmat : (R_op * (Q * B)).reindex e e = Matrix.fromBlocks
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (1 : R))
        (Matrix.of fun (_ : Unit) (_ : Unit ⊕ (α ⊕ β)) ↦ (0 : R))
        0
        (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : R))
          (Matrix.of fun (_ : Unit) x ↦ -Sum.elim d₁ d₂ x)
          0
          (Matrix.fromBlocks M₁ 0 0 M₂)) := by
      rw [hRQB]
      ext (_ | (_ | (a₁ | b₁))) (_ | (_ | (a₂ | b₂))) <;> simp [QB_tl, e]
    rw [hdet_eq, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_fromBlocks_zero₂₁]
    simp
  rw [hsplit, hA, hB]; ring

/-- If four pairwise distinct rows `i₀, i₁, i₂, i₃` of a square matrix `A` satisfy
`A i₀ + A i₂ = A i₁ + A i₃`, then `A.det = 0`. -/
theorem det_eq_zero_of_four_rows_relation {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) {i₀ i₁ i₂ i₃ : α}
    (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₀₃ : i₀ ≠ i₃)
    (hrow : ∀ j : α, A i₀ j + A i₂ j = A i₁ j + A i₃ j) : A.det = 0 := by
  have h1 : A.det = (A.updateRow i₀ (A i₀ + A i₂)).det := by
    have := Matrix.det_updateRow_add_smul_self A h₀₂ (c := 1)
    rw [one_smul] at this; exact this.symm
  let A₁ := A.updateRow i₀ (A i₀ + A i₂)
  have h2 : A₁.det = (A₁.updateRow i₀ (A₁ i₀ - A i₁)).det := by
    have := Matrix.det_updateRow_add_smul_self A₁ h₀₁ (c := -1)
    have hAi₁ : A₁ i₁ = A i₁ := Matrix.updateRow_ne h₀₁.symm
    rw [hAi₁, neg_one_smul, ← sub_eq_add_neg] at this; exact this.symm
  let A₂ := A₁.updateRow i₀ (A₁ i₀ - A i₁)
  have h3 : A₂.det = (A₂.updateRow i₀ (A₂ i₀ - A i₃)).det := by
    have := Matrix.det_updateRow_add_smul_self A₂ h₀₃ (c := -1)
    have hAi₃ : A₂ i₃ = A i₃ := by simp [A₂, A₁, Matrix.updateRow_ne h₀₃.symm]
    rw [hAi₃, neg_one_smul, ← sub_eq_add_neg] at this; exact this.symm
  rw [h1]; change A₁.det = 0; rw [h2]; change A₂.det = 0; rw [h3]
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
  have hA1 : A₁ i₀ j = A i₀ j + A i₂ j := by simp [A₁]
  have hA2 : A₂ i₀ j = A₁ i₀ j - A i₁ j := by simp [A₂]
  simp only [Matrix.updateRow_self, Pi.sub_apply]
  rw [hA2, hA1]
  linear_combination hrow j

end DeterminantTransformations

end SimpleGraph
