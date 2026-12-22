/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.McCormickEnvelope
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Forest Exactness and Four-Cycle Gap for Bilinear Interaction Graphs

Convex-hull exactness and cycle-obstruction theory for the pairwise McCormick relaxation
`Optimization.mccormickGraphSet G l u` of the bounded bilinear interaction multigraph
`Optimization.bilinearMultigraph G l u` from
`PaperLib.Optimization.NonlinearProgramming.McCormickEnvelope`:

1. **Forest and tree convex-hull exactness**
   (`SimpleGraph.IsAcyclic.convexHull_bilinearMultigraph_eq_mccormickGraphSet`,
   `SimpleGraph.IsTree.convexHull_bilinearMultigraph_eq_mccormickGraphSet`): leaf-peeling
   conditional-probability gluing over finite acyclic simple graphs via
   `SimpleGraph.IsAcyclic.exists_degree_le_one`, and specialization to finite trees.
2. **Induced-subgraph inheritance and obstruction transfer**
   (`Optimization.convexHull_bilinearMultigraph_induce_eq_mccormickGraphSet`,
   `Optimization.convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_induce`,
   `Optimization.convexHull_bilinearMultigraph_ssubset_mccormickGraphSet_of_induce`): exactness on
   `G` restricts to every induced subgraph `G.induce S`, so any induced-subgraph relaxation gap
   transfers to strict inclusion on `G`.
3. **Explicit four-cycle strict relaxation gap** (`Optimization.fourCycleGraph`,
   `Optimization.convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet`,
   `Optimization.convexHull_bilinearMultigraph_fourCycleGraph_ne_mccormickGraphSet`): strict
   inclusion `convexHull ℝ (bilinearMultigraph fourCycleGraph l u) ⊂
   mccormickGraphSet fourCycleGraph l u` on every strict box `∀ i, l i < u i`, proved via the
   Padberg-type valid inequality `z₀₁ + z₁₂ + z₂₃ - z₃₀ ≤ t₁ + t₂` on `[0, 1]⁴` transported across
   the positive affine normalization `tᵢ = (xᵢ - lᵢ) / (uᵢ - lᵢ)`.

## Main declarations

- **Forest and tree exactness**:
  `SimpleGraph.IsAcyclic.convexHull_bilinearMultigraph_eq_mccormickGraphSet`,
  `SimpleGraph.IsTree.convexHull_bilinearMultigraph_eq_mccormickGraphSet`.
- **Induced-subgraph inheritance and obstructions**:
  `Optimization.convexHull_bilinearMultigraph_induce_eq_mccormickGraphSet`,
  `Optimization.convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_induce`,
  `Optimization.convexHull_bilinearMultigraph_ssubset_mccormickGraphSet_of_induce`.
- **Four-cycle strict separation**: `Optimization.fourCycleGraph`,
  `Optimization.instDecidableRelFourCycleGraphAdj`, `Optimization.fourCycleGraph_def`,
  `Optimization.fourCycleGraph_adj_iff`, `Optimization.fourCycleGraph_eq_cycleGraph`,
  `Optimization.convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet`,
  `Optimization.convexHull_bilinearMultigraph_fourCycleGraph_ne_mccormickGraphSet`.

## References

* Gabor Riccardi, Ambrogio Maria Bernardelli, Stefano Gualandi, *Theoretical Perspectives on
  Jabr-Type Convex Relaxations for AC Optimal Power Flow*, arXiv:2604.00664 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Leaf-Peeling Helpers for Forest Exactness -/

section ForestHelpers

private lemma exists_unit_weight_of_mem_Icc {l u x : ℝ} (hx : x ∈ Set.Icc l u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * u + (1 - t) * l = x := by
  by_cases hlu : l = u
  · subst hlu
    exact ⟨0, le_rfl, zero_le_one, by linarith [le_antisymm hx.2 hx.1]⟩
  · have hd : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) hlu)
    refine ⟨(x - l) / (u - l), div_nonneg (sub_nonneg.mpr hx.1) hd.le,
      (div_le_one hd).mpr (by linarith [hx.2]), ?_⟩
    field_simp [hd.ne']; ring

private def induceEdgeMap {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : (G.induce S).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.val, by
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b => exact G.mem_edgeSet.mpr ((G.induce S).mem_edgeSet.mp he₀)⟩

private lemma induceEdgeMap_injective {V : Type*} {G : SimpleGraph V} {S : Set V} :
    Function.Injective (induceEdgeMap (G := G) (S := S)) := fun _ _ h ↦
  Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

private lemma edgeBilinearEval_induceEdgeMap {V : Type*} {G : SimpleGraph V} {S : Set V}
    (x : V → ℝ) (e : (G.induce S).edgeSet) :
    edgeBilinearEval x (induceEdgeMap e).val = edgeBilinearEval (x ∘ Subtype.val) e.val := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hmap : (induceEdgeMap (G := G) (S := S) ⟨s(a, b), he₀⟩).val = s(a.val, b.val) := rfl
    rw [hmap, edgeBilinearEval_mk, edgeBilinearEval_mk]
    rfl

private def boolPiSplitEquiv {V : Type*} [DecidableEq V] (k : V) :
    (V → Bool) ≃ (↑{v : V | v ≠ k} → Bool) × Bool where
  toFun w := (fun a ↦ w a.val, w k)
  invFun p v := if hv : v = k then p.2 else p.1 ⟨v, hv⟩
  left_inv w := by
    funext v; by_cases hv : v = k
    · subst hv; simp
    · simp [hv]
  right_inv p := by
    ext a
    · have ha : a.val ≠ k := a.property
      simp [ha]
    · simp

private lemma boolPiSplitEquiv_symm_sub {V : Type*} [DecidableEq V] {k : V}
    (w' : ↑{v : V | v ≠ k} → Bool) (b : Bool) :
    (fun a : ↑{v : V | v ≠ k} ↦ (boolPiSplitEquiv k).symm (w', b) a.val) = w' := by
  funext a
  have ha : a.val ≠ k := a.property
  simp [boolPiSplitEquiv, ha]

private lemma boolPiSplitEquiv_symm_self {V : Type*} [DecidableEq V] (k : V)
    (w' : ↑{v : V | v ≠ k} → Bool) (b : Bool) :
    (boolPiSplitEquiv k).symm (w', b) k = b := by
  simp [boolPiSplitEquiv]

private lemma boolPiSplitEquiv_symm_ne {V : Type*} [DecidableEq V] {k v : V} (hv : v ≠ k)
    (w' : ↑{v : V | v ≠ k} → Bool) (b : Bool) :
    (boolPiSplitEquiv k).symm (w', b) v = w' ⟨v, hv⟩ := by
  simp [boolPiSplitEquiv, hv]

private lemma sum_boolPiSplit {V : Type*} [Fintype V] [DecidableEq V] (k : V)
    (F : (V → Bool) → ℝ) :
    (∑ w : V → Bool, F w) =
      ∑ w' : ↑{v : V | v ≠ k} → Bool,
        (F ((boolPiSplitEquiv k).symm (w', true)) +
          F ((boolPiSplitEquiv k).symm (w', false))) := by
  rw [← (boolPiSplitEquiv k).symm.sum_comp F, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun w' _ ↦ Fintype.sum_bool _

private lemma induce_mccormick_restrict {V : Type*} {G : SimpleGraph V} {l u : V → ℝ}
    {x : V → ℝ} {y : G.edgeSet → ℝ} (hxy : (x, y) ∈ mccormickGraphSet G l u) (S : Set V) :
    (x ∘ Subtype.val, fun e ↦ y (induceEdgeMap e)) ∈
      mccormickGraphSet (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val) := by
  rw [mem_mccormickGraphSet_iff] at hxy ⊢
  rcases hxy with ⟨hx, hy⟩
  exact ⟨⟨fun a ↦ hx.1 a.val, fun a ↦ hx.2 a.val⟩, fun a b hab ↦ hy a.val b.val hab⟩

private lemma peel_isolated_weights {V : Type*} [Finite V]
    {G : SimpleGraph V} {l u x : V → ℝ} {y : G.edgeSet → ℝ} (k : V)
    (hno_adj : ∀ v, ¬ G.Adj k v) (hxk : x k ∈ Set.Icc (l k) (u k))
    (hIH : HasMultigraphVertexWeights (G.induce {v : V | v ≠ k})
      (l ∘ Subtype.val) (u ∘ Subtype.val) (x ∘ Subtype.val) (fun e ↦ y (induceEdgeMap e))) :
    HasMultigraphVertexWeights G l u x y := by
  cases nonempty_fintype V
  classical
  rw [hasMultigraphVertexWeights_iff] at hIH ⊢
  rcases hIH with ⟨μ, hμ_nn, hμ_sum, hμ_x, hμ_y⟩
  obtain ⟨t, ht0, ht1, htxk⟩ := exists_unit_weight_of_mem_Icc hxk
  let κ : Bool → ℝ := fun b ↦ if b then t else 1 - t
  have hκ_nn : ∀ b, 0 ≤ κ b := fun b ↦ by cases b <;> simp [κ] <;> linarith
  have hκ_sum : κ true + κ false = 1 := by simp [κ]
  refine ⟨fun w ↦ μ (fun a ↦ w a.val) * κ (w k),
    fun w ↦ mul_nonneg (hμ_nn _) (hκ_nn _), ?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [sum_boolPiSplit k, ← hμ_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_sub,
      boolPiSplitEquiv_symm_self, boolPiSplitEquiv_symm_self, ← mul_add, hκ_sum, mul_one]
  · dsimp only
    by_cases hik : i = k
    · subst hik
      rw [sum_boolPiSplit i]
      have hstep : ∀ w' : ↑{v : V | v ≠ i} → Bool,
          (μ fun a ↦ (boolPiSplitEquiv i).symm (w', true) a.val) *
            κ ((boolPiSplitEquiv i).symm (w', true) i) *
            (if (boolPiSplitEquiv i).symm (w', true) i then u i else l i) +
          (μ fun a ↦ (boolPiSplitEquiv i).symm (w', false) a.val) *
            κ ((boolPiSplitEquiv i).symm (w', false) i) *
            (if (boolPiSplitEquiv i).symm (w', false) i then u i else l i) =
          μ w' * x i := fun w' ↦ by
        rw [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_sub,
          boolPiSplitEquiv_symm_self, boolPiSplitEquiv_symm_self]
        simp only [↓reduceIte, Bool.false_eq_true, κ]
        linear_combination μ w' * htxk
      simp_rw [hstep, ← Finset.sum_mul, hμ_sum, one_mul]
    · rw [sum_boolPiSplit k]
      have hxi : x i = ∑ w', μ w' * (if w' ⟨i, hik⟩ then u i else l i) := hμ_x ⟨i, hik⟩
      rw [hxi]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_sub,
        boolPiSplitEquiv_symm_self, boolPiSplitEquiv_symm_self,
        boolPiSplitEquiv_symm_ne hik, boolPiSplitEquiv_symm_ne hik]
      linear_combination -μ w' * (if w' ⟨i, hik⟩ then u i else l i) * hκ_sum
  · dsimp only
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeSet.mp he₀
      have hik : i ≠ k := fun h ↦ hno_adj j (h ▸ hadj)
      have hjk : j ≠ k := fun h ↦ hno_adj i (h ▸ hadj.symm)
      let e' : (G.induce {v : V | v ≠ k}).edgeSet :=
        ⟨s(⟨i, hik⟩, ⟨j, hjk⟩), (G.induce _).mem_edgeSet.mpr hadj⟩
      have he_eq : (⟨s(i, j), he₀⟩ : G.edgeSet) = induceEdgeMap e' := rfl
      rw [he_eq, hμ_y e', sum_boolPiSplit k]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      have hmap : (induceEdgeMap e').val = s(i, j) := rfl
      have he'1 : e'.val = s(⟨i, hik⟩, ⟨j, hjk⟩) := rfl
      rw [hmap, he'1]
      simp only [edgeBilinearEval_mk, boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
        boolPiSplitEquiv_symm_ne hik, boolPiSplitEquiv_symm_ne hjk, Function.comp_apply]
      linear_combination
        -μ w' * ((if w' ⟨i, hik⟩ then u i else l i) * (if w' ⟨j, hjk⟩ then u j else l j)) * hκ_sum

private lemma peel_leaf_weights_with_kernel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l u x : V → ℝ} {y : G.edgeSet → ℝ} {k h : V}
    (hadj : G.Adj h k) (huniq : ∀ v, G.Adj k v → v = h)
    {μ : (↑{v : V | v ≠ k} → Bool) → ℝ} (hμ_nn : ∀ w', 0 ≤ μ w') (hμ_sum : ∑ w', μ w' = 1)
    (hμ_x : ∀ a : ↑{v : V | v ≠ k},
      x a.val = ∑ w', μ w' * (if w' a then u a.val else l a.val))
    (hμ_y : ∀ e' : (G.induce {v : V | v ≠ k}).edgeSet,
      y (induceEdgeMap e') =
        ∑ w', μ w' *
          edgeBilinearEval (fun a : ↑{v : V | v ≠ k} ↦ if w' a then u a.val else l a.val) e'.val)
    (κ : Bool → Bool → ℝ) (hκ_nn : ∀ bh bk, 0 ≤ κ bh bk) (hκ_sum : ∀ bh, κ bh true + κ bh false = 1)
    (hxk : x k = ∑ w', μ w' * (κ (w' ⟨h, hadj.ne⟩) true * u k + κ (w' ⟨h, hadj.ne⟩) false * l k))
    (hyhk : y ⟨s(h, k), G.mem_edgeSet.mpr hadj⟩ =
      ∑ w', μ w' * ((if w' ⟨h, hadj.ne⟩ then u h else l h) *
        (κ (w' ⟨h, hadj.ne⟩) true * u k + κ (w' ⟨h, hadj.ne⟩) false * l k))) :
    HasMultigraphVertexWeights G l u x y := by
  have hhk : h ≠ k := hadj.ne
  rw [hasMultigraphVertexWeights_iff]
  refine ⟨fun w ↦ μ (fun a ↦ w a.val) * κ (w h) (w k),
    fun w ↦ mul_nonneg (hμ_nn _) (hκ_nn _ _), ?_, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [sum_boolPiSplit k, ← hμ_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    simp only [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
      boolPiSplitEquiv_symm_ne hhk]
    rw [← mul_add, hκ_sum, mul_one]
  · dsimp only
    by_cases hik : i = k
    · subst hik
      rw [sum_boolPiSplit i, hxk]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      simp only [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
        boolPiSplitEquiv_symm_ne hhk, ↓reduceIte, Bool.false_eq_true]
      ring
    · rw [sum_boolPiSplit k]
      have hxi : x i = ∑ w', μ w' * (if w' ⟨i, hik⟩ then u i else l i) := hμ_x ⟨i, hik⟩
      rw [hxi]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      simp only [boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
        boolPiSplitEquiv_symm_ne hhk, boolPiSplitEquiv_symm_ne hik]
      linear_combination
        -μ w' * (if w' ⟨i, hik⟩ then u i else l i) * hκ_sum (w' ⟨h, hhk⟩)
  · dsimp only
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hij : G.Adj i j := G.mem_edgeSet.mp he₀
      by_cases hik : i = k
      · subst hik
        have hjh : j = h := huniq j hij
        subst hjh
        have he_eq : (⟨s(i, j), he₀⟩ : G.edgeSet) = ⟨s(j, i), G.mem_edgeSet.mpr hadj⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [he_eq, hyhk, sum_boolPiSplit i]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp only [edgeBilinearEval_mk, boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
          boolPiSplitEquiv_symm_ne hhk, ↓reduceIte, Bool.false_eq_true]
        ring
      · by_cases hjk : j = k
        · subst hjk
          have hih : i = h := huniq i hij.symm
          subst hih
          rw [hyhk, sum_boolPiSplit j]
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          simp only [edgeBilinearEval_mk, boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
            boolPiSplitEquiv_symm_ne hhk, ↓reduceIte, Bool.false_eq_true]
          ring
        · let e' : (G.induce {v : V | v ≠ k}).edgeSet :=
            ⟨s(⟨i, hik⟩, ⟨j, hjk⟩), (G.induce _).mem_edgeSet.mpr hij⟩
          have he_eq : (⟨s(i, j), he₀⟩ : G.edgeSet) = induceEdgeMap e' := rfl
          rw [he_eq, hμ_y e', sum_boolPiSplit k]
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          have hmap : (induceEdgeMap e').val = s(i, j) := rfl
          have he'1 : e'.val = s(⟨i, hik⟩, ⟨j, hjk⟩) := rfl
          rw [hmap, he'1]
          simp only [edgeBilinearEval_mk, boolPiSplitEquiv_symm_sub, boolPiSplitEquiv_symm_self,
            boolPiSplitEquiv_symm_ne hhk, boolPiSplitEquiv_symm_ne hik,
            boolPiSplitEquiv_symm_ne hjk]
          linear_combination -μ w' *
            ((if w' ⟨i, hik⟩ then u i else l i) * (if w' ⟨j, hjk⟩ then u j else l j)) *
            hκ_sum (w' ⟨h, hhk⟩)

private lemma peel_leaf_weights_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l u x : V → ℝ} {y : G.edgeSet → ℝ} {k h : V}
    (hadj : G.Adj h k) (huniq : ∀ v, G.Adj k v → v = h) (heq_h : l h = u h)
    {μ : (↑{v : V | v ≠ k} → Bool) → ℝ} (hμ_nn : ∀ w', 0 ≤ μ w') (hμ_sum : ∑ w', μ w' = 1)
    (hμ_x : ∀ a : ↑{v : V | v ≠ k},
      x a.val = ∑ w', μ w' * (if w' a then u a.val else l a.val))
    (hμ_y : ∀ e' : (G.induce {v : V | v ≠ k}).edgeSet,
      y (induceEdgeMap e') =
        ∑ w', μ w' *
          edgeBilinearEval (fun a : ↑{v : V | v ≠ k} ↦ if w' a then u a.val else l a.val) e'.val)
    {α : Bool × Bool → ℝ} (hα_nn : ∀ c, 0 ≤ α c) (hα_sum : ∑ c, α c = 1)
    (hα_xk : x k = ∑ c, α c * (if c.2 then u k else l k))
    (hα_y : y ⟨s(h, k), G.mem_edgeSet.mpr hadj⟩ =
      ∑ c, α c * ((if c.1 then u h else l h) * (if c.2 then u k else l k))) :
    HasMultigraphVertexWeights G l u x y := by
  let t := α (true, true) + α (false, true)
  have h1t : 1 - t = α (true, false) + α (false, false) := by
    have hs : α (true, true) + α (true, false) + (α (false, true) + α (false, false)) = 1 := by
      simpa [Fintype.sum_prod_type] using hα_sum
    dsimp [t]; linarith
  have hxk_eq : t * u k + (1 - t) * l k = x k := by
    rw [hα_xk, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    dsimp [t]; rw [h1t]; ring
  have hy_eq : y ⟨s(h, k), G.mem_edgeSet.mpr hadj⟩ = l h * x k := by
    rw [hα_y, ← hxk_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← heq_h, ↓reduceIte, Bool.false_eq_true]
    dsimp [t]; rw [h1t]; ring
  refine peel_leaf_weights_with_kernel hadj huniq hμ_nn hμ_sum hμ_x hμ_y
    (fun _ bk ↦ if bk then t else 1 - t)
    (fun _ bk ↦ by
      cases bk
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [h1t]
        exact add_nonneg (hα_nn _) (hα_nn _)
      · simp only [↓reduceIte]; exact add_nonneg (hα_nn _) (hα_nn _))
    (fun _ ↦ by simp)
    (by simp only [↓reduceIte, Bool.false_eq_true, hxk_eq, ← Finset.sum_mul, hμ_sum, one_mul]) ?_
  rw [hy_eq]
  have hterm : ∀ w' : ↑{v : V | v ≠ k} → Bool,
      μ w' * ((if w' ⟨h, hadj.ne⟩ then u h else l h) *
        ((if true then t else 1 - t) * u k + (if false then t else 1 - t) * l k)) =
      μ w' * (l h * x k) := fun w' ↦ by
    simp only [← heq_h, ite_self, ↓reduceIte, Bool.false_eq_true, hxk_eq]
  rw [Finset.sum_congr rfl fun w' _ ↦ hterm w', ← Finset.sum_mul, hμ_sum, one_mul]

private lemma peel_leaf_weights {V : Type*} [Finite V]
    {G : SimpleGraph V} {l u x : V → ℝ} {y : G.edgeSet → ℝ} {k h : V}
    (hadj : G.Adj h k) (huniq : ∀ v, G.Adj k v → v = h) (hlh : l h ≤ u h)
    (hhk_mc : HasBilinearCornerWeights (l h) (u h) (l k) (u k) (x h) (x k)
      (y ⟨s(h, k), G.mem_edgeSet.mpr hadj⟩))
    (hIH : HasMultigraphVertexWeights (G.induce {v : V | v ≠ k})
      (l ∘ Subtype.val) (u ∘ Subtype.val) (x ∘ Subtype.val) (fun e ↦ y (induceEdgeMap e))) :
    HasMultigraphVertexWeights G l u x y := by
  cases nonempty_fintype V
  classical
  rw [hasMultigraphVertexWeights_iff] at hIH
  rcases hIH with ⟨μ, hμ_nn, hμ_sum, hμ_x, hμ_y⟩
  rw [hasBilinearCornerWeights_iff] at hhk_mc
  rcases hhk_mc with ⟨α, hα_nn, hα_sum, hα_xh, hα_xk, hα_y⟩
  have hhk : h ≠ k := hadj.ne
  let hS : ↑{v : V | v ≠ k} := ⟨h, hhk⟩
  by_cases heq_h : l h = u h
  · exact peel_leaf_weights_eq hadj huniq heq_h hμ_nn hμ_sum hμ_x hμ_y hα_nn hα_sum hα_xk hα_y
  · have hlt_h : l h < u h := lt_of_le_of_ne hlh heq_h
    set p₁ := ∑ w', if w' hS then μ w' else 0
    set p₀ := ∑ w', if w' hS then 0 else μ w'
    have hp_nn₁ : 0 ≤ p₁ := Finset.sum_nonneg fun w' _ ↦ by cases w' hS <;> simp [hμ_nn w']
    have hp_nn₀ : 0 ≤ p₀ := Finset.sum_nonneg fun w' _ ↦ by cases w' hS <;> simp [hμ_nn w']
    have hp_sum : p₁ + p₀ = 1 := by
      simp only [p₁, p₀, ← Finset.sum_add_distrib, ← hμ_sum]
      exact Finset.sum_congr rfl fun w' _ ↦ by cases w' hS <;> simp
    have hp_xh : p₁ * u h + p₀ * l h = x h := by
      have hxh_eq : x h = ∑ w', μ w' * (if w' hS then u h else l h) := hμ_x hS
      rw [hxh_eq]
      simp only [p₁, p₀, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w' _ ↦ by cases w' hS <;> simp
    set q₁ := α (true, true) + α (true, false)
    set q₀ := α (false, true) + α (false, false)
    have hq_sum : q₁ + q₀ = 1 := by simpa [Fintype.sum_prod_type, q₁, q₀] using hα_sum
    have hq_xh : q₁ * u h + q₀ * l h = x h := by
      rw [hα_xh, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, q₁, q₀]; ring
    have hp₁_eq : p₁ = q₁ := by
      have hdiff : (p₁ - q₁) * (u h - l h) = 0 := by
        linear_combination (hp_xh - hq_xh) - l h * (hp_sum - hq_sum)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hlt_h.ne'))
    have hp₀_eq : p₀ = q₀ := by linarith
    set κ : Bool → Bool → ℝ := fun bh bk ↦
      if bh then (if p₁ = 0 then (if bk then 1 else 0) else α (true, bk) / p₁)
      else (if p₀ = 0 then (if bk then 1 else 0) else α (false, bk) / p₀)
    have hκ_nn : ∀ bh bk, 0 ≤ κ bh bk := by
      intro bh bk
      cases bh
      · simp only [κ, Bool.false_eq_true, ↓reduceIte]
        by_cases hp₀_z : p₀ = 0
        · cases bk <;> simp [hp₀_z]
        · simp only [hp₀_z, ↓reduceIte]; exact div_nonneg (hα_nn _) hp_nn₀
      · simp only [κ, ↓reduceIte]
        by_cases hp₁_z : p₁ = 0
        · cases bk <;> simp [hp₁_z]
        · simp only [hp₁_z, ↓reduceIte]; exact div_nonneg (hα_nn _) hp_nn₁
    have hκ_sum : ∀ bh, κ bh true + κ bh false = 1 := by
      intro bh
      cases bh
      · simp only [κ, Bool.false_eq_true, ↓reduceIte]
        by_cases hp₀_z : p₀ = 0
        · simp [hp₀_z]
        · simp only [hp₀_z, ↓reduceIte, ← add_div]
          have hq₀_def : α (false, true) + α (false, false) = p₀ := hp₀_eq.symm
          rw [hq₀_def, div_self hp₀_z]
      · simp only [κ, ↓reduceIte]
        by_cases hp₁_z : p₁ = 0
        · simp [hp₁_z]
        · simp only [hp₁_z, ↓reduceIte, ← add_div]
          have hq₁_def : α (true, true) + α (true, false) = p₁ := hp₁_eq.symm
          rw [hq₁_def, div_self hp₁_z]
    have hjoint₁ : ∀ bk, p₁ * κ true bk = α (true, bk) := by
      intro bk; simp only [κ, ↓reduceIte]
      by_cases hp₁_z : p₁ = 0
      · have hq₁_z : q₁ = 0 := hp₁_eq.symm.trans hp₁_z
        have htt := hα_nn (true, true); have htf := hα_nn (true, false)
        simp only [hp₁_z, zero_mul]; cases bk <;> linarith
      · simp only [hp₁_z, ↓reduceIte, mul_div_cancel₀ _ hp₁_z]
    have hjoint₀ : ∀ bk, p₀ * κ false bk = α (false, bk) := by
      intro bk; simp only [κ, Bool.false_eq_true, ↓reduceIte]
      by_cases hp₀_z : p₀ = 0
      · have hq₀_z : q₀ = 0 := hp₀_eq.symm.trans hp₀_z
        have hft := hα_nn (false, true); have hff := hα_nn (false, false)
        simp only [hp₀_z, zero_mul]; cases bk <;> linarith
      · simp only [hp₀_z, ↓reduceIte, mul_div_cancel₀ _ hp₀_z]
    have hsplit_sum : ∀ c₁ c₀ : ℝ,
        (∑ w', μ w' * (if w' hS then c₁ else c₀)) = p₁ * c₁ + p₀ * c₀ := by
      intro c₁ c₀
      simp only [p₁, p₀, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w' _ ↦ by cases w' hS <;> simp
    refine peel_leaf_weights_with_kernel hadj huniq hμ_nn hμ_sum hμ_x hμ_y κ hκ_nn hκ_sum ?_ ?_
    · have hsum1 : (∑ w', μ w' * (κ (w' hS) true * u k + κ (w' hS) false * l k)) =
          p₁ * (κ true true * u k + κ true false * l k) +
            p₀ * (κ false true * u k + κ false false * l k) := by
        rw [← hsplit_sum]
        exact Finset.sum_congr rfl fun w' _ ↦ by cases w' hS <;> rfl
      rw [hsum1, show p₁ * (κ true true * u k + κ true false * l k) +
          p₀ * (κ false true * u k + κ false false * l k) =
          p₁ * κ true true * u k + p₁ * κ true false * l k +
          p₀ * κ false true * u k + p₀ * κ false false * l k by ring,
        hjoint₁ true, hjoint₁ false, hjoint₀ true, hjoint₀ false, hα_xk, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring
    · have hsum2 : (∑ w', μ w' * ((if w' hS then u h else l h) *
            (κ (w' hS) true * u k + κ (w' hS) false * l k))) =
          p₁ * (u h * (κ true true * u k + κ true false * l k)) +
            p₀ * (l h * (κ false true * u k + κ false false * l k)) := by
        rw [← hsplit_sum]
        exact Finset.sum_congr rfl fun w' _ ↦ by cases w' hS <;> rfl
      rw [hsum2, show p₁ * (u h * (κ true true * u k + κ true false * l k)) +
          p₀ * (l h * (κ false true * u k + κ false false * l k)) =
          p₁ * κ true true * (u h * u k) + p₁ * κ true false * (u h * l k) +
          p₀ * κ false true * (l h * u k) + p₀ * κ false false * (l h * l k) by ring,
        hjoint₁ true, hjoint₁ false, hjoint₀ true, hjoint₀ false, hα_y, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring

end ForestHelpers

end Optimization

/-! ### Forest & Tree McCormick Exactness -/

namespace SimpleGraph

open Optimization

universe u in
/-- **Bilinear Forest McCormick Exactness Theorem**: for every finite acyclic simple graph (forest)
`G : SimpleGraph V` and every nonempty hyperbox `∀ i, l i ≤ u i`, the pairwise McCormick relaxation
equals the exact convex hull of `Optimization.bilinearMultigraph G l u`. -/
theorem IsAcyclic.convexHull_bilinearMultigraph_eq_mccormickGraphSet
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph G l u) = mccormickGraphSet G l u := by
  have := Fintype.ofFinite V
  refine Set.Subset.antisymm (convexHull_bilinearMultigraph_subset_mccormickGraphSet hlu) ?_
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : H.IsAcyclic)
      (hn : Fintype.card W = n) (lo hi : W → ℝ) (hlo : ∀ i, lo i ≤ hi i)
      (x : W → ℝ) (y : H.edgeSet → ℝ),
      (x, y) ∈ mccormickGraphSet H lo hi → HasMultigraphVertexWeights H lo hi x y by
    rintro ⟨x, y⟩ hxy
    exact (mem_convexHull_bilinearMultigraph_iff_hasMultigraphVertexWeights hlu).mpr
      (hmain (Fintype.card V) G hG rfl l u hlu x y hxy)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hH hn lo hi hlo x y hxy
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      rw [hasMultigraphVertexWeights_iff]
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun i ↦ isEmptyElim i, fun e ↦ ?_⟩
      exact False.elim (Sym2.ind (fun a _ ↦ isEmptyElim a) e.val)
    · have : Nonempty W := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨k, hdeg⟩ := hH.exists_degree_le_one
      have hcard_lt : Fintype.card ↑{v : W | v ≠ k} < n := by
        rw [← hn]
        refine Fintype.card_lt_of_injective_not_surjective
          (Subtype.val : ↑{v : W | v ≠ k} → W) Subtype.val_injective fun hsurj ↦ ?_
        obtain ⟨a, ha⟩ := hsurj k
        exact a.property ha
      have hIH : HasMultigraphVertexWeights (H.induce {v : W | v ≠ k})
          (lo ∘ Subtype.val) (hi ∘ Subtype.val) (x ∘ Subtype.val)
          (fun e ↦ y (induceEdgeMap e)) :=
        ih (Fintype.card ↑{v : W | v ≠ k}) hcard_lt (H.induce {v : W | v ≠ k})
          (hH.induce {v : W | v ≠ k}) rfl (lo ∘ Subtype.val) (hi ∘ Subtype.val)
          (fun a ↦ hlo a.val) (x ∘ Subtype.val) (fun e ↦ y (induceEdgeMap e))
          (induce_mccormick_restrict hxy {v : W | v ≠ k})
      rw [mem_mccormickGraphSet_iff] at hxy
      have hdeg_cases : H.degree k = 0 ∨ H.degree k = 1 := by omega
      rcases hdeg_cases with hdeg0 | hdeg1
      · have hno_adj : ∀ v, ¬ H.Adj k v := by
          intro v hadj
          have hmem : v ∈ H.neighborFinset k := (H.mem_neighborFinset k v).mpr hadj
          have hcard := H.card_neighborFinset_eq_degree k
          rw [hdeg0, Finset.card_eq_zero] at hcard
          simp [hcard] at hmem
        exact peel_isolated_weights k hno_adj ⟨hxy.1.1 k, hxy.1.2 k⟩ hIH
      · obtain ⟨h, hadj_kh, huniq⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hdeg1
        exact peel_leaf_weights hadj_kh.symm (fun v hv ↦ huniq v hv) (hlo h)
          (hxy.2 h k hadj_kh.symm) hIH

/-- **Bilinear Tree McCormick Exactness Theorem**: for every finite tree `G : SimpleGraph V` and
every nonempty hyperbox `∀ i, l i ≤ u i`, the pairwise McCormick relaxation equals the exact convex
hull of `Optimization.bilinearMultigraph G l u`. -/
theorem IsTree.convexHull_bilinearMultigraph_eq_mccormickGraphSet
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (bilinearMultigraph G l u) = mccormickGraphSet G l u :=
  hG.isAcyclic.convexHull_bilinearMultigraph_eq_mccormickGraphSet hlu

end SimpleGraph

namespace Optimization

/-! ### Induced Subgraph Exactness Inheritance and Obstruction Transfer -/

section InduceObstruction

/-- If McCormick relaxation is convex-hull exact on `G` over `[l, u]` (`∀ i, l i ≤ u i`), then it
is also exact on every induced subgraph `G.induce S` over the restricted hyperbox. -/
theorem convexHull_bilinearMultigraph_induce_eq_mccormickGraphSet
    {V : Type*} {G : SimpleGraph V} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i)
    (hG : convexHull ℝ (bilinearMultigraph G l u) = mccormickGraphSet G l u) (S : Set V) :
    convexHull ℝ (bilinearMultigraph (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val)) =
      mccormickGraphSet (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val) := by
  classical
  refine Set.Subset.antisymm
    (convexHull_bilinearMultigraph_subset_mccormickGraphSet fun a ↦ hlu a.val) ?_
  rintro ⟨x', y'⟩ hxy'
  rw [mem_mccormickGraphSet_iff] at hxy'
  let x : V → ℝ := fun i ↦ if hi : i ∈ S then x' ⟨i, hi⟩ else l i
  let y : G.edgeSet → ℝ := fun e ↦
    if h : ∃ e' : (G.induce S).edgeSet, induceEdgeMap e' = e then y' h.choose
    else edgeBilinearEval x e.val
  have hx_mem : x ∈ Set.Icc l u :=
    ⟨fun i ↦ by
      dsimp only [x]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte]; exact hxy'.1.1 ⟨i, hi⟩
      · simp [hi],
     fun i ↦ by
      dsimp only [x]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte]; exact hxy'.1.2 ⟨i, hi⟩
      · simp [hi, hlu i]⟩
  have hy_induce : ∀ e' : (G.induce S).edgeSet, y (induceEdgeMap e') = y' e' := by
    intro e'
    have hex : ∃ e'' : (G.induce S).edgeSet, induceEdgeMap e'' = induceEdgeMap e' := ⟨e', rfl⟩
    simp only [y, hex, ↓reduceDIte]
    exact congrArg y' (induceEdgeMap_injective hex.choose_spec)
  have hxy_G : (x, y) ∈ mccormickGraphSet G l u := by
    rw [mem_mccormickGraphSet_iff]
    refine ⟨hx_mem, fun i j hij ↦ ?_⟩
    dsimp only
    by_cases hijS : i ∈ S ∧ j ∈ S
    · rcases hijS with ⟨hi, hj⟩
      let e' : (G.induce S).edgeSet :=
        ⟨s(⟨i, hi⟩, ⟨j, hj⟩), (G.induce S).mem_edgeSet.mpr hij⟩
      have he_eq : (⟨s(i, j), G.mem_edgeSet.mpr hij⟩ : G.edgeSet) = induceEdgeMap e' := rfl
      rw [he_eq, hy_induce e']
      simpa [x, hi, hj] using hxy'.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    · have hno : ¬ ∃ e' : (G.induce S).edgeSet,
          induceEdgeMap e' = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ := by
        rintro ⟨⟨e₀, he₀⟩, heq⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hsym : s(a.val, b.val) = s(i, j) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hijS ⟨a.property, b.property⟩
          · exact hijS ⟨b.property, a.property⟩
      have hy_mul : y ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = x i * x j := by
        simp only [y, hno, ↓reduceDIte, edgeBilinearEval_mk]
      rw [hy_mul]
      exact (isMcCormickPair_mul ⟨hx_mem.1 i, hx_mem.2 i⟩
        ⟨hx_mem.1 j, hx_mem.2 j⟩).hasBilinearCornerWeights
  rw [← hG] at hxy_G
  let res : ((V → ℝ) × (G.edgeSet → ℝ)) →ₗ[ℝ]
      ((S → ℝ) × ((G.induce S).edgeSet → ℝ)) :=
    { toFun := fun p ↦ (p.1 ∘ Subtype.val, fun e' ↦ p.2 (induceEdgeMap e'))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_xy : res (x, y) = (x', y') := by
    ext a
    · simp [res, x]
    · simp [res, hy_induce a]
  have hres_img : res '' bilinearMultigraph G l u ⊆
      bilinearMultigraph (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val) := by
    rintro _ ⟨⟨z, w⟩, hzw, rfl⟩
    rw [mem_bilinearMultigraph_iff] at hzw ⊢
    rcases hzw with ⟨hz, hw⟩
    dsimp only at hw
    refine ⟨⟨fun a ↦ hz.1 a.val, fun a ↦ hz.2 a.val⟩, fun e' ↦ ?_⟩
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hw (induceEdgeMap e'), edgeBilinearEval_induceEdgeMap]
  have hmem_img : (x', y') ∈ res '' convexHull ℝ (bilinearMultigraph G l u) :=
    ⟨(x, y), hxy_G, hres_xy⟩
  rw [res.image_convexHull] at hmem_img
  exact convexHull_mono hres_img hmem_img

/-- **Induced Subgraph Obstruction Transfer (`≠`)**: if McCormick relaxation fails to equal the
exact convex hull on an induced subgraph `G.induce S` (`∀ i, l i ≤ u i`), then it also fails on
`G`. -/
theorem convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_induce
    {V : Type*} {G : SimpleGraph V} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) {S : Set V}
    (hS : convexHull ℝ (bilinearMultigraph (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val)) ≠
      mccormickGraphSet (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val)) :
    convexHull ℝ (bilinearMultigraph G l u) ≠ mccormickGraphSet G l u :=
  fun hG ↦ hS (convexHull_bilinearMultigraph_induce_eq_mccormickGraphSet hlu hG S)

/-- **Induced Subgraph Obstruction Transfer (`⊂`)**: if McCormick relaxation has a strict
convex-hull gap on an induced subgraph `G.induce S` (`∀ i, l i ≤ u i`), then
`convexHull ℝ (bilinearMultigraph G l u) ⊂ mccormickGraphSet G l u` holds strictly on `G`. -/
theorem convexHull_bilinearMultigraph_ssubset_mccormickGraphSet_of_induce
    {V : Type*} {G : SimpleGraph V} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) {S : Set V}
    (hS : convexHull ℝ (bilinearMultigraph (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val)) ≠
      mccormickGraphSet (G.induce S) (l ∘ Subtype.val) (u ∘ Subtype.val)) :
    convexHull ℝ (bilinearMultigraph G l u) ⊂ mccormickGraphSet G l u :=
  Set.ssubset_iff_subset_ne.mpr ⟨convexHull_bilinearMultigraph_subset_mccormickGraphSet hlu,
    convexHull_bilinearMultigraph_ne_mccormickGraphSet_of_induce hlu hS⟩

end InduceObstruction

/-! ### Explicit Four-Cycle Strict Separation Theorem -/

section FourCycleGap

/-- The four-cycle simple graph on `Fin 4` with edges `0–1`, `1–2`, `2–3`, and `3–0`. -/
def fourCycleGraph : SimpleGraph (Fin 4) where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency relation on `Optimization.fourCycleGraph`. -/
instance instDecidableRelFourCycleGraphAdj : DecidableRel fourCycleGraph.Adj := fun i j ↦
  decidable_of_iff' (i + 1 = j ∨ j + 1 = i) (by rfl)

/-- Definitional unfolding of `Optimization.fourCycleGraph`. -/
theorem fourCycleGraph_def :
    fourCycleGraph =
      { Adj := fun i j ↦ i + 1 = j ∨ j + 1 = i
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨by decide⟩ } := by
  rfl

@[simp, grind =]
theorem fourCycleGraph_adj_iff {i j : Fin 4} :
    fourCycleGraph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  rfl

/-- `Optimization.fourCycleGraph` coincides with `SimpleGraph.cycleGraph 4`. -/
theorem fourCycleGraph_eq_cycleGraph : fourCycleGraph = SimpleGraph.cycleGraph 4 := by
  ext i j
  revert i j
  decide

private lemma isMcCormickPair_midpoint_lower {l₁ u₁ l₂ u₂ : ℝ} (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    IsMcCormickPair l₁ u₁ l₂ u₂ ((l₁ + u₁) / 2) ((l₂ + u₂) / 2) ((l₁ * u₂ + u₁ * l₂) / 2) := by
  rw [isMcCormickPair_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hl₂)]

private lemma isMcCormickPair_midpoint_upper {l₁ u₁ l₂ u₂ : ℝ} (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂) :
    IsMcCormickPair l₁ u₁ l₂ u₂ ((l₁ + u₁) / 2) ((l₂ + u₂) / 2) ((l₁ * l₂ + u₁ * u₂) / 2) := by
  rw [isMcCormickPair_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_,
    by linarith, by linarith⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hl₂)]

/-- **Four-Cycle Strict Separation Theorem (`⊂`)**: on every strict hyperbox
`∀ i : Fin 4, l i < u i`, the pairwise McCormick relaxation strictly contains the convex hull of
`Optimization.bilinearMultigraph fourCycleGraph l u`. -/
theorem convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet
    {l u : Fin 4 → ℝ} (hl : ∀ i, l i < u i) :
    convexHull ℝ (bilinearMultigraph fourCycleGraph l u) ⊂
      mccormickGraphSet fourCycleGraph l u := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ (hl i).le
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨convexHull_bilinearMultigraph_subset_mccormickGraphSet hlu, fun heq ↦ ?_⟩
  let e01 : fourCycleGraph.edgeSet := ⟨s(0, 1), fourCycleGraph.mem_edgeSet.mpr (by decide)⟩
  let e12 : fourCycleGraph.edgeSet := ⟨s(1, 2), fourCycleGraph.mem_edgeSet.mpr (by decide)⟩
  let e23 : fourCycleGraph.edgeSet := ⟨s(2, 3), fourCycleGraph.mem_edgeSet.mpr (by decide)⟩
  let e30 : fourCycleGraph.edgeSet := ⟨s(3, 0), fourCycleGraph.mem_edgeSet.mpr (by decide)⟩
  let x₀ : Fin 4 → ℝ := fun i ↦ (l i + u i) / 2
  let yLo : Sym2 (Fin 4) → ℝ :=
    Sym2.lift ⟨fun i j ↦ (l i * u j + u i * l j) / 2, fun i j ↦ by ring⟩
  let yHi : Sym2 (Fin 4) → ℝ :=
    Sym2.lift ⟨fun i j ↦ (l i * l j + u i * u j) / 2, fun i j ↦ by ring⟩
  let y₀ : fourCycleGraph.edgeSet → ℝ := fun e ↦ if e.val = s(3, 0) then yLo e.val else yHi e.val
  have hmc : (x₀, y₀) ∈ mccormickGraphSet fourCycleGraph l u := by
    rw [mem_mccormickGraphSet_iff_isMcCormickPair hlu]
    refine ⟨⟨fun i ↦ by dsimp [x₀]; linarith [hlu i],
      fun i ↦ by dsimp [x₀]; linarith [hlu i]⟩, fun i j hij ↦ ?_⟩
    dsimp [x₀, y₀, yLo, yHi]
    split_ifs
    · exact isMcCormickPair_midpoint_lower (hlu i) (hlu j)
    · exact isMcCormickPair_midpoint_upper (hlu i) (hlu j)
  rw [← heq] at hmc
  have hd : ∀ i, 0 < u i - l i := fun i ↦ sub_pos.mpr (hl i)
  let t : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x i ↦ (x i - l i) / (u i - l i)
  let z : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ → ℝ := fun x i j yij ↦
    (yij - l i * x j - l j * x i + l i * l j) / ((u i - l i) * (u j - l j))
  let L : (Fin 4 → ℝ) × (fourCycleGraph.edgeSet → ℝ) → ℝ := fun p ↦
    z p.1 0 1 (p.2 e01) + z p.1 1 2 (p.2 e12) + z p.1 2 3 (p.2 e23) - z p.1 3 0 (p.2 e30) -
      (t p.1 1 + t p.1 2)
  have ht_aff : ∀ (x₁ x₂ : Fin 4 → ℝ) (a b : ℝ), a + b = 1 → ∀ i,
      t (a • x₁ + b • x₂) i = a * t x₁ i + b * t x₂ i := by
    intro x₁ x₂ a b hab i
    change ((a * x₁ i + b * x₂ i) - l i) / (u i - l i) =
      a * ((x₁ i - l i) / (u i - l i)) + b * ((x₂ i - l i) / (u i - l i))
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1; linear_combination l i * hab
  have hz_aff : ∀ (x₁ x₂ : Fin 4 → ℝ) (y₁ y₂ a b : ℝ), a + b = 1 → ∀ i j,
      z (a • x₁ + b • x₂) i j (a * y₁ + b * y₂) = a * z x₁ i j y₁ + b * z x₂ i j y₂ := by
    intro x₁ x₂ y₁ y₂ a b hab i j
    change ((a * y₁ + b * y₂) - l i * (a * x₁ j + b * x₂ j) - l j * (a * x₁ i + b * x₂ i) +
        l i * l j) / ((u i - l i) * (u j - l j)) =
      a * ((y₁ - l i * x₁ j - l j * x₁ i + l i * l j) / ((u i - l i) * (u j - l j))) +
        b * ((y₂ - l i * x₂ j - l j * x₂ i + l i * l j) / ((u i - l i) * (u j - l j)))
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1; linear_combination -l i * l j * hab
  have hL_aff : ∀ p q : (Fin 4 → ℝ) × (fourCycleGraph.edgeSet → ℝ), ∀ a b : ℝ, a + b = 1 →
      L (a • p + b • q) = a * L p + b * L q := by
    intro p q a b hab
    change z (a • p.1 + b • q.1) 0 1 (a * p.2 e01 + b * q.2 e01) +
        z (a • p.1 + b • q.1) 1 2 (a * p.2 e12 + b * q.2 e12) +
        z (a • p.1 + b • q.1) 2 3 (a * p.2 e23 + b * q.2 e23) -
        z (a • p.1 + b • q.1) 3 0 (a * p.2 e30 + b * q.2 e30) -
        (t (a • p.1 + b • q.1) 1 + t (a • p.1 + b • q.1) 2) =
      a * L p + b * L q
    rw [hz_aff p.1 q.1 (p.2 e01) (q.2 e01) a b hab 0 1,
      hz_aff p.1 q.1 (p.2 e12) (q.2 e12) a b hab 1 2,
      hz_aff p.1 q.1 (p.2 e23) (q.2 e23) a b hab 2 3,
      hz_aff p.1 q.1 (p.2 e30) (q.2 e30) a b hab 3 0,
      ht_aff p.1 q.1 a b hab 1, ht_aff p.1 q.1 a b hab 2]
    dsimp [L]; ring
  have hH_conv : Convex ℝ {p | L p ≤ 0} := by
    intro p hp q hq a b ha hb hab
    rw [Set.mem_ofPred_eq] at hp hq ⊢
    rw [hL_aff p q a b hab]; nlinarith
  have hH_sub : bilinearMultigraph fourCycleGraph l u ⊆ {p | L p ≤ 0} := by
    rintro ⟨x, y⟩ hxy
    rw [mem_bilinearMultigraph_iff] at hxy
    rcases hxy with ⟨hx, hy⟩
    rw [Set.mem_ofPred_eq]
    have ht_mem : ∀ i, 0 ≤ t x i ∧ t x i ≤ 1 := fun i ↦
      ⟨div_nonneg (sub_nonneg.mpr (hx.1 i)) (hd i).le,
        (div_le_one (hd i)).mpr (by linarith [hx.2 i])⟩
    have hz_mul : ∀ i j, z x i j (x i * x j) = t x i * t x j := fun i j ↦ by
      have hdi := (hd i).ne'; have hdj := (hd j).ne'
      dsimp [z, t]; field_simp [hdi, hdj]; ring
    have hy01 : y e01 = x 0 * x 1 := by simpa [e01] using hy e01
    have hy12 : y e12 = x 1 * x 2 := by simpa [e12] using hy e12
    have hy23 : y e23 = x 2 * x 3 := by simpa [e23] using hy e23
    have hy30 : y e30 = x 3 * x 0 := by simpa [e30] using hy e30
    dsimp [L]
    rw [hy01, hy12, hy23, hy30, hz_mul 0 1, hz_mul 1 2, hz_mul 2 3, hz_mul 3 0]
    have h0 := ht_mem 0; have h1 := ht_mem 1; have h2 := ht_mem 2; have h3 := ht_mem 3
    have hnn₁ : 0 ≤ (1 - t x 0) * (t x 1 * (1 - t x 2) + t x 2 * (1 - t x 3)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg h1.1 (by linarith))
        (mul_nonneg h2.1 (by linarith)))
    have hnn₂ : 0 ≤ t x 0 * (t x 2 * (1 - t x 1) + t x 3 * (1 - t x 2)) :=
      mul_nonneg h0.1 (add_nonneg (mul_nonneg h2.1 (by linarith))
        (mul_nonneg h3.1 (by linarith)))
    linarith
  have hle : L (x₀, y₀) ≤ 0 := convexHull_min hH_sub hH_conv hmc
  have he01 : e01.val ≠ s(3, 0) := by decide
  have he12 : e12.val ≠ s(3, 0) := by decide
  have he23 : e23.val ≠ s(3, 0) := by decide
  have he30 : e30.val = s(3, 0) := rfl
  have hz_hi : ∀ i j, z x₀ i j ((l i * l j + u i * u j) / 2) = 1 / 2 := fun i j ↦ by
    have hdi := (hd i).ne'; have hdj := (hd j).ne'
    dsimp [z, x₀]; field_simp [hdi, hdj]; ring
  have hz_lo : z x₀ 3 0 ((l 3 * u 0 + u 3 * l 0) / 2) = 0 := by
    have hd3 := (hd 3).ne'; have hd0 := (hd 0).ne'
    dsimp [z, x₀]; field_simp [hd3, hd0]; ring
  have ht_mid : ∀ i, t x₀ i = 1 / 2 := fun i ↦ by
    have hdi := (hd i).ne'
    dsimp [t, x₀]; field_simp [hdi]; ring
  have hL_val : L (x₀, y₀) = 1 / 2 := by
    dsimp [L, y₀]
    simp only [he01, he12, he23, he30, ↓reduceIte]
    dsimp [e01, e12, e23, e30, yHi, yLo]
    simp only [hz_hi, hz_lo, ht_mid]; norm_num
  linarith

/-- Non-equality corollary of
`Optimization.convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet`: on every
strict box `∀ i : Fin 4, l i < u i`, the McCormick relaxation of `Optimization.fourCycleGraph` is
not equal to the convex hull of its bilinear multigraph. -/
theorem convexHull_bilinearMultigraph_fourCycleGraph_ne_mccormickGraphSet
    {l u : Fin 4 → ℝ} (hl : ∀ i, l i < u i) :
    convexHull ℝ (bilinearMultigraph fourCycleGraph l u) ≠
      mccormickGraphSet fourCycleGraph l u :=
  (convexHull_bilinearMultigraph_fourCycleGraph_ssubset_mccormickGraphSet hl).ne

end FourCycleGap

end Optimization
