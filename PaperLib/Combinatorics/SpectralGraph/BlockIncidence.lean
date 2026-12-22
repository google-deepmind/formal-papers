/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Oriented Block Incidence Operators and Vector-Valued Graph Poincaré Inequalities

This module develops oriented block incidence operators `SimpleGraph.blockIncidence` and coboundary
(edge-difference) operators `SimpleGraph.blockIncidenceTranspose` for vector-valued signals on
finite simple graphs, together with the orientation predicate `SimpleGraph.IsGraphOrientation`,
skew-symmetric edge multipliers `SimpleGraph.skewEdgeVal`, and Hilbert-space graph Poincaré and
range-coercivity inequalities governed by `SimpleGraph.algebraicConnectivity`.

All spectral inequalities hold in an arbitrary real inner product space `H` without assuming
finite-dimensionality: for any vertex signal `x : V → H`, the finite span
`Submodule.span ℝ (Set.range x)` is finite-dimensional, allowing coordinatewise reduction to the
scalar variational inequality `SimpleGraph.algebraicConnectivity_mul_sum_sq_le` via
`stdOrthonormalBasis`.

## Main declarations

- **Block incidence and coboundary operators**: `SimpleGraph.blockIncidence`,
  `SimpleGraph.blockIncidence_def`, `SimpleGraph.blockIncidence_apply`,
  `SimpleGraph.blockIncidenceTranspose`, `SimpleGraph.blockIncidenceTranspose_def`,
  `SimpleGraph.blockIncidenceTranspose_apply`, `SimpleGraph.blockIncidenceLinearMap`,
  `SimpleGraph.blockIncidenceTransposeLinearMap`, `SimpleGraph.sum_blockIncidence`,
  `SimpleGraph.blockIncidenceTranspose_const`, `SimpleGraph.blockIncidenceTranspose_add_const`,
  `SimpleGraph.blockIncidenceTranspose_sub_const`, `SimpleGraph.sum_inner_blockIncidence`.
- **Graph orientations and skew-symmetric edge multipliers**: `SimpleGraph.IsGraphOrientation`,
  `SimpleGraph.isGraphOrientation_def`, `SimpleGraph.isGraphOrientation_iff`,
  `SimpleGraph.IsGraphOrientation.adj`, `SimpleGraph.IsGraphOrientation.src_ne_tgt`,
  `SimpleGraph.IsGraphOrientation.existsUnique_edge`, `SimpleGraph.exists_isGraphOrientation`,
  `SimpleGraph.skewEdgeVal`, `SimpleGraph.skewEdgeVal_def`, `SimpleGraph.skewEdgeVal_apply`,
  `SimpleGraph.skewEdgeVal_symm`, `SimpleGraph.IsGraphOrientation.skewEdgeVal_src_tgt`,
  `SimpleGraph.IsGraphOrientation.skewEdgeVal_tgt_src`,
  `SimpleGraph.IsGraphOrientation.skewEdgeVal_of_not_adj`,
  `SimpleGraph.IsGraphOrientation.sum_neighborFinset_skewEdgeVal`,
  `SimpleGraph.IsGraphOrientation.sum_inner_neighborFinset_skewEdgeVal`,
  `SimpleGraph.IsGraphOrientation.sum_neighborFinset_norm_sub_sq`,
  `SimpleGraph.sum_neighborFinset_eq_sum_degree_mul`,
  `SimpleGraph.sum_neighborFinset_eq_sum_degree_smul`,
  `SimpleGraph.IsGraphOrientation.sum_neighborFinset_inner_sub_le_blockIncidenceTranspose`.
- **Vector-valued graph Poincaré and range-coercivity inequalities**:
  `SimpleGraph.IsGraphOrientation.algebraicConnectivity_mul_sum_norm_sq_le`,
  `SimpleGraph.IsGraphOrientation.algebraicConnectivity_mul_sum_norm_sub_avg_sq_le`,
  `SimpleGraph.IsGraphOrientation.blockIncidenceTranspose_eq_zero_iff_const`,
  `SimpleGraph.IsGraphOrientation.algebraicConnectivity_mul_sum_norm_sq_le_blockIncidence`,
  `SimpleGraph.IsGraphOrientation.sum_norm_sub_avg_sq_le_div`,
  `SimpleGraph.IsGraphOrientation.sum_norm_sq_le_div_blockIncidence`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.isGraphOrientation_top_fin_two`,
  `SimpleGraph.not_isGraphOrientation_bot_fin_two`,
  `SimpleGraph.poincare_top_fin_two_witness`,
  `SimpleGraph.range_coercivity_top_fin_two_witness`,
  `SimpleGraph.not_poincare_bot_fin_two_witness`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Block Incidence and Coboundary Operators -/

section BlockIncidence

section AddCommGroup

variable {V E H : Type*} [AddCommGroup H]

/-- The oriented block incidence (divergence) operator $\mathcal{B}$ associated to endpoints
`src tgt : E → V`, mapping an edge-indexed family `y : E → H` to the vertex-indexed family whose
value at `i : V` is $\sum_{e : \mathrm{src}(e) = i} y(e) - \sum_{e : \mathrm{tgt}(e) = i} y(e)$. -/
def blockIncidence [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) (i : V) : H :=
  ∑ e : E, ((if i = src e then y e else 0) - (if i = tgt e then y e else 0))

/-- Definitional unfolding of `SimpleGraph.blockIncidence`. -/
lemma blockIncidence_def [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) :
    blockIncidence src tgt y =
      fun i ↦ ∑ e : E, ((if i = src e then y e else 0) - (if i = tgt e then y e else 0)) :=
  rfl

@[simp, grind =]
lemma blockIncidence_apply [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) (i : V) :
    blockIncidence src tgt y i =
      ∑ e : E, ((if i = src e then y e else 0) - (if i = tgt e then y e else 0)) :=
  rfl

/-- The oriented block coboundary (edge-difference) operator $\mathcal{B}^\top$ associated to
endpoints `src tgt : E → V`, mapping a vertex-indexed family `x : V → H` to the edge-indexed
family $e \mapsto x(\mathrm{src}(e)) - x(\mathrm{tgt}(e))$. -/
def blockIncidenceTranspose (src tgt : E → V) (x : V → H) (e : E) : H :=
  x (src e) - x (tgt e)

/-- Definitional unfolding of `SimpleGraph.blockIncidenceTranspose`. -/
lemma blockIncidenceTranspose_def (src tgt : E → V) (x : V → H) :
    blockIncidenceTranspose src tgt x = fun e ↦ x (src e) - x (tgt e) :=
  rfl

@[simp, grind =]
lemma blockIncidenceTranspose_apply (src tgt : E → V) (x : V → H) (e : E) :
    blockIncidenceTranspose src tgt x e = x (src e) - x (tgt e) :=
  rfl

@[simp]
lemma blockIncidence_zero [Fintype E] [DecidableEq V] (src tgt : E → V) :
    blockIncidence src tgt (0 : E → H) = 0 := by
  ext i; simp [blockIncidence_apply]

@[simp]
lemma blockIncidence_add [Fintype E] [DecidableEq V] (src tgt : E → V) (y₁ y₂ : E → H) :
    blockIncidence src tgt (y₁ + y₂) =
      blockIncidence src tgt y₁ + blockIncidence src tgt y₂ := by
  ext i
  simp only [blockIncidence_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel

@[simp]
lemma blockIncidence_neg [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) :
    blockIncidence src tgt (-y) = -blockIncidence src tgt y := by
  ext i
  simp only [blockIncidence_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel

@[simp]
lemma blockIncidence_sub [Fintype E] [DecidableEq V] (src tgt : E → V) (y₁ y₂ : E → H) :
    blockIncidence src tgt (y₁ - y₂) =
      blockIncidence src tgt y₁ - blockIncidence src tgt y₂ := by
  rw [sub_eq_add_neg, blockIncidence_add, blockIncidence_neg, ← sub_eq_add_neg]

@[simp]
lemma blockIncidenceTranspose_zero (src tgt : E → V) :
    blockIncidenceTranspose src tgt (0 : V → H) = 0 := by
  ext e; simp [blockIncidenceTranspose_apply]

@[simp]
lemma blockIncidenceTranspose_add (src tgt : E → V) (x₁ x₂ : V → H) :
    blockIncidenceTranspose src tgt (x₁ + x₂) =
      blockIncidenceTranspose src tgt x₁ + blockIncidenceTranspose src tgt x₂ := by
  ext e; simp only [blockIncidenceTranspose_apply, Pi.add_apply]; abel

@[simp]
lemma blockIncidenceTranspose_neg (src tgt : E → V) (x : V → H) :
    blockIncidenceTranspose src tgt (-x) = -blockIncidenceTranspose src tgt x := by
  ext e; simp only [blockIncidenceTranspose_apply, Pi.neg_apply]; abel

@[simp]
lemma blockIncidenceTranspose_sub (src tgt : E → V) (x₁ x₂ : V → H) :
    blockIncidenceTranspose src tgt (x₁ - x₂) =
      blockIncidenceTranspose src tgt x₁ - blockIncidenceTranspose src tgt x₂ := by
  rw [sub_eq_add_neg, blockIncidenceTranspose_add, blockIncidenceTranspose_neg, ← sub_eq_add_neg]

/-- Flow conservation: the vertex sum of `blockIncidence src tgt y` vanishes identically. -/
theorem sum_blockIncidence [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (y : E → H) :
    ∑ i : V, blockIncidence src tgt y i = 0 := by
  simp_rw [blockIncidence_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ ↦ by simp [Finset.sum_sub_distrib]

/-- Constant vertex signals lie in the kernel of `blockIncidenceTranspose`. -/
@[simp]
theorem blockIncidenceTranspose_const (src tgt : E → V) (c : H) :
    blockIncidenceTranspose src tgt (fun _ ↦ c) = 0 := by
  ext e; simp [blockIncidenceTranspose_apply]

/-- Shifting a vertex signal by a constant vector leaves `blockIncidenceTranspose` unchanged. -/
@[simp]
theorem blockIncidenceTranspose_add_const (src tgt : E → V) (x : V → H) (c : H) :
    blockIncidenceTranspose src tgt (fun i ↦ x i + c) = blockIncidenceTranspose src tgt x := by
  ext e; simp only [blockIncidenceTranspose_apply]; abel

/-- Shifting a vertex signal by subtracting a constant vector leaves `blockIncidenceTranspose`
unchanged. -/
@[simp]
theorem blockIncidenceTranspose_sub_const (src tgt : E → V) (x : V → H) (c : H) :
    blockIncidenceTranspose src tgt (fun i ↦ x i - c) = blockIncidenceTranspose src tgt x := by
  ext e; simp only [blockIncidenceTranspose_apply]; abel

end AddCommGroup

section Module

variable {R V E H : Type*} [Semiring R] [AddCommGroup H] [Module R H]

@[simp]
lemma blockIncidence_smul [Fintype E] [DecidableEq V] (src tgt : E → V) (r : R) (y : E → H) :
    blockIncidence src tgt (r • y) = r • blockIncidence src tgt y := by
  ext i
  simp only [blockIncidence_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

@[simp]
lemma blockIncidenceTranspose_smul (src tgt : E → V) (r : R) (x : V → H) :
    blockIncidenceTranspose src tgt (r • x) = r • blockIncidenceTranspose src tgt x := by
  ext e; simp [blockIncidenceTranspose_apply, smul_sub]

/-- Bundled `R`-linear map for `SimpleGraph.blockIncidence`. -/
def blockIncidenceLinearMap [Fintype E] [DecidableEq V] (src tgt : E → V) :
    (E → H) →ₗ[R] (V → H) where
  toFun := blockIncidence src tgt
  map_add' := blockIncidence_add src tgt
  map_smul' := blockIncidence_smul src tgt

@[simp, grind =]
lemma blockIncidenceLinearMap_apply [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) :
    blockIncidenceLinearMap (R := R) src tgt y = blockIncidence src tgt y :=
  rfl

/-- Bundled `R`-linear map for `SimpleGraph.blockIncidenceTranspose`. -/
def blockIncidenceTransposeLinearMap (src tgt : E → V) : (V → H) →ₗ[R] (E → H) where
  toFun := blockIncidenceTranspose src tgt
  map_add' := blockIncidenceTranspose_add src tgt
  map_smul' := blockIncidenceTranspose_smul src tgt

@[simp, grind =]
lemma blockIncidenceTransposeLinearMap_apply (src tgt : E → V) (x : V → H) :
    blockIncidenceTransposeLinearMap (R := R) src tgt x = blockIncidenceTranspose src tgt x :=
  rfl

end Module

section Adjointness

variable {V E H : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Hilbert-space adjointness between `blockIncidence` and `blockIncidenceTranspose`:
$\sum_{i \in V} \langle (\mathcal{B} y)_i, x_i \rangle =
\sum_{e \in E} \langle y_e, (\mathcal{B}^\top x)_e \rangle$. -/
theorem sum_inner_blockIncidence (src tgt : E → V) (y : E → H) (x : V → H) :
    ∑ i : V, ⟪blockIncidence src tgt y i, x i⟫_ℝ =
      ∑ e : E, ⟪y e, blockIncidenceTranspose src tgt x e⟫_ℝ := by
  have hpick : ∀ (v : V) (w : H),
      ∑ i : V, ⟪if i = v then w else 0, x i⟫_ℝ = ⟪w, x v⟫_ℝ := fun v w ↦ by
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  calc
    ∑ i : V, ⟪blockIncidence src tgt y i, x i⟫_ℝ
        = ∑ i : V, ∑ e : E,
            (⟪if i = src e then y e else 0, x i⟫_ℝ -
              ⟪if i = tgt e then y e else 0, x i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [blockIncidence_apply, sum_inner]
          exact Finset.sum_congr rfl fun e _ ↦ inner_sub_left _ _ _
    _ = ∑ e : E, ∑ i : V,
          (⟪if i = src e then y e else 0, x i⟫_ℝ -
            ⟪if i = tgt e then y e else 0, x i⟫_ℝ) := Finset.sum_comm
    _ = ∑ e : E, ⟪y e, blockIncidenceTranspose src tgt x e⟫_ℝ := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_sub_distrib, hpick (src e), hpick (tgt e),
            ← inner_sub_right, blockIncidenceTranspose_apply]

end Adjointness

end BlockIncidence

/-! ### 2. Graph Orientations and Skew-Symmetric Edge Multipliers -/

section Orientation

/-- An orientation of a simple graph `G` indexed by an edge type `E` consists of endpoint maps
`src tgt : E → V` such that every `e : E` connects adjacent vertices, distinct indices represent
distinct unordered edges, and every adjacent pair `{u, v}` is realized by some `e : E` in one of
its two directions. -/
def IsGraphOrientation {V E : Type*} (G : SimpleGraph V) (src tgt : E → V) : Prop :=
  (∀ e : E, G.Adj (src e) (tgt e)) ∧
    (∀ e₁ e₂ : E, s(src e₁, tgt e₁) = s(src e₂, tgt e₂) → e₁ = e₂) ∧
    ∀ u v : V, G.Adj u v → ∃ e : E, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)

/-- Definitional unfolding of `SimpleGraph.IsGraphOrientation`. -/
lemma isGraphOrientation_def {V E : Type*} (G : SimpleGraph V) (src tgt : E → V) :
    IsGraphOrientation G src tgt ↔
      (∀ e : E, G.Adj (src e) (tgt e)) ∧
        (∀ e₁ e₂ : E, s(src e₁, tgt e₁) = s(src e₂, tgt e₂) → e₁ = e₂) ∧
        ∀ u v : V, G.Adj u v →
          ∃ e : E, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) :=
  Iff.rfl

@[simp, grind =]
lemma isGraphOrientation_iff {V E : Type*} (G : SimpleGraph V) (src tgt : E → V) :
    IsGraphOrientation G src tgt ↔
      (∀ e : E, G.Adj (src e) (tgt e)) ∧
        (∀ e₁ e₂ : E, s(src e₁, tgt e₁) = s(src e₂, tgt e₂) → e₁ = e₂) ∧
        ∀ u v : V, G.Adj u v →
          ∃ e : E, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) :=
  Iff.rfl

namespace IsGraphOrientation

variable {V E : Type*} {G : SimpleGraph V} {src tgt : E → V}

lemma adj (h : IsGraphOrientation G src tgt) (e : E) : G.Adj (src e) (tgt e) :=
  h.1 e

lemma src_ne_tgt (h : IsGraphOrientation G src tgt) (e : E) : src e ≠ tgt e :=
  (h.adj e).ne

lemma inj (h : IsGraphOrientation G src tgt) {e₁ e₂ : E}
    (he : s(src e₁, tgt e₁) = s(src e₂, tgt e₂)) : e₁ = e₂ :=
  h.2.1 e₁ e₂ he

/-- For every adjacent pair `(u, v)`, an orientation admits a unique edge index `e : E`
whose unordered endpoint pair is `s(u, v)`. -/
theorem existsUnique_edge (h : IsGraphOrientation G src tgt) {u v : V} (huv : G.Adj u v) :
    ∃! e : E, s(src e, tgt e) = s(u, v) := by
  obtain ⟨e, he⟩ := h.2.2 u v huv
  refine ⟨e, ?_, fun e' he' ↦ h.inj (he'.trans ?_)⟩
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

lemma eq_of_src_eq_and_tgt_eq (h : IsGraphOrientation G src tgt) {e₁ e₂ : E}
    (hs : src e₁ = src e₂) (ht : tgt e₁ = tgt e₂) : e₁ = e₂ :=
  h.inj (by rw [hs, ht])

lemma false_of_src_eq_tgt_and_tgt_eq_src (h : IsGraphOrientation G src tgt) {e₁ e₂ : E}
    (hs : src e₁ = tgt e₂) (ht : tgt e₁ = src e₂) : False := by
  have he : e₁ = e₂ := h.inj (by rw [hs, ht, Sym2.eq_swap])
  subst he
  exact h.src_ne_tgt e₁ hs

end IsGraphOrientation

/-- Every finite simple graph admits an orientation indexed by its `edgeFinset`. -/
theorem exists_isGraphOrientation {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ src tgt : G.edgeFinset → V, IsGraphOrientation G src tgt := by
  classical
  have hex : ∀ e : G.edgeFinset, ∃ p : V × V, s(p.1, p.2) = e.val := fun e ↦ by
    obtain ⟨u, v⟩ := e.val
    exact ⟨(u, v), rfl⟩
  let src : G.edgeFinset → V := fun e ↦ (Classical.choose (hex e)).1
  let tgt : G.edgeFinset → V := fun e ↦ (Classical.choose (hex e)).2
  have hspec : ∀ e : G.edgeFinset, s(src e, tgt e) = e.val := fun e ↦
    Classical.choose_spec (hex e)
  refine ⟨src, tgt, ?_, ?_, ?_⟩
  · intro e
    have hmem : e.val ∈ G.edgeSet := (G.mem_edgeFinset).mp e.property
    rw [← hspec e] at hmem
    exact G.mem_edgeSet.mp hmem
  · intro e₁ e₂ he
    exact Subtype.ext (by rw [← hspec e₁, ← hspec e₂, he])
  · intro u v huv
    let e : G.edgeFinset := ⟨s(u, v), (G.mem_edgeFinset).mpr (G.mem_edgeSet.mpr huv)⟩
    have hpair : s(src e, tgt e) = s(u, v) := hspec e
    exact ⟨e, Sym2.eq_iff.mp hpair⟩

section SkewEdgeVal

variable {V E H : Type*} [Fintype E] [DecidableEq V] [AddCommGroup H]

/-- The skew-symmetric vertex-pair representation of an edge-indexed family `y : E → H`
associated to endpoint maps `src tgt : E → V`, defined unconditionally as
$y_{ij} = \sum_{e:\,\mathrm{src}(e)=i,\,\mathrm{tgt}(e)=j} y(e)
- \sum_{e:\,\mathrm{src}(e)=j,\,\mathrm{tgt}(e)=i} y(e)$. -/
def skewEdgeVal (src tgt : E → V) (y : E → H) (i j : V) : H :=
  (∑ e : E, if src e = i ∧ tgt e = j then y e else 0) -
    (∑ e : E, if src e = j ∧ tgt e = i then y e else 0)

/-- Definitional unfolding of `SimpleGraph.skewEdgeVal`. -/
lemma skewEdgeVal_def (src tgt : E → V) (y : E → H) (i j : V) :
    skewEdgeVal src tgt y i j =
      (∑ e : E, if src e = i ∧ tgt e = j then y e else 0) -
        (∑ e : E, if src e = j ∧ tgt e = i then y e else 0) :=
  rfl

@[simp, grind =]
lemma skewEdgeVal_apply (src tgt : E → V) (y : E → H) (i j : V) :
    skewEdgeVal src tgt y i j =
      (∑ e : E, if src e = i ∧ tgt e = j then y e else 0) -
        (∑ e : E, if src e = j ∧ tgt e = i then y e else 0) :=
  rfl

/-- Unconditional skew-symmetry: `skewEdgeVal src tgt y j i = -skewEdgeVal src tgt y i j`. -/
theorem skewEdgeVal_symm (src tgt : E → V) (y : E → H) (i j : V) :
    skewEdgeVal src tgt y j i = -skewEdgeVal src tgt y i j := by
  simp only [skewEdgeVal_apply, neg_sub]

lemma skewEdgeVal_self (src tgt : E → V) (y : E → H) (i : V) :
    skewEdgeVal src tgt y i i = 0 := by simp [skewEdgeVal_apply]

lemma skewEdgeVal_zero (src tgt : E → V) (i j : V) :
    skewEdgeVal src tgt (0 : E → H) i j = 0 := by simp [skewEdgeVal_apply]

lemma skewEdgeVal_add (src tgt : E → V) (y₁ y₂ : E → H) (i j : V) :
    skewEdgeVal src tgt (y₁ + y₂) i j =
      skewEdgeVal src tgt y₁ i j + skewEdgeVal src tgt y₂ i j := by
  have hsum : ∀ a b : V,
      (∑ e : E, if src e = a ∧ tgt e = b then y₁ e + y₂ e else 0) =
        (∑ e : E, if src e = a ∧ tgt e = b then y₁ e else 0) +
          (∑ e : E, if src e = a ∧ tgt e = b then y₂ e else 0) := fun a b ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel
  simp only [skewEdgeVal_apply, Pi.add_apply, hsum]; abel

lemma skewEdgeVal_neg (src tgt : E → V) (y : E → H) (i j : V) :
    skewEdgeVal src tgt (-y) i j = -skewEdgeVal src tgt y i j := by
  have hsum : ∀ a b : V,
      (∑ e : E, if src e = a ∧ tgt e = b then -y e else 0) =
        -(∑ e : E, if src e = a ∧ tgt e = b then y e else 0) := fun a b ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel
  simp only [skewEdgeVal_apply, Pi.neg_apply, hsum]; abel

lemma skewEdgeVal_sub (src tgt : E → V) (y₁ y₂ : E → H) (i j : V) :
    skewEdgeVal src tgt (y₁ - y₂) i j =
      skewEdgeVal src tgt y₁ i j - skewEdgeVal src tgt y₂ i j := by
  rw [sub_eq_add_neg, skewEdgeVal_add, skewEdgeVal_neg, ← sub_eq_add_neg]

lemma skewEdgeVal_smul {R : Type*} [Semiring R] [Module R H]
    (src tgt : E → V) (r : R) (y : E → H) (i j : V) :
    skewEdgeVal src tgt (r • y) i j = r • skewEdgeVal src tgt y i j := by
  have hsum : ∀ a b : V,
      (∑ e : E, if src e = a ∧ tgt e = b then r • y e else 0) =
        r • (∑ e : E, if src e = a ∧ tgt e = b then y e else 0) := fun a b ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  simp only [skewEdgeVal_apply, Pi.smul_apply, hsum, smul_sub]

namespace IsGraphOrientation

variable {G : SimpleGraph V} {src tgt : E → V}

/-- Along an oriented edge `(src e, tgt e)`, `skewEdgeVal` recovers `y e`. -/
theorem skewEdgeVal_src_tgt (h : IsGraphOrientation G src tgt) (y : E → H) (e : E) :
    skewEdgeVal src tgt y (src e) (tgt e) = y e := by
  rw [skewEdgeVal_apply]
  have h1 : (∑ e' : E, if src e' = src e ∧ tgt e' = tgt e then y e' else 0) = y e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      have hnot : ¬ (src e' = src e ∧ tgt e' = tgt e) := fun ⟨hs, ht⟩ ↦
        hne (h.eq_of_src_eq_and_tgt_eq hs ht)
      simp [hnot]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have h2 : (∑ e' : E, if src e' = tgt e ∧ tgt e' = src e then y e' else 0) = 0 :=
    Finset.sum_eq_zero fun e' _ ↦ by
      have hnot : ¬ (src e' = tgt e ∧ tgt e' = src e) := fun ⟨hs, ht⟩ ↦
        h.false_of_src_eq_tgt_and_tgt_eq_src hs ht
      simp [hnot]
  rw [h1, h2, sub_zero]

/-- Opposite an oriented edge `(tgt e, src e)`, `skewEdgeVal` evaluates to `-y e`. -/
theorem skewEdgeVal_tgt_src (h : IsGraphOrientation G src tgt) (y : E → H) (e : E) :
    skewEdgeVal src tgt y (tgt e) (src e) = -y e := by
  rw [skewEdgeVal_symm, h.skewEdgeVal_src_tgt]

/-- On any non-adjacent vertex pair, `skewEdgeVal` vanishes. -/
theorem skewEdgeVal_of_not_adj (h : IsGraphOrientation G src tgt) (y : E → H) {i j : V}
    (hn : ¬ G.Adj i j) :
    skewEdgeVal src tgt y i j = 0 := by
  rw [skewEdgeVal_apply]
  have h1 : (∑ e : E, if src e = i ∧ tgt e = j then y e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      have hnot : ¬ (src e = i ∧ tgt e = j) := by rintro ⟨rfl, rfl⟩; exact hn (h.adj e)
      simp [hnot]
  have h2 : (∑ e : E, if src e = j ∧ tgt e = i then y e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      have hnot : ¬ (src e = j ∧ tgt e = i) := by rintro ⟨rfl, rfl⟩; exact hn (h.adj e).symm
      simp [hnot]
  rw [h1, h2, sub_self]

/-- Summing `skewEdgeVal src tgt y i j` over neighbors `j ∈ G.neighborFinset i` yields the
vertex divergence `blockIncidence src tgt y i`. -/
theorem sum_neighborFinset_skewEdgeVal [Fintype V] [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (y : E → H) (i : V) :
    ∑ j ∈ G.neighborFinset i, skewEdgeVal src tgt y i j = blockIncidence src tgt y i := by
  have hpick : ∀ (a b : V) (w : H),
      (∑ j : V, if a = i ∧ b = j then w else 0) = if i = a then w else 0 := fun a b w ↦ by
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> simp [hi, eq_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  calc
    ∑ j ∈ G.neighborFinset i, skewEdgeVal src tgt y i j
        = ∑ j : V, skewEdgeVal src tgt y i j :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
            h.skewEdgeVal_of_not_adj y (by simpa [SimpleGraph.mem_neighborFinset] using hj)
    _ = (∑ j : V, ∑ e : E, if src e = i ∧ tgt e = j then y e else 0) -
          (∑ j : V, ∑ e : E, if src e = j ∧ tgt e = i then y e else 0) :=
          Finset.sum_sub_distrib _ _
    _ = (∑ e : E, ∑ j : V, if src e = i ∧ tgt e = j then y e else 0) -
          (∑ e : E, ∑ j : V, if src e = j ∧ tgt e = i then y e else 0) := by
          rw [Finset.sum_comm,
            Finset.sum_comm (f := fun j e ↦ if src e = j ∧ tgt e = i then y e else 0)]
    _ = (∑ e : E, if i = src e then y e else 0) -
          (∑ e : E, if i = tgt e then y e else 0) := by
          congr 1
          · exact Finset.sum_congr rfl fun e _ ↦ hpick (src e) (tgt e) (y e)
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hswap : ∀ j : V,
                (if src e = j ∧ tgt e = i then y e else 0) =
                  (if tgt e = i ∧ src e = j then y e else 0) := fun j ↦ by simp [and_comm]
            simp_rw [hswap]
            exact hpick (tgt e) (src e) (y e)
    _ = blockIncidence src tgt y i := by
          rw [← Finset.sum_sub_distrib, blockIncidence_apply]

end IsGraphOrientation

end SkewEdgeVal

section NeighborSums

private lemma sum_neighborFinset_eq_sum_ite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (g : V → M) :
    ∑ j ∈ G.neighborFinset i, g j = ∑ j : V, if G.Adj i j then g j else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Summing a vertex-indexed additive-monoid function over directed neighbor pairs weights each
vertex by its degree. -/
theorem sum_neighborFinset_eq_sum_degree_smul {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → M) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, f j = ∑ j : V, G.degree j • f j := by
  calc
    ∑ i : V, ∑ j ∈ G.neighborFinset i, f j
        = ∑ i : V, ∑ j : V, if G.Adj i j then f j else 0 :=
          Finset.sum_congr rfl fun i _ ↦ sum_neighborFinset_eq_sum_ite G i f
    _ = ∑ j : V, ∑ i : V, if G.Adj i j then f j else 0 := Finset.sum_comm
    _ = ∑ j : V, ∑ _i ∈ G.neighborFinset j, f j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [sum_neighborFinset_eq_sum_ite]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [G.adj_comm]
    _ = ∑ j : V, G.degree j • f j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]

/-- Summing a vertex-indexed real function over directed neighbor pairs weights each vertex by
its degree. -/
theorem sum_neighborFinset_eq_sum_degree_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, f j = ∑ j : V, (G.degree j : ℝ) * f j := by
  simpa only [nsmul_eq_mul] using sum_neighborFinset_eq_sum_degree_smul G f

private lemma sum_adj_symmetric_eq_two_mul_sum_edges {V E M : Type*} [Fintype V] [Fintype E]
    [AddCommMonoid M] {G : SimpleGraph V} [DecidableRel G.Adj] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (f : V → V → M) (hsym : ∀ u v, f u v = f v u) :
    ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0) =
      2 • ∑ e : E, f (src e) (tgt e) := by
  classical
  have hterm : ∀ i j : V,
      (if G.Adj i j then f i j else 0) =
        ∑ e : E, ((if src e = i ∧ tgt e = j then f i j else 0) +
          (if src e = j ∧ tgt e = i then f i j else 0)) := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      obtain ⟨e₀, he₀⟩ := h.2.2 i j hadj
      rw [Finset.sum_eq_single e₀]
      · rcases he₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simp [hs, ht, hadj.ne]
        · simp [hs, ht, hadj.ne.symm]
      · intro e _ hne
        have he₀_sym : s(src e₀, tgt e₀) = s(i, j) := by
          rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
        have h1 : ¬ (src e = i ∧ tgt e = j) := fun ⟨hs, ht⟩ ↦
          hne (h.inj (by rw [hs, ht, he₀_sym]))
        have h2 : ¬ (src e = j ∧ tgt e = i) := fun ⟨hs, ht⟩ ↦
          hne (h.inj (by rw [hs, ht, Sym2.eq_swap, he₀_sym]))
        simp [h1, h2]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp only [hadj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have h1 : ¬ (src e = i ∧ tgt e = j) := by rintro ⟨rfl, rfl⟩; exact hadj (h.adj e)
      have h2 : ¬ (src e = j ∧ tgt e = i) := by rintro ⟨rfl, rfl⟩; exact hadj (h.adj e).symm
      simp [h1, h2]
  have hsingle : ∀ a b : V,
      ∑ i : V, ∑ j : V, (if a = i ∧ b = j then f i j else 0) = f a b := fun a b ↦ by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  calc
    ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0)
        = ∑ i : V, ∑ j : V, ∑ e : E,
            ((if src e = i ∧ tgt e = j then f i j else 0) +
              (if src e = j ∧ tgt e = i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = ∑ i : V, ∑ e : E, ∑ j : V,
          ((if src e = i ∧ tgt e = j then f i j else 0) +
            (if src e = j ∧ tgt e = i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ e : E, ∑ i : V, ∑ j : V,
          ((if src e = i ∧ tgt e = j then f i j else 0) +
            (if src e = j ∧ tgt e = i then f i j else 0)) := Finset.sum_comm
    _ = ∑ e : E, (f (src e) (tgt e) + f (tgt e) (src e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp_rw [Finset.sum_add_distrib]
          rw [hsingle (src e) (tgt e)]
          have hcomm : ∀ i j : V,
              (if src e = j ∧ tgt e = i then f i j else 0) =
                (if tgt e = i ∧ src e = j then f i j else 0) := fun i j ↦ by simp [and_comm]
          simp_rw [hcomm, hsingle (tgt e) (src e)]
    _ = 2 • ∑ e : E, f (src e) (tgt e) := by
          rw [two_nsmul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [hsym (tgt e) (src e)]

namespace IsGraphOrientation

section Normed

variable {V E H : Type*} [Fintype V] [Fintype E] [SeminormedAddCommGroup H]
  {G : SimpleGraph V} {src tgt : E → V}

/-- The directed-pair sum of squared neighbor differences equals twice the edge-summed squared
norm of `blockIncidenceTranspose`. -/
theorem sum_neighborFinset_norm_sub_sq [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x i - x j‖ ^ 2 =
      2 * ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
  have h1 :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x i - x j‖ ^ 2 =
        ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i - x j‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      sum_neighborFinset_eq_sum_ite G i (fun j ↦ ‖x i - x j‖ ^ 2)
  rw [h1, sum_adj_symmetric_eq_two_mul_sum_edges h (fun u v ↦ ‖x u - x v‖ ^ 2)
    (fun u v ↦ by rw [norm_sub_rev])]
  simp [blockIncidenceTranspose_apply, two_mul]

private lemma half_sum_adj_sq_eq_sum_edges [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (u : V → ℝ) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (if G.Adj i j then (u i - u j) ^ 2 else 0) =
      ∑ e : E, (u (src e) - u (tgt e)) ^ 2 := by
  rw [sum_adj_symmetric_eq_two_mul_sum_edges h (fun a b ↦ (u a - u b) ^ 2) fun a b ↦ by ring]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

end Normed

section InnerProduct

variable {V E H : Type*} [Fintype V] [Fintype E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {G : SimpleGraph V} {src tgt : E → V}

/-- Rewriting the neighbor-sum inner product with skew-symmetric edge multipliers in terms of
`blockIncidenceTranspose`. -/
theorem sum_inner_neighborFinset_skewEdgeVal [DecidableEq V] [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (y : E → H) (x : V → H) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ⟪skewEdgeVal src tgt y i j, x i⟫_ℝ =
      ∑ e : E, ⟪y e, blockIncidenceTranspose src tgt x e⟫_ℝ := by
  calc
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ⟪skewEdgeVal src tgt y i j, x i⟫_ℝ
        = ∑ i : V, ⟪∑ j ∈ G.neighborFinset i, skewEdgeVal src tgt y i j, x i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ (sum_inner _ _ _).symm
    _ = ∑ i : V, ⟪blockIncidence src tgt y i, x i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [h.sum_neighborFinset_skewEdgeVal]
    _ = ∑ e : E, ⟪y e, blockIncidenceTranspose src tgt x e⟫_ℝ :=
          sum_inner_blockIncidence src tgt y x

/-- Young-type neighbor-reference bound: for any vertex signals `x z : V → H`,
$\sum_{i \in V} \sum_{j \in N(i)} \langle z_j - x_j, x_i - z_j \rangle \le
\sum_{e \in E} \|(\mathcal{B}^\top x)_e\|^2$. -/
theorem sum_neighborFinset_inner_sub_le_blockIncidenceTranspose [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x z : V → H) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ⟪z j - x j, x i - z j⟫_ℝ ≤
      ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
  have hpt : ∀ i j : V,
      ⟪z j - x j, x i - z j⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2 := fun i j ↦ by
    set a : H := z j - x j
    set b : H := x i - x j
    have hsub : x i - z j = b - a := by simp only [a, b]; abel
    have hexp : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖a‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hnonneg : 0 ≤ ‖b - a‖ ^ 2 := sq_nonneg _
    have ha_nonneg : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
    have hlin : ⟪a, b - a⟫_ℝ = ⟪a, b⟫_ℝ - ‖a‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hsub, hlin]; linarith
  calc
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ⟪z j - x j, x i - z j⟫_ℝ
        ≤ ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x i - x j‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
    _ = ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
          rw [h.sum_neighborFinset_norm_sub_sq]; ring

end InnerProduct

end IsGraphOrientation

end NeighborSums

end Orientation

/-! ### 3. Vector-Valued Graph Poincaré Inequality and Range Coercivity -/

section SpectralInequalities

private lemma sum_sub_avg_eq_zero {V H : Type*} [Fintype V] [Nonempty V]
    [AddCommGroup H] [Module ℝ H] (x : V → H) :
    ∑ i : V, (x i - (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x j) = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

namespace IsGraphOrientation

/-- Kernel characterization of `blockIncidenceTranspose`: on a connected graph, a vertex signal
with values in any additive group has zero edge differences if and only if it is constant. -/
theorem blockIncidenceTranspose_eq_zero_iff_const {V E H : Type*} [AddCommGroup H]
    {G : SimpleGraph V} {src tgt : E → V} (h : IsGraphOrientation G src tgt)
    (hconn : G.Connected) (x : V → H) :
    blockIncidenceTranspose src tgt x = 0 ↔ ∀ i j : V, x i = x j := by
  constructor
  · intro hx0 i j
    have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
      obtain ⟨e, he⟩ := h.2.2 u v huv
      have hst : x (src e) = x (tgt e) :=
        sub_eq_zero.mp (by simpa [blockIncidenceTranspose_apply] using congr_fun hx0 e)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hst; exact hst.symm]
    obtain ⟨w⟩ := hconn i j
    induction w with
    | nil => rfl
    | cons hA _ ih => exact (hadj _ _ hA).trans ih
  · intro hconst
    ext e; simp [blockIncidenceTranspose_apply, hconst (src e) (tgt e)]

section Hilbert

variable {V E H : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {src tgt : E → V}

/-- Vector-valued graph Poincaré inequality for mean-zero signals in an arbitrary real inner
product space `H` (no finite-dimensionality assumption required): if $\sum_{i \in V} x_i = 0$, then
$a(G) \sum_{i \in V} \|x_i\|^2 \le \sum_{e \in E} \|(\mathcal{B}^\top x)_e\|^2$. -/
theorem algebraicConnectivity_mul_sum_norm_sq_le (h : IsGraphOrientation G src tgt)
    {x : V → H} (hx : ∑ i : V, x i = 0) :
    G.algebraicConnectivity * ∑ i : V, ‖x i‖ ^ 2 ≤
      ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := stdOrthonormalBasis ℝ S
  let xs : V → S := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hnorm_x : ∀ i : V, ‖x i‖ ^ 2 = ∑ k, ⟪b k, xs i⟫_ℝ ^ 2 := fun i ↦ by
    have hp := b.sum_sq_norm_inner_right (xs i)
    simp only [Real.norm_eq_abs, sq_abs] at hp
    exact hp.symm
  have hnorm_diff : ∀ e : E,
      ‖blockIncidenceTranspose src tgt x e‖ ^ 2 =
        ∑ k, (⟪b k, xs (src e)⟫_ℝ - ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 := fun e ↦ by
    have hp := b.sum_sq_norm_inner_right (xs (src e) - xs (tgt e))
    simp only [Real.norm_eq_abs, sq_abs, inner_sub_right] at hp
    simpa [blockIncidenceTranspose_apply, xs] using hp.symm
  have hsum_k : ∀ k, ∑ i : V, ⟪b k, xs i⟫_ℝ = 0 := fun k ↦ by
    have hxs : ∑ i : V, xs i = 0 := Subtype.ext (by simpa [xs] using hx)
    rw [← inner_sum, hxs, inner_zero_right]
  calc
    G.algebraicConnectivity * ∑ i : V, ‖x i‖ ^ 2
        = G.algebraicConnectivity * ∑ i : V, ∑ k, ⟪b k, xs i⟫_ℝ ^ 2 :=
          congrArg _ (Finset.sum_congr rfl fun i _ ↦ hnorm_x i)
    _ = ∑ k, G.algebraicConnectivity * ∑ i : V, ⟪b k, xs i⟫_ℝ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ k, ∑ e : E, (⟪b k, xs (src e)⟫_ℝ - ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hs := G.algebraicConnectivity_mul_sum_sq_le
            (u := fun i ↦ ⟪b k, xs i⟫_ℝ) (hsum_k k)
          rwa [h.half_sum_adj_sq_eq_sum_edges] at hs
    _ = ∑ e : E, ∑ k, (⟪b k, xs (src e)⟫_ℝ - ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 :=
          Finset.sum_comm
    _ = ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 :=
          Finset.sum_congr rfl fun e _ ↦ (hnorm_diff e).symm

/-- Centered vector-valued graph Poincaré inequality in an arbitrary real inner product space `H`:
for any signal `x : V → H` on a nonempty finite vertex set with average
$\bar{x} = |V|^{-1} \sum_{i \in V} x_i$,
$a(G) \sum_{i \in V} \|x_i - \bar{x}\|^2 \le \sum_{e \in E} \|(\mathcal{B}^\top x)_e\|^2$. -/
theorem algebraicConnectivity_mul_sum_norm_sub_avg_sq_le [Nonempty V]
    (h : IsGraphOrientation G src tgt) (x : V → H) :
    G.algebraicConnectivity *
        ∑ i : V, ‖x i - ((Fintype.card V : ℝ)⁻¹ • ∑ j : V, x j)‖ ^ 2 ≤
      ∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
  simpa only [blockIncidenceTranspose_sub_const] using
    h.algebraicConnectivity_mul_sum_norm_sq_le (sum_sub_avg_eq_zero x)

/-- Range singular-value coercivity of `blockIncidence`: for any edge vector
`w ∈ LinearMap.range (blockIncidenceTransposeLinearMap (R := ℝ) src tgt)` in an arbitrary real
inner product space `H`,
$a(G) \sum_{e \in E} \|w_e\|^2 \le \sum_{i \in V} \|(\mathcal{B} w)_i\|^2$. -/
theorem algebraicConnectivity_mul_sum_norm_sq_le_blockIncidence
    (h : IsGraphOrientation G src tgt) {w : E → H}
    (hw : w ∈ LinearMap.range (blockIncidenceTransposeLinearMap (R := ℝ) src tgt)) :
    G.algebraicConnectivity * ∑ e : E, ‖w e‖ ^ 2 ≤
      ∑ i : V, ‖blockIncidence src tgt w i‖ ^ 2 := by
  obtain ⟨u, hu⟩ := hw
  change blockIncidenceTranspose src tgt u = w at hu
  by_cases hV : Nonempty V
  · let u' : V → H := fun i ↦ u i - (Fintype.card V : ℝ)⁻¹ • ∑ j : V, u j
    have hu'_sum : ∑ i : V, u' i = 0 := sum_sub_avg_eq_zero u
    have hu'_trans : blockIncidenceTranspose src tgt u' = w := by
      simpa only [u', blockIncidenceTranspose_sub_const] using hu
    have hw_eq :
        ∑ e : E, ‖w e‖ ^ 2 = ∑ i : V, ⟪blockIncidence src tgt w i, u' i⟫_ℝ := by
      calc
        ∑ e : E, ‖w e‖ ^ 2 = ∑ e : E, ⟪w e, w e⟫_ℝ :=
          Finset.sum_congr rfl fun e _ ↦ (real_inner_self_eq_norm_sq _).symm
        _ = ∑ e : E, ⟪w e, blockIncidenceTranspose src tgt u' e⟫_ℝ := by rw [hu'_trans]
        _ = ∑ i : V, ⟪blockIncidence src tgt w i, u' i⟫_ℝ :=
          (sum_inner_blockIncidence src tgt w u').symm
    have hcs :
        (∑ e : E, ‖w e‖ ^ 2) ^ 2 ≤
          (∑ i : V, ‖blockIncidence src tgt w i‖ ^ 2) * (∑ i : V, ‖u' i‖ ^ 2) := by
      have h1 :
        ∑ e : E, ‖w e‖ ^ 2 ≤ ∑ i : V, ‖blockIncidence src tgt w i‖ * ‖u' i‖ := by
        rw [hw_eq]; exact Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i ↦ ‖blockIncidence src tgt w i‖) (fun i ↦ ‖u' i‖))
    have hpoinc :
        G.algebraicConnectivity * ∑ i : V, ‖u' i‖ ^ 2 ≤ ∑ e : E, ‖w e‖ ^ 2 := by
      simpa only [hu'_trans] using h.algebraicConnectivity_mul_sum_norm_sq_le hu'_sum
    set W : ℝ := ∑ e : E, ‖w e‖ ^ 2
    set B : ℝ := ∑ i : V, ‖blockIncidence src tgt w i‖ ^ 2
    set U : ℝ := ∑ i : V, ‖u' i‖ ^ 2
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hW0 : W = 0
    · rw [hW0, mul_zero]; exact hB_nonneg
    · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
      have hmul : G.algebraicConnectivity * W ^ 2 ≤ B * W := calc
        G.algebraicConnectivity * W ^ 2
            ≤ G.algebraicConnectivity * (B * U) :=
              mul_le_mul_of_nonneg_left hcs G.algebraicConnectivity_nonneg
        _ = B * (G.algebraicConnectivity * U) := by ring
        _ ≤ B * W := mul_le_mul_of_nonneg_left hpoinc hB_nonneg
      exact le_of_mul_le_mul_right
        (by linarith : (G.algebraicConnectivity * W) * W ≤ B * W) hW_pos
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty E := ⟨fun e ↦ IsEmpty.false (src e)⟩
    simp

/-- Divided centered graph Poincaré inequality on a nontrivial connected graph:
$\sum_{i \in V} \|x_i - \bar{x}\|^2 \le a(G)^{-1} \sum_{e \in E} \|(\mathcal{B}^\top x)_e\|^2$. -/
theorem sum_norm_sub_avg_sq_le_div [Nontrivial V] (h : IsGraphOrientation G src tgt)
    (hconn : G.Connected) (x : V → H) :
    ∑ i : V, ‖x i - ((Fintype.card V : ℝ)⁻¹ • ∑ j : V, x j)‖ ^ 2 ≤
      (∑ e : E, ‖blockIncidenceTranspose src tgt x e‖ ^ 2) / G.algebraicConnectivity := by
  rw [le_div_iff₀ ((G.algebraicConnectivity_pos_iff_connected Fintype.one_lt_card).mpr hconn),
    mul_comm]
  exact h.algebraicConnectivity_mul_sum_norm_sub_avg_sq_le x

/-- Divided range coercivity of `blockIncidence` on a nontrivial connected graph: for
`w ∈ LinearMap.range (blockIncidenceTransposeLinearMap (R := ℝ) src tgt)`,
$\sum_{e \in E} \|w_e\|^2 \le a(G)^{-1} \sum_{i \in V} \|(\mathcal{B} w)_i\|^2$. -/
theorem sum_norm_sq_le_div_blockIncidence [Nontrivial V]
    (h : IsGraphOrientation G src tgt) (hconn : G.Connected) {w : E → H}
    (hw : w ∈ LinearMap.range (blockIncidenceTransposeLinearMap (R := ℝ) src tgt)) :
    ∑ e : E, ‖w e‖ ^ 2 ≤
      (∑ i : V, ‖blockIncidence src tgt w i‖ ^ 2) / G.algebraicConnectivity := by
  rw [le_div_iff₀ ((G.algebraicConnectivity_pos_iff_connected Fintype.one_lt_card).mpr hconn),
    mul_comm]
  exact h.algebraicConnectivity_mul_sum_norm_sq_le_blockIncidence hw

end Hilbert

end IsGraphOrientation

end SpectralInequalities

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: `Fin 1` with `src = 0`, `tgt = 1` orients the
complete graph `K_2` on `Fin 2`. -/
theorem isGraphOrientation_top_fin_two :
    IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
  refine ⟨fun _ ↦ by simp, fun e₁ e₂ _ ↦ Subsingleton.elim e₁ e₂, ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd huv (by simp)
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd huv (by simp)

/-- Concrete `[Nontrivial]` negative witness: the same single-edge maps do not orient the
edgeless graph `⊥` on `Fin 2`. -/
theorem not_isGraphOrientation_bot_fin_two :
    ¬ IsGraphOrientation (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
  fun h ↦ h.adj 0

/-- Concrete `[Nontrivial]` sharpness witness for vector-valued Poincaré on `K_2` with values in
`ℝ`: the mean-zero signal `x = ![1, -1]` attains equality in
`algebraicConnectivity_mul_sum_norm_sq_le` with `algebraicConnectivity = 2`. -/
theorem poincare_top_fin_two_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let x : Fin 2 → ℝ := ![1, -1]
    IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) src tgt ∧
      (∑ i : Fin 2, x i = 0) ∧
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity * ∑ i : Fin 2, ‖x i‖ ^ 2 =
        ∑ e : Fin 1, ‖blockIncidenceTranspose src tgt x e‖ ^ 2 := by
  refine ⟨isGraphOrientation_top_fin_two, by simp [Fin.sum_univ_two], ?_⟩
  rw [algebraicConnectivity_top_fin_two]
  simp [Fin.sum_univ_two, blockIncidenceTranspose_apply]
  norm_num

/-- Concrete `[Nontrivial]` sharpness witness for range coercivity on `K_2`: the edge vector
`w = ![2]` lies in `LinearMap.range (blockIncidenceTransposeLinearMap ...)` and attains equality
in `algebraicConnectivity_mul_sum_norm_sq_le_blockIncidence`. -/
theorem range_coercivity_top_fin_two_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let w : Fin 1 → ℝ := ![2]
    w ∈ LinearMap.range (blockIncidenceTransposeLinearMap (R := ℝ) src tgt) ∧
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity * ∑ e : Fin 1, ‖w e‖ ^ 2 =
        ∑ i : Fin 2, ‖blockIncidence src tgt w i‖ ^ 2 := by
  refine ⟨⟨![1, -1], ?_⟩, ?_⟩
  · ext e; fin_cases e
    simp [blockIncidenceTransposeLinearMap_apply, blockIncidenceTranspose_apply]; norm_num
  · rw [algebraicConnectivity_top_fin_two]
    simp [Fin.sum_univ_two, blockIncidence_apply]; norm_num

/-- Concrete `[Nontrivial]` disconnected counterexample: on the edgeless graph `⊥` on `Fin 2`
(oriented by `Fin 0`), `algebraicConnectivity = 0` and the non-constant mean-zero signal
`x = ![1, -1]` has zero edge differences despite strictly positive variance. -/
theorem not_poincare_bot_fin_two_witness :
    let src : Fin 0 → Fin 2 := Fin.elim0
    let tgt : Fin 0 → Fin 2 := Fin.elim0
    let x : Fin 2 → ℝ := ![1, -1]
    IsGraphOrientation (⊥ : SimpleGraph (Fin 2)) src tgt ∧
      (⊥ : SimpleGraph (Fin 2)).algebraicConnectivity = 0 ∧
      (∑ i : Fin 2, x i = 0) ∧
      0 < ∑ i : Fin 2, ‖x i‖ ^ 2 ∧
      blockIncidenceTranspose src tgt x = 0 := by
  refine ⟨⟨fun e ↦ e.elim0, fun e₁ ↦ e₁.elim0, fun _ _ h ↦ False.elim h⟩,
    algebraicConnectivity_bot_fin_two, by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
    funext fun e ↦ e.elim0⟩

end Witnesses

end SimpleGraph
