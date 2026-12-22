/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.Sos2.Basic
public import PaperLib.Optimization.IntegerProgramming.SOS2Grid

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Grids and Multilinear Interpolation of Lookup Tables

Reusable optimization and numerical-analysis infrastructure for non-uniform rectangular grids and
multilinear interpolation over `ℝ`, built on the canonical `PaperLib.Optimization.BreakpointGrid`,
`PaperLib.Optimization.IsGridWeights`, and `PaperLib.Optimization.BreakpointGrid.gridWeights`
carriers in `PaperLib.Optimization.IntegerProgramming.Sos2.Basic`:

1. **Multidimensional rectangular grids and product weights**: `RectGrid n dims`, `MultiIdx dims`,
   bounding box `RectGrid.box`, grid vertices `RectGrid.vertex`, `prodWeights`, axis-sum
   factorization `sum_prodWeights`, coordinate moment identity `sum_prodWeights_mul_coord`, and
   separable product factorization `sum_prodWeights_mul_prod`.
2. **Multilinear and recursive interpolation**: `multilinearEval`, `multilinearInterp`, and
   recursive axis-by-axis interpolation `recInterp`. Proves `convexHull ℝ G.gridPoints = G.box`,
   nodal exactness `multilinearInterp_vertex`, global equality `multilinearInterp_eq_recInterp`
   across all dimensions (with `n = 1` and `n = 3` specializations), exactness on separable affine
   products and off-diagonal quadratic forms, table enclosure bounds, and continuity on `G.box`.
3. **Non-vacuity and separation witness**: explicit non-uniform `2 × 3` grid verifying exact
   bilinear interpolation on `x₀ * x₁` versus strict approximation gap on `x₀ ^ 2`.

## Main declarations

- **Rectangular grids & product weights**: `RectGrid`, `MultiIdx`, `RectGrid.box`,
  `RectGrid.vertex`, `RectGrid.gridPoints`, `RectGrid.init`, `prodWeights`, `prodWeights_def`,
  `prodWeights_apply`, `sum_prodWeights`, `prodWeights_nonneg`, `sum_prodWeights_mul_coord`,
  `sum_prodWeights_mul_prod`.
- **Multilinear & recursive interpolation**: `multilinearEval`, `multilinearInterp`, `recInterp`,
  `convexHull_gridPoints_eq_box`, `multilinearInterp_vertex`, `multilinearInterp_eq_recInterp`,
  `multilinearInterp_fin_one`, `multilinearInterp_fin_three`, `multilinearInterp_of_linear_prod`,
  `multilinearInterp_add`, `multilinearInterp_const_mul`, `multilinearInterp_of_offDiagQuad`,
  `multilinearEval_mem_Icc`, `continuousOn_multilinearInterp`,
  `exists_nontrivial_nonuniform_interp_witness`.

## References

* Bruno Machado Pacheco, Pedro Marcolin Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius
  Ramos Rosa, et al., *A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
  interpolations*, arXiv:2502.21249 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.MultilinearInterp

/-! ### 1. Rectangular grids and multilinear interpolation -/

section RectGridSection

/-- An `n`-dimensional non-uniform rectangular breakpoint grid with `dims j + 1` breakpoints
along each coordinate `j : Fin n`. -/
@[ext]
structure RectGrid (n : ℕ) (dims : Fin n → ℕ) where
  /-- One-dimensional breakpoint grid along each coordinate axis `j : Fin n`. -/
  axis : ∀ j : Fin n, PaperLib.Optimization.BreakpointGrid (dims j)

/-- Index set `∏ j, Fin (dims j + 1)` labeling the vertices of `RectGrid n dims`. -/
abbrev MultiIdx {n : ℕ} (dims : Fin n → ℕ) : Type :=
  ∀ j : Fin n, Fin (dims j + 1)

namespace RectGrid

/-- Bounding hyperrectangle `∏ j, [(G.axis j).minPoint, (G.axis j).maxPoint]` of `G`. -/
def box {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin n, x j ∈ Set.Icc (G.axis j).minPoint (G.axis j).maxPoint}

/-- Definitional equality for `RectGrid.box`. -/
lemma box_def {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) :
    G.box = {x | ∀ j : Fin n, x j ∈ Set.Icc (G.axis j).minPoint (G.axis j).maxPoint} :=
  by rfl

@[simp, grind =]
lemma mem_box_iff {n : ℕ} {dims : Fin n → ℕ} {G : RectGrid n dims} {x : Fin n → ℝ} :
    x ∈ G.box ↔ ∀ j : Fin n, x j ∈ Set.Icc (G.axis j).minPoint (G.axis j).maxPoint :=
  by rfl

/-- Grid vertex corresponding to multi-index `k : MultiIdx dims`. -/
def vertex {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) (k : MultiIdx dims) (j : Fin n) :
    ℝ :=
  (G.axis j).point (k j)

/-- Definitional equality for `RectGrid.vertex`. -/
lemma vertex_def {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) (k : MultiIdx dims) (j : Fin n) :
    G.vertex k j = (G.axis j).point (k j) :=
  by rfl

@[simp, grind =]
lemma vertex_apply {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) (k : MultiIdx dims)
    (j : Fin n) :
    G.vertex k j = (G.axis j).point (k j) :=
  by rfl

/-- Every vertex of `G` belongs to `G.box`. -/
theorem vertex_mem_box {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) (k : MultiIdx dims) :
    G.vertex k ∈ G.box :=
  fun j ↦ (G.axis j).point_mem_Icc (k j)

/-- Finite set of all grid vertices of `G`. -/
def gridPoints {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) : Set (Fin n → ℝ) :=
  Set.range G.vertex

/-- Definitional equality for `RectGrid.gridPoints`. -/
lemma gridPoints_def {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) :
    G.gridPoints = Set.range G.vertex :=
  by rfl

@[simp, grind =]
lemma mem_gridPoints_iff {n : ℕ} {dims : Fin n → ℕ} {G : RectGrid n dims} {x : Fin n → ℝ} :
    x ∈ G.gridPoints ↔ ∃ k : MultiIdx dims, G.vertex k = x :=
  by rfl

/-- Drop the last coordinate axis of an `(n + 1)`-dimensional rectangular grid. -/
def init {n : ℕ} {dims : Fin (n + 1) → ℕ} (G : RectGrid (n + 1) dims) :
    RectGrid n (fun j : Fin n ↦ dims j.castSucc) where
  axis j := G.axis j.castSucc

@[simp]
lemma init_axis {n : ℕ} {dims : Fin (n + 1) → ℕ} (G : RectGrid (n + 1) dims) (j : Fin n) :
    G.init.axis j = G.axis j.castSucc :=
  by rfl

end RectGrid

/-- Multilinear product weights `λ_k = ∏ j, ξ j (k j)` associated with per-axis weights `ξ`. -/
def prodWeights {n : ℕ} {dims : Fin n → ℕ} (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ)
    (k : MultiIdx dims) : ℝ :=
  ∏ j : Fin n, ξ j (k j)

/-- Definitional equality for `prodWeights`. -/
lemma prodWeights_def {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (k : MultiIdx dims) :
    prodWeights ξ k = ∏ j : Fin n, ξ j (k j) :=
  by rfl

@[simp, grind =]
lemma prodWeights_apply {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (k : MultiIdx dims) :
    prodWeights ξ k = ∏ j : Fin n, ξ j (k j) :=
  by rfl

/-- Sum of `prodWeights ξ k` over all multi-indices factorizes into the product of axis sums. -/
theorem sum_prodWeights {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    ∑ k : MultiIdx dims, prodWeights ξ k = ∏ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i := by
  classical
  simp only [prodWeights_apply]
  exact (Fintype.prod_sum (fun j i ↦ ξ j i)).symm

/-- Nonnegativity of `prodWeights` when all axis weights are nonnegative. -/
theorem prodWeights_nonneg {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hξ : ∀ j i, 0 ≤ ξ j i) (k : MultiIdx dims) :
    0 ≤ prodWeights ξ k :=
  Finset.prod_nonneg fun j _ ↦ hξ j (k j)

/-- Sum of `prodWeights ξ k * F (k j₀)` over all multi-indices when every axis weight vector sums
to `1`. -/
theorem sum_prodWeights_mul_coord {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hsum : ∀ j, ∑ i : Fin (dims j + 1), ξ j i = 1)
    (j₀ : Fin n) (F : Fin (dims j₀ + 1) → ℝ) :
    ∑ k : MultiIdx dims, prodWeights ξ k * F (k j₀) =
      ∑ i : Fin (dims j₀ + 1), ξ j₀ i * F i := by
  classical
  let g (j : Fin n) (i : Fin (dims j + 1)) : ℝ :=
    if h : j = j₀ then ξ j i * F (h ▸ i) else ξ j i
  have hpoint (k : MultiIdx dims) :
      ∏ j : Fin n, g j (k j) = prodWeights ξ k * F (k j₀) := by
    rw [prodWeights_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ξ j (k j)) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (k j)) (Finset.mem_univ j₀)]
    have h0 : g j₀ (k j₀) = ξ j₀ (k j₀) * F (k j₀) := by simp [g]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, g j (k j) =
        ∏ j ∈ Finset.univ.erase j₀, ξ j (k j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne := (Finset.mem_erase.mp hj).1
      simp [g, hne]
    rw [h0, hrest]
    ring
  calc
    ∑ k : MultiIdx dims, prodWeights ξ k * F (k j₀) = ∑ k : MultiIdx dims, ∏ j : Fin n, g j (k j) :=
      Finset.sum_congr rfl fun k _ ↦ (hpoint k).symm
    _ = ∏ j : Fin n, ∑ i : Fin (dims j + 1), g j i := (Fintype.prod_sum g).symm
    _ = (∑ i : Fin (dims j₀ + 1), g j₀ i) *
        ∏ j ∈ Finset.univ.erase j₀, ∑ i : Fin (dims j + 1), g j i :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ i, g j i) (Finset.mem_univ j₀)).symm
    _ = ∑ i : Fin (dims j₀ + 1), ξ j₀ i * F i := by
      have h0 : ∑ i : Fin (dims j₀ + 1), g j₀ i = ∑ i : Fin (dims j₀ + 1), ξ j₀ i * F i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [g]
      have h1 : ∏ j ∈ Finset.univ.erase j₀, ∑ i : Fin (dims j + 1), g j i = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hne := (Finset.mem_erase.mp hj).1
        simpa [g, hne] using hsum j
      rw [h0, h1, mul_one]

/-- Product-of-factors sum identity: when `f k = ∏ j, F j (k j)`, the `prodWeights`-weighted
sum of `f` factorizes over axes. -/
theorem sum_prodWeights_mul_prod {n : ℕ} {dims : Fin n → ℕ}
    (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ)
    (F : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    ∑ k : MultiIdx dims, prodWeights ξ k * (∏ j : Fin n, F j (k j)) =
      ∏ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i * F j i := by
  classical
  have hpoint (k : MultiIdx dims) :
      prodWeights ξ k * (∏ j : Fin n, F j (k j)) = ∏ j : Fin n, (ξ j (k j) * F j (k j)) := by
    rw [prodWeights_apply, Finset.prod_mul_distrib]
  calc
    ∑ k : MultiIdx dims, prodWeights ξ k * (∏ j : Fin n, F j (k j))
        = ∑ k : MultiIdx dims, ∏ j : Fin n, (ξ j (k j) * F j (k j)) :=
      Finset.sum_congr rfl fun k _ ↦ hpoint k
    _ = ∏ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i * F j i :=
      (Fintype.prod_sum (fun j i ↦ ξ j i * F j i)).symm

/-- Linear combination of lookup-table values `table` with multi-index weights `lam`. -/
def multilinearEval {n : ℕ} {dims : Fin n → ℕ} (table lam : MultiIdx dims → ℝ) : ℝ :=
  ∑ k : MultiIdx dims, lam k * table k

/-- Definitional equality for `multilinearEval`. -/
lemma multilinearEval_def {n : ℕ} {dims : Fin n → ℕ} (table lam : MultiIdx dims → ℝ) :
    multilinearEval table lam = ∑ k : MultiIdx dims, lam k * table k :=
  by rfl

@[simp, grind =]
lemma multilinearEval_apply {n : ℕ} {dims : Fin n → ℕ} (table lam : MultiIdx dims → ℝ) :
    multilinearEval table lam = ∑ k : MultiIdx dims, lam k * table k :=
  by rfl

/-- Multilinear interpolant of a function `f : (Fin n → ℝ) → ℝ` over a rectangular grid `G`. -/
noncomputable def multilinearInterp {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  multilinearEval (fun k ↦ f (G.vertex k)) (prodWeights (fun j ↦ (G.axis j).gridWeights (x j)))

/-- Definitional equality for `multilinearInterp`. -/
lemma multilinearInterp_def {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multilinearInterp G f x =
      multilinearEval (fun k ↦ f (G.vertex k))
        (prodWeights (fun j ↦ (G.axis j).gridWeights (x j))) :=
  by rfl

@[simp, grind =]
lemma multilinearInterp_apply {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multilinearInterp G f x =
      ∑ k : MultiIdx dims,
        prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) k * f (G.vertex k) :=
  by rfl

/-- Recursive axis-by-axis multilinear interpolation over `RectGrid n dims` (interpolating the
last axis outermost). -/
noncomputable def recInterp :
    ∀ {n : ℕ} {dims : Fin n → ℕ}, RectGrid n dims → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, f, _ => f Fin.elim0
  | n + 1, dims, G, f, x =>
    ∑ kLast : Fin (dims (Fin.last n) + 1),
      (G.axis (Fin.last n)).gridWeights (x (Fin.last n)) kLast *
        recInterp G.init
          (fun y ↦ f (Fin.snoc y ((G.axis (Fin.last n)).point kLast)))
          (Fin.init x)

@[simp]
lemma recInterp_zero {dims : Fin 0 → ℕ} (G : RectGrid 0 dims) (f : (Fin 0 → ℝ) → ℝ)
    (x : Fin 0 → ℝ) :
    recInterp G f x = f Fin.elim0 :=
  by rfl

@[simp]
lemma recInterp_succ {n : ℕ} {dims : Fin (n + 1) → ℕ} (G : RectGrid (n + 1) dims)
    (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    recInterp G f x =
      ∑ kLast : Fin (dims (Fin.last n) + 1),
        (G.axis (Fin.last n)).gridWeights (x (Fin.last n)) kLast *
          recInterp G.init
            (fun y ↦ f (Fin.snoc y ((G.axis (Fin.last n)).point kLast)))
            (Fin.init x) :=
  by rfl

/-- Convex hull of all rectangular grid vertices `G.gridPoints` equals `G.box`. -/
theorem convexHull_gridPoints_eq_box {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) :
    convexHull ℝ G.gridPoints = G.box := by
  refine subset_antisymm ?_ ?_
  · have hconv : Convex ℝ G.box := by
      have heq : G.box = Set.pi Set.univ fun j : Fin n ↦
          Set.Icc (G.axis j).minPoint (G.axis j).maxPoint := by
        ext x
        simp only [RectGrid.mem_box_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [heq]
      exact convex_pi fun j _ ↦ convex_Icc _ _
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    exact G.vertex_mem_box k
  · intro x hx
    let ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ := fun j ↦ (G.axis j).gridWeights (x j)
    let lam : MultiIdx dims → ℝ := prodWeights ξ
    have hξ (j : Fin n) := PaperLib.Optimization.isGridWeights_gridWeights (G.axis j) (hx j)
    have hsum : ∑ k : MultiIdx dims, lam k = 1 := by
      change ∑ k : MultiIdx dims, prodWeights ξ k = 1
      rw [sum_prodWeights]
      exact Finset.prod_eq_one fun j _ ↦ (hξ j).sum_eq_one
    have hcenter : (Finset.univ : Finset (MultiIdx dims)).centerMass lam G.vertex = x := by
      ext j₀
      simp only [Finset.centerMass, hsum, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, RectGrid.vertex_apply]
      rw [one_mul]
      change ∑ k : MultiIdx dims, prodWeights ξ k * (G.axis j₀).point (k j₀) = x j₀
      rw [sum_prodWeights_mul_coord (fun j ↦ (hξ j).sum_eq_one) j₀ (G.axis j₀).point]
      exact (hξ j₀).sum_mul_point
    have hmem : (Finset.univ : Finset (MultiIdx dims)).centerMass lam G.vertex ∈
        convexHull ℝ G.gridPoints :=
      Finset.centerMass_mem_convexHull Finset.univ
        (fun k _ ↦ prodWeights_nonneg (fun j i ↦ (hξ j).nonneg i) k)
        (by rw [hsum]; exact zero_lt_one)
        (fun k _ ↦ by rw [RectGrid.mem_gridPoints_iff]; exact ⟨k, rfl⟩)
    rwa [hcenter] at hmem

/-- `multilinearInterp G f` agrees with `f` at every grid vertex `G.vertex k`. -/
theorem multilinearInterp_vertex {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f : (Fin n → ℝ) → ℝ) (k₀ : MultiIdx dims) :
    multilinearInterp G f (G.vertex k₀) = f (G.vertex k₀) := by
  classical
  rw [multilinearInterp_apply]
  have hsingle (k : MultiIdx dims) :
      prodWeights (fun j ↦ (G.axis j).gridWeights (G.vertex k₀ j)) k =
        if k = k₀ then 1 else 0 := by
    rw [prodWeights_apply]
    simp only [RectGrid.vertex_apply, PaperLib.Optimization.BreakpointGrid.gridWeights_point]
    by_cases hk : k = k₀
    · subst hk
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun j _ ↦ by simp
    · rw [ite_eq_right hk]
      have hex : ∃ j : Fin n, k j ≠ k₀ j := by
        by_contra hall
        push Not at hall
        exact hk (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hterm (k : MultiIdx dims) :
      prodWeights (fun j ↦ (G.axis j).gridWeights (G.vertex k₀ j)) k * f (G.vertex k) =
        if k = k₀ then f (G.vertex k₀) else 0 := by
    rw [hsingle k]
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk]
  simp_rw [hterm]
  simp

/-- Equivalence between recursive axis-by-axis interpolation (`recInterp`) and simultaneous
product-weight multilinear interpolation (`multilinearInterp`) for all dimensions `n : ℕ`. -/
theorem multilinearInterp_eq_recInterp :
    ∀ {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
      multilinearInterp G f x = recInterp G f x
  | 0, dims, G, f, x => by
    rw [multilinearInterp_apply, recInterp_zero]
    let k0 : MultiIdx dims := fun j ↦ j.elim0
    have huniq (k : MultiIdx dims) : k = k0 := funext fun j ↦ j.elim0
    have huniv : (Finset.univ : Finset (MultiIdx dims)) = {k0} :=
      (Finset.eq_univ_iff_forall.mpr fun k ↦ by simp [huniq k]).symm
    rw [huniv, Finset.sum_singleton]
    have hprod : prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) k0 = 1 := by
      rw [prodWeights_apply]
      exact Finset.prod_eq_one fun j _ ↦ j.elim0
    have harg : G.vertex k0 = Fin.elim0 := funext fun j ↦ j.elim0
    rw [hprod, one_mul, harg]
  | n + 1, dims, G, f, x => by
    let α : Fin (n + 1) → Type := fun j ↦ Fin (dims j + 1)
    let e : ((j : Fin n) → α j.castSucc) × α (Fin.last n) ≃ MultiIdx dims :=
      { toFun := fun p ↦ Fin.snoc (α := α) p.1 p.2
        invFun := fun k ↦ (Fin.init (α := α) k, k (Fin.last n))
        left_inv := fun p ↦ Prod.ext
          (funext fun j ↦ @Fin.snoc_castSucc n α p.2 p.1 j)
          (@Fin.snoc_last n α p.2 p.1)
        right_inv := fun k ↦ Fin.snoc_init_self k }
    rw [multilinearInterp_apply, ← Fintype.sum_equiv e
      (fun p ↦ prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) (Fin.snoc (α := α) p.1 p.2) *
        f (G.vertex (Fin.snoc (α := α) p.1 p.2))) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, recInterp_succ]
    refine Finset.sum_congr rfl fun kLast _ ↦ ?_
    rw [← multilinearInterp_eq_recInterp G.init
      (fun y ↦ f (Fin.snoc y ((G.axis (Fin.last n)).point kLast))) (Fin.init x),
      multilinearInterp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kInit _ ↦ ?_
    have hprod :
        prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) (Fin.snoc (α := α) kInit kLast) =
          (G.axis (Fin.last n)).gridWeights (x (Fin.last n)) kLast *
            prodWeights (fun j ↦ (G.init.axis j).gridWeights (Fin.init x j)) kInit := by
      rw [prodWeights_apply, Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · rw [@Fin.snoc_last n α kLast kInit]
      · rw [prodWeights_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [RectGrid.init_axis, Fin.init]
        rw [@Fin.snoc_castSucc n α kLast kInit j]
    have hvert : G.vertex (Fin.snoc (α := α) kInit kLast) =
        Fin.snoc (G.init.vertex kInit) ((G.axis (Fin.last n)).point kLast) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [RectGrid.vertex_apply, Fin.snoc_last]
      · simp only [RectGrid.vertex_apply, Fin.snoc_castSucc, RectGrid.init_axis]
    dsimp only
    rw [hprod, hvert, mul_assoc]

/-- One-dimensional specialization: on `[g.point k.castSucc, g.point k.succ]`,
`multilinearInterp` reduces to linear interpolation between the two adjacent endpoints. -/
theorem multilinearInterp_fin_one {m : ℕ} (G : RectGrid 1 (fun _ ↦ m + 1))
    (f : (Fin 1 → ℝ) → ℝ) (k : Fin (m + 1)) {x : Fin 1 → ℝ}
    (hx : x 0 ∈ Set.Icc ((G.axis 0).point k.castSucc) ((G.axis 0).point k.succ)) :
    multilinearInterp G f x =
      (((G.axis 0).point k.succ - x 0) /
          ((G.axis 0).point k.succ - (G.axis 0).point k.castSucc)) *
        f (fun _ ↦ (G.axis 0).point k.castSucc) +
      (((x 0 - (G.axis 0).point k.castSucc) /
          ((G.axis 0).point k.succ - (G.axis 0).point k.castSucc))) *
        f (fun _ ↦ (G.axis 0).point k.succ) := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  let x₀ := (G.axis 0).point k.castSucc
  let x₁ := (G.axis 0).point k.succ
  let ξ₀ := (x₁ - x 0) / (x₁ - x₀)
  let ξ₁ := (x 0 - x₀) / (x₁ - x₀)
  have hw := PaperLib.Optimization.gridWeights_segment (G.axis 0) k hx
  have hf (i : Fin (m + 2)) : G.vertex (fun _ ↦ i) = fun _ ↦ (G.axis 0).point i :=
    funext fun j ↦ by rw [Fin.eq_zero j]; simp
  let e : Fin (m + 2) ≃ MultiIdx (fun _ : Fin 1 ↦ m + 1) :=
    { toFun := fun i _ ↦ i
      invFun := fun r ↦ r 0
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ funext fun j ↦ by rw [Fin.eq_zero j] }
  rw [multilinearInterp_apply, ← Fintype.sum_equiv e _
    (fun r ↦ prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) r * f (G.vertex r))
    (fun _ ↦ rfl)]
  have hterm (i : Fin (m + 2)) :
      prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) (e i) * f (G.vertex (e i)) =
        (if i = k.castSucc then ξ₀ * f (fun _ ↦ x₀) else 0) +
          (if i = k.succ then ξ₁ * f (fun _ ↦ x₁) else 0) := by
    change prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) (fun _ ↦ i) *
        f (G.vertex (fun _ ↦ i)) = _
    rw [prodWeights_apply, Fin.prod_univ_one, hf i, congrFun hw i]
    by_cases hcs : i = k.castSucc
    · subst hcs; simp [hne, ξ₀, x₀, x₁]
    · by_cases hs : i = k.succ
      · subst hs; simp [Ne.symm hne, ξ₁, x₀, x₁]
      · simp [hcs, hs]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ξ₀, ξ₁, x₀, x₁]

/-- Three-dimensional specialization: expanding `multilinearInterp` on `G : RectGrid 3 dims` yields
the nested triple sum `∑ k₀, ∑ k₁, ∑ k₂, ξ₀ k₀ * ξ₁ k₁ * ξ₂ k₂ * f ![...]`. -/
theorem multilinearInterp_fin_three {dims : Fin 3 → ℕ} (G : RectGrid 3 dims)
    (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    multilinearInterp G f x =
      ∑ k₀ : Fin (dims 0 + 1), ∑ k₁ : Fin (dims 1 + 1), ∑ k₂ : Fin (dims 2 + 1),
        (G.axis 0).gridWeights (x 0) k₀ *
          ((G.axis 1).gridWeights (x 1) k₁ *
            ((G.axis 2).gridWeights (x 2) k₂ *
              f ![((G.axis 0).point k₀), ((G.axis 1).point k₁), ((G.axis 2).point k₂)])) := by
  let mk : Fin (dims 0 + 1) × Fin (dims 1 + 1) × Fin (dims 2 + 1) → MultiIdx dims :=
    fun p j ↦ match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  let e : MultiIdx dims ≃ Fin (dims 0 + 1) × Fin (dims 1 + 1) × Fin (dims 2 + 1) :=
    { toFun := fun k ↦ (k 0, k 1, k 2)
      invFun := mk
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ rfl }
  rw [multilinearInterp_apply, Fintype.sum_equiv e _
    (fun p ↦ (G.axis 0).gridWeights (x 0) p.1 * ((G.axis 1).gridWeights (x 1) p.2.1 *
      ((G.axis 2).gridWeights (x 2) p.2.2 *
        f ![((G.axis 0).point p.1), ((G.axis 1).point p.2.1), ((G.axis 2).point p.2.2)])))
      (fun k ↦ by
        simp only [e, Equiv.coe_fn_mk, prodWeights_apply, Fin.prod_univ_three]
        have hv : G.vertex k =
            ![((G.axis 0).point (k 0)), ((G.axis 1).point (k 1)), ((G.axis 2).point (k 2))] := by
          ext i; fin_cases i <;> simp
        rw [hv]
        ring)]
  simp only [Fintype.sum_prod_type]

/-- Exactness of multilinear interpolation on any separable product of affine axis functions
`f x = ∏ j, (c j * x j + d j)` across the entire box `G.box`. -/
theorem multilinearInterp_of_linear_prod {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (c d : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G (fun z ↦ ∏ j : Fin n, (c j * z j + d j)) x =
      ∏ j : Fin n, (c j * x j + d j) := by
  rw [multilinearInterp_apply]
  have hvert (k : MultiIdx dims) :
      (∏ j : Fin n, (c j * G.vertex k j + d j)) =
        ∏ j : Fin n, (c j * (G.axis j).point (k j) + d j) := by
    simp only [RectGrid.vertex_apply]
  simp_rw [hvert]
  rw [sum_prodWeights_mul_prod (fun j ↦ (G.axis j).gridWeights (x j))
    (fun j i ↦ c j * (G.axis j).point i + d j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hw := PaperLib.Optimization.isGridWeights_gridWeights (G.axis j) (hx j)
  have hexpand : ∑ i : Fin (dims j + 1),
      (G.axis j).gridWeights (x j) i * (c j * (G.axis j).point i + d j) =
      c j * (∑ i, (G.axis j).gridWeights (x j) i * (G.axis j).point i) +
        d j * (∑ i, (G.axis j).gridWeights (x j) i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, hw.sum_mul_point, hw.sum_eq_one, mul_one]

/-- Linearity of `multilinearInterp G` in the interpolated function. -/
theorem multilinearInterp_add {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multilinearInterp G (fun z ↦ f₁ z + f₂ z) x =
      multilinearInterp G f₁ x + multilinearInterp G f₂ x := by
  simp only [multilinearInterp_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `multilinearInterp G` in the interpolated function. -/
theorem multilinearInterp_const_mul {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (a : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multilinearInterp G (fun z ↦ a * f z) x = a * multilinearInterp G f x := by
  simp only [multilinearInterp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exactness of multilinear interpolation on any off-diagonal quadratic form plus affine part
`f z = c₀ + ∑ j, c₁ j * z j + ∑ j₁, ∑ j₂, (if j₁ = j₂ then 0 else A j₁ j₂ * z j₁ * z j₂)`
everywhere on `G.box`. -/
theorem multilinearInterp_of_offDiagQuad {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (c₀ : ℝ) (c₁ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G
        (fun z ↦ c₀ + ∑ j, c₁ j * z j +
          ∑ j₁, ∑ j₂, if j₁ = j₂ then 0 else A j₁ j₂ * z j₁ * z j₂) x =
      c₀ + ∑ j, c₁ j * x j +
        ∑ j₁, ∑ j₂, if j₁ = j₂ then 0 else A j₁ j₂ * x j₁ * x j₂ := by
  have hw (j : Fin n) := PaperLib.Optimization.isGridWeights_gridWeights (G.axis j) (hx j)
  have hconst : multilinearInterp G (fun _ ↦ c₀) x = c₀ := by
    rw [multilinearInterp_apply, ← Finset.sum_mul, sum_prodWeights,
      Finset.prod_eq_one fun j _ ↦ (hw j).sum_eq_one, one_mul]
  have hlin (j : Fin n) : multilinearInterp G (fun z ↦ c₁ j * z j) x = c₁ j * x j := by
    rw [multilinearInterp_apply]
    simp_rw [RectGrid.vertex_apply]
    rw [sum_prodWeights_mul_coord (fun r ↦ (hw r).sum_eq_one) j (fun i ↦ c₁ j * (G.axis j).point i)]
    have hexp : ∑ i : Fin (dims j + 1), (G.axis j).gridWeights (x j) i *
        (c₁ j * (G.axis j).point i) =
        c₁ j * ∑ i, (G.axis j).gridWeights (x j) i * (G.axis j).point i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, (hw j).sum_mul_point]
  have hbilin {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
      multilinearInterp G (fun z ↦ A j₁ j₂ * z j₁ * z j₂) x = A j₁ j₂ * x j₁ * x j₂ := by
    let F : Fin n → ℝ → ℝ := fun r t ↦ if r = j₁ then t else if r = j₂ then t else 1
    let cF : Fin n → ℝ := fun r ↦ if r = j₁ ∨ r = j₂ then 1 else 0
    let dF : Fin n → ℝ := fun r ↦ if r = j₁ ∨ r = j₂ then 0 else 1
    have hF (z : Fin n → ℝ) : z j₁ * z j₂ = ∏ r : Fin n, (cF r * z r + dF r) := by
      have hsub : ∀ r : Fin n, cF r * z r + dF r = F r (z r) := fun r ↦ by
        dsimp [cF, dF, F]
        by_cases hr1 : r = j₁
        · subst hr1; simp
        · by_cases hr2 : r = j₂ <;> simp [hr1, hr2]
      simp_rw [hsub]
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ F r (z r)) (Finset.mem_univ j₁),
        ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun r ↦ F r (z r))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have hrest : ∏ r ∈ (Finset.univ.erase j₁).erase j₂, F r (z r) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hr
        simp [F, hr.2.1, hr.1]
      simp [F, Ne.symm hne, hrest]
    have hprod : multilinearInterp G (fun z ↦ z j₁ * z j₂) x = x j₁ * x j₂ := by
      simp_rw [hF]
      exact multilinearInterp_of_linear_prod G cF dF hx
    calc
      multilinearInterp G (fun z ↦ A j₁ j₂ * z j₁ * z j₂) x
          = multilinearInterp G (fun z ↦ A j₁ j₂ * (z j₁ * z j₂)) x := by
        congr 1; ext z; ring
      _ = A j₁ j₂ * multilinearInterp G (fun z ↦ z j₁ * z j₂) x :=
        multilinearInterp_const_mul G (A j₁ j₂) (fun z ↦ z j₁ * z j₂) x
      _ = A j₁ j₂ * x j₁ * x j₂ := by rw [hprod, mul_assoc]
  rw [multilinearInterp_add, multilinearInterp_add, hconst]
  congr 1
  · congr 1
    have hsum_lin : multilinearInterp G (fun z ↦ ∑ j : Fin n, c₁ j * z j) x =
        ∑ j : Fin n, multilinearInterp G (fun z ↦ c₁ j * z j) x := by
      simp only [multilinearInterp_apply]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_lin]
    exact Finset.sum_congr rfl fun j _ ↦ hlin j
  · have hsum_ij : multilinearInterp G
        (fun z ↦ ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          if j₁ = j₂ then 0 else A j₁ j₂ * z j₁ * z j₂) x =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ = j₂ then 0 else
          multilinearInterp G (fun z ↦ A j₁ j₂ * z j₁ * z j₂) x := by
      simp only [multilinearInterp_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs
      · simp
      · rfl
    rw [hsum_ij]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    split_ifs with h
    · rfl
    · exact hbilin h

/-- Any convex combination of lookup-table values with nonnegative weights summing to `1` is
bounded above and below by the global maximum and minimum of the table. -/
theorem multilinearEval_mem_Icc {n : ℕ} {dims : Fin n → ℕ} (table lam : MultiIdx dims → ℝ)
    (hnonneg : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1) {lo hi : ℝ}
    (hbound : ∀ k, table k ∈ Set.Icc lo hi) :
    multilinearEval table lam ∈ Set.Icc lo hi := by
  rw [multilinearEval_apply]
  refine ⟨?_, ?_⟩
  · calc
      lo = ∑ k : MultiIdx dims, lam k * lo := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ k : MultiIdx dims, lam k * table k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbound k).1 (hnonneg k)
  · calc
      ∑ k : MultiIdx dims, lam k * table k ≤ ∑ k : MultiIdx dims, lam k * hi :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbound k).2 (hnonneg k)
      _ = hi := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The multilinear interpolant `multilinearInterp G f` is continuous everywhere on `G.box`. -/
theorem continuousOn_multilinearInterp {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    (f : (Fin n → ℝ) → ℝ) :
    ContinuousOn (multilinearInterp G f) G.box := by
  have hpi : ∀ j : Fin n, ContinuousOn (fun x : Fin n → ℝ ↦ (G.axis j).gridWeights (x j)) G.box :=
    fun j ↦ (PaperLib.Optimization.continuousOn_gridWeights (G.axis j)).comp
      (continuous_apply j).continuousOn fun _ hx ↦ hx j
  have heval : ∀ x ∈ G.box, multilinearInterp G f x =
      ∑ k : MultiIdx dims,
        (∏ j : Fin n, (G.axis j).gridWeights (x j) (k j)) * f (G.vertex k) :=
    fun _ _ ↦ by simp
  refine (continuousOn_finsetSum Finset.univ fun k _ ↦ ?_).congr fun x hx ↦ heval x hx
  refine ContinuousOn.mul ?_ continuousOn_const
  exact continuousOn_finsetProd Finset.univ fun j _ ↦
    ((continuous_apply (k j)).continuousOn.comp (hpi j) fun _ _ ↦ Set.mem_univ _)

end RectGridSection

/-! ### 2. Non-vacuity and sharpness witness -/

section Witnesses

/-- Concrete non-uniform `2 × 3` grid witness demonstrating exact off-diagonal bilinear
interpolation `x₀ * x₁` versus strict approximation gap for the diagonal quadratic `x₀ ^ 2` at an
interior fractional point. -/
theorem exists_nontrivial_nonuniform_interp_witness :
    ∃ (dims : Fin 2 → ℕ) (G : RectGrid 2 dims) (x : Fin 2 → ℝ),
      x ∈ G.box ∧
      multilinearInterp G (fun z ↦ z 0 * z 1) x = x 0 * x 1 ∧
      multilinearInterp G (fun z ↦ z 0 ^ 2) x ≠ x 0 ^ 2 := by
  let dims : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
  let g₀ : PaperLib.Optimization.BreakpointGrid 1 :=
    { point := ![0, 2]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  let g₁ : PaperLib.Optimization.BreakpointGrid 2 :=
    { point := ![1, 2, 5]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all; norm_num }
  let G : RectGrid 2 dims :=
    { axis := fun j ↦ match j with | 0 => g₀ | 1 => g₁ }
  let x : Fin 2 → ℝ := ![1, 3]
  have hx : x ∈ G.box := by
    rw [RectGrid.mem_box_iff]
    intro j
    fin_cases j
    · refine ⟨?_, ?_⟩
      · simp [x, G, g₀, PaperLib.Optimization.BreakpointGrid.minPoint_def]
      · simp [x, G, g₀, PaperLib.Optimization.BreakpointGrid.maxPoint_def, dims]
    · refine ⟨?_, ?_⟩
      · simp [x, G, g₁, PaperLib.Optimization.BreakpointGrid.minPoint_def]
      · simp [x, G, g₁, PaperLib.Optimization.BreakpointGrid.maxPoint_def, dims]; norm_num
  have hbilin : multilinearInterp G (fun z ↦ z 0 * z 1) x = x 0 * x 1 := by
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    have heq (z : Fin 2 → ℝ) :
        0 + ∑ j : Fin 2, (0 : ℝ) * z j +
          ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, (if j₁ = j₂ then 0 else A j₁ j₂ * z j₁ * z j₂) =
        z 0 * z 1 := by
      simp [A, Fin.sum_univ_two]
    simpa [← heq] using multilinearInterp_of_offDiagQuad G 0 (fun _ ↦ 0) A hx
  have hdiag : multilinearInterp G (fun z ↦ z 0 ^ 2) x ≠ x 0 ^ 2 := by
    have hw0 : g₀.gridWeights (x 0) = ![1 / 2, 1 / 2] := by
      refine PaperLib.Optimization.gridWeights_eq_of_isGridWeights
        (PaperLib.Optimization.isGridWeights_iff.mpr
          ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, ?_, ?_⟩)
      · simp [Fin.sum_univ_two]; norm_num
      · simp [Fin.sum_univ_two, g₀, x]
      · have hvec : (![1 / 2, 1 / 2] : Fin 2 → ℝ) = fun j : Fin 2 ↦
            (if j = (0 : Fin 1).castSucc then (1 / 2 : ℝ) else 0) +
              (if j = (0 : Fin 1).succ then 1 / 2 else 0) := by
          ext j; fin_cases j <;> norm_num
        rw [hvec]
        exact PaperLib.Optimization.isSos2_pair_succ (0 : Fin 1) (1 / 2) (1 / 2)
    have hge : 2 ≤ multilinearInterp G (fun z ↦ z 0 ^ 2) x := by
      have hsum : ∑ k : MultiIdx dims, prodWeights (fun j ↦ (G.axis j).gridWeights (x j)) k *
          ((G.axis 0).point (k 0)) ^ 2 =
          ∑ i : Fin (dims 0 + 1), (G.axis 0).gridWeights (x 0) i * ((G.axis 0).point i) ^ 2 :=
        sum_prodWeights_mul_coord
          (fun j ↦ (PaperLib.Optimization.isGridWeights_gridWeights (G.axis j)
            (RectGrid.mem_box_iff.mp hx j)).sum_eq_one)
          0 (fun i ↦ ((G.axis 0).point i) ^ 2)
      have hsq : multilinearInterp G (fun z ↦ z 0 ^ 2) x =
          ∑ i : Fin (dims 0 + 1), (G.axis 0).gridWeights (x 0) i * ((G.axis 0).point i) ^ 2 := by
        simpa [multilinearInterp_apply] using hsum
      rw [hsq]
      change ∑ i : Fin 2, g₀.gridWeights (x 0) i * (g₀.point i) ^ 2 ≥ 2
      rw [hw0]
      simp [Fin.sum_univ_two, g₀]
      norm_num
    have hx0sq : x 0 ^ 2 = 1 := by norm_num [x]
    linarith
  exact ⟨dims, G, x, hx, hbilin, hdiag⟩

end Witnesses

end Optimization.MultilinearInterp
