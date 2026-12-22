/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Constructive Fourier–Motzkin Variable Elimination and Linear Images of Convex Polyhedra

This module develops constructive single-step and multi-step Fourier–Motzkin variable elimination
over arbitrary linearly ordered fields, and deduces closure of `TauCeti.IsConvexPolyhedron` under
arbitrary linear maps between finite-dimensional Hausdorff real topological vector spaces. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Matrix.FourierMotzkinRow`, `Matrix.fourierMotzkinStepMatrix`, `Matrix.fourierMotzkinStepRhs`:
  row index type, matrix, and right-hand side of single-step Fourier–Motzkin elimination.
- `Matrix.FourierMotzkinElimRow`, `Matrix.fourierMotzkinElimMatrix`,
  `Matrix.fourierMotzkinElimRhs`, `Matrix.FourierMotzkinPrefixRow`,
  `Matrix.fourierMotzkinActiveCol`: recursive `k`-step Fourier–Motzkin elimination and
  intermediate active columns.

## Main results

- `Matrix.exists_scalar_add_mulVec_le_iff`, `Matrix.exists_sumElim_unit_mulVec_le_iff`:
  single-step Fourier–Motzkin projection equivalence in separated and `Unit ⊕ n` block forms.
- `Matrix.isEmpty_fourierMotzkinRow_of_forall_pos`,
  `Matrix.isEmpty_fourierMotzkinRow_of_forall_neg`,
  `Matrix.exists_scalar_add_mulVec_le_of_forall_pos`,
  `Matrix.exists_scalar_add_mulVec_le_of_forall_neg`: uniform strict sign yields an empty
  Fourier–Motzkin row set and universal feasibility.
- `Matrix.exists_fin_mulVec_add_mulVec_le_iff`, `Matrix.exists_sumElim_fin_mulVec_le_iff`,
  `Matrix.isEmpty_fourierMotzkinElimRow_of_activeCol_pos`,
  `Matrix.isEmpty_fourierMotzkinElimRow_of_activeCol_neg`,
  `Matrix.exists_fin_matrix_projection_iff`, `Matrix.exists_fin_matrix_image_mulVec_setOf_le`,
  `Matrix.exists_fin_halfspacePolyhedron_image_mulVec`: multi-step projection equivalence,
  uniform-sign emptiness propagation, and finite half-space presentations of linear images.
- `Convex.isConvexPolyhedron_pi_iff_exists_halfspacePolyhedron`,
  `TauCeti.IsConvexPolyhedron.image_linearMap`,
  `TauCeti.IsConvexPolyhedron.image_continuousLinearMap`: matrix presentation in `n → ℝ` and
  closure of convex polyhedra under linear and continuous linear maps in finite dimensions.
- `Matrix.isEmpty_fourierMotzkinRow_const_one`,
  `Matrix.halfspacePolyhedron_fourierMotzkinStep_const_one`,
  `Matrix.halfspacePolyhedron_fourierMotzkinStep_two_row`,
  `Matrix.fourierMotzkinStep_separation_witnesses`: concrete `ℝ` elimination separation witnesses.

## References

- G. B. Dantzig and B. C. Eaves, *Fourier-Motzkin elimination and its dual*, Journal of
  Combinatorial Theory, Series A **14** (1973), no. 3, 288–297,
  `doi:10.1016/0097-3165(73)90004-6`.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics **152**, Springer-Verlag,
  New York, 1995, `doi:10.1007/978-1-4613-8431-1`, ISBN `0-387-94365-X`.
- D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*, Athena Scientific,
  Belmont, MA, 1997.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton University
  Press, Princeton, NJ, 1970, `doi:10.1515/9781400873173`, ISBN `0-691-08069-0`.
* Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*, arXiv:2302.09139 (2023)
  (source licensed under CC BY 4.0).

## Tags

Fourier–Motzkin elimination, convex polyhedron, half-space system, linear projection
-/

public section

open scoped Matrix

universe u

namespace Matrix

/-! ### Single-step constructive Fourier–Motzkin elimination -/

section SingleStepDefs

/-- Row index type for single-step Fourier–Motzkin elimination of a scalar variable with column
coefficients `a : m → K`, consisting of the zero-coefficient rows `{i : m // a i = 0}` disjointly
united with pairs `({i : m // 0 < a i} × {k : m // a k < 0})` of strictly positive and strictly
negative rows. -/
abbrev FourierMotzkinRow {m K : Type*} [Zero K] [LT K] (a : m → K) : Type _ :=
  {i : m // a i = 0} ⊕ ({i : m // 0 < a i} × {k : m // a k < 0})

/-- Single-step Fourier–Motzkin matrix eliminating a scalar variable with column `a : m → K` from
the remaining matrix `D : Matrix m n K`: zero-coefficient rows are kept unchanged, and each pair of
a strictly positive row `i` and a strictly negative row `k` forms the positive combination
`(-a k) * D i j + a i * D k j`. -/
@[expose]
def fourierMotzkinStepMatrix {m n K : Type*} [Ring K] [LT K] (a : m → K) (D : Matrix m n K) :
    Matrix (FourierMotzkinRow a) n K :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl i => D i.val j
    | Sum.inr ik => (-a ik.2.val) * D ik.1.val j + a ik.1.val * D ik.2.val j

/-- Definitional expansion of `Matrix.fourierMotzkinStepMatrix`. -/
lemma fourierMotzkinStepMatrix_def {m n K : Type*} [Ring K] [LT K]
    (a : m → K) (D : Matrix m n K) :
    fourierMotzkinStepMatrix a D =
      Matrix.of fun r j ↦
        match r with
        | Sum.inl i => D i.val j
        | Sum.inr ik => (-a ik.2.val) * D ik.1.val j + a ik.1.val * D ik.2.val j :=
  rfl

/-- Evaluating `Matrix.fourierMotzkinStepMatrix a D` on a zero-coefficient row `Sum.inl i` returns
the original row `D i.1`. -/
@[simp, grind =]
lemma fourierMotzkinStepMatrix_inl_apply {m n K : Type*} [Ring K] [LT K]
    (a : m → K) (D : Matrix m n K) (i : {i : m // a i = 0}) (j : n) :
    fourierMotzkinStepMatrix a D (Sum.inl i) j = D i.val j :=
  rfl

/-- Evaluating `Matrix.fourierMotzkinStepMatrix a D` on a positive–negative row pair
`Sum.inr (i, k)` returns `(-a k.1) * D i.1 j + a i.1 * D k.1 j`. -/
@[simp, grind =]
lemma fourierMotzkinStepMatrix_inr_apply {m n K : Type*} [Ring K] [LT K]
    (a : m → K) (D : Matrix m n K)
    (i : {i : m // 0 < a i}) (k : {k : m // a k < 0}) (j : n) :
    fourierMotzkinStepMatrix a D (Sum.inr (i, k)) j =
      (-a k.val) * D i.val j + a i.val * D k.val j :=
  rfl

/-- Matrix-vector product of `Matrix.fourierMotzkinStepMatrix a D` at a zero-coefficient row
`Sum.inl i`. -/
@[simp, grind =]
lemma mulVec_fourierMotzkinStepMatrix_inl {m n K : Type*} [Ring K] [LT K] [Fintype n]
    (a : m → K) (D : Matrix m n K) (y : n → K) (i : {i : m // a i = 0}) :
    (fourierMotzkinStepMatrix a D *ᵥ y) (Sum.inl i) = (D *ᵥ y) i.val := by
  simp [mulVec, dotProduct]

/-- Matrix-vector product of `Matrix.fourierMotzkinStepMatrix a D` at a positive–negative row pair
`Sum.inr (i, k)`. -/
@[simp, grind =]
lemma mulVec_fourierMotzkinStepMatrix_inr {m n K : Type*} [Ring K] [LT K] [Fintype n]
    (a : m → K) (D : Matrix m n K) (y : n → K)
    (i : {i : m // 0 < a i}) (k : {k : m // a k < 0}) :
    (fourierMotzkinStepMatrix a D *ᵥ y) (Sum.inr (i, k)) =
      (-a k.val) * (D *ᵥ y) i.val + a i.val * (D *ᵥ y) k.val := by
  simp only [mulVec, dotProduct, fourierMotzkinStepMatrix_inr_apply, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- `Matrix.fourierMotzkinStepMatrix` commutes with column reindexing. -/
lemma fourierMotzkinStepMatrix_submatrix_id {m n n' K : Type*} [Ring K] [LT K]
    (a : m → K) (D : Matrix m n K) (f : n' → n) :
    fourierMotzkinStepMatrix a (D.submatrix id f) =
      (fourierMotzkinStepMatrix a D).submatrix id f := by
  ext r j
  cases r <;> rfl

/-- `Matrix.fourierMotzkinStepMatrix` distributes over `Sum.elim` horizontal column blocks. -/
lemma fourierMotzkinStepMatrix_sumElim {m n₁ n₂ K : Type*} [Ring K] [LT K]
    (a : m → K) (D₁ : Matrix m n₁ K) (D₂ : Matrix m n₂ K) :
    fourierMotzkinStepMatrix a (Matrix.of fun i ↦ Sum.elim (D₁ i) (D₂ i)) =
      Matrix.of fun r ↦ Sum.elim (fourierMotzkinStepMatrix a D₁ r)
        (fourierMotzkinStepMatrix a D₂ r) := by
  ext r j
  cases r <;> cases j <;> rfl

/-- Single-step Fourier–Motzkin right-hand side vector eliminating a scalar variable with column
`a : m → K` and right-hand side `c : m → K`. -/
@[expose]
def fourierMotzkinStepRhs {m K : Type*} [Ring K] [LT K] (a : m → K) (c : m → K) :
    FourierMotzkinRow a → K
  | Sum.inl i => c i.val
  | Sum.inr ik => (-a ik.2.val) * c ik.1.val + a ik.1.val * c ik.2.val

/-- Definitional expansion of `Matrix.fourierMotzkinStepRhs`. -/
lemma fourierMotzkinStepRhs_def {m K : Type*} [Ring K] [LT K] (a : m → K) (c : m → K) :
    fourierMotzkinStepRhs a c = fun r ↦
      match r with
      | Sum.inl i => c i.val
      | Sum.inr ik => (-a ik.2.val) * c ik.1.val + a ik.1.val * c ik.2.val :=
  rfl

/-- Evaluating `Matrix.fourierMotzkinStepRhs a c` on a zero-coefficient row `Sum.inl i` returns
`c i.1`. -/
@[simp, grind =]
lemma fourierMotzkinStepRhs_inl {m K : Type*} [Ring K] [LT K]
    (a : m → K) (c : m → K) (i : {i : m // a i = 0}) :
    fourierMotzkinStepRhs a c (Sum.inl i) = c i.val :=
  rfl

/-- Evaluating `Matrix.fourierMotzkinStepRhs a c` on a positive–negative row pair `Sum.inr (i, k)`
returns `(-a k.1) * c i.1 + a i.1 * c k.1`. -/
@[simp, grind =]
lemma fourierMotzkinStepRhs_inr {m K : Type*} [Ring K] [LT K]
    (a : m → K) (c : m → K) (i : {i : m // 0 < a i}) (k : {k : m // a k < 0}) :
    fourierMotzkinStepRhs a c (Sum.inr (i, k)) = (-a k.val) * c i.val + a i.val * c k.val :=
  rfl

/-- Eliminating a column over an empty row index type produces an empty `FourierMotzkinRow` index
type. -/
theorem isEmpty_fourierMotzkinRow_of_isEmpty {m K : Type*} [Zero K] [LT K] [IsEmpty m]
    (a : m → K) : IsEmpty (FourierMotzkinRow a) :=
  inferInstance

/-- If every entry of `a : m → K` is strictly positive, then `FourierMotzkinRow a` is empty. -/
theorem isEmpty_fourierMotzkinRow_of_forall_pos {m K : Type*} [Zero K] [Preorder K]
    {a : m → K} (ha : ∀ i, 0 < a i) : IsEmpty (FourierMotzkinRow a) := by
  refine ⟨fun r ↦ ?_⟩
  rcases r with ⟨i, hi0⟩ | ⟨_, ⟨k, hk⟩⟩
  · exact (ha i).ne' hi0
  · exact lt_irrefl (0 : K) ((ha k).trans hk)

/-- If every entry of `a : m → K` is strictly negative, then `FourierMotzkinRow a` is empty. -/
theorem isEmpty_fourierMotzkinRow_of_forall_neg {m K : Type*} [Zero K] [Preorder K]
    {a : m → K} (ha : ∀ i, a i < 0) : IsEmpty (FourierMotzkinRow a) := by
  refine ⟨fun r ↦ ?_⟩
  rcases r with ⟨i, hi0⟩ | ⟨⟨i, hi⟩, _⟩
  · exact (ha i).ne hi0
  · exact lt_irrefl (0 : K) (hi.trans (ha i))

/-- When every entry of `a : m → K` is strictly positive, the eliminated inequality system
`fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c` holds vacuously for every `y`. -/
theorem fourierMotzkinStepMatrix_mulVec_le_of_forall_pos {m n K : Type*} [Ring K] [Preorder K]
    [Fintype n] {a : m → K} (ha : ∀ i, 0 < a i) (D : Matrix m n K) (c : m → K) (y : n → K) :
    fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c :=
  (isEmpty_fourierMotzkinRow_of_forall_pos ha).elim

/-- When every entry of `a : m → K` is strictly negative, the eliminated inequality system
`fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c` holds vacuously for every `y`. -/
theorem fourierMotzkinStepMatrix_mulVec_le_of_forall_neg {m n K : Type*} [Ring K] [Preorder K]
    [Fintype n] {a : m → K} (ha : ∀ i, a i < 0) (D : Matrix m n K) (c : m → K) (y : n → K) :
    fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c :=
  (isEmpty_fourierMotzkinRow_of_forall_neg ha).elim

end SingleStepDefs

section SingleStepExact

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Single-step Fourier–Motzkin projection equivalence.** Over any linearly ordered field `K` and
finite row index type `m`, there exists `t : K` satisfying `a i * t + (D *ᵥ y) i ≤ c i` for every
`i : m` if and only if `y` satisfies the reduced linear inequality system
`fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c`. -/
theorem exists_scalar_add_mulVec_le_iff {m n : Type*} [Finite m] [Fintype n]
    (a : m → K) (D : Matrix m n K) (c : m → K) (y : n → K) :
    (∃ t : K, ∀ i : m, a i * t + (D *ᵥ y) i ≤ c i) ↔
      fourierMotzkinStepMatrix a D *ᵥ y ≤ fourierMotzkinStepRhs a c := by
  constructor
  · -- Step 1: Forward elimination by nonnegative linear combination of rows.
    rintro ⟨t, ht⟩ r
    rcases r with ⟨i, hi0⟩ | ⟨⟨i, hi_pos⟩, ⟨k, hk_neg⟩⟩
    · rw [mulVec_fourierMotzkinStepMatrix_inl, fourierMotzkinStepRhs_inl]
      have hti := ht i
      rw [hi0, zero_mul, zero_add] at hti
      exact hti
    · rw [mulVec_fourierMotzkinStepMatrix_inr, fourierMotzkinStepRhs_inr]
      have h1 : (-a k) * (a i * t + (D *ᵥ y) i) ≤ (-a k) * c i :=
        mul_le_mul_of_nonneg_left (ht i) (neg_nonneg.mpr hk_neg.le)
      have h2 : a i * (a k * t + (D *ᵥ y) k) ≤ a i * c k :=
        mul_le_mul_of_nonneg_left (ht k) hi_pos.le
      linarith
  · -- Step 2: Convert reduced inequalities into lower/upper bounds on `t`.
    intro hFM
    classical
    let _ := Fintype.ofFinite m
    let r : m → K := fun i ↦ c i - (D *ᵥ y) i
    have hzero (i : m) (hi0 : a i = 0) (t : K) : a i * t + (D *ᵥ y) i ≤ c i := by
      have h0 : (D *ᵥ y) i ≤ c i := by
        simpa using hFM (Sum.inl ⟨i, hi0⟩)
      simpa [hi0] using h0
    have hpair (i : {i : m // 0 < a i}) (k : {k : m // a k < 0}) :
        r k.val / a k.val ≤ r i.val / a i.val := by
      have hcomb : (-a k.val) * (D *ᵥ y) i.val + a i.val * (D *ᵥ y) k.val ≤
          (-a k.val) * c i.val + a i.val * c k.val := by
        simpa using hFM (Sum.inr (i, k))
      have hpos_k : 0 < -a k.val := neg_pos.mpr k.property
      rw [← neg_div_neg_eq (r k.val) (a k.val), div_le_div_iff₀ hpos_k i.property]
      dsimp only [r]
      linarith
    have h_of_pos (i : {i : m // 0 < a i}) {t : K} (ht : t ≤ r i.val / a i.val) :
        a i.val * t + (D *ᵥ y) i.val ≤ c i.val := by
      have hmul : a i.val * t ≤ r i.val := (le_div_iff₀' i.property).mp ht
      dsimp only [r] at hmul
      linarith
    have h_of_neg (k : {k : m // a k < 0}) {t : K} (ht : r k.val / a k.val ≤ t) :
        a k.val * t + (D *ᵥ y) k.val ≤ c k.val := by
      have hpos_k : 0 < -a k.val := neg_pos.mpr k.property
      rw [← neg_div_neg_eq (r k.val) (a k.val), div_le_iff₀' hpos_k] at ht
      dsimp only [r] at ht
      linarith
    -- Step 3: Select `t` from the supremum of lower bounds, infimum of upper bounds, or `0`.
    let P : Finset {i : m // 0 < a i} := Finset.univ
    let N : Finset {k : m // a k < 0} := Finset.univ
    by_cases hN : N.Nonempty
    · refine ⟨N.sup' hN fun k ↦ r k.val / a k.val, fun i ↦ ?_⟩
      rcases lt_trichotomy (a i) 0 with hi_neg | hi_zero | hi_pos
      · exact h_of_neg ⟨i, hi_neg⟩
          (Finset.le_sup' (f := fun k : {k : m // a k < 0} ↦ r k.val / a k.val)
            (Finset.mem_univ ⟨i, hi_neg⟩))
      · exact hzero i hi_zero _
      · exact h_of_pos ⟨i, hi_pos⟩
          (Finset.sup'_le hN _ fun k _ ↦ hpair ⟨i, hi_pos⟩ k)
    · by_cases hP : P.Nonempty
      · refine ⟨P.inf' hP fun i ↦ r i.val / a i.val, fun i ↦ ?_⟩
        rcases lt_trichotomy (a i) 0 with hi_neg | hi_zero | hi_pos
        · exact False.elim (hN ⟨⟨i, hi_neg⟩, Finset.mem_univ _⟩)
        · exact hzero i hi_zero _
        · exact h_of_pos ⟨i, hi_pos⟩
            (Finset.inf'_le (f := fun j : {j : m // 0 < a j} ↦ r j.val / a j.val)
              (Finset.mem_univ ⟨i, hi_pos⟩))
      · refine ⟨0, fun i ↦ ?_⟩
        rcases lt_trichotomy (a i) 0 with hi_neg | hi_zero | hi_pos
        · exact False.elim (hN ⟨⟨i, hi_neg⟩, Finset.mem_univ _⟩)
        · exact hzero i hi_zero 0
        · exact False.elim (hP ⟨⟨i, hi_pos⟩, Finset.mem_univ _⟩)

/-- Block-column single-step Fourier–Motzkin equivalence for `B : Matrix m (Unit ⊕ n) K`
eliminating the `Unit` column. -/
theorem exists_sumElim_unit_mulVec_le_iff {m n : Type*} [Finite m] [Fintype n]
    (B : Matrix m (Unit ⊕ n) K) (c : m → K) (y : n → K) :
    (∃ t : K, B *ᵥ Sum.elim (fun _ : Unit ↦ t) y ≤ c) ↔
      fourierMotzkinStepMatrix (fun i ↦ B i (Sum.inl ())) (B.submatrix id Sum.inr) *ᵥ y ≤
        fourierMotzkinStepRhs (fun i ↦ B i (Sum.inl ())) c := by
  rw [← exists_scalar_add_mulVec_le_iff]
  refine exists_congr fun t ↦ ?_
  rw [Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- If every entry of `a : m → K` is strictly positive on a finite index set `m`, then for every
`y : n → K` there exists `t : K` satisfying `a i * t + (D *ᵥ y) i ≤ c i` for all `i : m`. -/
theorem exists_scalar_add_mulVec_le_of_forall_pos {m n : Type*} [Finite m] [Fintype n]
    {a : m → K} (ha : ∀ i, 0 < a i) (D : Matrix m n K) (c : m → K) (y : n → K) :
    ∃ t : K, ∀ i : m, a i * t + (D *ᵥ y) i ≤ c i :=
  (exists_scalar_add_mulVec_le_iff a D c y).mpr
    (fourierMotzkinStepMatrix_mulVec_le_of_forall_pos ha D c y)

/-- If every entry of `a : m → K` is strictly negative on a finite index set `m`, then for every
`y : n → K` there exists `t : K` satisfying `a i * t + (D *ᵥ y) i ≤ c i` for all `i : m`. -/
theorem exists_scalar_add_mulVec_le_of_forall_neg {m n : Type*} [Finite m] [Fintype n]
    {a : m → K} (ha : ∀ i, a i < 0) (D : Matrix m n K) (c : m → K) (y : n → K) :
    ∃ t : K, ∀ i : m, a i * t + (D *ᵥ y) i ≤ c i :=
  (exists_scalar_add_mulVec_le_iff a D c y).mpr
    (fourierMotzkinStepMatrix_mulVec_le_of_forall_neg ha D c y)

end SingleStepExact

/-! ### Multi-step constructive Fourier–Motzkin elimination -/

section MultiStepDefs

/-- Row index type produced by `k`-step recursive Fourier–Motzkin elimination of the `k` columns
of `B₁ : Matrix m (Fin k) K`, eliminating column `0` at each step and recursing on the remaining
columns. At `k = 0`, the original row index type `m` is preserved definitionally. -/
@[expose]
def FourierMotzkinElimRow {K : Type*} [Ring K] [LT K] :
    (k : ℕ) → {m : Type u} → Matrix m (Fin k) K → Type u
  | 0, m, _ => m
  | k + 1, _, B₁ =>
      FourierMotzkinElimRow k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- Zero-step `FourierMotzkinElimRow` preserves the initial row index type `m`. -/
lemma fourierMotzkinElimRow_zero {m : Type u} {K : Type*} [Ring K] [LT K]
    (B₁ : Matrix m (Fin 0) K) :
    FourierMotzkinElimRow 0 B₁ = m :=
  rfl

/-- Successor unfolding of `FourierMotzkinElimRow`. -/
lemma fourierMotzkinElimRow_succ {m : Type u} {K : Type*} [Ring K] [LT K] (k : ℕ)
    (B₁ : Matrix m (Fin (k + 1)) K) :
    FourierMotzkinElimRow (k + 1) B₁ =
      FourierMotzkinElimRow k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ)) :=
  rfl

/-- `FourierMotzkinElimRow k B₁` is finite whenever the initial row index type `m` is finite. -/
instance instFiniteFourierMotzkinElimRow {K : Type*} [Ring K] [LT K] (k : ℕ) {m : Type u}
    [Finite m] (B₁ : Matrix m (Fin k) K) : Finite (FourierMotzkinElimRow k B₁) := by
  induction k generalizing m with
  | zero => exact ‹Finite m›
  | succ k ih =>
      exact ih (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- Computable `Fintype` instance on `FourierMotzkinElimRow k B₁` when `m` is a `Fintype` and `K`
has decidable equality and strict order. -/
instance instFintypeFourierMotzkinElimRow {K : Type*} [Ring K] [LT K] [DecidableEq K]
    [DecidableLT K] (k : ℕ) {m : Type u} [Fintype m] (B₁ : Matrix m (Fin k) K) :
    Fintype (FourierMotzkinElimRow k B₁) := by
  induction k generalizing m with
  | zero => exact ‹Fintype m›
  | succ k ih =>
      exact ih (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- Emptiness of the row index type is preserved across arbitrarily many Fourier–Motzkin
elimination steps. -/
instance instIsEmptyFourierMotzkinElimRow {K : Type*} [Ring K] [LT K] (k : ℕ) {m : Type u}
    [IsEmpty m] (B₁ : Matrix m (Fin k) K) : IsEmpty (FourierMotzkinElimRow k B₁) := by
  induction k generalizing m with
  | zero => exact ‹IsEmpty m›
  | succ k ih =>
      exact ih (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- Matrix of remaining columns produced by `k`-step Fourier–Motzkin elimination of
`B₁ : Matrix m (Fin k) K` alongside `B₂ : Matrix m n K`. -/
@[expose]
def fourierMotzkinElimMatrix {n K : Type*} [Ring K] [LT K] :
    (k : ℕ) → {m : Type u} → (B₁ : Matrix m (Fin k) K) → Matrix m n K →
      Matrix (FourierMotzkinElimRow k B₁) n K
  | 0, _, _, B₂ => B₂
  | k + 1, _, B₁, B₂ =>
      fourierMotzkinElimMatrix k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) B₂)

/-- Zero-step `Matrix.fourierMotzkinElimMatrix` returns `B₂` unchanged. -/
@[simp, grind =]
lemma fourierMotzkinElimMatrix_zero {m : Type u} {n K : Type*} [Ring K] [LT K]
    (B₁ : Matrix m (Fin 0) K) (B₂ : Matrix m n K) :
    fourierMotzkinElimMatrix 0 B₁ B₂ = B₂ :=
  rfl

/-- Successor step of `Matrix.fourierMotzkinElimMatrix`. -/
lemma fourierMotzkinElimMatrix_succ {m : Type u} {n K : Type*} [Ring K] [LT K] (k : ℕ)
    (B₁ : Matrix m (Fin (k + 1)) K) (B₂ : Matrix m n K) :
    fourierMotzkinElimMatrix (k + 1) B₁ B₂ =
      fourierMotzkinElimMatrix k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) B₂) :=
  rfl

/-- Right-hand side vector produced by `k`-step Fourier–Motzkin elimination of
`B₁ : Matrix m (Fin k) K` with initial right-hand side `c : m → K`. -/
@[expose]
def fourierMotzkinElimRhs {K : Type*} [Ring K] [LT K] :
    (k : ℕ) → {m : Type u} → (B₁ : Matrix m (Fin k) K) → (m → K) →
      FourierMotzkinElimRow k B₁ → K
  | 0, _, _, c => c
  | k + 1, _, B₁, c =>
      fourierMotzkinElimRhs k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
        (fourierMotzkinStepRhs (fun i ↦ B₁ i 0) c)

/-- Zero-step `Matrix.fourierMotzkinElimRhs` returns `c` unchanged. -/
@[simp, grind =]
lemma fourierMotzkinElimRhs_zero {m : Type u} {K : Type*} [Ring K] [LT K]
    (B₁ : Matrix m (Fin 0) K) (c : m → K) :
    fourierMotzkinElimRhs 0 B₁ c = c :=
  rfl

/-- Successor step of `Matrix.fourierMotzkinElimRhs`. -/
lemma fourierMotzkinElimRhs_succ {m : Type u} {K : Type*} [Ring K] [LT K] (k : ℕ)
    (B₁ : Matrix m (Fin (k + 1)) K) (c : m → K) :
    fourierMotzkinElimRhs (k + 1) B₁ c =
      fourierMotzkinElimRhs k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
        (fourierMotzkinStepRhs (fun i ↦ B₁ i 0) c) :=
  rfl

/-- Intermediate row index type immediately prior to the `s`-th elimination step (`s ≤ k`) of
`k`-step Fourier–Motzkin elimination on `B₁ : Matrix m (Fin k) K`. -/
@[expose]
def FourierMotzkinPrefixRow {K : Type*} [Ring K] [LT K] :
    (s : ℕ) → {k : ℕ} → s ≤ k → {m : Type u} → Matrix m (Fin k) K → Type u
  | 0, _, _, m, _ => m
  | s + 1, _ + 1, hs, _, B₁ =>
      FourierMotzkinPrefixRow s (Nat.le_of_succ_le_succ hs)
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- At step `0`, `FourierMotzkinPrefixRow` is the initial row index type `m`. -/
lemma fourierMotzkinPrefixRow_zero {k : ℕ} (h : 0 ≤ k) {m : Type u} {K : Type*} [Ring K] [LT K]
    (B₁ : Matrix m (Fin k) K) :
    FourierMotzkinPrefixRow 0 h B₁ = m :=
  rfl

/-- Successor step of `FourierMotzkinPrefixRow`. -/
lemma fourierMotzkinPrefixRow_succ {k s : ℕ} (hs : s + 1 ≤ k + 1) {m : Type u} {K : Type*}
    [Ring K] [LT K] (B₁ : Matrix m (Fin (k + 1)) K) :
    FourierMotzkinPrefixRow (s + 1) hs B₁ =
      FourierMotzkinPrefixRow s (Nat.le_of_succ_le_succ hs)
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ)) :=
  rfl

/-- Active column vector eliminated at the `s`-th step (`s < k`) of `k`-step Fourier–Motzkin
elimination on `B₁ : Matrix m (Fin k) K`. -/
@[expose]
def fourierMotzkinActiveCol {K : Type*} [Ring K] [LT K] :
    (s : ℕ) → {k : ℕ} → (hs : s < k) → {m : Type u} → (B₁ : Matrix m (Fin k) K) →
      FourierMotzkinPrefixRow s hs.le B₁ → K
  | 0, _ + 1, _, _, B₁ => fun i ↦ B₁ i 0
  | s + 1, _ + 1, hs, _, B₁ =>
      fourierMotzkinActiveCol s (Nat.lt_of_succ_lt_succ hs)
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))

/-- At step `0`, `fourierMotzkinActiveCol` is the initial `0`-th column `fun i ↦ B₁ i 0`. -/
@[simp, grind =]
lemma fourierMotzkinActiveCol_zero {k : ℕ} (h : 0 < k + 1) {m : Type u} {K : Type*}
    [Ring K] [LT K] (B₁ : Matrix m (Fin (k + 1)) K) (i : m) :
    fourierMotzkinActiveCol 0 h B₁ i = B₁ i 0 :=
  rfl

/-- Successor step of `fourierMotzkinActiveCol`. -/
lemma fourierMotzkinActiveCol_succ {k s : ℕ} (hs : s + 1 < k + 1) {m : Type u} {K : Type*}
    [Ring K] [LT K] (B₁ : Matrix m (Fin (k + 1)) K) :
    fourierMotzkinActiveCol (s + 1) hs B₁ =
      fourierMotzkinActiveCol s (Nat.lt_of_succ_lt_succ hs)
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ)) :=
  rfl

/-- If at some step `s < k` the active column of `B₁` has all strictly positive entries, then the
final row index type `FourierMotzkinElimRow k B₁` is empty. -/
theorem isEmpty_fourierMotzkinElimRow_of_activeCol_pos {K : Type*} [Ring K] [Preorder K] :
    ∀ {s k : ℕ} (hs : s < k) {m : Type u} {B₁ : Matrix m (Fin k) K},
      (∀ r, 0 < fourierMotzkinActiveCol s hs B₁ r) → IsEmpty (FourierMotzkinElimRow k B₁)
  | 0, k + 1, _, _, B₁, hpos => by
      let _ : IsEmpty (FourierMotzkinRow (fun i ↦ B₁ i 0)) :=
        isEmpty_fourierMotzkinRow_of_forall_pos hpos
      exact instIsEmptyFourierMotzkinElimRow k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
  | s + 1, _ + 1, hs, _, B₁, hpos =>
      isEmpty_fourierMotzkinElimRow_of_activeCol_pos (Nat.lt_of_succ_lt_succ hs) hpos

/-- If at some step `s < k` the active column of `B₁` has all strictly negative entries, then the
final row index type `FourierMotzkinElimRow k B₁` is empty. -/
theorem isEmpty_fourierMotzkinElimRow_of_activeCol_neg {K : Type*} [Ring K] [Preorder K] :
    ∀ {s k : ℕ} (hs : s < k) {m : Type u} {B₁ : Matrix m (Fin k) K},
      (∀ r, fourierMotzkinActiveCol s hs B₁ r < 0) → IsEmpty (FourierMotzkinElimRow k B₁)
  | 0, k + 1, _, _, B₁, hneg => by
      let _ : IsEmpty (FourierMotzkinRow (fun i ↦ B₁ i 0)) :=
        isEmpty_fourierMotzkinRow_of_forall_neg hneg
      exact instIsEmptyFourierMotzkinElimRow k
        (fourierMotzkinStepMatrix (fun i ↦ B₁ i 0) (B₁.submatrix id Fin.succ))
  | s + 1, _ + 1, hs, _, B₁, hneg =>
      isEmpty_fourierMotzkinElimRow_of_activeCol_neg (Nat.lt_of_succ_lt_succ hs) hneg

/-- If at some step `s < k` the active column of `B₁` has all strictly positive entries, then the
eliminated system holds for every `y : n → K`. -/
theorem fourierMotzkinElimMatrix_mulVec_le_of_activeCol_pos {m : Type u} {n K : Type*}
    [Ring K] [Preorder K] [Fintype n] {k s : ℕ} (hs : s < k) {B₁ : Matrix m (Fin k) K}
    (hpos : ∀ r, 0 < fourierMotzkinActiveCol s hs B₁ r) (B₂ : Matrix m n K) (c : m → K)
    (y : n → K) :
    fourierMotzkinElimMatrix k B₁ B₂ *ᵥ y ≤ fourierMotzkinElimRhs k B₁ c :=
  (isEmpty_fourierMotzkinElimRow_of_activeCol_pos hs hpos).elim

/-- If at some step `s < k` the active column of `B₁` has all strictly negative entries, then the
eliminated system holds for every `y : n → K`. -/
theorem fourierMotzkinElimMatrix_mulVec_le_of_activeCol_neg {m : Type u} {n K : Type*}
    [Ring K] [Preorder K] [Fintype n] {k s : ℕ} (hs : s < k) {B₁ : Matrix m (Fin k) K}
    (hneg : ∀ r, fourierMotzkinActiveCol s hs B₁ r < 0) (B₂ : Matrix m n K) (c : m → K)
    (y : n → K) :
    fourierMotzkinElimMatrix k B₁ B₂ *ᵥ y ≤ fourierMotzkinElimRhs k B₁ c :=
  (isEmpty_fourierMotzkinElimRow_of_activeCol_neg hs hneg).elim

end MultiStepDefs

section MultiStepExact

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Multi-step Fourier–Motzkin projection equivalence.** Over any linearly ordered field `K` and
finite initial row index set `m`, there exists `w : Fin k → K` satisfying `B₁ *ᵥ w + B₂ *ᵥ y ≤ c`
if and only if `y` satisfies `fourierMotzkinElimMatrix k B₁ B₂ *ᵥ y ≤ fourierMotzkinElimRhs k B₁ c`.
-/
theorem exists_fin_mulVec_add_mulVec_le_iff {m : Type u} {n : Type*} [Finite m] [Fintype n]
    (k : ℕ) (B₁ : Matrix m (Fin k) K) (B₂ : Matrix m n K) (c : m → K) (y : n → K) :
    (∃ w : Fin k → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c) ↔
      fourierMotzkinElimMatrix k B₁ B₂ *ᵥ y ≤ fourierMotzkinElimRhs k B₁ c := by
  induction k generalizing m with
  | zero =>
      change (∃ w : Fin 0 → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c) ↔ B₂ *ᵥ y ≤ c
      have hzero (w : Fin 0 → K) : B₁ *ᵥ w = 0 := by
        ext i
        simp [mulVec, dotProduct]
      exact ⟨fun ⟨w, hw⟩ ↦ by rwa [hzero w, zero_add] at hw,
        fun hy ↦ ⟨0, by rwa [hzero 0, zero_add]⟩⟩
  | succ k ih =>
      -- Step 1: Peel off the `0`-th eliminated variable `t` from `w : Fin (k + 1) → K`.
      let a : m → K := fun i ↦ B₁ i 0
      let B₁' : Matrix m (Fin k) K := B₁.submatrix id Fin.succ
      let D : Matrix m (Fin k ⊕ n) K := Matrix.of fun i ↦ Sum.elim (B₁' i) (B₂ i)
      have hsum_mul {m' : Type u} (M₁ : Matrix m' (Fin k) K) (M₂ : Matrix m' n K)
          (w' : Fin k → K) :
          (Matrix.of fun r ↦ Sum.elim (M₁ r) (M₂ r)) *ᵥ Sum.elim w' y =
            M₁ *ᵥ w' + M₂ *ᵥ y := by
        ext r
        simp [mulVec, dotProduct, Fintype.sum_sum_type]
      have hsplit : (∃ w : Fin (k + 1) → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c) ↔
          ∃ w' : Fin k → K, ∃ t : K, ∀ i : m, a i * t + (D *ᵥ Sum.elim w' y) i ≤ c i := by
        constructor
        · rintro ⟨w, hw⟩
          refine ⟨Fin.tail w, w 0, fun i ↦ ?_⟩
          have hi := hw i
          simp only [Pi.add_apply, mulVec, dotProduct] at hi
          rw [Fin.sum_univ_succ] at hi
          rw [show D *ᵥ Sum.elim (Fin.tail w) y = B₁' *ᵥ Fin.tail w + B₂ *ᵥ y from
            hsum_mul B₁' B₂ (Fin.tail w)]
          simpa [a, B₁', mulVec, dotProduct, Fin.tail, add_assoc] using hi
        · rintro ⟨w', t, htw⟩
          refine ⟨Fin.cons t w', fun i ↦ ?_⟩
          have hi := htw i
          rw [show D *ᵥ Sum.elim w' y = B₁' *ᵥ w' + B₂ *ᵥ y from hsum_mul B₁' B₂ w'] at hi
          simp only [Pi.add_apply, mulVec, dotProduct]
          rw [Fin.sum_univ_succ]
          simpa [a, B₁', mulVec, dotProduct, add_assoc] using hi
      -- Step 2: Eliminate `t` via single-step Fourier–Motzkin and apply the induction hypothesis.
      rw [hsplit]
      have hstep (w' : Fin k → K) :
          (∃ t : K, ∀ i : m, a i * t + (D *ᵥ Sum.elim w' y) i ≤ c i) ↔
            fourierMotzkinStepMatrix a B₁' *ᵥ w' + fourierMotzkinStepMatrix a B₂ *ᵥ y ≤
              fourierMotzkinStepRhs a c := by
        rw [exists_scalar_add_mulVec_le_iff a D c (Sum.elim w' y)]
        simp only [D, fourierMotzkinStepMatrix_sumElim, hsum_mul]
      simp_rw [hstep]
      exact ih (fourierMotzkinStepMatrix a B₁') (fourierMotzkinStepMatrix a B₂)
        (fourierMotzkinStepRhs a c)

/-- Block-column `k`-step Fourier–Motzkin projection equivalence for `B : Matrix m (Fin k ⊕ n) K`
eliminating the `Fin k` block of variables. -/
theorem exists_sumElim_fin_mulVec_le_iff {m : Type u} {n : Type*} [Finite m] [Fintype n]
    (k : ℕ) (B : Matrix m (Fin k ⊕ n) K) (c : m → K) (y : n → K) :
    (∃ w : Fin k → K, B *ᵥ Sum.elim w y ≤ c) ↔
      fourierMotzkinElimMatrix k (B.submatrix id Sum.inl) (B.submatrix id Sum.inr) *ᵥ y ≤
        fourierMotzkinElimRhs k (B.submatrix id Sum.inl) c := by
  have hB (w : Fin k → K) :
      B *ᵥ Sum.elim w y = B.submatrix id Sum.inl *ᵥ w + B.submatrix id Sum.inr *ᵥ y := by
    ext i
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  simp_rw [hB]
  exact exists_fin_mulVec_add_mulVec_le_iff k (B.submatrix id Sum.inl) (B.submatrix id Sum.inr) c y

/-- If at some step `s < k` the active column of `B₁` has all strictly positive entries on a finite
initial row set `m`, then for every `y : n → K` there exists `w : Fin k → K` satisfying
`B₁ *ᵥ w + B₂ *ᵥ y ≤ c`. -/
theorem exists_fin_mulVec_add_mulVec_le_of_activeCol_pos {m : Type u} {n : Type*}
    [Finite m] [Fintype n] {k s : ℕ} (hs : s < k) {B₁ : Matrix m (Fin k) K}
    (hpos : ∀ r, 0 < fourierMotzkinActiveCol s hs B₁ r) (B₂ : Matrix m n K) (c : m → K)
    (y : n → K) :
    ∃ w : Fin k → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c :=
  (exists_fin_mulVec_add_mulVec_le_iff k B₁ B₂ c y).mpr
    (fourierMotzkinElimMatrix_mulVec_le_of_activeCol_pos hs hpos B₂ c y)

/-- If at some step `s < k` the active column of `B₁` has all strictly negative entries on a finite
initial row set `m`, then for every `y : n → K` there exists `w : Fin k → K` satisfying
`B₁ *ᵥ w + B₂ *ᵥ y ≤ c`. -/
theorem exists_fin_mulVec_add_mulVec_le_of_activeCol_neg {m : Type u} {n : Type*}
    [Finite m] [Fintype n] {k s : ℕ} (hs : s < k) {B₁ : Matrix m (Fin k) K}
    (hneg : ∀ r, fourierMotzkinActiveCol s hs B₁ r < 0) (B₂ : Matrix m n K) (c : m → K)
    (y : n → K) :
    ∃ w : Fin k → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c :=
  (exists_fin_mulVec_add_mulVec_le_iff k B₁ B₂ c y).mpr
    (fourierMotzkinElimMatrix_mulVec_le_of_activeCol_neg hs hneg B₂ c y)

/-- Packaging `k`-step Fourier–Motzkin elimination over a `Fin s` row index type: for any finite
initial row type `m`, there exist `s : ℕ`, `B' : Matrix (Fin s) n K`, and `c' : Fin s → K` cutting
out the exact projection `{y | ∃ w : Fin k → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c}`. -/
theorem exists_fin_matrix_projection_iff {m : Type u} {n : Type*} [Finite m] [Fintype n]
    (k : ℕ) (B₁ : Matrix m (Fin k) K) (B₂ : Matrix m n K) (c : m → K) :
    ∃ (s : ℕ) (B' : Matrix (Fin s) n K) (c' : Fin s → K),
      ∀ y : n → K, (∃ w : Fin k → K, B₁ *ᵥ w + B₂ *ᵥ y ≤ c) ↔ B' *ᵥ y ≤ c' := by
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin (FourierMotzkinElimRow k B₁)
  refine ⟨s, (fourierMotzkinElimMatrix k B₁ B₂).submatrix e.symm id,
    fourierMotzkinElimRhs k B₁ c ∘ e.symm, fun y ↦ ?_⟩
  rw [exists_fin_mulVec_add_mulVec_le_iff k B₁ B₂ c y, Pi.le_def, Pi.le_def]
  refine ⟨fun h i ↦ ?_, fun h r ↦ ?_⟩
  · simpa [mulVec, dotProduct] using h (e.symm i)
  · simpa [mulVec, dotProduct] using h (e r)

/-- Over any linearly ordered field `K`, the image of a finite matrix half-space set
`{x : m → K | B *ᵥ x ≤ c}` under the linear map `x ↦ Λ *ᵥ x` equals `{y : n → K | B' *ᵥ y ≤ c'}`
for some `s : ℕ`, `B' : Matrix (Fin s) n K`, and `c' : Fin s → K`. -/
theorem exists_fin_matrix_image_mulVec_setOf_le {r m n : Type*} [Finite r] [Fintype m] [Fintype n]
    (B : Matrix r m K) (c : r → K) (Λ : Matrix n m K) :
    ∃ (s : ℕ) (B' : Matrix (Fin s) n K) (c' : Fin s → K),
      (fun x : m → K ↦ Λ *ᵥ x) '' {x : m → K | B *ᵥ x ≤ c} =
        {y : n → K | B' *ᵥ y ≤ c'} := by
  classical
  -- Step 1: Encode `B *ᵥ x ≤ c` and `Λ *ᵥ x = y` as a linear inequality system in `(x, y)`.
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let B₁ : Matrix (r ⊕ (n ⊕ n)) (Fin (Fintype.card m)) K :=
    Matrix.of fun row j ↦
      match row with
      | Sum.inl i => B i (e.symm j)
      | Sum.inr (Sum.inl j') => Λ j' (e.symm j)
      | Sum.inr (Sum.inr j') => -Λ j' (e.symm j)
  let B₂ : Matrix (r ⊕ (n ⊕ n)) n K :=
    Matrix.of fun row j ↦
      match row with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl j') => if j = j' then -1 else 0
      | Sum.inr (Sum.inr j') => if j = j' then 1 else 0
  let c₀ : r ⊕ (n ⊕ n) → K :=
    Sum.elim c (Sum.elim 0 0)
  have hB₁_inl (w : Fin (Fintype.card m) → K) (i : r) :
      (B₁ *ᵥ w) (Sum.inl i) = (B *ᵥ (w ∘ e)) i := by
    simp only [B₁, mulVec, dotProduct, of_apply, Function.comp_apply]
    simpa using (e.sum_comp fun j ↦ B i (e.symm j) * w j).symm
  have hB₁_pos (w : Fin (Fintype.card m) → K) (j' : n) :
      (B₁ *ᵥ w) (Sum.inr (Sum.inl j')) = (Λ *ᵥ (w ∘ e)) j' := by
    simp only [B₁, mulVec, dotProduct, of_apply, Function.comp_apply]
    simpa using (e.sum_comp fun j ↦ Λ j' (e.symm j) * w j).symm
  have hB₁_neg (w : Fin (Fintype.card m) → K) (j' : n) :
      (B₁ *ᵥ w) (Sum.inr (Sum.inr j')) = -(Λ *ᵥ (w ∘ e)) j' := by
    simp only [B₁, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
      Function.comp_apply]
    exact congrArg Neg.neg (by simpa using (e.sum_comp fun j ↦ Λ j' (e.symm j) * w j).symm)
  have hB₂_inl (v : n → K) (i : r) : (B₂ *ᵥ v) (Sum.inl i) = 0 := by
    simp [B₂, mulVec, dotProduct]
  have hB₂_pos (v : n → K) (j' : n) : (B₂ *ᵥ v) (Sum.inr (Sum.inl j')) = -v j' := by
    simp [B₂, mulVec, dotProduct]
  have hB₂_neg (v : n → K) (j' : n) : (B₂ *ᵥ v) (Sum.inr (Sum.inr j')) = v j' := by
    simp [B₂, mulVec, dotProduct]
  -- Step 2: Eliminate the `m` preimage coordinates via multi-step Fourier–Motzkin.
  obtain ⟨s, B', c', hproj⟩ := exists_fin_matrix_projection_iff (Fintype.card m) B₁ B₂ c₀
  refine ⟨s, B', c', ?_⟩
  -- Step 3: Verify that the projected inequalities cut out the linear image set.
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, ← hproj y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_comp : (x ∘ e.symm) ∘ e = x := by
      ext l
      simp
    refine ⟨x ∘ e.symm, fun row ↦ ?_⟩
    rcases row with i | (j' | j')
    · simpa only [Pi.add_apply, hB₁_inl, hx_comp, hB₂_inl, add_zero, c₀, Sum.elim_inl] using hx i
    · simp only [Pi.add_apply, hB₁_pos, hx_comp, hB₂_pos, c₀, Sum.elim_inr, Sum.elim_inl,
        Pi.zero_apply]
      linarith
    · simp only [Pi.add_apply, hB₁_neg, hx_comp, hB₂_neg, c₀, Sum.elim_inr, Pi.zero_apply]
      linarith
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e, fun i ↦ ?_, ?_⟩
    · have hi := hw (Sum.inl i)
      simpa only [Pi.add_apply, hB₁_inl, hB₂_inl, add_zero, c₀, Sum.elim_inl] using hi
    · ext j'
      have hle := hw (Sum.inr (Sum.inl j'))
      have hge := hw (Sum.inr (Sum.inr j'))
      simp only [Pi.add_apply, hB₁_pos, hB₁_neg, hB₂_pos, hB₂_neg, c₀, Sum.elim_inr, Sum.elim_inl,
        Pi.zero_apply] at hle hge
      linarith

/-- The linear image `(fun x ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c` of any finite-row real half-space
polyhedron is again a finite-row half-space polyhedron `B'.halfspacePolyhedron c'`. -/
theorem exists_fin_halfspacePolyhedron_image_mulVec {r m n : Type*}
    [Finite r] [Fintype m] [Fintype n]
    (B : Matrix r m ℝ) (c : r → ℝ) (Λ : Matrix n m ℝ) :
    ∃ (s : ℕ) (B' : Matrix (Fin s) n ℝ) (c' : Fin s → ℝ),
      (fun x : m → ℝ ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c = B'.halfspacePolyhedron c' := by
  simpa only [halfspacePolyhedron_def] using exists_fin_matrix_image_mulVec_setOf_le B c Λ

end MultiStepExact

end Matrix

/-! ### Linear images of `TauCeti.IsConvexPolyhedron` -/

namespace Convex

private lemma linearMap_apply_eq_sum_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (φ : (m → ℝ) →ₗ[ℝ] ℝ) (x : m → ℝ) :
    φ x = ∑ j : m, φ (Pi.single j 1) * x j := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]

/-- In a finite real coordinate space `n → ℝ`, a subset `P` is a `TauCeti.IsConvexPolyhedron` if and
only if `P = B.halfspacePolyhedron c` for some finite row count `r : ℕ`, matrix
`B : Matrix (Fin r) n ℝ`, and right-hand side `c : Fin r → ℝ`. -/
theorem isConvexPolyhedron_pi_iff_exists_halfspacePolyhedron {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (r : ℕ) (B : Matrix (Fin r) n ℝ) (c : Fin r → ℝ), P = B.halfspacePolyhedron c := by
  constructor
  · intro hP
    classical
    obtain ⟨r, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
    let B : Matrix (Fin r) n ℝ :=
      Matrix.of fun i j ↦ (g i).contLinear (Pi.single j 1)
    let c : Fin r → ℝ := fun i ↦ -g i 0
    refine ⟨r, B, c, ?_⟩
    ext x
    rw [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hdecomp : g i x = (g i).contLinear x + g i 0 := by
      have hv := (g i).contLinear_apply_vsub x 0
      rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at hv
      linarith
    have hlin : (g i).contLinear x = (B *ᵥ x) i :=
      linearMap_apply_eq_sum_mul_single (g i).contLinear.toLinearMap x
    rw [hdecomp, hlin]
    dsimp only [c]
    constructor <;> intro h <;> linarith
  · rintro ⟨r, B, c, rfl⟩
    let ℓ (i : Fin r) : (n → ℝ) →L[ℝ] ℝ :=
      ∑ j : n, B i j • ContinuousLinearMap.proj j
    let g (i : Fin r) : (n → ℝ) →ᴬ[ℝ] ℝ :=
      (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) (c i)
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq, g, ℓ,
      ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousAffineMap.coe_const,
      Function.const_apply, Matrix.mulVec, dotProduct, sub_nonpos]

end Convex

namespace TauCeti.IsConvexPolyhedron

section FiniteDimensionalImages

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
  [FiniteDimensional ℝ F]

/-- **Linear image of a convex polyhedron.** Between finite-dimensional Hausdorff real topological
vector spaces, the image `T '' P` of any convex polyhedron `P` under a linear map `T : E →ₗ[ℝ] F`
is a convex polyhedron. -/
theorem image_linearMap {P : Set E} (hP : IsConvexPolyhedron P)
    (T : E →ₗ[ℝ] F) : IsConvexPolyhedron (T '' P) := by
  -- Step 1: Identify `E`, `F` with coordinate spaces and pull `P` back to `B *ᵥ x ≤ c`.
  let eE : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let eF : F ≃L[ℝ] Fin (Module.finrank ℝ F) → ℝ :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let Q : Set (Fin (Module.finrank ℝ E) → ℝ) :=
    eE.symm.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P
  have hQ : IsConvexPolyhedron Q :=
    hP.preimage eE.symm.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨r, B, c, hQ_eq⟩ := Convex.isConvexPolyhedron_pi_iff_exists_halfspacePolyhedron.mp hQ
  -- Step 2: Apply coordinate Fourier–Motzkin linear-image closure to `eF ∘ T ∘ eE.symm`.
  let L : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    eF.toLinearMap ∘ₗ T ∘ₗ eE.symm.toLinearMap
  let Λ : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j ↦ L (Pi.single j 1) i
  have hΛ (x : Fin (Module.finrank ℝ E) → ℝ) : Λ *ᵥ x = L x := by
    ext i
    exact (Convex.linearMap_apply_eq_sum_mul_single ((LinearMap.proj i).comp L) x).symm
  obtain ⟨s, B', c', himg⟩ := Matrix.exists_fin_halfspacePolyhedron_image_mulVec B c Λ
  -- Step 3: Pull the resulting coordinate half-space polyhedron back along `eF`.
  have hB' : IsConvexPolyhedron (B'.halfspacePolyhedron c') :=
    Convex.isConvexPolyhedron_pi_iff_exists_halfspacePolyhedron.mpr ⟨s, B', c', rfl⟩
  have hTP : T '' P =
      eF.toContinuousLinearMap.toContinuousAffineMap ⁻¹' B'.halfspacePolyhedron c' := by
    rw [← himg, ← hQ_eq]
    ext z
    simp only [Set.mem_image, Set.mem_preimage, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearEquiv.coe_coe, hΛ]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨eE p, ?_, ?_⟩
      · simpa [Q] using hp
      · simp [L]
    · rintro ⟨x, hx, hx_eq⟩
      refine ⟨eE.symm x, hx, eF.injective ?_⟩
      simpa [L] using hx_eq
  rw [hTP]
  exact hB'.preimage eF.toContinuousLinearMap.toContinuousAffineMap

/-- The image of a convex polyhedron under a continuous linear map between finite-dimensional
Hausdorff real topological vector spaces is a convex polyhedron. -/
theorem image_continuousLinearMap {P : Set E} (hP : IsConvexPolyhedron P)
    (T : E →L[ℝ] F) : IsConvexPolyhedron (T '' P) :=
  hP.image_linearMap T.toLinearMap

end FiniteDimensionalImages

end TauCeti.IsConvexPolyhedron

/-! ### Separation and boundary witnesses for Fourier–Motzkin elimination -/

namespace Matrix

/-- Eliminating `t` from the single inequality `1 * t + (-1) * y 0 ≤ 0` (`a = fun _ : Fin 1 ↦ 1`,
uniform strict positive sign) produces an empty `FourierMotzkinRow` index type. -/
theorem isEmpty_fourierMotzkinRow_const_one :
    IsEmpty (FourierMotzkinRow (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  isEmpty_fourierMotzkinRow_of_forall_pos fun _ ↦ zero_lt_one

/-- Eliminating `t : ℝ` from the single inequality `1 * t + (-1) * y 0 ≤ 0` yields the
unconstrained projection `Set.univ : Set (Fin 1 → ℝ)`. -/
theorem halfspacePolyhedron_fourierMotzkinStep_const_one :
    (fourierMotzkinStepMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
        (Matrix.of fun _ _ ↦ (-1 : ℝ))).halfspacePolyhedron
      (fourierMotzkinStepRhs (fun _ : Fin 1 ↦ (1 : ℝ)) 0) =
      (Set.univ : Set (Fin 1 → ℝ)) := by
  ext y
  simp only [mem_halfspacePolyhedron_iff, Set.mem_univ, iff_true]
  exact fourierMotzkinStepMatrix_mulVec_le_of_forall_pos (fun _ ↦ zero_lt_one) _ 0 y

/-- Eliminating `t : ℝ` from the two-inequality system `t - y 0 ≤ 0` and `-t ≤ -1` on `Fin 2`
yields `{y : Fin 1 → ℝ | 1 ≤ y 0}`. -/
theorem halfspacePolyhedron_fourierMotzkinStep_two_row :
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
    (fourierMotzkinStepMatrix a D).halfspacePolyhedron (fourierMotzkinStepRhs a c) =
      {y : Fin 1 → ℝ | 1 ≤ y 0} := by
  intro a D c
  ext y
  rw [mem_halfspacePolyhedron_iff, ← exists_scalar_add_mulVec_le_iff a D c y, Set.mem_ofPred_eq]
  simp only [Fin.forall_fin_two, a, D, c, mulVec, dotProduct, Fintype.sum_unique,
    Fin.default_eq_zero, of_apply]
  norm_num
  constructor
  · rintro ⟨t, ht0, ht1⟩
    linarith
  · intro hy
    exact ⟨1, by linarith, by linarith⟩

/-- Combined separation witness contrasting uniform-sign vacuous Fourier–Motzkin elimination
(`IsEmpty` row index and projection `Set.univ`) against opposite-sign constrained elimination
(nonempty row index and proper half-line projection `{y : Fin 1 → ℝ | 1 ≤ y 0}`). -/
theorem fourierMotzkinStep_separation_witnesses :
    (IsEmpty (FourierMotzkinRow (fun _ : Fin 1 ↦ (1 : ℝ))) ∧
      (fourierMotzkinStepMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
          (Matrix.of fun _ _ ↦ (-1 : ℝ))).halfspacePolyhedron
        (fourierMotzkinStepRhs (fun _ : Fin 1 ↦ (1 : ℝ)) 0) =
          (Set.univ : Set (Fin 1 → ℝ))) ∧
    (let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
      let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
      Nonempty (FourierMotzkinRow a) ∧
        (fourierMotzkinStepMatrix a D).halfspacePolyhedron (fourierMotzkinStepRhs a c) =
          {y : Fin 1 → ℝ | 1 ≤ y 0} ∧
        {y : Fin 1 → ℝ | 1 ≤ y 0} ≠ Set.univ) := by
  refine ⟨⟨isEmpty_fourierMotzkinRow_const_one, halfspacePolyhedron_fourierMotzkinStep_const_one⟩,
    ?_⟩
  dsimp only
  refine ⟨⟨Sum.inr (⟨0, zero_lt_one⟩, ⟨1, by norm_num⟩)⟩,
    halfspacePolyhedron_fourierMotzkinStep_two_row, ?_⟩
  intro huniv
  have h0 : (0 : Fin 1 → ℝ) ∈ {y : Fin 1 → ℝ | 1 ≤ y 0} := huniv.symm ▸ Set.mem_univ 0
  norm_num at h0

end Matrix
