/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.ProductKernel

/-!
# One-Dimensional Intersection Kernels and Weighted Generalized Intersection Kernels

This module develops the positive-semidefiniteness theory of one-dimensional min/max-min kernels,
shifted absolute-difference intersection kernels, and the Weighted Generalized Intersection Kernel
(WGIK) of Shang, Huang, and You (2017, *Comput. Chem. Eng.* 106, 464--479) on arbitrary data
types `Z`:

1. **Min and max-min kernels**: `RKHS.minKernel m f x y = min (f x - m) (f y - m)` and
   `RKHS.maxMinKernel M f x y = min (M - f x) (M - f y)`, proved positive semidefinite on any
   finite sample satisfying `m ≤ f (z i)` and `f (z i) ≤ M` respectively.
2. **One-dimensional intersection kernels**:
   `RKHS.intersectionKernel1D ξ f x y = ξ - |f x - f y|`, the algebraic identity
   `minKernel m f x y + maxMinKernel M f x y = intersectionKernel1D (M - m) f x y`, positive
   semidefiniteness under the sharp half-span threshold `(M - m) / 2 ≤ ξ`, and the oscillation
   bound `M - m ≤ ξ`.
3. **Weighted generalized intersection kernels (WGIK)**:
   `RKHS.wgikKernel Ξ f x y = ∑ k, Ξ k - ∑ k, |f k x - f k y|` and its matrix-projected form
   `RKHS.wgikMatrixKernel Ξ Q x y = wgikKernel Ξ (fun k v ↦ (Q *ᵥ v) k) x y`, including the
   finite-sample coordinate-range criteria `(sup' - inf') / 2 ≤ Ξ k`, `sup' - inf' ≤ Ξ k`, and
   `sup' - inf' < Ξ k`.
4. **Sharpness and non-strictness witnesses**: failure of positive semidefiniteness at two points
   when `ξ < (M - m) / 2`, and a four-corner unit-square witness for `wgikMatrixKernel` where
   `sup' - inf' = 1 < 10 = Ξ k` gives a `PosSemidef` Gram matrix that is not `PosDef` (the
   alternating contrast `![1, -1, -1, 1]` lies in its kernel).

## Main declarations

* `RKHS.minKernel`, `RKHS.minKernel_def`, `RKHS.minKernel_apply`, `RKHS.minKernel_symm`,
  `RKHS.minKernel_self`, `RKHS.minKernel_nonneg`, `RKHS.posSemidef_gramMatrix_minKernel`,
  `RKHS.isPsdKernel_minKernel`.
* `RKHS.maxMinKernel`, `RKHS.maxMinKernel_def`, `RKHS.maxMinKernel_apply`,
  `RKHS.maxMinKernel_symm`, `RKHS.maxMinKernel_self`, `RKHS.maxMinKernel_eq_minKernel`,
  `RKHS.maxMinKernel_nonneg`, `RKHS.posSemidef_gramMatrix_maxMinKernel`,
  `RKHS.isPsdKernel_maxMinKernel`.
* `RKHS.intersectionKernel1D`, `RKHS.intersectionKernel1D_def`,
  `RKHS.intersectionKernel1D_apply`, `RKHS.intersectionKernel1D_symm`,
  `RKHS.intersectionKernel1D_self`, `RKHS.minKernel_add_maxMinKernel_eq`,
  `RKHS.posSemidef_gramMatrix_intersectionKernel1D`,
  `RKHS.posSemidef_gramMatrix_intersectionKernel1D_of_osc`,
  `RKHS.isPsdKernel_intersectionKernel1D`, `RKHS.isPsdKernel_intersectionKernel1D_of_osc`.
* `RKHS.wgikKernel`, `RKHS.wgikKernel_def`, `RKHS.wgikKernel_apply`, `RKHS.wgikKernel_symm`,
  `RKHS.wgikKernel_self`, `RKHS.wgikKernel_eq_sum_intersectionKernel1D`,
  `RKHS.posSemidef_gramMatrix_wgikKernel`, `RKHS.posSemidef_gramMatrix_wgikKernel_of_osc`,
  `RKHS.isPsdKernel_wgikKernel`.
* `RKHS.wgikMatrixKernel`, `RKHS.wgikMatrixKernel_def`, `RKHS.wgikMatrixKernel_apply`,
  `RKHS.wgikMatrixKernel_symm`, `RKHS.wgikMatrixKernel_self`,
  `RKHS.posSemidef_gramMatrix_wgikMatrixKernel`,
  `RKHS.posSemidef_gramMatrix_wgikMatrixKernel_of_half_range_le`,
  `RKHS.posSemidef_gramMatrix_wgikMatrixKernel_of_range_le`,
  `RKHS.posSemidef_gramMatrix_wgikMatrixKernel_of_range_lt`.
* `RKHS.not_posSemidef_intersectionKernel1D_of_lt_half_span`,
  `RKHS.not_isPsdKernel_intersectionKernel1D_Icc`,
  `RKHS.wgikMatrixKernel_posSemidef_not_posDef_unitSquare`.

## References

* Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q. S. Quek, *Learning-Based Robust Resource
  allocation for D2D Underlaying Cellular Network*, arXiv:2105.08324 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Matrix

namespace RKHS

/-! ### Internal matrix and decomposition helpers -/

section Helpers

private lemma posSemidef_const_matrix {ι : Type*} [Finite ι] {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun _ _ : ι ↦ c).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ (Matrix.of fun _ _ : ι ↦ c) *ᵥ x = c * (∑ i : ι, x i) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply]
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact mul_nonneg hc (sq_nonneg _)

private lemma posSemidef_finset_sum {ι κ : Type*} [Fintype κ]
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).PosSemidef) :
    (∑ k : κ, A k).PosSemidef := by
  classical
  refine Finset.sum_induction A (fun M ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ hA k

private lemma posSemidef_min_fin :
    ∀ (T : ℕ) (u : Fin T → ℝ), (∀ i, 0 ≤ u i) →
      (Matrix.of fun i j : Fin T ↦ min (u i) (u j)).PosSemidef
  | 0, u, _ => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i; exact Fin.elim0 i, fun x ↦ by simp⟩
  | n + 1, u, hu => by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
      let α : ℝ := u i₀
      let u' : Fin (n + 1) → ℝ := fun i ↦ u i - α
      have hα : 0 ≤ α := hu i₀
      have hu' : ∀ i, 0 ≤ u' i := fun i ↦ sub_nonneg.mpr (hi₀ i (Finset.mem_univ i))
      have hu'₀ : u' i₀ = 0 := sub_self α
      have hih : (Matrix.of fun a b : Fin n ↦
          min (u' (i₀.succAbove a)) (u' (i₀.succAbove b))).PosSemidef :=
        posSemidef_min_fin n (fun a ↦ u' (i₀.succAbove a)) (fun a ↦ hu' (i₀.succAbove a))
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [min_comm], fun x ↦ ?_⟩
      let x' : Fin n → ℝ := fun a ↦ x (i₀.succAbove a)
      let M' : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun a b : Fin n ↦ min (u' (i₀.succAbove a)) (u' (i₀.succAbove b))
      have hmin_shift (i j : Fin (n + 1)) : min (u i) (u j) = α + min (u' i) (u' j) := by
        dsimp [u']
        rcases le_total (u i) (u j) with h | h
        · have h' : u i - α ≤ u j - α := sub_le_sub_right h α
          rw [min_eq_left h, min_eq_left h']
          ring
        · have h' : u j - α ≤ u i - α := sub_le_sub_right h α
          rw [min_eq_right h, min_eq_right h']
          ring
      have hzero_left (j : Fin (n + 1)) : min (u' i₀) (u' j) = 0 := by
        rw [hu'₀]
        exact min_eq_left (hu' j)
      have hzero_right (i : Fin (n + 1)) : min (u' i) (u' i₀) = 0 := by
        rw [hu'₀]
        exact min_eq_right (hu' i)
      have hquad :
          star x ⬝ᵥ (Matrix.of fun i j : Fin (n + 1) ↦ min (u i) (u j)) *ᵥ x =
            α * (∑ i : Fin (n + 1), x i) ^ 2 + star x' ⬝ᵥ M' *ᵥ x' := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
          hmin_shift]
        have hsplit :
            (∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1), (α + min (u' i) (u' j)) * x j) =
              (∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1), α * x j) +
                (∑ i : Fin (n + 1),
                  x i * ∑ j : Fin (n + 1), min (u' i) (u' j) * x j) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        rw [hsplit]
        congr 1
        · rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · rw [Fin.sum_univ_succAbove _ i₀]
          have hfirst : x i₀ * ∑ j : Fin (n + 1), min (u' i₀) (u' j) * x j = 0 := by
            simp [hzero_left]
          rw [hfirst, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fin.sum_univ_succAbove _ i₀, hzero_right, zero_mul, zero_add]
          rfl
      rw [hquad]
      exact add_nonneg (mul_nonneg hα (sq_nonneg _)) (hih.dotProduct_mulVec_nonneg x')

private lemma exists_rankOne_half_span :
    ∀ (T : ℕ) (m M : ℝ), m ≤ M → ∀ (u : Fin T → ℝ), (∀ i, m ≤ u i ∧ u i ≤ M) →
      ∃ (k : ℕ) (w : Fin k → ℝ) (s : Fin k → Fin T → ℝ),
        (∀ r, 0 ≤ w r) ∧
        (∑ r, w r = (M - m) / 2) ∧
        (∀ i, ∑ r, w r * s r i = u i - (M + m) / 2) ∧
        (∀ i j, ∑ r, w r * s r i * s r j = (M - m) / 2 - |u i - u j|)
  | 0, m, M, hmM, _, _ => by
      refine ⟨1, fun _ ↦ (M - m) / 2, fun _ i ↦ Fin.elim0 i, ?_, ?_, ?_, ?_⟩
      · intro _
        linarith
      · simp
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | n + 1, m, M, _, u, hu => by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
      let a : ℝ := u i₀
      have hma : m ≤ a := (hu i₀).1
      have haM : a ≤ M := (hu i₀).2
      let v : Fin n → ℝ := fun j ↦ u (i₀.succAbove j)
      have hv : ∀ j, a ≤ v j ∧ v j ≤ M := fun j ↦
        ⟨hi₀ (i₀.succAbove j) (Finset.mem_univ _), (hu (i₀.succAbove j)).2⟩
      obtain ⟨k, w, s, hw, hw_sum, hs_lin, hs_quad⟩ :=
        exists_rankOne_half_span n a M haM v hv
      let w' : Fin (k + 1) → ℝ := Fin.cons ((a - m) / 2) w
      let s' : Fin (k + 1) → Fin (n + 1) → ℝ :=
        Fin.cons (fun _ ↦ 1) (fun r ↦ i₀.insertNth (-1) (s r))
      refine ⟨k + 1, w', s', ?_, ?_, ?_, ?_⟩
      · intro r
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp only [w', Fin.cons_zero]
          linarith
        · simpa [w', Fin.cons_succ] using hw r'
      · rw [Fin.sum_univ_succ]
        simp only [w', Fin.cons_zero, Fin.cons_succ, hw_sum]
        ring
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [w', s', Fin.cons_zero, Fin.cons_succ, mul_one]
        by_cases hi : i = i₀
        · subst hi
          simp only [Fin.insertNth_apply_same, mul_neg, mul_one, Finset.sum_neg_distrib, hw_sum]
          dsimp [a]
          ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [Fin.insertNth_apply_succAbove]
          rw [hs_lin j]
          dsimp [v]
          ring
      · intro i₁ i₂
        rw [Fin.sum_univ_succ]
        simp only [w', s', Fin.cons_zero, Fin.cons_succ, mul_one]
        by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
        · subst h1; subst h2
          simp only [Fin.insertNth_apply_same, mul_neg, mul_one, neg_neg, hw_sum, sub_self,
            abs_zero, sub_zero]
          ring
        · subst h1
          obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_neg, mul_one,
            neg_mul, Finset.sum_neg_distrib]
          rw [hs_lin j₂]
          have hle : 0 ≤ v j₂ - a := sub_nonneg.mpr (hv j₂).1
          have habs : |a - v j₂| = v j₂ - a := by
            rw [abs_sub_comm, abs_of_nonneg hle]
          dsimp [v] at hle habs ⊢
          rw [habs]
          dsimp [a]
          ring
        · subst h2
          obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq h1
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_neg, mul_one,
            Finset.sum_neg_distrib]
          rw [hs_lin j₁]
          have hle : 0 ≤ v j₁ - a := sub_nonneg.mpr (hv j₁).1
          have habs : |v j₁ - a| = v j₁ - a := abs_of_nonneg hle
          dsimp [v] at hle habs ⊢
          rw [habs]
          dsimp [a]
          ring
        · obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq h1
          obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
          simp only [Fin.insertNth_apply_succAbove]
          rw [hs_quad j₁ j₂]
          dsimp [v]
          ring

private lemma posSemidef_half_span_sub_abs_fin {T : ℕ} {m M : ℝ} (hmM : m ≤ M)
    {u : Fin T → ℝ} (hu : ∀ i, m ≤ u i ∧ u i ≤ M) :
    (Matrix.of fun i j : Fin T ↦ (M - m) / 2 - |u i - u j|).PosSemidef := by
  obtain ⟨k, w, s, hw, _, _, hs_quad⟩ := exists_rankOne_half_span T m M hmM u hu
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [abs_sub_comm], fun x ↦ ?_⟩
  have hsum :
      star x ⬝ᵥ (Matrix.of fun i j : Fin T ↦ (M - m) / 2 - |u i - u j|) *ᵥ x =
        ∑ r : Fin k, w r * (∑ i : Fin T, x i * s r i) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply]
    simp_rw [← hs_quad]
    calc
      ∑ i : Fin T, x i * ∑ j : Fin T, (∑ r : Fin k, w r * s r i * s r j) * x j
          = ∑ i : Fin T, ∑ j : Fin T, ∑ r : Fin k, w r * (x i * s r i) * (x j * s r j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
      _ = ∑ r : Fin k, ∑ i : Fin T, ∑ j : Fin T, w r * (x i * s r i) * (x j * s r j) := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ r : Fin k, w r * (∑ i : Fin T, x i * s r i) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  rw [hsum]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (sq_nonneg _)

end Helpers

/-! ### 1. Min and max-min kernels -/

section MinAndMaxMin

variable {Z : Type*}

/-- The one-dimensional min kernel `minKernel m f x y = min (f x - m) (f y - m)` relative to a
lower threshold `m`. -/
def minKernel (m : ℝ) (f : Z → ℝ) (x y : Z) : ℝ :=
  min (f x - m) (f y - m)

/-- Definitional equation for `RKHS.minKernel`. -/
theorem minKernel_def (m : ℝ) (f : Z → ℝ) :
    minKernel m f = fun x y ↦ min (f x - m) (f y - m) := by
  rfl

/-- Pointwise evaluation of `RKHS.minKernel`. -/
@[simp, grind =]
theorem minKernel_apply (m : ℝ) (f : Z → ℝ) (x y : Z) :
    minKernel m f x y = min (f x - m) (f y - m) := by
  rfl

/-- Symmetry of `RKHS.minKernel`. -/
theorem minKernel_symm (m : ℝ) (f : Z → ℝ) (x y : Z) :
    minKernel m f x y = minKernel m f y x :=
  min_comm _ _

/-- Diagonal evaluation of `RKHS.minKernel`. -/
theorem minKernel_self (m : ℝ) (f : Z → ℝ) (x : Z) :
    minKernel m f x x = f x - m :=
  min_self _

/-- Nonnegativity of `RKHS.minKernel` on points where `m ≤ f`. -/
theorem minKernel_nonneg {m : ℝ} {f : Z → ℝ} {x y : Z} (hx : m ≤ f x) (hy : m ≤ f y) :
    0 ≤ minKernel m f x y :=
  le_min (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)

/-- The Gram matrix of `RKHS.minKernel m f` on any finite sample `z : ι → Z` satisfying
`∀ i, m ≤ f (z i)` is positive semidefinite. -/
theorem posSemidef_gramMatrix_minKernel {m : ℝ} {f : Z → ℝ}
    {ι : Type*} [Finite ι] {z : ι → Z} (hm : ∀ i, m ≤ f (z i)) :
    (gramMatrix (minKernel m f) z).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := posSemidef_min_fin (Fintype.card ι) (fun k ↦ f (z (e.symm k)) - m)
    fun k ↦ sub_nonneg.mpr (hm (e.symm k))
  have hsub : gramMatrix (minKernel m f) z =
      (Matrix.of fun k l : Fin (Fintype.card ι) ↦
        min (f (z (e.symm k)) - m) (f (z (e.symm l)) - m)).submatrix e e := by
    ext i j
    simp [gramMatrix_apply, minKernel_apply]
  rw [hsub]
  exact hfin.submatrix e

/-- If `m ≤ f z` for every `z : Z`, then `RKHS.minKernel m f` is a positive-semidefinite scalar
kernel on `Z`. -/
theorem isPsdKernel_minKernel {m : ℝ} {f : Z → ℝ} (hm : ∀ z, m ≤ f z) :
    IsPsdKernel (minKernel m f) :=
  isPsdKernel_iff.mpr
    ⟨minKernel_symm m f, fun _ z ↦ posSemidef_gramMatrix_minKernel fun i ↦ hm (z i)⟩

/-- The one-dimensional max-min kernel `maxMinKernel M f x y = min (M - f x) (M - f y)` relative
to an upper threshold `M`. -/
def maxMinKernel (M : ℝ) (f : Z → ℝ) (x y : Z) : ℝ :=
  min (M - f x) (M - f y)

/-- Definitional equation for `RKHS.maxMinKernel`. -/
theorem maxMinKernel_def (M : ℝ) (f : Z → ℝ) :
    maxMinKernel M f = fun x y ↦ min (M - f x) (M - f y) := by
  rfl

/-- Pointwise evaluation of `RKHS.maxMinKernel`. -/
@[simp, grind =]
theorem maxMinKernel_apply (M : ℝ) (f : Z → ℝ) (x y : Z) :
    maxMinKernel M f x y = min (M - f x) (M - f y) := by
  rfl

/-- Symmetry of `RKHS.maxMinKernel`. -/
theorem maxMinKernel_symm (M : ℝ) (f : Z → ℝ) (x y : Z) :
    maxMinKernel M f x y = maxMinKernel M f y x :=
  min_comm _ _

/-- Diagonal evaluation of `RKHS.maxMinKernel`. -/
theorem maxMinKernel_self (M : ℝ) (f : Z → ℝ) (x : Z) :
    maxMinKernel M f x x = M - f x :=
  min_self _

/-- Rewriting `RKHS.maxMinKernel M f` as `RKHS.minKernel (-M) (-f)`. -/
theorem maxMinKernel_eq_minKernel (M : ℝ) (f : Z → ℝ) :
    maxMinKernel M f = minKernel (-M) (-f) := by
  ext x y
  simp [maxMinKernel_apply, minKernel_apply]
  ring_nf

/-- Nonnegativity of `RKHS.maxMinKernel` on points where `f ≤ M`. -/
theorem maxMinKernel_nonneg {M : ℝ} {f : Z → ℝ} {x y : Z} (hx : f x ≤ M) (hy : f y ≤ M) :
    0 ≤ maxMinKernel M f x y :=
  le_min (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)

/-- The Gram matrix of `RKHS.maxMinKernel M f` on any finite sample `z : ι → Z` satisfying
`∀ i, f (z i) ≤ M` is positive semidefinite. -/
theorem posSemidef_gramMatrix_maxMinKernel {M : ℝ} {f : Z → ℝ}
    {ι : Type*} [Finite ι] {z : ι → Z} (hM : ∀ i, f (z i) ≤ M) :
    (gramMatrix (maxMinKernel M f) z).PosSemidef := by
  have hge : ∀ i, -M ≤ (-f) (z i) := fun i ↦ neg_le_neg (hM i)
  simpa [maxMinKernel_eq_minKernel] using posSemidef_gramMatrix_minKernel hge

/-- If `f z ≤ M` for every `z : Z`, then `RKHS.maxMinKernel M f` is a positive-semidefinite
scalar kernel on `Z`. -/
theorem isPsdKernel_maxMinKernel {M : ℝ} {f : Z → ℝ} (hM : ∀ z, f z ≤ M) :
    IsPsdKernel (maxMinKernel M f) :=
  isPsdKernel_iff.mpr
    ⟨maxMinKernel_symm M f, fun _ z ↦ posSemidef_gramMatrix_maxMinKernel fun i ↦ hM (z i)⟩

end MinAndMaxMin

/-! ### 2. One-dimensional intersection kernels -/

section Intersection1D

variable {Z : Type*}

/-- The shifted one-dimensional intersection kernel
`intersectionKernel1D ξ f x y = ξ - |f x - f y|`. -/
def intersectionKernel1D (ξ : ℝ) (f : Z → ℝ) (x y : Z) : ℝ :=
  ξ - |f x - f y|

/-- Definitional equation for `RKHS.intersectionKernel1D`. -/
theorem intersectionKernel1D_def (ξ : ℝ) (f : Z → ℝ) :
    intersectionKernel1D ξ f = fun x y ↦ ξ - |f x - f y| := by
  rfl

/-- Pointwise evaluation of `RKHS.intersectionKernel1D`. -/
@[simp, grind =]
theorem intersectionKernel1D_apply (ξ : ℝ) (f : Z → ℝ) (x y : Z) :
    intersectionKernel1D ξ f x y = ξ - |f x - f y| := by
  rfl

/-- Symmetry of `RKHS.intersectionKernel1D`. -/
theorem intersectionKernel1D_symm (ξ : ℝ) (f : Z → ℝ) (x y : Z) :
    intersectionKernel1D ξ f x y = intersectionKernel1D ξ f y x := by
  simp [intersectionKernel1D_apply, abs_sub_comm]

/-- Diagonal evaluation of `RKHS.intersectionKernel1D`. -/
theorem intersectionKernel1D_self (ξ : ℝ) (f : Z → ℝ) (x : Z) :
    intersectionKernel1D ξ f x x = ξ := by
  simp [intersectionKernel1D_apply]

/-- Fundamental decomposition relating the min kernel, the max-min kernel, and the
one-dimensional intersection kernel:
`min (f x - m) (f y - m) + min (M - f x) (M - f y) = (M - m) - |f x - f y|`. -/
theorem minKernel_add_maxMinKernel_eq (m M : ℝ) (f : Z → ℝ) (x y : Z) :
    minKernel m f x y + maxMinKernel M f x y = intersectionKernel1D (M - m) f x y := by
  simp only [minKernel_apply, maxMinKernel_apply, intersectionKernel1D_apply]
  rcases le_total (f x) (f y) with h | h
  · have h1 : f x - m ≤ f y - m := sub_le_sub_right h m
    have h2 : M - f y ≤ M - f x := sub_le_sub_left h M
    have h3 : |f x - f y| = f y - f x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [min_eq_left h1, min_eq_right h2, h3]
    ring
  · have h1 : f y - m ≤ f x - m := sub_le_sub_right h m
    have h2 : M - f x ≤ M - f y := sub_le_sub_left h M
    have h3 : |f x - f y| = f x - f y := abs_of_nonneg (sub_nonneg.mpr h)
    rw [min_eq_right h1, min_eq_left h2, h3]
    ring

/-- Sharp half-span criterion for `RKHS.intersectionKernel1D`: on any finite sample `z : ι → Z`
satisfying `m ≤ f (z i) ≤ M`, the Gram matrix of `intersectionKernel1D ξ f` is positive
semidefinite whenever `(M - m) / 2 ≤ ξ`. -/
theorem posSemidef_gramMatrix_intersectionKernel1D {m M ξ : ℝ} {f : Z → ℝ}
    {ι : Type*} [Finite ι] {z : ι → Z}
    (hmM : ∀ i, m ≤ f (z i) ∧ f (z i) ≤ M) (hξ : (M - m) / 2 ≤ ξ) :
    (gramMatrix (intersectionKernel1D ξ f) z).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hι : IsEmpty ι
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i; exact hι.elim i, fun x ↦ ?_⟩
    simp [dotProduct]
  · rw [not_isEmpty_iff] at hι
    let i₀ : ι := Classical.arbitrary ι
    have hmM₀ : m ≤ M := (hmM i₀).1.trans (hmM i₀).2
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hhalf : (Matrix.of fun k l : Fin (Fintype.card ι) ↦
        (M - m) / 2 - |f (z (e.symm k)) - f (z (e.symm l))|).PosSemidef :=
      posSemidef_half_span_sub_abs_fin hmM₀ fun k ↦ hmM (e.symm k)
    have hbase : (gramMatrix (intersectionKernel1D ((M - m) / 2) f) z).PosSemidef := by
      have hsub : gramMatrix (intersectionKernel1D ((M - m) / 2) f) z =
          (Matrix.of fun k l : Fin (Fintype.card ι) ↦
            (M - m) / 2 - |f (z (e.symm k)) - f (z (e.symm l))|).submatrix e e := by
        ext i j
        simp [gramMatrix_apply, intersectionKernel1D_apply]
      rw [hsub]
      exact hhalf.submatrix e
    have hconst : (Matrix.of fun _ _ : ι ↦ ξ - (M - m) / 2).PosSemidef :=
      posSemidef_const_matrix (sub_nonneg.mpr hξ)
    have heq : gramMatrix (intersectionKernel1D ξ f) z =
        gramMatrix (intersectionKernel1D ((M - m) / 2) f) z +
          Matrix.of fun _ _ : ι ↦ ξ - (M - m) / 2 := by
      ext i j
      simp [gramMatrix_apply, intersectionKernel1D_apply]
    rw [heq]
    exact hbase.add hconst

/-- Oscillation criterion for `RKHS.intersectionKernel1D`: on any finite sample `z : ι → Z`
satisfying `m ≤ f (z i) ≤ M`, the Gram matrix of `intersectionKernel1D ξ f` is positive
semidefinite whenever `M - m ≤ ξ`, proved via `minKernel + maxMinKernel`. -/
theorem posSemidef_gramMatrix_intersectionKernel1D_of_osc {m M ξ : ℝ} {f : Z → ℝ}
    {ι : Type*} [Finite ι] {z : ι → Z}
    (hmM : ∀ i, m ≤ f (z i) ∧ f (z i) ≤ M) (hξ : M - m ≤ ξ) :
    (gramMatrix (intersectionKernel1D ξ f) z).PosSemidef := by
  have hmin := posSemidef_gramMatrix_minKernel (m := m) (f := f) (z := z) fun i ↦ (hmM i).1
  have hmax := posSemidef_gramMatrix_maxMinKernel (M := M) (f := f) (z := z) fun i ↦ (hmM i).2
  have hconst : (Matrix.of fun _ _ : ι ↦ ξ - (M - m)).PosSemidef :=
    posSemidef_const_matrix (sub_nonneg.mpr hξ)
  have heq : gramMatrix (intersectionKernel1D ξ f) z =
      gramMatrix (minKernel m f) z + gramMatrix (maxMinKernel M f) z +
        Matrix.of fun _ _ : ι ↦ ξ - (M - m) := by
    ext i j
    simp only [Matrix.add_apply, gramMatrix_apply, Matrix.of_apply]
    rw [minKernel_add_maxMinKernel_eq m M f (z i) (z j), intersectionKernel1D_apply,
      intersectionKernel1D_apply]
    ring
  rw [heq]
  exact (hmin.add hmax).add hconst

/-- If `m ≤ f z ≤ M` everywhere on `Z` and `(M - m) / 2 ≤ ξ`, then
`RKHS.intersectionKernel1D ξ f` is a positive-semidefinite scalar kernel on `Z`. -/
theorem isPsdKernel_intersectionKernel1D {m M ξ : ℝ} {f : Z → ℝ}
    (hmM : ∀ z, m ≤ f z ∧ f z ≤ M) (hξ : (M - m) / 2 ≤ ξ) :
    IsPsdKernel (intersectionKernel1D ξ f) :=
  isPsdKernel_iff.mpr
    ⟨intersectionKernel1D_symm ξ f,
      fun _ z ↦ posSemidef_gramMatrix_intersectionKernel1D (fun i ↦ hmM (z i)) hξ⟩

/-- If `m ≤ f z ≤ M` everywhere on `Z` and `M - m ≤ ξ`, then
`RKHS.intersectionKernel1D ξ f` is a positive-semidefinite scalar kernel on `Z`. -/
theorem isPsdKernel_intersectionKernel1D_of_osc {m M ξ : ℝ} {f : Z → ℝ}
    (hmM : ∀ z, m ≤ f z ∧ f z ≤ M) (hξ : M - m ≤ ξ) :
    IsPsdKernel (intersectionKernel1D ξ f) :=
  isPsdKernel_iff.mpr
    ⟨intersectionKernel1D_symm ξ f,
      fun _ z ↦ posSemidef_gramMatrix_intersectionKernel1D_of_osc (fun i ↦ hmM (z i)) hξ⟩

end Intersection1D

/-! ### 3. Weighted generalized intersection kernels (WGIK) -/

section WGIK

variable {Z : Type*}

/-- The Weighted Generalized Intersection Kernel (WGIK) of Shang, Huang, and You (2017):
`wgikKernel Ξ f x y = ∑ k, Ξ k - ∑ k, |f k x - f k y|`. -/
def wgikKernel {κ : Type*} [Fintype κ] (Ξ : κ → ℝ) (f : κ → Z → ℝ) (x y : Z) : ℝ :=
  ∑ k, Ξ k - ∑ k, |f k x - f k y|

/-- Definitional equation for `RKHS.wgikKernel`. -/
theorem wgikKernel_def {κ : Type*} [Fintype κ] (Ξ : κ → ℝ) (f : κ → Z → ℝ) :
    wgikKernel Ξ f = fun x y ↦ ∑ k, Ξ k - ∑ k, |f k x - f k y| := by
  rfl

/-- Pointwise evaluation of `RKHS.wgikKernel`. -/
@[simp, grind =]
theorem wgikKernel_apply {κ : Type*} [Fintype κ] (Ξ : κ → ℝ) (f : κ → Z → ℝ) (x y : Z) :
    wgikKernel Ξ f x y = ∑ k, Ξ k - ∑ k, |f k x - f k y| := by
  rfl

/-- Symmetry of `RKHS.wgikKernel`. -/
theorem wgikKernel_symm {κ : Type*} [Fintype κ] (Ξ : κ → ℝ) (f : κ → Z → ℝ) (x y : Z) :
    wgikKernel Ξ f x y = wgikKernel Ξ f y x := by
  simp only [wgikKernel_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _

/-- Diagonal evaluation of `RKHS.wgikKernel`. -/
theorem wgikKernel_self {κ : Type*} [Fintype κ] (Ξ : κ → ℝ) (f : κ → Z → ℝ) (x : Z) :
    wgikKernel Ξ f x x = ∑ k, Ξ k := by
  simp [wgikKernel_apply]

/-- Decomposition of `RKHS.wgikKernel` as the coordinatewise sum of one-dimensional intersection
kernels `intersectionKernel1D (Ξ k) (f k)`. -/
theorem wgikKernel_eq_sum_intersectionKernel1D {κ : Type*} [Fintype κ]
    (Ξ : κ → ℝ) (f : κ → Z → ℝ) (x y : Z) :
    wgikKernel Ξ f x y = ∑ k, intersectionKernel1D (Ξ k) (f k) x y := by
  simp [wgikKernel_apply, intersectionKernel1D_apply, Finset.sum_sub_distrib]

/-- Sharp coordinatewise half-span criterion for the WGIK Gram matrix on any finite sample
`z : ι → Z`. -/
theorem posSemidef_gramMatrix_wgikKernel {κ : Type*} [Fintype κ]
    {m M Ξ : κ → ℝ} {f : κ → Z → ℝ} {ι : Type*} [Finite ι] {z : ι → Z}
    (hmM : ∀ k i, m k ≤ f k (z i) ∧ f k (z i) ≤ M k)
    (hΞ : ∀ k, (M k - m k) / 2 ≤ Ξ k) :
    (gramMatrix (wgikKernel Ξ f) z).PosSemidef := by
  have heq : gramMatrix (wgikKernel Ξ f) z =
      ∑ k : κ, gramMatrix (intersectionKernel1D (Ξ k) (f k)) z := by
    ext i j
    rw [gramMatrix_apply, wgikKernel_eq_sum_intersectionKernel1D, Matrix.sum_apply]
    simp only [gramMatrix_apply]
  rw [heq]
  exact posSemidef_finset_sum fun k ↦
    posSemidef_gramMatrix_intersectionKernel1D (hmM k) (hΞ k)

/-- Oscillation criterion for the WGIK Gram matrix on any finite sample `z : ι → Z`. -/
theorem posSemidef_gramMatrix_wgikKernel_of_osc {κ : Type*} [Fintype κ]
    {m M Ξ : κ → ℝ} {f : κ → Z → ℝ} {ι : Type*} [Finite ι] {z : ι → Z}
    (hmM : ∀ k i, m k ≤ f k (z i) ∧ f k (z i) ≤ M k)
    (hΞ : ∀ k, M k - m k ≤ Ξ k) :
    (gramMatrix (wgikKernel Ξ f) z).PosSemidef := by
  have heq : gramMatrix (wgikKernel Ξ f) z =
      ∑ k : κ, gramMatrix (intersectionKernel1D (Ξ k) (f k)) z := by
    ext i j
    rw [gramMatrix_apply, wgikKernel_eq_sum_intersectionKernel1D, Matrix.sum_apply]
    simp only [gramMatrix_apply]
  rw [heq]
  exact posSemidef_finset_sum fun k ↦
    posSemidef_gramMatrix_intersectionKernel1D_of_osc (hmM k) (hΞ k)

/-- If every feature `f k` is globally bounded in `[m k, M k]` and `(M k - m k) / 2 ≤ Ξ k`, then
`RKHS.wgikKernel Ξ f` is a positive-semidefinite scalar kernel on `Z`. -/
theorem isPsdKernel_wgikKernel {κ : Type*} [Fintype κ]
    {m M Ξ : κ → ℝ} {f : κ → Z → ℝ}
    (hmM : ∀ k z, m k ≤ f k z ∧ f k z ≤ M k)
    (hΞ : ∀ k, (M k - m k) / 2 ≤ Ξ k) :
    IsPsdKernel (wgikKernel Ξ f) :=
  isPsdKernel_iff.mpr
    ⟨wgikKernel_symm Ξ f,
      fun _ z ↦ posSemidef_gramMatrix_wgikKernel (fun k i ↦ hmM k (z i)) hΞ⟩

end WGIK

/-! ### 4. Matrix-projected WGIK on Euclidean vectors -/

section WGIKMatrix

/-- The matrix-projected WGIK of Shang, Huang, and You (2017) on `n → ℝ`:
`wgikMatrixKernel Ξ Q x y = ∑ k, Ξ k - ∑ k, |(Q *ᵥ x) k - (Q *ᵥ y) k|`. -/
def wgikMatrixKernel {n m : Type*} [Fintype n] [Fintype m]
    (Ξ : m → ℝ) (Q : Matrix m n ℝ) (x y : n → ℝ) : ℝ :=
  wgikKernel Ξ (fun k v ↦ (Q *ᵥ v) k) x y

/-- Definitional equation for `RKHS.wgikMatrixKernel`. -/
theorem wgikMatrixKernel_def {n m : Type*} [Fintype n] [Fintype m]
    (Ξ : m → ℝ) (Q : Matrix m n ℝ) :
    wgikMatrixKernel Ξ Q = fun x y ↦ wgikKernel Ξ (fun k v ↦ (Q *ᵥ v) k) x y := by
  rfl

/-- Pointwise evaluation of `RKHS.wgikMatrixKernel`. -/
@[simp, grind =]
theorem wgikMatrixKernel_apply {n m : Type*} [Fintype n] [Fintype m]
    (Ξ : m → ℝ) (Q : Matrix m n ℝ) (x y : n → ℝ) :
    wgikMatrixKernel Ξ Q x y = wgikKernel Ξ (fun k v ↦ (Q *ᵥ v) k) x y := by
  rfl

/-- Symmetry of `RKHS.wgikMatrixKernel`. -/
theorem wgikMatrixKernel_symm {n m : Type*} [Fintype n] [Fintype m]
    (Ξ : m → ℝ) (Q : Matrix m n ℝ) (x y : n → ℝ) :
    wgikMatrixKernel Ξ Q x y = wgikMatrixKernel Ξ Q y x :=
  wgikKernel_symm Ξ _ x y

/-- Diagonal evaluation of `RKHS.wgikMatrixKernel`. -/
theorem wgikMatrixKernel_self {n m : Type*} [Fintype n] [Fintype m]
    (Ξ : m → ℝ) (Q : Matrix m n ℝ) (x : n → ℝ) :
    wgikMatrixKernel Ξ Q x x = ∑ k, Ξ k :=
  wgikKernel_self Ξ _ x

/-- Sharp half-span criterion for the matrix-projected WGIK Gram matrix on any finite sample
`z : ι → (n → ℝ)`. -/
theorem posSemidef_gramMatrix_wgikMatrixKernel {n m : Type*} [Fintype n] [Fintype m]
    {m₀ M₀ Ξ : m → ℝ} {Q : Matrix m n ℝ} {ι : Type*} [Finite ι] {z : ι → n → ℝ}
    (hmM : ∀ k i, m₀ k ≤ (Q *ᵥ z i) k ∧ (Q *ᵥ z i) k ≤ M₀ k)
    (hΞ : ∀ k, (M₀ k - m₀ k) / 2 ≤ Ξ k) :
    (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef :=
  posSemidef_gramMatrix_wgikKernel (f := fun k v ↦ (Q *ᵥ v) k) hmM hΞ

/-- Finite-sample half-range criterion for `RKHS.wgikMatrixKernel`: if `(sup' - inf') / 2 ≤ Ξ k`
for every coordinate `k`, then the Gram matrix on `z : ι → (n → ℝ)` is positive semidefinite. -/
theorem posSemidef_gramMatrix_wgikMatrixKernel_of_half_range_le
    {n m : Type*} [Fintype n] [Fintype m] {Ξ : m → ℝ} {Q : Matrix m n ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → n → ℝ}
    (hΞ : ∀ k, (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k)) / 2 ≤ Ξ k) :
    (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef :=
  posSemidef_gramMatrix_wgikMatrixKernel
    (m₀ := fun k ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k))
    (M₀ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k))
    (fun k i ↦ ⟨Finset.inf'_le (fun j ↦ (Q *ᵥ z j) k) (Finset.mem_univ i),
      Finset.le_sup' (fun j ↦ (Q *ᵥ z j) k) (Finset.mem_univ i)⟩)
    hΞ

/-- Finite-sample range criterion of Shang, Huang, and You (2017): if
`sup_i (Q z_i)_k - inf_i (Q z_i)_k ≤ Ξ k` for every coordinate `k`, then the Gram matrix of
`wgikMatrixKernel Ξ Q` on `z` is positive semidefinite. -/
theorem posSemidef_gramMatrix_wgikMatrixKernel_of_range_le
    {n m : Type*} [Fintype n] [Fintype m] {Ξ : m → ℝ} {Q : Matrix m n ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → n → ℝ}
    (hΞ : ∀ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) ≤ Ξ k) :
    (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef := by
  refine posSemidef_gramMatrix_wgikMatrixKernel_of_half_range_le fun k ↦ ?_
  have hi₀ : ∀ i : ι,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (Q *ᵥ z j) k) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Q *ᵥ z j) k) := fun i ↦
    (Finset.inf'_le (fun j ↦ (Q *ᵥ z j) k) (Finset.mem_univ i)).trans
      (Finset.le_sup' (fun j ↦ (Q *ᵥ z j) k) (Finset.mem_univ i))
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Q *ᵥ z j) k) -
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (Q *ᵥ z j) k) :=
    sub_nonneg.mpr (hi₀ (Classical.arbitrary ι))
  linarith [hΞ k]

/-- Strict finite-sample range criterion: if `sup_i (Q z_i)_k - inf_i (Q z_i)_k < Ξ k` for every
coordinate `k`, then the Gram matrix of `wgikMatrixKernel Ξ Q` on `z` is positive semidefinite. -/
theorem posSemidef_gramMatrix_wgikMatrixKernel_of_range_lt
    {n m : Type*} [Fintype n] [Fintype m] {Ξ : m → ℝ} {Q : Matrix m n ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → n → ℝ}
    (hΞ : ∀ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) < Ξ k) :
    (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef :=
  posSemidef_gramMatrix_wgikMatrixKernel_of_range_le fun k ↦ (hΞ k).le

end WGIKMatrix

/-! ### 5. Sharpness and non-strictness witnesses -/

section Witnesses

/-- Sharpness of the half-span threshold `(M - m) / 2 ≤ ξ`: whenever `ξ < (M - m) / 2`, the
`2 × 2` Gram matrix of `intersectionKernel1D ξ id` at the two boundary points `![m, M]` fails to be
positive semidefinite (evaluated on `![1, 1]`, the quadratic form is `4 * ξ - 2 * |M - m| < 0`).
-/
theorem not_posSemidef_intersectionKernel1D_of_lt_half_span
    {m M ξ : ℝ} (hξ : ξ < (M - m) / 2) :
    ¬ (gramMatrix (intersectionKernel1D ξ (id : ℝ → ℝ)) ![m, M]).PosSemidef := by
  intro hpsd
  let c : Fin 2 → ℝ := ![1, 1]
  have hnonneg :
      0 ≤ star c ⬝ᵥ gramMatrix (intersectionKernel1D ξ (id : ℝ → ℝ)) ![m, M] *ᵥ c :=
    hpsd.dotProduct_mulVec_nonneg c
  have hval :
      star c ⬝ᵥ gramMatrix (intersectionKernel1D ξ (id : ℝ → ℝ)) ![m, M] *ᵥ c =
        4 * ξ - 2 * |m - M| := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
      intersectionKernel1D_apply, id_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, c]
    rw [abs_sub_comm M m]
    ring
  rw [hval] at hnonneg
  have hle : M - m ≤ |m - M| := by
    rw [abs_sub_comm]
    exact le_abs_self (M - m)
  linarith

/-- Sharpness of the half-span threshold on the exact bounded interval `Set.Icc m M`: whenever
`m ≤ M` and `ξ < (M - m) / 2`, the kernel `intersectionKernel1D ξ Subtype.val` is not positive
semidefinite on `Set.Icc m M`. -/
theorem not_isPsdKernel_intersectionKernel1D_Icc
    {m M ξ : ℝ} (hmM : m ≤ M) (hξ : ξ < (M - m) / 2) :
    ¬ IsPsdKernel (intersectionKernel1D ξ (Subtype.val : Set.Icc m M → ℝ)) := by
  intro hpsd
  let x₀ : Set.Icc m M := ⟨m, Set.left_mem_Icc.mpr hmM⟩
  let x₁ : Set.Icc m M := ⟨M, Set.right_mem_Icc.mpr hmM⟩
  let c : Fin 2 → ℝ := ![1, 1]
  have hnonneg :
      0 ≤ star c ⬝ᵥ gramMatrix (intersectionKernel1D ξ (Subtype.val : Set.Icc m M → ℝ))
        ![x₀, x₁] *ᵥ c :=
    (hpsd.posSemidef_gramMatrix ![x₀, x₁]).dotProduct_mulVec_nonneg c
  have hval :
      star c ⬝ᵥ gramMatrix (intersectionKernel1D ξ (Subtype.val : Set.Icc m M → ℝ))
        ![x₀, x₁] *ᵥ c = 4 * ξ - 2 * (M - m) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply,
      intersectionKernel1D_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, c, x₀, x₁]
    rw [abs_sub_comm m M, abs_of_nonneg (sub_nonneg.mpr hmM)]
    ring
  rw [hval] at hnonneg
  linarith

/-- Unit-square non-strictness witness for `RKHS.wgikMatrixKernel`: on the four distinct corners
`(0, 0), (0, 1), (1, 0), (1, 1)` of `[0, 1]^2` with `Q = 1` and `Ξ = fun _ ↦ 10` (strictly
exceeding every coordinate sample range `1 - 0 = 1`), the WGIK Gram matrix is positive semidefinite
yet not positive definite, as the nonzero alternating vector `![1, -1, -1, 1]` lies in its
kernel. -/
theorem wgikMatrixKernel_posSemidef_not_posDef_unitSquare :
    let z : Fin 4 → Fin 2 → ℝ :=
      ![![(0 : ℝ), 0], ![0, 1], ![1, 0], ![1, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ξ : Fin 2 → ℝ := fun _ ↦ 10
    let v : Fin 4 → ℝ := ![1, -1, -1, 1]
    Function.Injective z ∧
      (∀ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) < Ξ k) ∧
      (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef ∧
      v ≠ 0 ∧
      gramMatrix (wgikMatrixKernel Ξ Q) z *ᵥ v = 0 ∧
      ¬ (gramMatrix (wgikMatrixKernel Ξ Q) z).PosDef := by
  intro z Q Ξ v
  have hinj : Function.Injective z := by
    intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> simp [z] at h0 h1 <;> rfl
  have hrange : ∀ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) < Ξ k := by
    intro k
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) ≤ 1 := by
      rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> fin_cases k <;> simp [Q, z]
    have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ z i) k) := by
      rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> fin_cases k <;> simp [Q, z]
    have hΞk : Ξ k = 10 := rfl
    linarith
  have hpsd : (gramMatrix (wgikMatrixKernel Ξ Q) z).PosSemidef :=
    posSemidef_gramMatrix_wgikMatrixKernel_of_range_lt hrange
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hmul : gramMatrix (wgikMatrixKernel Ξ Q) z *ᵥ v = 0 := by
    ext i
    simp only [mulVec, dotProduct, gramMatrix_apply, wgikMatrixKernel_apply, wgikKernel_apply,
      Q, Pi.zero_apply]
    fin_cases i <;>
      simp [z, v, Ξ, Fin.sum_univ_succ] <;>
      norm_num
  have hnot_pd : ¬ (gramMatrix (wgikMatrixKernel Ξ Q) z).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    rw [hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, hrange, hpsd, hv_ne, hmul, hnot_pd⟩

end Witnesses

end RKHS
