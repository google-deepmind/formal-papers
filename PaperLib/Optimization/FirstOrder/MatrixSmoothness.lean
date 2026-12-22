/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrix Smoothness and Block-Diagonal Spectral Upper Bounds

Matrix-valued smoothness (`Optimization.IsMatrixSmooth`) on finite-dimensional Euclidean spaces,
bridges to coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`), the weighted
self-bounding gradient inequality at global minimizers, and Nesterov's block-diagonal spectral
inequalities for positive semidefinite matrices.

## Main declarations

* `Optimization.IsMatrixSmooth`, `Optimization.isMatrixSmooth_def`,
  `Optimization.isMatrixSmooth_iff`: matrix-valued smoothness with respect to a positive
  semidefinite matrix `L : Matrix ι ι ℝ`.
* `Optimization.IsMatrixSmooth.apply_le_add_inner_add_div_maxEigenvalue_norm_sq`,
  `Optimization.IsMatrixSmooth.hasLipschitzGrad_maxEigenvalue_of_convexOn`, and
  `Optimization.isMatrixSmooth_of_hasLipschitzGrad`: bridges between matrix smoothness and
  scalar smoothness.
* `Optimization.IsMatrixSmooth.weighted_norm_grad_sq_le_two_mul_sub_of_isMin`: weighted
  self-bounding gradient inequality `g(x)ᵀ W g(x) ≤ 2 λ_max(W^{1/2} L W^{1/2}) (f(x) - f(x*))`
  for positive diagonal weights `W`.
* `Matrix.PosSemidef.maxEigenvalue_submatrix_le` and
  `Matrix.PosSemidef.maxEigenvalue_le_sum_submatrix`: Nesterov's block-diagonal spectral sandwich
  `max_i λ_max(M_{ii}) ≤ λ_max(M) ≤ ∑_i λ_max(M_{ii})` for positive semidefinite block matrices.
* `Optimization.exists_isMatrixSmooth_quadratic_witness`: non-vacuity witness.

## References

* Rafał Szlendak, Elnur Gasanov, Peter Richtárik, *Understanding Progressive Training Through
  the Framework of Randomized Coordinate Descent*, arXiv:2306.03626 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped MatrixOrder RealInnerProductSpace

namespace Optimization

section MatrixSmoothness

variable {ι : Type*} [Fintype ι]

/-- A differentiable function `f : EuclideanSpace ℝ ι → ℝ` with gradient `g` is `L`-matrix-smooth
with respect to a positive semidefinite matrix `L : Matrix ι ι ℝ` if
`f x - f y - ⟪g y, x - y⟫ ≤ (1 / 2) * (x - y)ᵀ L (x - y)` for all `x, y`. -/
def IsMatrixSmooth (L : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  L.PosSemidef ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : EuclideanSpace ℝ ι,
      f x - f y - ⟪g y, x - y⟫ ≤ (1 / 2 : ℝ) * dotProduct (x - y).ofLp (L *ᵥ (x - y).ofLp)

/-- Defining condition for `Optimization.IsMatrixSmooth`. -/
theorem isMatrixSmooth_def (L : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsMatrixSmooth L f g =
      (L.PosSemidef ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : EuclideanSpace ℝ ι,
          f x - f y - ⟪g y, x - y⟫ ≤
            (1 / 2 : ℝ) * dotProduct (x - y).ofLp (L *ᵥ (x - y).ofLp)) := rfl

/-- Equivalence characterization of `Optimization.IsMatrixSmooth`. -/
@[simp, grind =]
theorem isMatrixSmooth_iff {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsMatrixSmooth L f g ↔
      L.PosSemidef ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : EuclideanSpace ℝ ι,
          f x - f y - ⟪g y, x - y⟫ ≤
            (1 / 2 : ℝ) * dotProduct (x - y).ofLp (L *ᵥ (x - y).ofLp) := Iff.rfl

private lemma dotProduct_self_eq_norm_sq {κ : Type*} [Fintype κ] (x : EuclideanSpace ℝ κ) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

namespace IsMatrixSmooth

/-- The smoothness matrix `L` is positive semidefinite. -/
theorem posSemidef {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g) :
    L.PosSemidef := h.1

/-- The Fréchet derivative of `f` at `x` is given by `innerSL ℝ (g x)`. -/
theorem hasFDerivAt {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g)
    (x : EuclideanSpace ℝ ι) : HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x

/-- Matrix-quadratic descent upper bound for `IsMatrixSmooth`. -/
theorem apply_sub_sub_inner_le {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g)
    (x y : EuclideanSpace ℝ ι) :
    f x - f y - ⟪g y, x - y⟫ ≤ (1 / 2 : ℝ) * dotProduct (x - y).ofLp (L *ᵥ (x - y).ofLp) :=
  h.2.2 x y

/-- Monotonicity of `IsMatrixSmooth` in the Loewner order `L₁ ≤ L₂` (`(L₂ - L₁).PosSemidef`). -/
theorem mono {L₁ L₂ : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L₁ f g)
    (hL₂ : L₂.PosSemidef) (hle : (L₂ - L₁).PosSemidef) : IsMatrixSmooth L₂ f g := by
  refine ⟨hL₂, h.hasFDerivAt, fun x y ↦ (h.apply_sub_sub_inner_le x y).trans ?_⟩
  have hq : 0 ≤ dotProduct (x - y).ofLp ((L₂ - L₁) *ᵥ (x - y).ofLp) :=
    hle.dotProduct_mulVec_nonneg (x - y).ofLp
  rw [sub_mulVec, dotProduct_sub] at hq
  linarith

/-- Scalar quadratic descent upper bound with constant `λ_max(L)` implied by `IsMatrixSmooth`. -/
theorem apply_le_add_inner_add_div_maxEigenvalue_norm_sq [DecidableEq ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g)
    (x y : EuclideanSpace ℝ ι) :
    f y ≤ f x + ⟪g x, y - x⟫ +
      h.posSemidef.isHermitian.maxEigenvalue / 2 * ‖y - x‖ ^ 2 := by
  have h1 := h.apply_sub_sub_inner_le y x
  have h2 := h.posSemidef.isHermitian.dotProduct_le_maxEigenvalue_mul (y - x).ofLp
  rw [dotProduct_self_eq_norm_sq] at h2
  linarith

/-- For convex functions on a nonempty finite index type, `IsMatrixSmooth L f g` implies
coordinate-free `TauCeti.HasLipschitzGrad λ_max(L) f g`. -/
theorem hasLipschitzGrad_maxEigenvalue_of_convexOn [DecidableEq ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g)
    (hconv : ConvexOn ℝ univ f) :
    TauCeti.HasLipschitzGrad h.posSemidef.isHermitian.maxEigenvalue f g := by
  set Lmax := h.posSemidef.isHermitian.maxEigenvalue
  have hL_nonneg : 0 ≤ Lmax :=
    (h.posSemidef.eigenvalues_nonneg _).trans
      (h.posSemidef.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))
  refine ⟨hL_nonneg, h.hasFDerivAt, fun x y ↦ ?_⟩
  rcases hL_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, norm_le_zero_iff, sub_eq_zero]
    have hquad0 : ∀ u v : EuclideanSpace ℝ ι, f v ≤ f u + ⟪g u, v - u⟫ := fun u v ↦ by
      have := h.apply_le_add_inner_add_div_maxEigenvalue_norm_sq u v
      change f v ≤ f u + ⟪g u, v - u⟫ + Lmax / 2 * ‖v - u‖ ^ 2 at this
      rw [← h0] at this
      linarith
    set d : EuclideanSpace ℝ ι := g x - g y
    have hline : ∀ t : ℝ, t * ‖d‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ := fun t ↦ by
      have hupp : f (x - t • d) ≤ f x - t * ⟪g x, d⟫ := by
        have := hquad0 x (x - t • d)
        simp only [sub_sub_cancel_left, inner_neg_right, inner_smul_right] at this
        linarith
      have hlow : f y + ⟪g y, (x - t • d) - y⟫ ≤ f (x - t • d) :=
        hconv.add_inner_le_of_hasFDerivAt (h.hasFDerivAt y) (x - t • d)
      have hin : ⟪g y, (x - t • d) - y⟫ = ⟪g y, x - y⟫ - t * ⟪g y, d⟫ := by
        rw [sub_right_comm, inner_sub_right, inner_smul_right]
      have hdsq : ‖d‖ ^ 2 = ⟪g x, d⟫ - ⟪g y, d⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        exact inner_sub_left _ _ _
      rw [hin] at hlow
      have hlin : t * (⟪g x, d⟫ - ⟪g y, d⟫) = t * ⟪g x, d⟫ - t * ⟪g y, d⟫ := by ring
      have hdiff : t * (⟪g x, d⟫ - ⟪g y, d⟫) ≤ f x - f y - ⟪g y, x - y⟫ := by linarith
      rwa [← hdsq] at hdiff
    by_contra! hne
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have h1 := hline ((f x - f y - ⟪g y, x - y⟫ + 1) / ‖d‖ ^ 2)
    rw [div_mul_cancel₀ _ hd_pos.ne'] at h1
    linarith
  · have hbh : ∀ u v : EuclideanSpace ℝ ι,
        1 / (2 * Lmax) * ‖g v - g u‖ ^ 2 ≤ f v - f u - ⟪g u, v - u⟫ := by
      intro u v
      set z : EuclideanSpace ℝ ι := v - Lmax⁻¹ • (g v - g u)
      have hc : f u + ⟪g u, z - u⟫ ≤ f z := hconv.add_inner_le_of_hasFDerivAt (h.hasFDerivAt u) z
      have hq : f z ≤ f v + ⟪g v, z - v⟫ + Lmax / 2 * ‖z - v‖ ^ 2 :=
        h.apply_le_add_inner_add_div_maxEigenvalue_norm_sq v z
      have hzv : z - v = -(Lmax⁻¹ • (g v - g u)) := by simp [z]
      have hzu : z - u = (v - u) - Lmax⁻¹ • (g v - g u) := by simp [z, sub_right_comm]
      have hin1 : ⟪g u, z - u⟫ = ⟪g u, v - u⟫ - Lmax⁻¹ * ⟪g u, g v - g u⟫ := by
        rw [hzu, inner_sub_right, inner_smul_right]
      have hin2 : ⟪g v, z - v⟫ = -Lmax⁻¹ * ⟪g v, g v - g u⟫ := by
        rw [hzv, inner_neg_right, inner_smul_right]
        ring
      have hnorm : ‖z - v‖ ^ 2 = (Lmax⁻¹) ^ 2 * ‖g v - g u‖ ^ 2 := by
        rw [hzv, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), mul_pow]
      have hdiff : ⟪g v, g v - g u⟫ - ⟪g u, g v - g u⟫ = ‖g v - g u‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hin1] at hc
      rw [hin2, hnorm] at hq
      have hcomb : Lmax⁻¹ * (⟪g v, g v - g u⟫ - ⟪g u, g v - g u⟫) -
          Lmax / 2 * ((Lmax⁻¹) ^ 2 * ‖g v - g u‖ ^ 2) ≤ f v - f u - ⟪g u, v - u⟫ := by
        linarith
      rw [hdiff] at hcomb
      have hcoeff : Lmax⁻¹ * ‖g v - g u‖ ^ 2 - Lmax / 2 * ((Lmax⁻¹) ^ 2 * ‖g v - g u‖ ^ 2) =
          1 / (2 * Lmax) * ‖g v - g u‖ ^ 2 := by
        field_simp [hpos.ne']
        ring
      linarith
    have h1 := hbh x y
    have h2 := hbh y x
    have hsym : ‖g y - g x‖ ^ 2 = ‖g x - g y‖ ^ 2 := by rw [norm_sub_rev]
    rw [hsym] at h1
    have hsum : 1 / Lmax * ‖g x - g y‖ ^ 2 ≤ -⟪g y, x - y⟫ - ⟪g x, y - x⟫ := by
      have h2' : 1 / (2 * Lmax) * ‖g x - g y‖ ^ 2 + 1 / (2 * Lmax) * ‖g x - g y‖ ^ 2 =
          1 / Lmax * ‖g x - g y‖ ^ 2 := by
        field_simp [hpos.ne']
        ring
      linarith
    have hinner_eq : -⟪g y, x - y⟫ - ⟪g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
      have hyx : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by rw [← inner_neg_right, neg_sub]
      rw [hyx, inner_sub_left]
      ring
    rw [hinner_eq] at hsum
    have hcs := hsum.trans (real_inner_le_norm (g x - g y) (x - y))
    by_cases hgx : ‖g x - g y‖ = 0
    · rw [hgx]
      exact mul_nonneg hpos.le (norm_nonneg _)
    · have hgx_pos : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)
      have hmul := mul_le_mul_of_nonneg_left hcs hpos.le
      rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul, sq, mul_left_comm Lmax] at hmul
      exact le_of_mul_le_mul_left hmul hgx_pos

/-- **Weighted self-bounding gradient inequality**: for any `IsMatrixSmooth L f g`, positive
diagonal weights `w : ι → ℝ`, and global minimizer `xStar` of `f`,
`g(x)ᵀ W g(x) ≤ 2 λ_max(W^{1/2} L W^{1/2}) (f(x) - f(x*))`. -/
theorem weighted_norm_grad_sq_le_two_mul_sub_of_isMin [DecidableEq ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : IsMatrixSmooth L f g)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsMinOn f univ xStar)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hWLW : (diagonal (fun i ↦ Real.sqrt (w i)) * L *
      diagonal (fun i ↦ Real.sqrt (w i))).IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    dotProduct (g x).ofLp (diagonal w *ᵥ (g x).ofLp) ≤
      2 * hWLW.maxEigenvalue * (f x - f xStar) := by
  set W : Matrix ι ι ℝ := diagonal w
  set Wsqrt : Matrix ι ι ℝ := diagonal (fun i ↦ Real.sqrt (w i))
  set A : ℝ := hWLW.maxEigenvalue
  set gx : ι → ℝ := (g x).ofLp
  set v : ι → ℝ := W *ᵥ gx
  have hWsqrt_symm : Wsqrt.IsSymm := isSymm_diagonal _
  have hWsqrt_mul : Wsqrt * Wsqrt = W := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Wsqrt, W, Real.mul_self_sqrt (hw i).le]
    · simp [Wsqrt, W, hij]
  have hquad_v : dotProduct v (L *ᵥ v) ≤ A * dotProduct gx (W *ᵥ gx) := by
    set z : ι → ℝ := Wsqrt *ᵥ gx
    have hv_eq : v = Wsqrt *ᵥ z := by
      simp only [v, z, mulVec_mulVec, hWsqrt_mul]
    have hdot1 : dotProduct v (L *ᵥ v) = dotProduct z ((Wsqrt * L * Wsqrt) *ᵥ z) := by
      calc dotProduct v (L *ᵥ v)
          = dotProduct (Wsqrt *ᵥ z) (L *ᵥ (Wsqrt *ᵥ z)) := by rw [hv_eq]
        _ = dotProduct (z ᵥ* Wsqrt) (L *ᵥ (Wsqrt *ᵥ z)) := by
            rw [← vecMul_transpose, hWsqrt_symm.eq]
        _ = dotProduct z (Wsqrt *ᵥ (L *ᵥ (Wsqrt *ᵥ z))) := (dotProduct_mulVec z Wsqrt _).symm
        _ = dotProduct z ((Wsqrt * L * Wsqrt) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]
    have hdot2 : dotProduct z z = dotProduct gx (W *ᵥ gx) := by
      calc dotProduct z z
          = dotProduct (Wsqrt *ᵥ gx) (Wsqrt *ᵥ gx) := rfl
        _ = dotProduct (gx ᵥ* Wsqrt) (Wsqrt *ᵥ gx) := by rw [← vecMul_transpose, hWsqrt_symm.eq]
        _ = dotProduct gx (Wsqrt *ᵥ (Wsqrt *ᵥ gx)) := (dotProduct_mulVec gx Wsqrt _).symm
        _ = dotProduct gx (W *ᵥ gx) := by rw [mulVec_mulVec, hWsqrt_mul]
    rw [hdot1, ← hdot2]
    exact hWLW.dotProduct_le_maxEigenvalue_mul z
  have hstep : ∀ α : ℝ,
      (α - α ^ 2 * A / 2) * dotProduct gx (W *ᵥ gx) ≤ f x - f xStar := by
    intro α
    set y : EuclideanSpace ℝ ι := x - α • WithLp.toLp 2 v
    have hyx : y - x = -(α • WithLp.toLp 2 v) := by simp [y]
    have hmin_y : f xStar ≤ f y := hmin (mem_univ y)
    have hsm := h.apply_sub_sub_inner_le y x
    have hinner : ⟪g x, y - x⟫ = -α * dotProduct gx (W *ᵥ gx) := by
      rw [hyx, inner_neg_right, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
      simp [gx, v]
    have hvec : (y - x).ofLp = -(α • v) := by
      rw [hyx]
      rfl
    have hquad_yx : dotProduct (y - x).ofLp (L *ᵥ (y - x).ofLp) =
        α ^ 2 * dotProduct v (L *ᵥ v) := by
      rw [hvec, mulVec_neg, mulVec_smul, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hinner, hquad_yx] at hsm
    nlinarith [sq_nonneg α]
  have hgxW_nonneg : 0 ≤ dotProduct gx (W *ᵥ gx) := by
    have hWpsd : W.PosSemidef := PosSemidef.diagonal fun i ↦ (hw i).le
    exact hWpsd.dotProduct_mulVec_nonneg gx
  have hA_nonneg : 0 ≤ A := by
    have hWLW_psd : (Wsqrt * L * Wsqrt).PosSemidef := by
      have h1 := h.posSemidef.conjTranspose_mul_mul_same Wsqrt
      have hW_star : Wsqrtᴴ = Wsqrt := by simpa using hWsqrt_symm.eq
      rwa [hW_star] at h1
    exact (hWLW_psd.eigenvalues_nonneg _).trans
      (hWLW.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hlin : ∀ α : ℝ, α * dotProduct gx (W *ᵥ gx) ≤ f x - f xStar := fun α ↦ by
      have := hstep α
      rw [← hA0] at this
      simpa using this
    by_contra! hgt
    have hsub_nn : 0 ≤ f x - f xStar := sub_nonneg.2 (hmin (mem_univ x))
    have hpos_val : 0 < dotProduct gx (W *ᵥ gx) := by
      have : 2 * A * (f x - f xStar) = 0 := by rw [← hA0]; ring
      linarith
    have h1 := hlin ((f x - f xStar + 1) / dotProduct gx (W *ᵥ gx))
    rw [div_mul_cancel₀ _ hpos_val.ne'] at h1
    linarith
  · have hopt := hstep A⁻¹
    have hcalc : A⁻¹ - (A⁻¹) ^ 2 * A / 2 = (2 * A)⁻¹ := by
      field_simp [hApos.ne']
      ring
    rw [hcalc] at hopt
    have hmul := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ 2 * A)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * A ≠ 0), one_mul] at hmul
    exact hmul

end IsMatrixSmooth

section ScalarToMatrix

variable [DecidableEq ι]

/-- Every scalar `TauCeti.HasLipschitzGrad c f g` function with `0 ≤ c` is
`(c • 1)`-matrix-smooth. -/
theorem isMatrixSmooth_of_hasLipschitzGrad {c : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (h : TauCeti.HasLipschitzGrad c f g) :
    IsMatrixSmooth (c • (1 : Matrix ι ι ℝ)) f g := by
  refine ⟨PosSemidef.one.smul h.nonneg, h.hasFDerivAt, fun x y ↦ ?_⟩
  have h1 := h.apply_le_add_inner_add_div_norm_sq y x
  have hnorm : dotProduct (x - y).ofLp ((c • (1 : Matrix ι ι ℝ)) *ᵥ (x - y).ofLp) =
      c * ‖x - y‖ ^ 2 := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm]
  linarith

end ScalarToMatrix

end MatrixSmoothness

end Optimization

namespace Matrix

section BlockEmbedHelpers

private def blockEmbed {ι : Type*} [DecidableEq ι] {κ : ι → Type*}
    (i : ι) (x : κ i → ℝ) : (Σ j : ι, κ j) → ℝ
  | ⟨j, k⟩ => if h : j = i then x (h ▸ k) else 0

private lemma blockEmbed_apply_same {ι : Type*} [DecidableEq ι] {κ : ι → Type*}
    (i : ι) (x : κ i → ℝ) (k : κ i) :
    blockEmbed i x ⟨i, k⟩ = x k := by
  simp [blockEmbed]

private lemma blockEmbed_apply_of_ne {ι : Type*} [DecidableEq ι] {κ : ι → Type*}
    {i j : ι} (hij : j ≠ i) (x : κ i → ℝ) (k : κ j) :
    blockEmbed i x ⟨j, k⟩ = 0 := by
  simp [blockEmbed, hij]

private lemma dotProduct_blockEmbed_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ) (i : ι) (x : κ i → ℝ) :
    dotProduct (blockEmbed i x) (M *ᵥ blockEmbed i x) =
      dotProduct x (M.submatrix (Sigma.mk i) (Sigma.mk i) *ᵥ x) := by
  simp only [dotProduct, mulVec, submatrix_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockEmbed_apply_same, Finset.sum_eq_single i]
    · simp [blockEmbed_apply_same]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun l _ ↦ by simp [blockEmbed_apply_of_ne hj']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ ↦ by simp [blockEmbed_apply_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dotProduct_blockEmbed_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (i : ι) (x : κ i → ℝ) :
    dotProduct (blockEmbed i x) (blockEmbed i x) = dotProduct x x := by
  simp only [dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [blockEmbed_apply_same]
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ ↦ by simp [blockEmbed_apply_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_blockEmbed_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (x : (Σ i : ι, κ i) → ℝ) :
    ∑ i : ι, blockEmbed i (fun k ↦ x ⟨i, k⟩) = x := by
  ext ⟨j, k⟩
  simp only [Finset.sum_apply, blockEmbed]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma maxEigenvalue_submatrix_le_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    [Nonempty (Σ j : ι, κ j)]
    {M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ} (hM : M.PosSemidef) (i : ι) :
    (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue ≤ hM.isHermitian.maxEigenvalue := by
  set Mi := M.submatrix (Sigma.mk i) (Sigma.mk i)
  have hMi_herm : Mi.IsHermitian := (hM.submatrix (Sigma.mk i)).isHermitian
  obtain ⟨r, hr⟩ := hMi_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  set u : κ i → ℝ := ⇑(hMi_herm.eigenvectorBasis r)
  have hu_eig : Mi *ᵥ u = hMi_herm.maxEigenvalue • u := by
    rw [← hr]
    exact hMi_herm.mulVec_eigenvectorBasis r
  have hu_norm : dotProduct u u = 1 := by
    have h1 := hMi_herm.eigenvectorBasis.norm_eq_one r
    have h2 : dotProduct u u = ‖hMi_herm.eigenvectorBasis r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, Real.norm_eq_abs, sq]
    rw [h2, h1, one_pow]
  have hquad_u : dotProduct u (Mi *ᵥ u) = hMi_herm.maxEigenvalue := by
    rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have hquad_emb := hM.isHermitian.dotProduct_le_maxEigenvalue_mul (blockEmbed i u)
  rw [dotProduct_blockEmbed_mulVec, hquad_u, dotProduct_blockEmbed_self, hu_norm, mul_one]
    at hquad_emb
  exact hquad_emb

private lemma maxEigenvalue_le_sum_submatrix_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    [Nonempty (Σ j : ι, κ j)]
    {M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ} (hM : M.PosSemidef) :
    hM.isHermitian.maxEigenvalue ≤
      ∑ i : ι, (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue := by
  set R : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ := CFC.sqrt M
  have hR_herm : R.IsHermitian := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hR_t : Rᵀ = R := by simpa using hR_herm.eq
  have hR_mul : R * R = M := by simpa [sq] using CFC.sq_sqrt M
  have hquad_R : ∀ z : (Σ i : ι, κ i) → ℝ,
      dotProduct z (M *ᵥ z) = ‖WithLp.toLp 2 (R *ᵥ z)‖ ^ 2 := by
    intro z
    calc dotProduct z (M *ᵥ z) = dotProduct z ((R * R) *ᵥ z) := by rw [hR_mul]
      _ = dotProduct z (R *ᵥ (R *ᵥ z)) := by rw [mulVec_mulVec]
      _ = dotProduct (z ᵥ* R) (R *ᵥ z) := dotProduct_mulVec z R (R *ᵥ z)
      _ = dotProduct (R *ᵥ z) (R *ᵥ z) := by rw [← vecMul_transpose, hR_t]
      _ = ‖WithLp.toLp 2 (R *ᵥ z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
  have hquad_all : ∀ z : (Σ i : ι, κ i) → ℝ,
      dotProduct z (M *ᵥ z) ≤
        (∑ i : ι, (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue) * dotProduct z z := by
    intro z
    set z_blk : ∀ i : ι, κ i → ℝ := fun i k ↦ z ⟨i, k⟩
    have hz_decomp : R *ᵥ z = ∑ i : ι, R *ᵥ blockEmbed i (z_blk i) := by
      conv_lhs => rw [← sum_blockEmbed_eq z]
      rw [mulVec_sum]
    have hnorm_sum : ‖WithLp.toLp 2 (R *ᵥ z)‖ ≤
        ∑ i : ι, ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ := by
      have htoLp : WithLp.toLp 2 (R *ᵥ z) =
          ∑ i : ι, WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i)) := by
        ext p
        simp [hz_decomp, Finset.sum_apply]
      rw [htoLp]
      exact norm_sum_le _ _
    have hterm_le : ∀ i : ι,
        ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ ≤
          Real.sqrt (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue *
            ‖WithLp.toLp 2 (z_blk i)‖ := by
      intro i
      set Mi := M.submatrix (Sigma.mk i) (Sigma.mk i)
      have hMi_psd : Mi.PosSemidef := hM.submatrix (Sigma.mk i)
      have hMi_nonneg : 0 ≤ hMi_psd.isHermitian.maxEigenvalue :=
        (hMi_psd.eigenvalues_nonneg _).trans
          (hMi_psd.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary (κ i)))
      have hsq1 : ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ ^ 2 ≤
          hMi_psd.isHermitian.maxEigenvalue * ‖WithLp.toLp 2 (z_blk i)‖ ^ 2 := by
        rw [← hquad_R (blockEmbed i (z_blk i)), dotProduct_blockEmbed_mulVec]
        have hdot_zi : dotProduct (z_blk i) (z_blk i) = ‖WithLp.toLp 2 (z_blk i)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← hdot_zi]
        exact hMi_psd.isHermitian.dotProduct_le_maxEigenvalue_mul (z_blk i)
      have hsq2 : ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ ^ 2 ≤
          (Real.sqrt hMi_psd.isHermitian.maxEigenvalue * ‖WithLp.toLp 2 (z_blk i)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hMi_nonneg]
        exact hsq1
      have ha_nn : 0 ≤ ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ := norm_nonneg _
      have hb_nn : 0 ≤ Real.sqrt hMi_psd.isHermitian.maxEigenvalue *
          ‖WithLp.toLp 2 (z_blk i)‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      by_contra! hlt
      have hmul_lt : (Real.sqrt hMi_psd.isHermitian.maxEigenvalue * ‖WithLp.toLp 2 (z_blk i)‖) ^ 2 <
          ‖WithLp.toLp 2 (R *ᵥ blockEmbed i (z_blk i))‖ ^ 2 := by
        nlinarith
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
      (fun i ↦ Real.sqrt (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue)
      (fun i ↦ ‖WithLp.toLp 2 (z_blk i)‖)
    have hsqrt_sq :
        ∑ i : ι, (Real.sqrt (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue) ^ 2 =
          ∑ i : ι, (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue := by
      refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ?_
      have hMi_psd : (M.submatrix (Sigma.mk i) (Sigma.mk i)).PosSemidef := hM.submatrix (Sigma.mk i)
      exact (hMi_psd.eigenvalues_nonneg _).trans
        (hMi_psd.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary (κ i)))
    have hnorm_z_sq : ∑ i : ι, ‖WithLp.toLp 2 (z_blk i)‖ ^ 2 = dotProduct z z := by
      have hterm : ∀ i : ι, ‖WithLp.toLp 2 (z_blk i)‖ ^ 2 = dotProduct (z_blk i) (z_blk i) := by
        intro i
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
      simp_rw [hterm]
      simp [dotProduct, Fintype.sum_sigma, z_blk]
    rw [hsqrt_sq, hnorm_z_sq] at hcs
    have hchain : ‖WithLp.toLp 2 (R *ᵥ z)‖ ≤
        ∑ i : ι, Real.sqrt (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue *
          ‖WithLp.toLp 2 (z_blk i)‖ :=
      hnorm_sum.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
    rw [hquad_R]
    have hchain_sq : ‖WithLp.toLp 2 (R *ᵥ z)‖ ^ 2 ≤
        (∑ i : ι, Real.sqrt (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue *
          ‖WithLp.toLp 2 (z_blk i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hchain 2
    exact hchain_sq.trans hcs
  obtain ⟨r, hr⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  set u : (Σ i : ι, κ i) → ℝ := ⇑(hM.isHermitian.eigenvectorBasis r)
  have hu_eig : M *ᵥ u = hM.isHermitian.maxEigenvalue • u := by
    rw [← hr]
    exact hM.isHermitian.mulVec_eigenvectorBasis r
  have hu_norm : dotProduct u u = 1 := by
    have h1 := hM.isHermitian.eigenvectorBasis.norm_eq_one r
    have h2 : dotProduct u u = ‖hM.isHermitian.eigenvectorBasis r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, Real.norm_eq_abs, sq]
    rw [h2, h1, one_pow]
  have heval := hquad_all u
  rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, mul_one] at heval
  exact heval

end BlockEmbedHelpers

section BlockPosSemidefEigenvalue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
variable [Nonempty (Σ j : ι, κ j)]

/-- **Block-diagonal lower spectral bound (Nesterov 2012, Lemma 1)**: for any positive
semidefinite block matrix `M`, the maximum eigenvalue of each diagonal subblock `M_{ii}` is at
most `λ_max(M)`. -/
theorem PosSemidef.maxEigenvalue_submatrix_le
    {M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ} (hM : M.PosSemidef) (i : ι) :
    (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue ≤ hM.isHermitian.maxEigenvalue :=
  maxEigenvalue_submatrix_le_aux hM i

/-- **Block-diagonal upper spectral bound (Nesterov 2012, Lemma 1)**: for any positive
semidefinite block matrix `M`, `λ_max(M)` is at most the sum of the maximum eigenvalues of its
diagonal subblocks `M_{ii}`. -/
theorem PosSemidef.maxEigenvalue_le_sum_submatrix
    {M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) ℝ} (hM : M.PosSemidef) :
    hM.isHermitian.maxEigenvalue ≤
      ∑ i : ι, (hM.submatrix (Sigma.mk i)).isHermitian.maxEigenvalue :=
  maxEigenvalue_le_sum_submatrix_aux hM

end BlockPosSemidefEigenvalue

end Matrix

namespace Optimization

section Witnesses

/-- Non-vacuity witness: the diagonal quadratic `f(x) = x₀² + 2 x₁²` on `EuclideanSpace ℝ (Fin 2)`
is `L`-matrix-smooth for `L = diag(2, 4)` and attains its global minimum at `0`. -/
theorem exists_isMatrixSmooth_quadratic_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x.ofLp 0, 4 * x.ofLp 1]
    IsMatrixSmooth L f g ∧ IsMinOn f univ 0 := by
  intro L f g
  refine ⟨⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩,
    fun x _ ↦ ?_⟩
  · have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hd := (hx0.mul hx0).add ((hx1.mul hx1).const_mul (2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [f, sq])).congr_fderiv ?_
    ext v
    simp [g, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, star_trivial]
    ring
  · simp only [f, g, L, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
      WithLp.ofLp_sub, Pi.sub_apply, mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    linarith
  · change f 0 ≤ f x
    simp only [f, WithLp.ofLp_zero, Pi.zero_apply]
    norm_num
    positivity

end Witnesses

end Optimization

end
