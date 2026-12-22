/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Conic.SProcedure
import PaperLib.Optimization.RobustControl.H2Norm
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Continuous-Time Bounded Real Lemma and Frequency-Response LMIs

For continuous-time linear time-invariant (LTI) state-space realizations `(A, B, C, D)` over `ℝ`,
this module develops the complex transfer function matrix `G(s) = C (s I - A)⁻¹ B + D`, the
frequency response `G(i ω)`, the two-block and three-block Bounded Real Lemma (BRL) linear matrix
inequalities (LMIs), and the strict Continuous-Time Bounded Real Lemma equivalence between Hurwitz
stability with `sup_{ω ∈ ℝ} ‖G(i ω)‖ < γ` and strict BRL LMI feasibility.

## Main declarations

- **Transfer matrix, frequency response, and BRL LMIs**: `Matrix.transferMatrix`,
  `Matrix.transferMatrix_def`, `Matrix.transferMatrix_zero_left`,
  `Matrix.transferMatrix_zero_right`, `Matrix.freqResponseMatrix`, `Matrix.freqResponseMatrix_def`,
  `Matrix.freqResponseMatrix_zero_left`, `Matrix.freqResponseMatrix_zero_right`,
  `Matrix.brlMatrix`, `Matrix.brlMatrix_def`, `Matrix.brlThreeBlockMatrix`,
  `Matrix.brlThreeBlockMatrix_def`, and `Matrix.neg_brlThreeBlockMatrix_posDef_iff`.
- **Strict Continuous-Time Bounded Real Lemma**:
  `Matrix.isHurwitzStable_and_freqResponse_bound_of_posDef_brlMatrix`,
  `Matrix.exists_posDef_brlMatrix_of_isHurwitzStable_of_freqResponse_bound`,
  `Matrix.boundedReal_iff_exists_posDef_brlMatrix`, and
  `Matrix.boundedReal_iff_exists_posDef_brlThreeBlockMatrix`.

## References

* Eliot Nychka, Raktim Bhattacharya, *Optimal Sensing Precision for Celestial Navigation Systems
  in Cislunar Space using LPV Framework*, arXiv:2410.02013 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Set Topology
open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Transfer Matrix, Frequency Response, and Bounded-Real Matrices -/

section TransferAndBRL

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- The continuous-time transfer function matrix `G(s) = C (s I - A)⁻¹ B + D` over `ℂ` of a
real state-space realization `(A, B, C, D)`. -/
@[expose] def transferMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (s : ℂ) : Matrix p m ℂ :=
  (C.map (algebraMap ℝ ℂ)) * (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
    (B.map (algebraMap ℝ ℂ)) + D.map (algebraMap ℝ ℂ)

/-- Definitional expansion of `Matrix.transferMatrix`. -/
theorem transferMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (s : ℂ) :
    transferMatrix A B C D s =
      (C.map (algebraMap ℝ ℂ)) * (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
        (B.map (algebraMap ℝ ℂ)) + D.map (algebraMap ℝ ℂ) := rfl

/-- With zero output matrix `C = 0`, `Matrix.transferMatrix` reduces to the feedthrough `D`. -/
@[simp, grind =]
theorem transferMatrix_zero_left (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ)
    (s : ℂ) : transferMatrix A B (0 : Matrix p n ℝ) D s = D.map (algebraMap ℝ ℂ) := by
  simp [transferMatrix_def]

/-- With zero input matrix `B = 0`, `Matrix.transferMatrix` reduces to the feedthrough `D`. -/
@[simp, grind =]
theorem transferMatrix_zero_right (A : Matrix n n ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (s : ℂ) : transferMatrix A (0 : Matrix n m ℝ) C D s = D.map (algebraMap ℝ ℂ) := by
  simp [transferMatrix_def]

/-- The imaginary-axis frequency-response matrix `G(i ω) = transferMatrix A B C D (i ω)`. -/
@[expose] def freqResponseMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (ω : ℝ) : Matrix p m ℂ :=
  transferMatrix A B C D (Complex.I * (ω : ℂ))

/-- Definitional expansion of `Matrix.freqResponseMatrix`. -/
theorem freqResponseMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (ω : ℝ) :
    freqResponseMatrix A B C D ω = transferMatrix A B C D (Complex.I * (ω : ℂ)) := rfl

/-- With zero output matrix `C = 0`, `Matrix.freqResponseMatrix` reduces to `D`. -/
@[simp, grind =]
theorem freqResponseMatrix_zero_left (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ)
    (ω : ℝ) : freqResponseMatrix A B (0 : Matrix p n ℝ) D ω = D.map (algebraMap ℝ ℂ) := by
  simp [freqResponseMatrix_def]

/-- With zero input matrix `B = 0`, `Matrix.freqResponseMatrix` reduces to `D`. -/
@[simp, grind =]
theorem freqResponseMatrix_zero_right (A : Matrix n n ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (ω : ℝ) : freqResponseMatrix A (0 : Matrix n m ℝ) C D ω = D.map (algebraMap ℝ ℂ) := by
  simp [freqResponseMatrix_def]

end TransferAndBRL

section BRLMatrices

variable {n m p : Type*} [Fintype n]

/-- The two-block Bounded Real Lemma matrix on `(n ⊕ m) × (n ⊕ m)` associated with `(A, B, C, D)`,
attenuation level `γ`, and symmetric matrix `X`. -/
@[expose] def brlMatrix [DecidableEq m] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (X * A + Aᵀ * X + Cᵀ * C) (X * B + Cᵀ * D)
    (Bᵀ * X + Dᵀ * C) (Dᵀ * D - γ ^ 2 • 1)

/-- Definitional expansion of `Matrix.brlMatrix`. -/
theorem brlMatrix_def [DecidableEq m] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    brlMatrix A B C D γ X =
      fromBlocks (X * A + Aᵀ * X + Cᵀ * C) (X * B + Cᵀ * D)
        (Bᵀ * X + Dᵀ * C) (Dᵀ * D - γ ^ 2 • 1) := rfl

/-- The three-block Bounded Real Lemma matrix on `((n ⊕ m) ⊕ p) × ((n ⊕ m) ⊕ p)` for a strictly
proper realization `(A, B, C)` (`D = 0`) at attenuation level `γ`. -/
@[expose] def brlThreeBlockMatrix [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  fromBlocks (fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-γ ^ 2 • 1))
    (fromRows Cᵀ 0) (fromCols C 0) (-1)

/-- Definitional expansion of `Matrix.brlThreeBlockMatrix`. -/
theorem brlThreeBlockMatrix_def [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    brlThreeBlockMatrix A B C γ X =
      fromBlocks (fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-γ ^ 2 • 1))
        (fromRows Cᵀ 0) (fromCols C 0) (-1) := rfl

/-- **Three-block Bounded Real Lemma Schur equivalence**: for strictly proper systems (`D = 0`),
strict negative definiteness of `brlThreeBlockMatrix A B C γ X` is equivalent to strict negative
definiteness of `brlMatrix A B C 0 γ X`. -/
theorem neg_brlThreeBlockMatrix_posDef_iff [Finite m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    (-brlThreeBlockMatrix A B C γ X).PosDef ↔ (-brlMatrix A B C 0 γ X).PosDef := by
  cases nonempty_fintype m
  have htr : (fromRows Cᵀ (0 : Matrix m p ℝ))ᵀ = fromCols C (0 : Matrix p m ℝ) := by
    ext i (j | k) <;> simp
  rw [brlThreeBlockMatrix_def, ← htr, neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ PosDef.one,
    htr, inv_one, Matrix.mul_one]
  have hschur :
      fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-γ ^ 2 • 1) +
        fromRows Cᵀ (0 : Matrix m p ℝ) * fromCols C (0 : Matrix p m ℝ) =
      brlMatrix A B C 0 γ X := by
    rw [brlMatrix_def]; ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  rw [hschur]

end BRLMatrices

/-! ### 2. Strict Continuous-Time Bounded Real Lemma -/

section BoundedRealLemma

open scoped Matrix.Norms.L2Operator

private lemma brl_l2_opNorm_le_of_forall_norm_toEuclideanLin_le
    {𝕜 : Type*} [RCLike 𝕜] {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {A : Matrix p m 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : EuclideanSpace 𝕜 m, ‖A.toEuclideanLin x‖ ≤ r * ‖x‖) : ‖A‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ h x

private lemma brl_norm_toEuclideanLin_le
    {𝕜 : Type*} [RCLike 𝕜] {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix p m 𝕜) (x : EuclideanSpace 𝕜 m) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm x

private lemma brl_mul_toEuclideanLin_apply
    {𝕜 : Type*} [RCLike 𝕜] {a b c : Type*} [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (A : Matrix a b 𝕜) (B : Matrix b c 𝕜) (x : EuclideanSpace 𝕜 c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

private lemma brl_inner_transpose_mul_self_toEuclideanLin
    {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (D : Matrix p m ℝ) (u : EuclideanSpace ℝ m) :
    ⟪u, (Dᵀ * D).toEuclideanLin u⟫_ℝ = ⟪D.toEuclideanLin u, D.toEuclideanLin u⟫_ℝ := by
  classical
  rw [brl_mul_toEuclideanLin_apply, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

private lemma re_star_dotProduct_map_real_gen {q : Type*} [Fintype q] (S : Matrix q q ℝ)
    (z : q → ℂ) :
    (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma exists_pos_mul_dotProduct_le_of_posDef {q : Type*} [Fintype q]
    {M : Matrix q q ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : q → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  by_cases hq : IsEmpty q
  · exact ⟨1, zero_lt_one, fun v ↦ by simp [dotProduct]⟩
  · rw [not_isEmpty_iff] at hq
    let f : EuclideanSpace ℝ q → ℝ := fun x ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ q) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hf_cont.continuousOn
    have hx₀_ne : x₀.ofLp ≠ 0 := fun h0 ↦ by
      have hx₀0 : x₀ = 0 := WithLp.ofLp_injective 2 h0; simp [hx₀0] at hx₀
    refine ⟨f x₀, by simpa [f] using hM.dotProduct_mulVec_pos hx₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let x : EuclideanSpace ℝ q := WithLp.toLp 2 v
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
      have hu_ge : f x₀ ≤ f (‖x‖⁻¹ • x) := hx₀_min (show ‖x‖⁻¹ • x ∈
        Metric.sphere (0 : EuclideanSpace ℝ q) 1 by simp [norm_smul, inv_mul_cancel₀ hxn.ne'])
      have hfu : f (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
        simp only [f, x, WithLp.ofLp_smul, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [x, Real.norm_eq_abs, dotProduct, sq,
          _root_.abs_mul_abs_self]
      rw [hfu] at hu_ge
      have hmul := mul_le_mul_of_nonneg_left hu_ge (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v))) = v ⬝ᵥ (M *ᵥ v) := by
        calc ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v)))
            = (‖x‖ * ‖x‖⁻¹) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by ring
          _ = v ⬝ᵥ (M *ᵥ v) := by rw [mul_inv_cancel₀ hxn.ne', one_pow, one_mul]
      rw [hcancel, hnorm_sq] at hmul
      linarith only [hmul]

private lemma isUnit_sub_map_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
  by_contra hne
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0 : (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hlt := (Iff.mp (isHurwitzStable_iff_forall_eigenvector A) hA) s (x - y) hv h0.symm
  linarith

private lemma add_conj_re (z : ℂ) : (z + starRingEnd ℂ z).re = 2 * z.re := by
  rw [Complex.add_conj, Complex.ofReal_re]

private lemma brl_freq_quadForm_identity {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm)
    (ω : ℝ) (u : EuclideanSpace ℂ m) :
    let Aℂ := A.map (algebraMap ℝ ℂ); let Bℂ := B.map (algebraMap ℝ ℂ)
    let s : ℂ := Complex.I * (ω : ℂ)
    let x : n → ℂ := (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ *ᵥ (Bℂ *ᵥ u.ofLp)
    let z : (n ⊕ m) → ℂ := Sum.elim x u.ofLp;
    - (star z ⬝ᵥ (((brlMatrix A B C D γ X).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      γ ^ 2 * ‖u‖ ^ 2 - ‖(freqResponseMatrix A B C D ω).toEuclideanLin u‖ ^ 2 := by
  intro Aℂ Bℂ s x z
  let Cℂ := C.map (algebraMap ℝ ℂ); let Dℂ := D.map (algebraMap ℝ ℂ)
  let Xℂ := X.map (algebraMap ℝ ℂ)
  have hinv : (s • (1 : Matrix n n ℂ) - Aℂ) * (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (s • (1 : Matrix n n ℂ) - Aℂ) (Iff.mp (isUnit_iff_isUnit_det _)
      (isUnit_sub_map_of_isHurwitzStable hA (s := s) (by simp [s])))
  have hAx : Aℂ *ᵥ x = s • x - Bℂ *ᵥ u.ofLp := by
    have hmul : (s • (1 : Matrix n n ℂ) - Aℂ) *ᵥ x = Bℂ *ᵥ u.ofLp := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul; linear_combination -hmul
  have hy : Cℂ *ᵥ x + Dℂ *ᵥ u.ofLp = ((freqResponseMatrix A B C D ω).toEuclideanLin u).ofLp := by
    simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, freqResponseMatrix_def,
      transferMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      x, s, Aℂ, Bℂ, Cℂ, Dℂ]
  have hXℂ : Xℂᴴ = Xℂ := by ext i j; simp [Xℂ, hX.apply i j]
  have hsym_xb : star (Bℂ *ᵥ u.ofLp) ⬝ᵥ (Xℂ *ᵥ x) =
      starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hXij : starRingEnd ℂ (Xℂ j i) = Xℂ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hXℂ i) j
    rw [← hXij]; simp only [starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hlyap_re : (star x ⬝ᵥ ((Xℂ * Aℂ + Aℂᴴ * Xℂ) *ᵥ x)).re =
      -2 * (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))).re := by
    have h1 : star x ⬝ᵥ ((Xℂ * Aℂ) *ᵥ x) =
        s * (star x ⬝ᵥ (Xℂ *ᵥ x)) - star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)) := by
      rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h2 : star x ⬝ᵥ ((Aℂᴴ * Xℂ) *ᵥ x) =
        starRingEnd ℂ s * (star x ⬝ᵥ (Xℂ *ᵥ x)) -
          starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
        hAx, star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        RCLike.star_def, hsym_xb]
    have hs_sum : s + starRingEnd ℂ s = 0 := by simp [s, Complex.conj_I]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
    have hsum_c : (s * (star x ⬝ᵥ (Xℂ *ᵥ x)) - star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))) +
        (starRingEnd ℂ s * (star x ⬝ᵥ (Xℂ *ᵥ x)) -
          starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)))) =
        -(star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)) +
          starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)))) := by
      linear_combination (star x ⬝ᵥ (Xℂ *ᵥ x)) * hs_sum
    rw [hsum_c, Complex.neg_re, add_conj_re]; ring
  have hcross_re :
      (star x ⬝ᵥ ((Xℂ * Bℂ + Cℂᴴ * Dℂ) *ᵥ u.ofLp) +
        star u.ofLp ⬝ᵥ ((Bℂᴴ * Xℂ + Dℂᴴ * Cℂ) *ᵥ x)).re =
      2 * (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))).re +
        2 * (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)).re := by
    have hXB : star u.ofLp ⬝ᵥ ((Bℂᴴ * Xℂ) *ᵥ x) =
        starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
        hsym_xb]
    have hCD1 : star x ⬝ᵥ ((Cℂᴴ * Dℂ) *ᵥ u.ofLp) = star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    have hCD2 : star u.ofLp ⬝ᵥ ((Dℂᴴ * Cℂ) *ᵥ x) =
        starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      simp [dotProduct, mul_comm]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      ← Matrix.mulVec_mulVec (M := Xℂ), hXB, hCD1, hCD2,
      show (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)) + star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) +
          (starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp))) +
            starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp))) =
        (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)) + starRingEnd ℂ (star x ⬝ᵥ (Xℂ *ᵥ (Bℂ *ᵥ u.ofLp)))) +
          (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp) +
            starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp))) by ring,
      Complex.add_re, add_conj_re, add_conj_re]
  have hmap_brl : (brlMatrix A B C D γ X).map (algebraMap ℝ ℂ) =
      fromBlocks (Xℂ * Aℂ + Aℂᴴ * Xℂ + Cℂᴴ * Cℂ) (Xℂ * Bℂ + Cℂᴴ * Dℂ)
        (Bℂᴴ * Xℂ + Dℂᴴ * Cℂ) (Dℂᴴ * Dℂ - ((γ ^ 2 : ℝ) : ℂ) • 1) := by
    rw [brlMatrix_def]; ext (i | i) (j | j) <;>
      simp [Aℂ, Bℂ, Cℂ, Dℂ, Xℂ, Matrix.mul_apply, Complex.ofReal_pow, Matrix.one_apply]
    split_ifs <;> simp
  have hquad_expand :
      star z ⬝ᵥ (((brlMatrix A B C D γ X).map (algebraMap ℝ ℂ)) *ᵥ z) =
        star x ⬝ᵥ ((Xℂ * Aℂ + Aℂᴴ * Xℂ) *ᵥ x) +
          (star x ⬝ᵥ ((Xℂ * Bℂ + Cℂᴴ * Dℂ) *ᵥ u.ofLp) +
            star u.ofLp ⬝ᵥ ((Bℂᴴ * Xℂ + Dℂᴴ * Cℂ) *ᵥ x)) +
          (star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x) + star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp) -
            ((γ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ u.ofLp)) := by
    have hCC : star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x) = star x ⬝ᵥ ((Cℂᴴ * Cℂ) *ᵥ x) := by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    have hDD : star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp) = star u.ofLp ⬝ᵥ ((Dℂᴴ * Dℂ) *ᵥ u.ofLp) := by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hmap_brl, hCC, hDD, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_add]
    simp only [z, Fintype.sum_sum_type, dotProduct, mulVec, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_add, add_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [sub_eq_add_neg, mul_left_comm (star (u.ofLp _)) ((γ ^ 2 : ℝ) : ℂ) (u.ofLp _)]
    abel
  have hy_norm :
      (star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x) + 2 * (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)).re +
        (star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp)).re).re =
      ‖(freqResponseMatrix A B C D ω).toEuclideanLin u‖ ^ 2 := by
    have hcomm : star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Cℂ *ᵥ x) =
        starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) := by simp [dotProduct, mul_comm]
    have h1 : (star (Cℂ *ᵥ x + Dℂ *ᵥ u.ofLp) ⬝ᵥ (Cℂ *ᵥ x + Dℂ *ᵥ u.ofLp)).re =
        (star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x)).re + 2 * (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)).re +
          (star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp)).re := by
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm,
        show (star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x) + star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) +
            (starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) +
              star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp)) =
          star (Cℂ *ᵥ x) ⬝ᵥ (Cℂ *ᵥ x) + (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp) +
            starRingEnd ℂ (star (Cℂ *ᵥ x) ⬝ᵥ (Dℂ *ᵥ u.ofLp))) +
            star (Dℂ *ᵥ u.ofLp) ⬝ᵥ (Dℂ *ᵥ u.ofLp) by ring,
        Complex.add_re, Complex.add_re, add_conj_re]
    have h2 : (star (Cℂ *ᵥ x + Dℂ *ᵥ u.ofLp) ⬝ᵥ (Cℂ *ᵥ x + Dℂ *ᵥ u.ofLp)).re =
        ‖(freqResponseMatrix A B C D ω).toEuclideanLin u‖ ^ 2 := by
      rw [hy, EuclideanSpace.norm_sq_eq]; simp [dotProduct, ← Complex.normSq_apply,
        Complex.normSq_eq_norm_sq]
    simpa [← h1] using h2
  have hu_norm : (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero] at hy_norm
  rw [hquad_expand, Complex.add_re, Complex.add_re, Complex.sub_re, hlyap_re, hcross_re,
    Complex.re_ofReal_mul, hu_norm, Complex.add_re]
  linarith [hy_norm]

private lemma neg_topLeft_posDef_of_neg_brlMatrix_posDef {n m p : Type*}
    [Fintype n] [Finite m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {γ : ℝ} {X : Matrix n n ℝ} (hX : X.IsSymm) (hBRL : (-brlMatrix A B C D γ X).PosDef) :
    (-(X * A + Aᵀ * X)).PosDef := by
  cases nonempty_fintype m
  have htop_pos : (-(X * A + Aᵀ * X + Cᵀ * C)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add, transpose_add,
        transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hX.eq]; abel
    · have hne : (Sum.elim x (0 : m → ℝ)) ≠ 0 := fun h0 ↦
        hx (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i))
      have hpos := hBRL.dotProduct_mulVec_pos hne; rw [star_trivial] at hpos ⊢
      have heq : (Sum.elim x (0 : m → ℝ)) ⬝ᵥ ((-brlMatrix A B C D γ X) *ᵥ Sum.elim x 0) =
          x ⬝ᵥ (-(X * A + Aᵀ * X + Cᵀ * C) *ᵥ x) := by
        simp only [brlMatrix_def, Fintype.sum_sum_type, dotProduct, mulVec,
          fromBlocks_apply₁₁, fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply,
          Matrix.add_apply, Pi.zero_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero,
          Finset.mul_sum]
      rwa [heq] at hpos
  rw [show -(X * A + Aᵀ * X) = -(X * A + Aᵀ * X + Cᵀ * C) + Cᵀ * C by abel]
  have hC_psd : (Cᴴ * C).PosSemidef := posSemidef_conjTranspose_mul_self C
  rw [conjTranspose_eq_transpose_of_trivial] at hC_psd
  exact htop_pos.add_posSemidef hC_psd

/-- **Strict Continuous-Time Bounded Real Lemma (sufficiency, `(ii) → (i)`)**: if `γ > 0`,
`X.PosDef`, and `(-brlMatrix A B C D γ X).PosDef`, then `A` is Hurwitz stable and there exists
`δ > 0` such that `‖freqResponseMatrix A B C D ω‖ ≤ γ - δ` for all `ω : ℝ`. -/
theorem isHurwitzStable_and_freqResponse_bound_of_posDef_brlMatrix
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {γ : ℝ} (hγ : 0 < γ) {X : Matrix n n ℝ} (hX : X.PosDef)
    (hBRL : (-brlMatrix A B C D γ X).PosDef) :
    A.IsHurwitzStable ∧ ∃ δ > 0, ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ γ - δ := by
  have hX_symm : X.IsSymm := isHermitian_iff_isSelfAdjoint.mp hX.isHermitian
  have hA : A.IsHurwitzStable :=
    isHurwitzStable_of_posDef_of_neg_transpose_lyapunov_posDef hX
      (neg_topLeft_posDef_of_neg_brlMatrix_posDef (m := m) hX_symm hBRL)
  refine ⟨hA, ?_⟩
  by_cases hm : IsEmpty m
  · refine ⟨γ / 2, half_pos hγ, fun ω ↦ ?_⟩
    have hzero : freqResponseMatrix A B C D ω = 0 := by ext i j; exact hm.elim j
    rw [hzero, norm_zero]; linarith
  · rw [not_isEmpty_iff] at hm
    obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_dotProduct_le_of_posDef hBRL
    have hquad_bound : ∀ (ω : ℝ) (u : EuclideanSpace ℂ m),
        ‖(freqResponseMatrix A B C D ω).toEuclideanLin u‖ ^ 2 ≤ (γ ^ 2 - c) * ‖u‖ ^ 2 := by
      intro ω u
      let x : n → ℂ := ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) -
        A.map (algebraMap ℝ ℂ))⁻¹ *ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ u.ofLp)
      let z : (n ⊕ m) → ℂ := Sum.elim x u.ofLp
      have hid := brl_freq_quadForm_identity hA B C D γ hX_symm ω u; dsimp only at hid
      have hre := re_star_dotProduct_map_real_gen (-brlMatrix A B C D γ X) z
      have hmap_neg : (-brlMatrix A B C D γ X).map (algebraMap ℝ ℂ) =
          -(brlMatrix A B C D γ X).map (algebraMap ℝ ℂ) := by ext i j; simp
      rw [hmap_neg, neg_mulVec, dotProduct_neg, Complex.neg_re] at hre
      have hsum_z : ((fun i ↦ (z i).re) ⬝ᵥ fun i ↦ (z i).re) +
          ((fun i ↦ (z i).im) ⬝ᵥ fun i ↦ (z i).im) = (star z ⬝ᵥ z).re := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
          Complex.conj_mul', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hz_ge_u : ‖u‖ ^ 2 ≤ (star z ⬝ᵥ z).re := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [z, Fintype.sum_sum_type, dotProduct, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
          RCLike.star_def, Complex.conj_mul', Complex.add_re, Complex.re_sum, ← Complex.ofReal_pow,
          Complex.ofReal_re]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖x i‖]
      have hcz : c * (star z ⬝ᵥ z).re ≤
          -(star z ⬝ᵥ (((brlMatrix A B C D γ X).map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
        rw [hre, ← hsum_z]; nlinarith [hc_bound (fun i ↦ (z i).re), hc_bound (fun i ↦ (z i).im)]
      rw [hid] at hcz; nlinarith
    obtain ⟨j₀⟩ := hm
    have hc_le_γsq : c ≤ γ ^ 2 := by
      have h0 := hquad_bound 0 (PiLp.single 2 j₀ 1)
      have hu₀ : ‖(PiLp.single 2 j₀ 1 : EuclideanSpace ℂ m)‖ = 1 := by simp [PiLp.norm_single]
      rw [hu₀, one_pow, mul_one] at h0
      linarith [sq_nonneg ‖(freqResponseMatrix A B C D 0).toEuclideanLin (PiLp.single 2 j₀ 1)‖]
    let r : ℝ := Real.sqrt (γ ^ 2 - c)
    have hr_lt : r < γ :=
      (Real.sqrt_lt_sqrt (sub_nonneg.mpr hc_le_γsq) (by linarith)).trans_eq (Real.sqrt_sq hγ.le)
    refine ⟨γ - r, sub_pos.mpr hr_lt, fun ω ↦ ?_⟩
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hle_r : ‖freqResponseMatrix A B C D ω‖ ≤ r := by
      refine brl_l2_opNorm_le_of_forall_norm_toEuclideanLin_le hr_nn fun u ↦ ?_
      have hsq := hquad_bound ω u
      rw [← Real.sq_sqrt (sub_nonneg.mpr hc_le_γsq), ← mul_pow] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr_nn (norm_nonneg u))).mp hsq
    linarith

private def selfAdjointSymmBilin {q : Type*} [DecidableEq q]
    (f : StrongDual ℝ (selfAdjoint (Matrix q q ℝ))) : selfAdjoint (Matrix q q ℝ) :=
  ⟨Matrix.of fun i j ↦
      (1 / 2 : ℝ) * f ⟨Matrix.single i j 1 + Matrix.single j i 1, by
        change IsSelfAdjoint (Matrix.single i j 1 + Matrix.single j i 1)
        rw [isSelfAdjoint_iff, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_single,
          transpose_single, add_comm]⟩,
    by
      change IsSelfAdjoint _
      rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [Matrix.of_apply, add_comm]⟩

private lemma strongDual_selfAdjoint_eq_trace_mul {q : Type*} [Fintype q] [DecidableEq q]
    (f : StrongDual ℝ (selfAdjoint (Matrix q q ℝ))) (M : selfAdjoint (Matrix q q ℝ)) :
    f M = ((selfAdjointSymmBilin f : Matrix q q ℝ) * (M : Matrix q q ℝ)).trace := by
  let M₀ : Matrix q q ℝ := M
  have hM_symm : M₀ᵀ = M₀ := isHermitian_iff_isSelfAdjoint.mp M.prop
  let B : q → q → selfAdjoint (Matrix q q ℝ) := fun i j ↦
    ⟨Matrix.single i j 1 + Matrix.single j i 1, by
      change IsSelfAdjoint (Matrix.single i j 1 + Matrix.single j i 1)
      rw [isSelfAdjoint_iff, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_single,
        transpose_single, add_comm]⟩
  have hM_expand : M = ∑ i : q, ∑ j : q, ((1 / 2 : ℝ) * M₀ i j) • B i j := by
    apply Subtype.ext; ext a b
    have hval : (∑ i : q, ∑ j : q, ((1 / 2 : ℝ) * M₀ i j) • B i j :
        selfAdjoint (Matrix q q ℝ)).val a b =
        ∑ i : q, ∑ j : q, ((1 / 2 : ℝ) * M₀ i j) *
          ((Matrix.single i j (1 : ℝ) + Matrix.single j i 1 : Matrix q q ℝ) a b) := by
      simp [B, mul_add, Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply,
        Matrix.single_apply]
    change M₀ a b = _
    rw [hval]
    have h1 : (∑ i : q, ∑ j : q,
        (1 / 2 : ℝ) * M₀ i j * (Matrix.single i j (1 : ℝ)) a b) =
        (1 / 2 : ℝ) * M₀ a b := by simp [Matrix.single_apply, ite_and]
    have h2 : (∑ i : q, ∑ j : q,
        (1 / 2 : ℝ) * M₀ i j * (Matrix.single j i (1 : ℝ)) a b) =
        (1 / 2 : ℝ) * M₀ b a := by rw [Finset.sum_comm]; simp [Matrix.single_apply, ite_and]
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, h1, h2]
    have hba : M₀ b a = M₀ a b := by simpa using congrFun (congrFun hM_symm a) b
    rw [hba]; ring
  conv_lhs => rw [hM_expand]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    selfAdjointSymmBilin, Matrix.of_apply, M₀]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym_f : f (B j i) = f (B i j) := by congr 1; ext a b; simp [B, add_comm]
  rw [hsym_f]; ring

private lemma l2_opNorm_map_complex {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (D : Matrix p m ℝ) : ‖D.map (algebraMap ℝ ℂ)‖ = ‖D‖ := by
  let Dℂ : Matrix p m ℂ := D.map (algebraMap ℝ ℂ)
  apply le_antisymm
  · refine brl_l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg D) fun z ↦ ?_
    let u : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let v : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have hz_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u, v, Real.norm_eq_abs, _root_.abs_mul_abs_self, ← Complex.normSq_apply,
        Complex.normSq_eq_norm_sq, sq]
    have hDz_sq : ‖Dℂ.toEuclideanLin z‖ ^ 2 =
        ‖D.toEuclideanLin u‖ ^ 2 + ‖D.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((Dℂ.toEuclideanLin z).ofLp i).re = (D.toEuclideanLin u).ofLp i := by
        simp [Dℂ, u, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct]
      have him : ((Dℂ.toEuclideanLin z).ofLp i).im = (D.toEuclideanLin v).ofLp i := by
        simp [Dℂ, v, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [show ‖Dℂ.toEuclideanLin z i‖ = ‖(Dℂ.toEuclideanLin z).ofLp i‖ from rfl,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      simp only [Real.norm_eq_abs, sq, _root_.abs_mul_abs_self]
    have hsq : ‖Dℂ.toEuclideanLin z‖ ^ 2 ≤ (‖D‖ * ‖z‖) ^ 2 := by
      rw [hDz_sq, mul_pow, ← hz_sq]
      nlinarith [sq_nonneg ‖D‖, sq_nonneg ‖u‖, sq_nonneg ‖v‖,
        pow_le_pow_left₀ (norm_nonneg _) (brl_norm_toEuclideanLin_le D u) 2,
        pow_le_pow_left₀ (norm_nonneg _) (brl_norm_toEuclideanLin_le D v) 2]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg D) (norm_nonneg z))).mp hsq
  · refine brl_l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg Dℂ) fun u ↦ ?_
    let z : EuclideanSpace ℂ m := WithLp.toLp 2 (fun j ↦ (u.ofLp j : ℂ))
    have hz_norm : ‖z‖ = ‖u‖ := by simp only [EuclideanSpace.norm_eq, z, Complex.norm_real]
    have hDz_norm : ‖Dℂ.toEuclideanLin z‖ = ‖D.toEuclideanLin u‖ := by
      simp only [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi : (Dℂ.toEuclideanLin z).ofLp i = ((D.toEuclideanLin u).ofLp i : ℂ) := by
        simp [Dℂ, z, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [show ‖Dℂ.toEuclideanLin z i‖ = ‖(Dℂ.toEuclideanLin z).ofLp i‖ from rfl, hi,
        Complex.norm_real]
    rw [← hDz_norm, ← hz_norm]; exact brl_norm_toEuclideanLin_le Dℂ z

private lemma l2_opNorm_feedthrough_le_of_forall_freqResponse_le
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {c : ℝ} (hbound : ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ c) : ‖D‖ ≤ c := by
  let Aℂ := A.map (algebraMap ℝ ℂ); let Bℂ := B.map (algebraMap ℝ ℂ)
  let Cℂ := C.map (algebraMap ℝ ℂ); let Dℂ := D.map (algebraMap ℝ ℂ)
  rw [← l2_opNorm_map_complex D]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ω : ℝ := max (2 * ‖Aℂ‖ + 1) (2 * ‖Cℂ‖ * ‖Bℂ‖ / ε + 1)
  have hω_pos : 0 < ω := (by positivity : (0 : ℝ) < 2 * ‖Aℂ‖ + 1).trans_le (le_max_left _ _)
  let s : ℂ := Complex.I * (ω : ℂ)
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne')
  have hs_norm : ‖s‖ = ω := by simp [s, abs_of_pos hω_pos]
  let M : Matrix n n ℂ := s⁻¹ • Aℂ
  have hM_norm : ‖M‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, hs_norm, inv_mul_eq_div]
    have hA_le : ‖Aℂ‖ ≤ ω / 2 := by linarith [le_max_left (2 * ‖Aℂ‖ + 1) (2 * ‖Cℂ‖ * ‖Bℂ‖ / ε + 1)]
    exact (div_le_iff₀ hω_pos).mpr (by linarith)
  have h1M_unit : IsUnit (1 - M) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
    have h0 : (1 - M) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0; by_contra hne
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 (x - y)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ sub_ne_zero.mpr hne (congrArg WithLp.ofLp h)
    have hv_eq : M.toEuclideanLin v = v := by
      apply WithLp.ofLp_injective 2; simpa [v, toEuclideanLin, toLpLin_apply] using h0.symm
    have hle := brl_norm_toEuclideanLin_le M v; rw [hv_eq] at hle; nlinarith
  have h1M_inv : (1 - M) * (1 - M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - M) (Iff.mp (isUnit_iff_isUnit_det _) h1M_unit)
  have h1M_inv_norm : ‖(1 - M)⁻¹‖ ≤ 2 := by
    have heq : (1 - M)⁻¹ = 1 + M * (1 - M)⁻¹ := by
      calc (1 - M)⁻¹ = 1 * (1 - M)⁻¹ := (Matrix.one_mul _).symm
        _ = ((1 - M) + M) * (1 - M)⁻¹ := by rw [sub_add_cancel]
        _ = 1 + M * (1 - M)⁻¹ := by rw [Matrix.add_mul, h1M_inv]
    have h1_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := l2_opNorm_one_le
    have htri : ‖(1 - M)⁻¹‖ ≤ 1 + (1 / 2) * ‖(1 - M)⁻¹‖ := by
      calc ‖(1 - M)⁻¹‖ = ‖1 + M * (1 - M)⁻¹‖ := congrArg norm heq
        _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖M * (1 - M)⁻¹‖ := norm_add_le _ _
        _ ≤ 1 + ‖M‖ * ‖(1 - M)⁻¹‖ := by gcongr; exact l2_opNorm_mul M (1 - M)⁻¹
        _ ≤ 1 + (1 / 2) * ‖(1 - M)⁻¹‖ := by gcongr
    linarith
  have hsA_inv : (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ = s⁻¹ • (1 - M)⁻¹ := by
    have hsM : s • M = Aℂ := by dsimp [M]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    rw [← hsM, ← smul_sub]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul, h1M_inv]
  have hdiff_norm : ‖freqResponseMatrix A B C D ω - Dℂ‖ ≤ ε := by
    have hsub : freqResponseMatrix A B C D ω - Dℂ = Cℂ * (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ := by
      simp [freqResponseMatrix_def, transferMatrix_def, Aℂ, Bℂ, Cℂ, Dℂ, s]
    have hres_norm : ‖(s • (1 : Matrix n n ℂ) - Aℂ)⁻¹‖ ≤ 2 / ω := by
      rw [hsA_inv, norm_smul, norm_inv, hs_norm, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h1M_inv_norm hω_pos.le
    rw [hsub]
    calc ‖Cℂ * (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ‖
        ≤ (‖Cℂ‖ * ‖(s • (1 : Matrix n n ℂ) - Aℂ)⁻¹‖) * ‖Bℂ‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (‖Cℂ‖ * (2 / ω)) * ‖Bℂ‖ := by gcongr
      _ = (2 * ‖Cℂ‖ * ‖Bℂ‖) / ω := by ring
      _ ≤ ε := by
            rw [div_le_iff₀ hω_pos]
            have h1 : 2 * ‖Cℂ‖ * ‖Bℂ‖ / ε ≤ ω := by
              linarith [le_max_right (2 * ‖Aℂ‖ + 1) (2 * ‖Cℂ‖ * ‖Bℂ‖ / ε + 1)]
            rw [div_le_iff₀ hε] at h1; linarith
  calc ‖Dℂ‖ = ‖freqResponseMatrix A B C D ω - (freqResponseMatrix A B C D ω - Dℂ)‖ := by
        congr 1; abel
    _ ≤ ‖freqResponseMatrix A B C D ω‖ + ‖freqResponseMatrix A B C D ω - Dℂ‖ := norm_sub_le _ _
    _ ≤ c + ε := add_le_add (hbound ω) hdiff_norm

private lemma posDef_of_isHurwitzStable_of_neg_transpose_lyapunov_posDef
    {n : Type*} [Fintype n] [DecidableEq n] {A X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hLyap : (-(X * A + Aᵀ * X)).PosDef) : X.PosDef := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  obtain ⟨L, -, -, hL⟩ :=
    (hLyap.posSemidef.submatrix e.symm).exists_isLowerTriangular_mul_transpose_self
  let E : Matrix n n ℝ := L.submatrix e e
  have hE : -(X * A + Aᵀ * X) = E * Eᵀ := by
    have hmul : E * Eᵀ = (L * Lᵀ).submatrix e e := by
      dsimp [E]; rw [transpose_submatrix, ← submatrix_mul_equiv L Lᵀ e e e]
    rw [hmul, ← hL]; ext i j; simp
  have hE_det : E.det ≠ 0 := fun h0 ↦
    hLyap.det_pos.ne' (by rw [hE, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul])
  have hX_lyap : Aᵀ * X + X * Aᵀᵀ = -(E * Eᵀ) := by
    rw [transpose_transpose, add_comm, ← hE, neg_neg]
  rw [hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hX_lyap]
  refine hA.transpose.posDef_infiniteControllabilityGramian ?_
  rw [Matrix.isControllable_iff_forall_exists_control_zero]; intro x
  refine ⟨1, fun _ ↦ E⁻¹ *ᵥ x, ?_⟩
  rw [controlTrajectory_succ, controlTrajectory_zero, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hE_det),
    Matrix.one_mulVec]

private lemma norm_toEuclideanLin_sq_le_of_norm_le
    {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (M : Matrix p m ℂ) {c : ℝ} (hM : ‖M‖ ≤ c) (y : EuclideanSpace ℂ m) :
    ‖M.toEuclideanLin y‖ ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
  have hle : ‖M.toEuclideanLin y‖ ≤ c * ‖y‖ :=
    (brl_norm_toEuclideanLin_le M y).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg y))
  calc ‖M.toEuclideanLin y‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = c ^ 2 * ‖y‖ ^ 2 := by ring

private lemma frobenius_sq_eq_sum_onb {q k : Type*} [Fintype q]
    [Fintype k] [DecidableEq k] (M : Matrix q k ℂ) (b : OrthonormalBasis k ℂ (EuclideanSpace ℂ k)) :
    (M * Mᴴ).trace.re = ∑ j : k, ‖M.toEuclideanLin (b j)‖ ^ 2 := by
  have h1 : (M * Mᴴ).trace.re = ∑ i : q, ∑ l : k, ‖M i l‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ∑ j : k, ‖M.toEuclideanLin (b j)‖ ^ 2 = ∑ i : q, ∑ l : k, ‖M i l‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let row : EuclideanSpace ℂ k := WithLp.toLp 2 (fun l ↦ star (M i l))
    have hrow : ∀ j : k, (M.toEuclideanLin (b j)).ofLp i = ⟪row, b j⟫_ℂ := fun j ↦ by
      simp [row, toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        RCLike.inner_apply, mul_comm]
    have hparseval := b.sum_sq_norm_inner_right row
    have hrow_norm : ‖row‖ ^ 2 = ∑ l : k, ‖M i l‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [row]
    rw [hrow_norm] at hparseval; convert hparseval using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ‖M.toEuclideanLin (b j) i‖ = ‖(M.toEuclideanLin (b j)).ofLp i‖ from rfl, hrow j,
      norm_inner_symm]
  rw [h1, h2]

private lemma frobenius_sq_split_proj {q k : Type*} [Fintype q]
    [Fintype k] [DecidableEq k] (M : Matrix q k ℂ) (Q : Matrix k k ℂ)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q) :
    (M * Mᴴ).trace.re =
      ((M * Q) * (M * Q)ᴴ).trace.re + ((M * (1 - Q)) * (M * (1 - Q))ᴴ).trace.re := by
  have h1 : (M * Q) * (M * Q)ᴴ = M * Q * Mᴴ := by
    rw [Matrix.conjTranspose_mul, hQ_herm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc M Q Q, hQ_idem]
  have h2 : (M * (1 - Q)) * (M * (1 - Q))ᴴ = M * (1 - Q) * Mᴴ := by
    have h1Q_idem : (1 - Q) * (1 - Q) = 1 - Q := by
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = 1 - Q := by rw [hQ_idem]; abel
    rw [Matrix.conjTranspose_mul, (isHermitian_one.sub hQ_herm).eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc M (1 - Q) (1 - Q), h1Q_idem]
  have hsum : M * Q * Mᴴ + M * (1 - Q) * Mᴴ = M * Mᴴ := by
    calc M * Q * Mᴴ + M * (1 - Q) * Mᴴ = (M * Q + M * (1 - Q)) * Mᴴ := by
          rw [← Matrix.add_mul]
      _ = M * (Q + (1 - Q)) * Mᴴ := by rw [← Matrix.mul_add]
      _ = M * Mᴴ := by rw [add_sub_cancel, Matrix.mul_one]
  rw [h1, h2, ← Complex.add_re, ← Matrix.trace_add, hsum]

private lemma frobenius_sq_mul_le_l2_opNorm_sq_mul {p m k : Type*} [Fintype p]
    [Fintype m] [DecidableEq m] [Fintype k]
    (D : Matrix p m ℂ) (W : Matrix m k ℂ) :
    ((D * W) * (D * W)ᴴ).trace.re ≤ ‖D‖ ^ 2 * (W * Wᴴ).trace.re := by
  classical
  let b := EuclideanSpace.basisFun k ℂ
  rw [frobenius_sq_eq_sum_onb (D * W) b, frobenius_sq_eq_sum_onb W b, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [brl_mul_toEuclideanLin_apply]
  calc ‖D.toEuclideanLin (W.toEuclideanLin (b j))‖ ^ 2
      ≤ (‖D‖ * ‖W.toEuclideanLin (b j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (brl_norm_toEuclideanLin_le D _) 2
    _ = ‖D‖ ^ 2 * ‖W.toEuclideanLin (b j)‖ ^ 2 := by ring

private lemma trace_map_mul_conjTranspose_re {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    ((M.map (algebraMap ℝ ℂ)) * (M.map (algebraMap ℝ ℂ))ᴴ).trace.re = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, map_apply, Complex.coe_algebraMap, Complex.re_sum,
    RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma kyp_cayley_contradiction {n m p k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ δ : ℝ} (hδ₀ : 0 < δ) (hδγ : δ < γ)
    (hω_bound : ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ γ - δ)
    (hD_le : ‖D‖ ≤ γ - δ) (V₁ : Matrix n k ℝ) (V₂ : Matrix m k ℝ)
    (hV₂_tr_pos : 0 < (V₂ * V₂ᵀ).trace)
    (hlyap_F : (A * V₁ + B * V₂) * V₁ᵀ + V₁ * (A * V₁ + B * V₂)ᵀ = 0)
    (hY₀_ge : γ ^ 2 * (V₂ * V₂ᵀ).trace ≤ ((C * V₁ + D * V₂) * (C * V₁ + D * V₂)ᵀ).trace) :
    False := by
  classical
  let F : Matrix n k ℝ := A * V₁ + B * V₂
  let Y₀ : Matrix p k ℝ := C * V₁ + D * V₂
  let V₁ℂ := V₁.map (algebraMap ℝ ℂ); let V₂ℂ := V₂.map (algebraMap ℝ ℂ)
  let Fℂ := F.map (algebraMap ℝ ℂ); let Y₀ℂ := Y₀.map (algebraMap ℝ ℂ)
  let Aℂ := A.map (algebraMap ℝ ℂ); let Bℂ := B.map (algebraMap ℝ ℂ)
  let Cℂ := C.map (algebraMap ℝ ℂ); let Dℂ := D.map (algebraMap ℝ ℂ)
  have hFℂ_def : Fℂ = Aℂ * V₁ℂ + Bℂ * V₂ℂ := by
    ext i j; simp [Fℂ, F, Aℂ, Bℂ, V₁ℂ, V₂ℂ, Matrix.mul_apply]
  have hY₀ℂ_def : Y₀ℂ = Cℂ * V₁ℂ + Dℂ * V₂ℂ := by
    ext i j; simp [Y₀ℂ, Y₀, Cℂ, Dℂ, V₁ℂ, V₂ℂ, Matrix.mul_apply]
  have hgram_cayley : (V₁ℂ - Fℂ) * (V₁ℂ - Fℂ)ᴴ = (V₁ℂ + Fℂ) * (V₁ℂ + Fℂ)ᴴ := by
    have hlyap_F' : F * V₁ᵀ + V₁ * Fᵀ = 0 := hlyap_F
    have h1 : (V₁ - F) * (V₁ - F)ᵀ = V₁ * V₁ᵀ - V₁ * Fᵀ - F * V₁ᵀ + F * Fᵀ := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    have h2 : (V₁ + F) * (V₁ + F)ᵀ = V₁ * V₁ᵀ + V₁ * Fᵀ + F * V₁ᵀ + F * Fᵀ := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    have hreal_eq : (V₁ - F) * (V₁ - F)ᵀ = (V₁ + F) * (V₁ + F)ᵀ := by
      rw [h1, h2]
      calc V₁ * V₁ᵀ - V₁ * Fᵀ - F * V₁ᵀ + F * Fᵀ
          = V₁ * V₁ᵀ - (F * V₁ᵀ + V₁ * Fᵀ) + F * Fᵀ := by abel
        _ = V₁ * V₁ᵀ + (F * V₁ᵀ + V₁ * Fᵀ) + F * Fᵀ := by rw [hlyap_F', sub_zero, add_zero]
        _ = V₁ * V₁ᵀ + V₁ * Fᵀ + F * V₁ᵀ + F * Fᵀ := by abel
    ext i j
    simpa [V₁ℂ, Fℂ, Matrix.mul_apply] using
      congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hreal_eq i) j)
  obtain ⟨W, hW_eq⟩ := (TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul
    (A := (V₁ℂ + Fℂ)ᴴ) (B := (V₁ℂ - Fℂ)ᴴ)).mp
    (by simpa only [conjTranspose_conjTranspose] using hgram_cayley.symm)
  let U : Matrix k k ℂ := (W : Matrix k k ℂ)ᴴ
  have hU_eq : V₁ℂ - Fℂ = (V₁ℂ + Fℂ) * U := by
    simpa only [U, Matrix.conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hW_eq
  have hU_unit2 : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp W.property
  let ker1U : Submodule ℂ (EuclideanSpace ℂ k) := LinearMap.ker (1 + U).toEuclideanLin
  let P : Matrix k k ℂ := toEuclideanLin.symm ker1U.starProjection.toLinearMap
  have hP_lin : P.toEuclideanLin = ker1U.starProjection.toLinearMap :=
    toEuclideanLin.apply_symm_apply _
  have hP_herm : P.IsHermitian := by
    rw [IsHermitian]; apply toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hP_lin]
    change ⟪x, (ker1U.starProjection y : EuclideanSpace ℂ k)⟫_ℂ =
      ⟪(ker1U.starProjection x : EuclideanSpace ℂ k), y⟫_ℂ
    have hx := Submodule.starProjection_add_starProjection_orthogonal (K := ker1U) x
    have hy := Submodule.starProjection_add_starProjection_orthogonal (K := ker1U) y
    have h1 : ⟪ker1U.starProjection x, ker1Uᗮ.starProjection y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.starProjection_apply_mem _ x) (Submodule.starProjection_apply_mem _ y)
    have h2 : ⟪ker1Uᗮ.starProjection x, ker1U.starProjection y⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (Submodule.starProjection_apply_mem _ y) (Submodule.starProjection_apply_mem _ x)
    calc ⟪x, (ker1U.starProjection y : EuclideanSpace ℂ k)⟫_ℂ
        = ⟪ker1U.starProjection x + ker1Uᗮ.starProjection x, ker1U.starProjection y⟫_ℂ := by
            conv_lhs => rw [← hx]
      _ = ⟪ker1U.starProjection x, ker1U.starProjection y⟫_ℂ := by
            rw [inner_add_left, h2, add_zero]
      _ = ⟪ker1U.starProjection x, ker1U.starProjection y + ker1Uᗮ.starProjection y⟫_ℂ := by
            rw [inner_add_right, h1, add_zero]
      _ = ⟪(ker1U.starProjection x : EuclideanSpace ℂ k), y⟫_ℂ := by rw [hy]
  have hP_idem : P * P = P := by
    apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
    rw [brl_mul_toEuclideanLin_apply, hP_lin]
    exact (Submodule.starProjection_eq_self_iff (K := ker1U)).mpr
      (Submodule.starProjection_apply_mem _ x)
  have h1U_P : (1 + U) * P = 0 := by
    apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
    rw [brl_mul_toEuclideanLin_apply, hP_lin, map_zero]
    exact LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem ker1U x)
  have hUP : U * P = -P := by
    have h : P + U * P = 0 := by simpa [Matrix.add_mul, Matrix.one_mul] using h1U_P
    calc U * P = (P + U * P) - P := by abel
      _ = -P := by rw [h, zero_sub]
  have hUH_P : Uᴴ * P = -P := by
    calc Uᴴ * P = Uᴴ * (-(-P)) := by rw [neg_neg]
      _ = Uᴴ * (-(U * P)) := by rw [← hUP]
      _ = -((Uᴴ * U) * P) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -P := by rw [hU_unit2, Matrix.one_mul]
  have hPU : P * U = -P := by
    have h := congrArg Matrix.conjTranspose hUH_P
    simpa only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_neg, hP_herm.eq] using h
  have hrel : V₁ℂ * (1 - U) = Fℂ * (1 + U) := by
    have h1 : V₁ℂ * (1 - U) = (V₁ℂ - Fℂ) + (Fℂ - V₁ℂ * U) := by
      rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, hU_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]; abel
  have hV₁P : V₁ℂ * P = 0 := by
    have h2 : (2 : ℂ) • (V₁ℂ * P) = 0 := by
      calc (2 : ℂ) • (V₁ℂ * P) = V₁ℂ * ((1 - U) * P) := by
            rw [Matrix.sub_mul, Matrix.one_mul, hUP, sub_neg_eq_add,
              ← two_smul ℂ P, Matrix.mul_smul]
        _ = (V₁ℂ * (1 - U)) * P := (Matrix.mul_assoc _ _ _).symm
        _ = Fℂ * ((1 + U) * P) := by rw [hrel, Matrix.mul_assoc]
        _ = 0 := by rw [h1U_P, Matrix.mul_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  let U' : Matrix k k ℂ := U + (2 : ℂ) • P
  have hU'P : U' * P = P := by
    dsimp [U']; rw [Matrix.add_mul, hUP, Matrix.smul_mul, hP_idem, two_smul]; abel
  have hPU' : P * U' = P := by
    dsimp [U']; rw [Matrix.mul_add, hPU, Matrix.mul_smul, hP_idem, two_smul]; abel
  have hU'_unit2 : U'ᴴ * U' = 1 := by
    dsimp [U']
    rw [conjTranspose_add, conjTranspose_smul, RCLike.star_def, map_ofNat, hP_herm.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU_unit2, hUH_P, hPU, hP_idem]; module
  have h1U'_unit : IsUnit (1 + U') := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
    have h0 : (1 + U') *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hP0 : (2 : ℂ) • (P *ᵥ (x - y)) = 0 := by
      have hPmul := congrArg (fun v ↦ P *ᵥ v) h0
      rw [Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, hPU', ← two_smul ℂ (P *ᵥ (x - y))] at hPmul
      exact hPmul
    have hPx : P *ᵥ (x - y) = 0 := (smul_eq_zero.mp hP0).resolve_left (by norm_num)
    have h1Ux : (1 + U) *ᵥ (x - y) = 0 := by
      have h0' : (1 + U) *ᵥ (x - y) + (2 : ℂ) • (P *ᵥ (x - y)) = 0 := by
        have h' : (1 + U + (2 : ℂ) • P) *ᵥ (x - y) = 0 := by
          simpa only [U', add_assoc] using h0
        simpa only [Matrix.add_mulVec, Matrix.smul_mulVec] using h'
      rwa [hPx, smul_zero, add_zero] at h0'
    have hmem : WithLp.toLp 2 (x - y) ∈ ker1U := by
      dsimp [ker1U]; rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
      simpa [toEuclideanLin, toLpLin_apply, Matrix.add_mulVec, Matrix.one_mulVec] using h1Ux
    have hP_fix : P *ᵥ (x - y) = x - y := by
      have hfix : (ker1U.starProjection : EuclideanSpace ℂ k →ₗ[ℂ] EuclideanSpace ℂ k)
          (WithLp.toLp 2 (x - y)) = WithLp.toLp 2 (x - y) :=
        (Submodule.starProjection_eq_self_iff (K := ker1U)).mpr hmem
      rw [← hP_lin] at hfix
      have hfix' := congrArg WithLp.ofLp hfix
      simpa [toEuclideanLin, toLpLin_apply, Matrix.mulVec_sub] using hfix'
    rw [hPx] at hP_fix; exact sub_eq_zero.mp hP_fix.symm
  have h1U'_inv : (1 + U') * (1 + U')⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + U') (Iff.mp (isUnit_iff_isUnit_det _) h1U'_unit)
  have h1U'_inv' : (1 + U')⁻¹ * (1 + U') = 1 :=
    Matrix.nonsing_inv_mul (1 + U') (Iff.mp (isUnit_iff_isUnit_det _) h1U'_unit)
  have h1U'_inv_P : (1 + U')⁻¹ * P = (1 / 2 : ℂ) • P := by
    have h1 : (1 + U') * P = (2 : ℂ) • P := by
      rw [Matrix.add_mul, Matrix.one_mul, hU'P, two_smul]
    have h2 := congrArg (fun M ↦ (1 / 2 : ℂ) • ((1 + U')⁻¹ * M)) h1
    rw [← Matrix.mul_assoc, h1U'_inv', Matrix.one_mul, Matrix.mul_smul, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h2
    exact h2.symm
  have hP_1U'_inv : P * (1 + U')⁻¹ = (1 / 2 : ℂ) • P := by
    have h1 : P * (1 + U') = (2 : ℂ) • P := by
      rw [Matrix.mul_add, Matrix.mul_one, hPU', two_smul]
    have h2 := congrArg (fun M ↦ (1 / 2 : ℂ) • (M * (1 + U')⁻¹)) h1
    rw [Matrix.mul_assoc, h1U'_inv, Matrix.mul_one, Matrix.smul_mul, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h2
    exact h2.symm
  let H : Matrix k k ℂ := Complex.I • ((1 - U') * (1 + U')⁻¹)
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian]
    have hkey : (1 + U')ᴴ * Hᴴ * (1 + U') = (1 + U')ᴴ * H * (1 + U') := by
      dsimp [H]
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_I, conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      have hid : (1 + U')ᴴ * (1 + U')⁻¹ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, h1U'_inv', conjTranspose_one]
      have hlhs : (1 + U')ᴴ * ((1 + U')⁻¹ᴴ * (1 - U'ᴴ)) * (1 + U') = (1 - U'ᴴ) * (1 + U') := by
        rw [← Matrix.mul_assoc, hid, Matrix.one_mul]
      have hrhs : (1 + U')ᴴ * ((1 - U') * (1 + U')⁻¹) * (1 + U') = (1 + U'ᴴ) * (1 - U') := by
        rw [Matrix.mul_assoc ((1 + U')ᴴ), Matrix.mul_assoc (1 - U'), h1U'_inv',
          Matrix.mul_one, conjTranspose_add, conjTranspose_one]
      rw [hlhs, hrhs]
      have hanti : (1 - U'ᴴ) * (1 + U') = -((1 + U'ᴴ) * (1 - U')) := by
        calc (1 - U'ᴴ) * (1 + U') = 1 - U'ᴴ + U' - U'ᴴ * U' := by noncomm_ring
          _ = -(1 + U'ᴴ - U' - U'ᴴ * U') := by rw [hU'_unit2]; noncomm_ring
          _ = -((1 + U'ᴴ) * (1 - U')) := by noncomm_ring
      rw [hanti, smul_neg, ← neg_smul, neg_neg]
    have hidL : (1 + U')⁻¹ᴴ * (1 + U')ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1U'_inv, conjTranspose_one]
    calc Hᴴ = ((1 + U')⁻¹ᴴ * (1 + U')ᴴ) * Hᴴ * ((1 + U') * (1 + U')⁻¹) := by
          rw [hidL, h1U'_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (1 + U')⁻¹ᴴ * ((1 + U')ᴴ * Hᴴ * (1 + U')) * (1 + U')⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (1 + U')⁻¹ᴴ * ((1 + U')ᴴ * H * (1 + U')) * (1 + U')⁻¹ := by rw [hkey]
      _ = H := by
          simp only [← Matrix.mul_assoc, hidL, Matrix.one_mul]
          rw [Matrix.mul_assoc, h1U'_inv, Matrix.mul_one]
  have hHP : H * P = P * H := by
    dsimp [H]
    have h1 : (1 - U') * P = P * (1 - U') := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hU'P, hPU']
    have hcomm : (1 - U') * (1 + U')⁻¹ = (1 + U')⁻¹ * (1 - U') := by
      have h1m : 1 - U' = (2 : ℂ) • 1 - (1 + U') := by rw [two_smul]; abel
      rw [h1m, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, h1U'_inv, h1U'_inv']
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (1 - U'), h1U'_inv_P,
      Matrix.mul_smul, h1, ← Matrix.smul_mul, ← hP_1U'_inv, Matrix.mul_assoc, hcomm]
  have hV₁H : V₁ℂ * (-Complex.I • H) = Fℂ * (1 - P) := by
    have hIH : -Complex.I • H = (1 - U') * (1 + U')⁻¹ := by
      dsimp [H]; rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hV₁U' : V₁ℂ * (1 - U') = Fℂ * (1 + U' - (2 : ℂ) • P) := by
      calc V₁ℂ * (1 - U') = V₁ℂ * (1 - U) - (2 : ℂ) • (V₁ℂ * P) := by
            dsimp [U']; rw [sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.mul_smul]
        _ = Fℂ * (1 + U' - (2 : ℂ) • P) := by
            rw [hV₁P, smul_zero, sub_zero, hrel]; dsimp [U']
            rw [← add_assoc, add_sub_cancel_right]
    rw [hIH, ← Matrix.mul_assoc, hV₁U', Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
      h1U'_inv, hP_1U'_inv, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
  obtain ⟨b, ω, hHb_all⟩ :
      ∃ (b : OrthonormalBasis k ℂ (EuclideanSpace ℂ k)) (ω : k → ℝ),
        ∀ j : k, H.toEuclideanLin (b j) = (-(ω j : ℂ)) • b j :=
    ⟨hH_herm.eigenvectorBasis, fun j ↦ -hH_herm.eigenvalues j, fun j ↦ by
      apply WithLp.ofLp_injective 2
      simpa [toEuclideanLin, toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
        hH_herm.mulVec_eigenvectorBasis j⟩
  have hY₀_eig : ∀ j : k, (Y₀ℂ * (1 - P)).toEuclideanLin (b j) =
      (freqResponseMatrix A B C D (ω j)).toEuclideanLin ((V₂ℂ * (1 - P)).toEuclideanLin (b j)) := by
    intro j; let w : EuclideanSpace ℂ k := (1 - P).toEuclideanLin (b j)
    have hw_idem : (1 - P).toEuclideanLin w = w := by
      rw [← brl_mul_toEuclideanLin_apply]
      have h1P : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hP_idem]; abel
      rw [h1P]
    have hHw : (-Complex.I • H).toEuclideanLin w = (Complex.I * (ω j : ℂ)) • w := by
      have hcomm_w : H.toEuclideanLin w = (1 - P).toEuclideanLin (H.toEuclideanLin (b j)) := by
        dsimp [w]; rw [← brl_mul_toEuclideanLin_apply, ← brl_mul_toEuclideanLin_apply,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hHP]
      have hsmul_lin : (-Complex.I • H).toEuclideanLin w = -Complex.I • H.toEuclideanLin w := by
        apply WithLp.ofLp_injective 2; simp [toEuclideanLin, toLpLin_apply]
      rw [hsmul_lin, hcomm_w, hHb_all j, map_smul, smul_smul]; congr 1; ring
    have hV₁w : (Complex.I * (ω j : ℂ)) • (V₁ℂ.toEuclideanLin w) =
        Aℂ.toEuclideanLin (V₁ℂ.toEuclideanLin w) + Bℂ.toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
      calc (Complex.I * (ω j : ℂ)) • (V₁ℂ.toEuclideanLin w)
          = V₁ℂ.toEuclideanLin ((-Complex.I • H).toEuclideanLin w) := by rw [hHw, map_smul]
        _ = (V₁ℂ * (-Complex.I • H)).toEuclideanLin w := (brl_mul_toEuclideanLin_apply _ _ _).symm
        _ = Fℂ.toEuclideanLin w := by rw [hV₁H, brl_mul_toEuclideanLin_apply, hw_idem]
        _ = Aℂ.toEuclideanLin (V₁ℂ.toEuclideanLin w) +
              Bℂ.toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
            apply WithLp.ofLp_injective 2
            simp [hFℂ_def, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
    let s : ℂ := Complex.I * (ω j : ℂ)
    have hinv : (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * (s • (1 : Matrix n n ℂ) - Aℂ) = 1 :=
      Matrix.nonsing_inv_mul (s • (1 : Matrix n n ℂ) - Aℂ) (Iff.mp (isUnit_iff_isUnit_det _)
        (isUnit_sub_map_of_isHurwitzStable hA (s := s) (by simp [s])))
    have hstate : (s • (1 : Matrix n n ℂ) - Aℂ).toEuclideanLin (V₁ℂ.toEuclideanLin w) =
        Bℂ.toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
      have h1 : (s • (1 : Matrix n n ℂ) - Aℂ).toEuclideanLin (V₁ℂ.toEuclideanLin w) =
          s • (V₁ℂ.toEuclideanLin w) - Aℂ.toEuclideanLin (V₁ℂ.toEuclideanLin w) := by
        apply WithLp.ofLp_injective 2
        simp [toEuclideanLin, toLpLin_apply]
      rw [h1]; dsimp [s]; rw [hV₁w, add_sub_cancel_left]
    have hV₁_sol : V₁ℂ.toEuclideanLin w =
        ((s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ).toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
      calc V₁ℂ.toEuclideanLin w
          = ((s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * (s • (1 : Matrix n n ℂ) - Aℂ)).toEuclideanLin
              (V₁ℂ.toEuclideanLin w) := by
              rw [hinv]; apply WithLp.ofLp_injective 2; simp [toEuclideanLin, toLpLin_apply]
        _ = ((s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ).toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
              rw [brl_mul_toEuclideanLin_apply, hstate, ← brl_mul_toEuclideanLin_apply]
    rw [brl_mul_toEuclideanLin_apply, brl_mul_toEuclideanLin_apply]
    change Y₀ℂ.toEuclideanLin w =
      (freqResponseMatrix A B C D (ω j)).toEuclideanLin (V₂ℂ.toEuclideanLin w)
    have hlhs : Y₀ℂ.toEuclideanLin w =
        Cℂ.toEuclideanLin (V₁ℂ.toEuclideanLin w) + Dℂ.toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
      apply WithLp.ofLp_injective 2
      simp [hY₀ℂ_def, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
    have hrhs : (freqResponseMatrix A B C D (ω j)).toEuclideanLin (V₂ℂ.toEuclideanLin w) =
        Cℂ.toEuclideanLin (((s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ).toEuclideanLin
          (V₂ℂ.toEuclideanLin w)) + Dℂ.toEuclideanLin (V₂ℂ.toEuclideanLin w) := by
      apply WithLp.ofLp_injective 2
      simp [freqResponseMatrix_def, transferMatrix_def, toEuclideanLin, toLpLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, s, Aℂ, Bℂ, Cℂ, Dℂ]
    rw [hlhs, hrhs, hV₁_sol]
  have hpart1 : ((Y₀ℂ * P) * (Y₀ℂ * P)ᴴ).trace.re ≤
      (γ - δ) ^ 2 * ((V₂ℂ * P) * (V₂ℂ * P)ᴴ).trace.re := by
    have hY₀P : Y₀ℂ * P = Dℂ * (V₂ℂ * P) := by
      rw [hY₀ℂ_def, Matrix.add_mul, Matrix.mul_assoc, hV₁P, Matrix.mul_zero, zero_add,
        Matrix.mul_assoc]
    rw [hY₀P]
    have hD_norm : ‖Dℂ‖ ≤ γ - δ := (l2_opNorm_map_complex D).le.trans hD_le
    have htr_nn : 0 ≤ ((V₂ℂ * P) * (V₂ℂ * P)ᴴ).trace.re := by
      rw [frobenius_sq_eq_sum_onb _ b]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith [frobenius_sq_mul_le_l2_opNorm_sq_mul Dℂ (V₂ℂ * P),
      pow_le_pow_left₀ (norm_nonneg _) hD_norm 2]
  have hpart2 : ((Y₀ℂ * (1 - P)) * (Y₀ℂ * (1 - P))ᴴ).trace.re ≤
      (γ - δ) ^ 2 * ((V₂ℂ * (1 - P)) * (V₂ℂ * (1 - P))ᴴ).trace.re := by
    rw [frobenius_sq_eq_sum_onb (Y₀ℂ * (1 - P)) b, frobenius_sq_eq_sum_onb (V₂ℂ * (1 - P)) b,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [hY₀_eig j]
    have hMj_le := hω_bound (ω j)
    generalize freqResponseMatrix A B C D (ω j) = Mj at hMj_le ⊢
    generalize (V₂ℂ * (1 - P)).toEuclideanLin (b j) = yj
    exact norm_toEuclideanLin_sq_le_of_norm_le Mj hMj_le yj
  have hY₀_tr_eq := trace_map_mul_conjTranspose_re Y₀
  have hV₂_tr_eq := trace_map_mul_conjTranspose_re V₂
  have hsplitY := frobenius_sq_split_proj Y₀ℂ P hP_herm hP_idem
  have hsplitV := frobenius_sq_split_proj V₂ℂ P hP_herm hP_idem
  have hγ_lt : (γ - δ) ^ 2 < γ ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  nlinarith

/-- **Strict Continuous-Time Bounded Real Lemma (necessity, `(i) → (ii)`)**: if `A` is Hurwitz
stable and `∃ δ ∈ Set.Ioo 0 γ, ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ γ - δ`, then there
exists `X : Matrix n n ℝ` such that `X.PosDef` and `(-brlMatrix A B C D γ X).PosDef`. -/
theorem exists_posDef_brlMatrix_of_isHurwitzStable_of_freqResponse_bound
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {γ : ℝ} (hA : A.IsHurwitzStable)
    (hbound : ∃ δ ∈ Set.Ioo 0 γ, ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ γ - δ) :
    ∃ X : Matrix n n ℝ, X.PosDef ∧ (-brlMatrix A B C D γ X).PosDef := by
  classical
  obtain ⟨δ, ⟨hδ₀, hδγ⟩, hω_bound⟩ := hbound
  have hD_le : ‖D‖ ≤ γ - δ := l2_opNorm_feedthrough_le_of_forall_freqResponse_le A B C D hω_bound
  by_cases hn : IsEmpty n
  · refine ⟨0, ?_, ?_⟩
    · rw [posDef_iff_dotProduct_mulVec]
      exact ⟨isHermitian_zero, fun x hx ↦ False.elim (hx (funext fun i ↦ hn.elim i))⟩
    · have hD_pos : (γ ^ 2 • (1 : Matrix m m ℝ) - Dᵀ * D).PosDef := by
        refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
        · rw [isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
            transpose_one, transpose_mul, transpose_transpose]
        · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          let u : EuclideanSpace ℝ m := WithLp.toLp 2 y
          have hu_pos : 0 < ‖u‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hy (congrArg WithLp.ofLp h))
          have hy_sq : y ⬝ᵥ y = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [u, Real.norm_eq_abs, dotProduct, sq, _root_.abs_mul_abs_self]
          have hDy_sq : y ⬝ᵥ ((Dᵀ * D) *ᵥ y) = ‖D.toEuclideanLin u‖ ^ 2 := by
            simpa [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, dotProduct, mul_comm] using
              brl_inner_transpose_mul_self_toEuclideanLin D u
          have hDu_le : ‖D.toEuclideanLin u‖ ^ 2 ≤ (γ - δ) ^ 2 * ‖u‖ ^ 2 := by
            have hle :=
              (brl_norm_toEuclideanLin_le D u).trans
                (mul_le_mul_of_nonneg_right hD_le (norm_nonneg u))
            calc ‖D.toEuclideanLin u‖ ^ 2 ≤ ((γ - δ) * ‖u‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = (γ - δ) ^ 2 * ‖u‖ ^ 2 := by ring
          have hγ_lt : (γ - δ) ^ 2 < γ ^ 2 := sq_lt_sq' (by linarith) (by linarith)
          rw [hy_sq, hDy_sq]; nlinarith
      refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
      · rw [isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, transpose_neg, brlMatrix_def, fromBlocks_transpose,
          transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose]
        congr 1; ext (i | i) (j | j) <;> first | exact hn.elim i | exact hn.elim j | rfl
      · rw [star_trivial]
        have hy_ne : (fun j : m ↦ z (Sum.inr j)) ≠ 0 := fun h0 ↦ by
          apply hz; ext (i | j); exacts [hn.elim i, congrFun h0 j]
        have hpos := hD_pos.dotProduct_mulVec_pos hy_ne; rw [star_trivial] at hpos
        have heq : z ⬝ᵥ ((-brlMatrix A B C D γ 0) *ᵥ z) = (fun j ↦ z (Sum.inr j)) ⬝ᵥ
            ((γ ^ 2 • (1 : Matrix m m ℝ) - Dᵀ * D) *ᵥ fun j ↦ z (Sum.inr j)) := by
          simp only [brlMatrix_def, Fintype.sum_sum_type, dotProduct, mulVec,
            fromBlocks_apply₂₂, Matrix.neg_apply,
            Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
        rw [heq]; exact hpos
  rw [not_isEmpty_iff] at hn
  let E := selfAdjoint (Matrix (n ⊕ m) (n ⊕ m) ℝ)
  let Pset : Set E := {M : E | (M : Matrix (n ⊕ m) (n ⊕ m) ℝ).PosDef}
  have hP_open : IsOpen Pset := isOpen_setOfPred_posDef_selfAdjoint
  have hP_conv : Convex ℝ Pset := fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ by
    change (a • (M₁ : Matrix (n ⊕ m) (n ⊕ m) ℝ) + b • (M₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosDef
    exact TauCeti.convex_setOfPred_posDef hM₁ hM₂ ha hb hab
  let M₀ : E := ⟨-brlMatrix A B C D γ 0, by
    change IsSelfAdjoint (-brlMatrix A B C D γ 0)
    rw [isSelfAdjoint_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_neg, brlMatrix_def, fromBlocks_transpose]
    congr 1; congr 1
    · rw [transpose_add, transpose_add, transpose_mul, transpose_mul, transpose_mul,
        transpose_zero, transpose_transpose]; abel
    · rw [transpose_add, transpose_mul, transpose_mul, transpose_zero, transpose_transpose,
        transpose_transpose]
    · rw [transpose_add, transpose_mul, transpose_mul, transpose_zero, transpose_transpose]
    · rw [transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose]⟩
  let L : selfAdjoint (Matrix n n ℝ) →ₗ[ℝ] E :=
    { toFun := fun X ↦
        ⟨fromBlocks ((X : Matrix n n ℝ) * A + Aᵀ * (X : Matrix n n ℝ))
          ((X : Matrix n n ℝ) * B) (Bᵀ * (X : Matrix n n ℝ)) 0, by
          have hX_symm : (X : Matrix n n ℝ)ᵀ = (X : Matrix n n ℝ) :=
            isHermitian_iff_isSelfAdjoint.mp X.prop
          change IsSelfAdjoint
            (fromBlocks ((X : Matrix n n ℝ) * A + Aᵀ * (X : Matrix n n ℝ))
              ((X : Matrix n n ℝ) * B) (Bᵀ * (X : Matrix n n ℝ)) 0)
          have h11 : ((X : Matrix n n ℝ) * A + Aᵀ * (X : Matrix n n ℝ))ᵀ =
              (X : Matrix n n ℝ) * A + Aᵀ * (X : Matrix n n ℝ) := by
            rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hX_symm, add_comm]
          have h12 : ((X : Matrix n n ℝ) * B)ᵀ = Bᵀ * (X : Matrix n n ℝ) := by
            rw [transpose_mul, hX_symm]
          have h21 : (Bᵀ * (X : Matrix n n ℝ))ᵀ = (X : Matrix n n ℝ) * B := by
            rw [transpose_mul, transpose_transpose, hX_symm]
          rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
            fromBlocks_transpose, h11, h12, h21, transpose_zero]⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        change fromBlocks _ _ _ _ = fromBlocks _ _ _ _ + fromBlocks _ _ _ _
        ext (i | i) (j | j) <;> simp [Matrix.add_mul, Matrix.mul_add, add_add_add_comm])
      map_smul' := fun r X ↦ Subtype.ext (by
        change fromBlocks _ _ _ _ = r • fromBlocks _ _ _ _
        ext (i | i) (j | j) <;> simp [Matrix.smul_mul, Matrix.mul_smul]; ring) }
  let Mset : Set E := Set.range (fun X : selfAdjoint (Matrix n n ℝ) ↦ M₀ - L X)
  have hM_conv : Convex ℝ Mset := by
    rintro _ ⟨X₁, rfl⟩ _ ⟨X₂, rfl⟩ a b ha hb hab; refine ⟨a • X₁ + b • X₂, ?_⟩
    dsimp only; rw [map_add, map_smul, map_smul]
    calc M₀ - (a • L X₁ + b • L X₂) = (a + b) • M₀ - (a • L X₁ + b • L X₂) := by rw [hab, one_smul]
      _ = a • (M₀ - L X₁) + b • (M₀ - L X₂) := by module
  by_cases hdisj : Disjoint Pset Mset
  · exfalso
    obtain ⟨f, u, hfP, hfM⟩ := geometric_hahn_banach_open hP_conv hP_open hM_conv hdisj
    have h1_mem : (1 : E) ∈ Pset := PosDef.one
    have hu_nn : 0 ≤ u := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (|f 1| / ε)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      let t : ℝ := 1 / ((k : ℝ) + 1); have ht_pos : 0 < t := one_div_pos.mpr hk1
      have ht1_mem : t • (1 : E) ∈ Pset := by
        change (t • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosDef; exact PosDef.one.smul ht_pos
      have hlt : t * f 1 < u := by simpa [map_smul, smul_eq_mul] using hfP (t • (1 : E)) ht1_mem
      have h1 : |f 1| ≤ ε * ((k : ℝ) + 1) := by nlinarith [(div_le_iff₀ hε).mp (le_of_lt hk)]
      have h2 : |t * f 1| ≤ ε := by
        rw [abs_mul, abs_of_pos ht_pos]; dsimp [t]
        rw [one_div, inv_mul_le_iff₀ hk1]; linarith only [h1]
      linarith only [hlt, h2, neg_abs_le (t * f 1)]
    have hfP_nonpos : ∀ P ∈ Pset, f P ≤ 0 := fun P hP ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (u / ε); have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkP : (((k : ℝ) + 1) • P) ∈ Pset := by
        change (((k : ℝ) + 1) • (P : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosDef; exact hP.smul hk1
      have hlt : ((k : ℝ) + 1) * f P < u := by
        simpa [map_smul, smul_eq_mul] using hfP (((k : ℝ) + 1) • P) hkP
      have hu_le : u ≤ ε * ((k : ℝ) + 1) := by nlinarith [(div_le_iff₀ hε).mp (le_of_lt hk)]
      nlinarith only [hlt, hu_le, hε, hk1]
    have hfL_zero : ∀ X : selfAdjoint (Matrix n n ℝ), f (L X) = 0 := fun X ↦ by
      have hbound_r : ∀ r : ℝ, r * f (L X) ≤ f M₀ - u := fun r ↦ by
        have hle := hfM (M₀ - L (r • X)) ⟨r • X, rfl⟩
        rw [map_smul] at hle
        have hle' : u ≤ f M₀ - r * f (L X) := by simpa [smul_eq_mul] using hle
        linarith only [hle']
      by_contra hne; rcases lt_trichotomy (f (L X)) 0 with hlt | heq | hgt
      · have h := hbound_r ((f M₀ - u + 1) / f (L X)); rw [div_mul_cancel₀ _ hne] at h
        linarith only [h]
      · exact hne heq
      · have h := hbound_r ((f M₀ - u + 1) / f (L X)); rw [div_mul_cancel₀ _ hne] at h
        linarith only [h]
    have hfM₀_ge : u ≤ f M₀ := hfM M₀ ⟨0, by dsimp only; rw [map_zero, sub_zero]⟩
    let Z : E := selfAdjointSymmBilin f
    let W : Matrix (n ⊕ m) (n ⊕ m) ℝ := -(Z : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    have hZ_symm : (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ)ᵀ = (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) :=
      isHermitian_iff_isSelfAdjoint.mp Z.prop
    have hW_symm : W.IsSymm := by unfold Matrix.IsSymm W; rw [transpose_neg, hZ_symm]
    have hW_psd : W.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_iff_isSelfAdjoint.mpr hW_symm, fun v ↦ ?_⟩; rw [star_trivial]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let c_tr : ℝ := |(Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace| + 1
      have hc_tr : 0 < c_tr := by positivity
      obtain ⟨k, hk⟩ := exists_nat_gt (c_tr / ε); have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      let t : ℝ := 1 / ((k : ℝ) + 1); have ht_pos : 0 < t := one_div_pos.mpr hk1
      let Pt : E := ⟨t • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + Matrix.vecMulVec v v, by
        change IsSelfAdjoint (t • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + Matrix.vecMulVec v v)
        rw [isSelfAdjoint_iff, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
          transpose_one, transpose_vecMulVec]⟩
      have hPt_mem : Pt ∈ Pset := by
        change (Pt : Matrix (n ⊕ m) (n ⊕ m) ℝ).PosDef; dsimp [Pt]
        refine (PosDef.one.smul ht_pos).add_posSemidef ?_
        rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
        · rw [isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]
        · rw [star_trivial]
          have hvv : x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) * (x ⬝ᵥ v) := by
            simp only [Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hvv]; exact mul_self_nonneg _
      have hfPt := hfP_nonpos Pt hPt_mem; rw [strongDual_selfAdjoint_eq_trace_mul] at hfPt
      have htr_expand :
          ((Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) * (Pt : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace =
            t * (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace - v ⬝ᵥ (W *ᵥ v) := by
        dsimp [Pt, W]
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg, sub_neg_eq_add]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hZij : (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) j i =
            (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) i j := by simpa using congrFun (congrFun hZ_symm i) j
        rw [hZij]; ring
      rw [htr_expand] at hfPt
      have h1 : c_tr ≤ ε * ((k : ℝ) + 1) := by nlinarith [(div_le_iff₀ hε).mp (le_of_lt hk)]
      have habs_le : |(Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace| ≤ ε * ((k : ℝ) + 1) := by
        dsimp [c_tr] at h1; linarith only [h1]
      have ht_bound : t * |(Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace| ≤ ε :=
        (mul_le_mul_of_nonneg_left habs_le ht_pos.le).trans_eq (by dsimp [t]; field_simp)
      have habs : |t * (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace| ≤ ε := by
        rwa [abs_mul, abs_of_pos ht_pos]
      linarith only [hfPt, habs, neg_abs_le (t * (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ).trace)]
    have hW_ne : W ≠ 0 := by
      intro hW0
      have hZ0 : (Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) = 0 := by
        ext i j; have h := congrFun (congrFun hW0 i) j
        simp only [W, Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero] at h; exact h
      have hf0 : ∀ M : E, f M = 0 := fun M ↦ by
        rw [strongDual_selfAdjoint_eq_trace_mul]
        change ((Z : Matrix (n ⊕ m) (n ⊕ m) ℝ) * (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace = 0
        rw [hZ0]; simp
      have h1_lt := hfP 1 h1_mem; rw [hf0 1] at h1_lt; rw [hf0 M₀] at hfM₀_ge
      linarith only [h1_lt, hfM₀_ge]
    let e_nm := Fintype.equivFin (n ⊕ m)
    obtain ⟨L_w, -, -, hLw⟩ :=
      (hW_psd.submatrix e_nm.symm).exists_isLowerTriangular_mul_transpose_self
    let V : Matrix (n ⊕ m) (n ⊕ m) ℝ := L_w.submatrix e_nm e_nm
    have hW_VVT : W = V * Vᵀ := by
      have hmul : V * Vᵀ = (L_w * L_wᵀ).submatrix e_nm e_nm := by
        dsimp [V]; rw [transpose_submatrix, ← submatrix_mul_equiv L_w L_wᵀ e_nm e_nm e_nm]
      rw [hmul, ← hLw]; ext i j; simp
    let V₁ : Matrix n (n ⊕ m) ℝ := V.submatrix Sum.inl id
    let V₂ : Matrix m (n ⊕ m) ℝ := V.submatrix Sum.inr id
    have h11 : ∀ i j : n, W (Sum.inl i) (Sum.inl j) = (V₁ * V₁ᵀ) i j := fun i j ↦ by
      rw [hW_VVT]; simp [V₁, Matrix.mul_apply, Fintype.sum_sum_type]
    have h12 : ∀ i : n, ∀ j : m, W (Sum.inl i) (Sum.inr j) = (V₁ * V₂ᵀ) i j := fun i j ↦ by
      rw [hW_VVT]; simp [V₁, V₂, Matrix.mul_apply, Fintype.sum_sum_type]
    have h21 : ∀ i : m, ∀ j : n, W (Sum.inr i) (Sum.inl j) = (V₂ * V₁ᵀ) i j := fun i j ↦ by
      rw [hW_VVT]; simp [V₁, V₂, Matrix.mul_apply, Fintype.sum_sum_type]
    have h22 : ∀ i j : m, W (Sum.inr i) (Sum.inr j) = (V₂ * V₂ᵀ) i j := fun i j ↦ by
      rw [hW_VVT]; simp [V₂, Matrix.mul_apply, Fintype.sum_sum_type]
    have hW_blocks : W = fromBlocks (V₁ * V₁ᵀ) (V₁ * V₂ᵀ) (V₂ * V₁ᵀ) (V₂ * V₂ᵀ) := by
      ext (i | i) (j | j) <;> simp [h11, h12, h21, h22]
    let F : Matrix n (n ⊕ m) ℝ := A * V₁ + B * V₂
    have hlyap_F : F * V₁ᵀ + V₁ * Fᵀ = 0 := by
      let S : Matrix n n ℝ := F * V₁ᵀ + V₁ * Fᵀ
      have hS_symm : S.IsSymm := by
        unfold Matrix.IsSymm S
        rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
          add_comm]
      let SX : selfAdjoint (Matrix n n ℝ) := ⟨S, isHermitian_iff_isSelfAdjoint.mpr hS_symm⟩
      have htr0 := hfL_zero SX; rw [strongDual_selfAdjoint_eq_trace_mul] at htr0
      have htrS : (S * S).trace = 0 := by
        have hW_tr : (W * (L SX : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace = 0 := by
          dsimp [W]; rw [Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero]; exact htr0
        have hcalc : (W * (L SX : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace = (S * S).trace := by
          have htr_fb : ∀ (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n m ℝ)
              (P₂₁ : Matrix m n ℝ) (P₂₂ : Matrix m m ℝ),
              (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂).trace = P₁₁.trace + P₂₂.trace := fun _ _ _ _ ↦ by
            simp [Matrix.trace, Fintype.sum_sum_type]
          rw [hW_blocks]
          change (fromBlocks (V₁ * V₁ᵀ) (V₁ * V₂ᵀ) (V₂ * V₁ᵀ) (V₂ * V₂ᵀ) *
            fromBlocks (S * A + Aᵀ * S) (S * B) (Bᵀ * S) 0).trace = (S * S).trace
          rw [Matrix.fromBlocks_multiply, htr_fb, Matrix.mul_zero, add_zero, Matrix.trace_add]
          have ht1 : ((V₁ * V₁ᵀ) * (S * A + Aᵀ * S)).trace =
              (S * (A * V₁ * V₁ᵀ + V₁ * V₁ᵀ * Aᵀ)).trace := by
            rw [Matrix.trace_mul_comm (V₁ * V₁ᵀ) (S * A + Aᵀ * S), Matrix.add_mul, Matrix.trace_add,
              Matrix.mul_assoc Aᵀ S (V₁ * V₁ᵀ), Matrix.trace_mul_comm Aᵀ (S * (V₁ * V₁ᵀ)),
              ← Matrix.trace_add]
            congr 1; simp only [Matrix.mul_add, Matrix.mul_assoc]
          have ht2 : ((V₁ * V₂ᵀ) * (Bᵀ * S)).trace = (S * (V₁ * (B * V₂)ᵀ)).trace := by
            rw [Matrix.trace_mul_comm (V₁ * V₂ᵀ) (Bᵀ * S), ← Matrix.mul_assoc (Bᵀ * S) V₁ V₂ᵀ,
              Matrix.mul_assoc Bᵀ S V₁, Matrix.mul_assoc Bᵀ (S * V₁) V₂ᵀ,
              Matrix.trace_mul_comm Bᵀ (S * V₁ * V₂ᵀ)]
            congr 1; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          have ht3 : ((V₂ * V₁ᵀ) * (S * B)).trace = (S * (B * V₂ * V₁ᵀ)).trace := by
            rw [Matrix.trace_mul_comm (V₂ * V₁ᵀ) (S * B)]; congr 1; simp only [Matrix.mul_assoc]
          rw [ht1, ht2, ht3, ← Matrix.trace_add, ← Matrix.trace_add]
          congr 1; dsimp [S, F]; rw [Matrix.transpose_add, Matrix.transpose_mul]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        linarith only [hW_tr, hcalc]
      ext i j
      have hsum_sq : ∑ a : n, ∑ b : n, S a b ^ 2 = 0 := by
        have htr_eq : (S * S).trace = ∑ a : n, ∑ b : n, S a b ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hba : S b a = S a b := by simpa using congrFun (congrFun hS_symm a) b
          rw [hba, sq]
        linarith only [htrS, htr_eq]
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum_sq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j))
    have hV₂_ne : V₂ ≠ 0 := by
      intro hV₂0
      have hlyap1 : A * (V₁ * V₁ᵀ) + (V₁ * V₁ᵀ) * Aᵀ = 0 := by
        have h := hlyap_F; dsimp [F] at h; rw [hV₂0, Matrix.mul_zero, add_zero] at h
        simpa only [Matrix.mul_assoc, Matrix.transpose_mul] using h
      have hV₁V₁ : V₁ * V₁ᵀ = 0 := hA.eq_zero_of_mul_add_mul_transpose_eq_zero hlyap1
      have hV₁0 : V₁ = 0 := by
        ext i k; have hdiag : (V₁ * V₁ᵀ) i i = 0 := congrFun (congrFun hV₁V₁ i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hdiag
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
          mul_self_nonneg _).mp hdiag k (Finset.mem_univ k))
      apply hW_ne; ext (i | i) (j | j) <;> simp [h11, h12, h21, h22, hV₁0, hV₂0]
    have hV₂_tr_pos : 0 < (V₂ * V₂ᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      obtain ⟨i₀, k₀, hik₀⟩ : ∃ i k, V₂ i k ≠ 0 := by
        by_contra hall; push Not at hall; exact hV₂_ne (Matrix.ext hall)
      refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
          ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hik₀⟩⟩
    have hWM₀ : (W * (M₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace ≤ 0 := by
      have htr0 := hfM₀_ge; rw [strongDual_selfAdjoint_eq_trace_mul] at htr0
      dsimp [W]; rw [Matrix.neg_mul, Matrix.trace_neg]; linarith only [hu_nn, htr0]
    have hY₀_ge : γ ^ 2 * (V₂ * V₂ᵀ).trace ≤ ((C * V₁ + D * V₂) * (C * V₁ + D * V₂)ᵀ).trace := by
      have hM₀_val : (M₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
          fromBlocks (-(Cᵀ * C)) (-(Cᵀ * D)) (-(Dᵀ * C)) (γ ^ 2 • 1 - Dᵀ * D) := by
        dsimp [M₀]; rw [brlMatrix_def]; ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]
      have hcalc : (W * (M₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ)).trace =
          γ ^ 2 * (V₂ * V₂ᵀ).trace - ((C * V₁ + D * V₂) * (C * V₁ + D * V₂)ᵀ).trace := by
        have htr_fb : ∀ (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n m ℝ)
            (P₂₁ : Matrix m n ℝ) (P₂₂ : Matrix m m ℝ),
            (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂).trace = P₁₁.trace + P₂₂.trace := fun _ _ _ _ ↦ by
          simp [Matrix.trace, Fintype.sum_sum_type]
        rw [hW_blocks, hM₀_val, Matrix.fromBlocks_multiply, htr_fb,
          Matrix.trace_add, Matrix.trace_add]
        have ht1 : ((V₁ * V₁ᵀ) * (-(Cᵀ * C))).trace = -((C * V₁ * V₁ᵀ) * Cᵀ).trace := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm (V₁ * V₁ᵀ) (Cᵀ * C),
            Matrix.mul_assoc Cᵀ C (V₁ * V₁ᵀ), Matrix.trace_mul_comm Cᵀ (C * (V₁ * V₁ᵀ)),
            Matrix.mul_assoc C V₁ V₁ᵀ]
        have ht2 : ((V₁ * V₂ᵀ) * (-(Dᵀ * C))).trace = -((C * V₁ * V₂ᵀ) * Dᵀ).trace := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm (V₁ * V₂ᵀ) (Dᵀ * C),
            Matrix.mul_assoc Dᵀ C (V₁ * V₂ᵀ), Matrix.trace_mul_comm Dᵀ (C * (V₁ * V₂ᵀ)),
            Matrix.mul_assoc C V₁ V₂ᵀ]
        have ht3 : ((V₂ * V₁ᵀ) * (-(Cᵀ * D))).trace = -((D * V₂ * V₁ᵀ) * Cᵀ).trace := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm (V₂ * V₁ᵀ) (Cᵀ * D),
            Matrix.mul_assoc Cᵀ D (V₂ * V₁ᵀ), Matrix.trace_mul_comm Cᵀ (D * (V₂ * V₁ᵀ)),
            Matrix.mul_assoc D V₂ V₁ᵀ]
        have ht4 : ((V₂ * V₂ᵀ) * (γ ^ 2 • 1 - Dᵀ * D)).trace =
            γ ^ 2 * (V₂ * V₂ᵀ).trace - ((D * V₂ * V₂ᵀ) * Dᵀ).trace := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
            smul_eq_mul, Matrix.trace_mul_comm (V₂ * V₂ᵀ) (Dᵀ * D),
            Matrix.mul_assoc Dᵀ D (V₂ * V₂ᵀ), Matrix.trace_mul_comm Dᵀ (D * (V₂ * V₂ᵀ)),
            Matrix.mul_assoc D V₂ V₂ᵀ]
        rw [ht1, ht2, ht3, ht4]
        have hprod : ((C * V₁ + D * V₂) * (C * V₁ + D * V₂)ᵀ).trace =
            ((C * V₁ * V₁ᵀ) * Cᵀ + (C * V₁ * V₂ᵀ) * Dᵀ +
              (D * V₂ * V₁ᵀ) * Cᵀ + (D * V₂ * V₂ᵀ) * Dᵀ).trace := by
          congr 1; rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        rw [hprod, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]; ring
      linarith only [hWM₀, hcalc]
    exact kyp_cayley_contradiction hA B C D hδ₀ hδγ hω_bound hD_le V₁ V₂ hV₂_tr_pos hlyap_F hY₀_ge
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨Y, hYP, X, hXM⟩ := hdisj
    have hBRL_X : (-brlMatrix A B C D γ (X : Matrix n n ℝ)).PosDef := by
      have hY_eq : (Y : Matrix (n ⊕ m) (n ⊕ m) ℝ) = -brlMatrix A B C D γ (X : Matrix n n ℝ) := by
        rw [congrArg Subtype.val hXM.symm]; dsimp [M₀, L]
        ext (i | i) (j | j) <;>
          simp only [brlMatrix_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, Matrix.zero_apply, Matrix.zero_mul, Matrix.mul_zero,
            zero_add, add_zero] <;>
          abel_nf
      rwa [← hY_eq]
    have hX_symm : (X : Matrix n n ℝ).IsSymm := isHermitian_iff_isSelfAdjoint.mp X.prop
    exact ⟨X, posDef_of_isHurwitzStable_of_neg_transpose_lyapunov_posDef hA
      (neg_topLeft_posDef_of_neg_brlMatrix_posDef (m := m) hX_symm hBRL_X), hBRL_X⟩

/-- **Strict Continuous-Time Bounded Real Lemma (two-block LMI equivalence)**: for `γ > 0`,
`A` is Hurwitz stable and `sup_{ω ∈ ℝ} ‖freqResponseMatrix A B C D ω‖ < γ` if and only if there
exists `X : Matrix n n ℝ` with `X.PosDef` and `(-brlMatrix A B C D γ X).PosDef`. -/
theorem boundedReal_iff_exists_posDef_brlMatrix
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {γ : ℝ} (hγ : 0 < γ) :
    (A.IsHurwitzStable ∧ ∃ δ ∈ Set.Ioo 0 γ, ∀ ω : ℝ, ‖freqResponseMatrix A B C D ω‖ ≤ γ - δ) ↔
      ∃ X : Matrix n n ℝ, X.PosDef ∧ (-brlMatrix A B C D γ X).PosDef := by
  constructor
  · rintro ⟨hA, hbound⟩
    exact exists_posDef_brlMatrix_of_isHurwitzStable_of_freqResponse_bound hA hbound
  · rintro ⟨X, hX, hBRL⟩
    obtain ⟨hA, δ, hδ_pos, hω⟩ :=
      isHurwitzStable_and_freqResponse_bound_of_posDef_brlMatrix hγ hX hBRL
    refine ⟨hA, δ / 2, ⟨half_pos hδ_pos, ?_⟩, fun ω ↦ (hω ω).trans (by linarith)⟩
    linarith [norm_nonneg (freqResponseMatrix A B C D 0), hω 0]

/-- **Strict Continuous-Time Bounded Real Lemma (three-block strictly proper LMI equivalence)**:
for `γ > 0` and strictly proper `(A, B, C)` (`D = 0`), `A` is Hurwitz stable and
`sup_{ω ∈ ℝ} ‖freqResponseMatrix A B C 0 ω‖ < γ` if and only if there exists `X : Matrix n n ℝ`
with `X.PosDef` and `(-brlThreeBlockMatrix A B C γ X).PosDef`. -/
theorem boundedReal_iff_exists_posDef_brlThreeBlockMatrix
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (A.IsHurwitzStable ∧ ∃ δ ∈ Set.Ioo 0 γ, ∀ ω : ℝ, ‖freqResponseMatrix A B C 0 ω‖ ≤ γ - δ) ↔
      ∃ X : Matrix n n ℝ, X.PosDef ∧ (-brlThreeBlockMatrix A B C γ X).PosDef := by
  classical
  rw [boundedReal_iff_exists_posDef_brlMatrix hγ]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦
    (neg_brlThreeBlockMatrix_posDef_iff A B C γ X).symm

end BoundedRealLemma

end Matrix
