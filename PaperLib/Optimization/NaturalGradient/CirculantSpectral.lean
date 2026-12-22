/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Circulant Linear Solvers and Normal-Equation Diagonalization on `ZMod N`

This module bridges Mathlib's circulant matrices `Matrix.circulant` on `ZMod N` (`[NeZero N]`)
with the discrete Fourier transform `ZMod.dft` (`Mathlib.Analysis.Fourier.ZMod`) and cyclic
convolution `ZMod.cyclicConv` (`PaperLib.Analysis.Fourier.CyclicPlancherel`).

## Main declarations

- `ZMod.circulant_mulVec_eq_cyclicConv`: `(Matrix.circulant c).mulVec u = ZMod.cyclicConv c u`.
- `ZMod.dft_circulant_mulVec_apply`, `ZMod.dft_circulant_mulVec`:
  `ZMod.dft ((Matrix.circulant c).mulVec u) = ZMod.dft c * ZMod.dft u`.
- `ZMod.conjReflect`, `ZMod.dft_conjReflect`: reflected conjugate `m ↦ star (x (-m))` and its
  conjugate DFT identity `ZMod.dft (ZMod.conjReflect x) k = star (ZMod.dft x k)`.
- `ZMod.conjTranspose_circulant`, `ZMod.conjTranspose_circulant_mul_circulant`: Hermitian adjoint
  and normal-equation matrix `(Matrix.circulant x)ᴴ * Matrix.circulant x` as an explicit circulant
  matrix with nonnegative DFT eigenvalues `‖ZMod.dft x k‖ ^ 2`.
- `ZMod.circulant_mulVec_eq_iff_dft`, `ZMod.isUnit_circulant_of_dft_ne_zero`,
  `ZMod.inv_circulant_mulVec_eq_invDFT`: exact spectral characterization and closed-form inverse
  of invertible circulant linear systems via DFT scalar division.
- `ZMod.posDef_conjTranspose_circulant_mul_add`, `ZMod.inv_normalCirculant_add_mulVec_eq_invDFT`:
  positive definiteness and exact DFT-division inverse for regularized circulant normal matrices
  `(Matrix.circulant x)ᴴ * Matrix.circulant x + ε • 1`.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix ZMod

namespace ZMod

section CirculantDFT

variable {N : ℕ} [NeZero N]

private theorem isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {A : Matrix n n R} (hA : IsUnit A) : IsUnit A.det := by
  obtain ⟨U, rfl⟩ := hA
  exact ⟨⟨(U : Matrix n n R).det, (↑U⁻¹ : Matrix n n R).det,
    by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]⟩, rfl⟩

/-- Multiplying `Matrix.circulant c` by `u` equals cyclic convolution `ZMod.cyclicConv c u`. -/
theorem circulant_mulVec_eq_cyclicConv (c u : ZMod N → ℂ) :
    (Matrix.circulant c).mulVec u = cyclicConv c u := by
  rw [cyclicConv_comm]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.circulant_apply, cyclicConv_apply, mul_comm]

/-- Pointwise DFT action of a circulant matrix:
`𝓕 ((Matrix.circulant c) *ᵥ u) k = 𝓕 c k * 𝓕 u k`. -/
theorem dft_circulant_mulVec_apply (c u : ZMod N → ℂ) (k : ZMod N) :
    𝓕 ((Matrix.circulant c).mulVec u) k = 𝓕 c k * 𝓕 u k := by
  rw [circulant_mulVec_eq_cyclicConv, dft_cyclicConv_apply]

/-- Function-level DFT action of a circulant matrix:
`𝓕 ((Matrix.circulant c) *ᵥ u) = 𝓕 c * 𝓕 u`. -/
theorem dft_circulant_mulVec (c u : ZMod N → ℂ) :
    𝓕 ((Matrix.circulant c).mulVec u) = 𝓕 c * 𝓕 u :=
  funext (dft_circulant_mulVec_apply c u)

section ReflectionsAndUnits

/-- Reflected star-conjugate sequence `m ↦ star (x (-m))` representing the adjoint convolution
kernel. -/
def conjReflect {N : ℕ} (x : ZMod N → ℂ) (m : ZMod N) : ℂ :=
  star (x (-m))

/-- Definitional unfolding of `conjReflect`. -/
theorem conjReflect_def {N : ℕ} (x : ZMod N → ℂ) (m : ZMod N) :
    conjReflect x m = star (x (-m)) :=
  rfl

/-- Pointwise evaluation of `conjReflect`. -/
@[simp, grind =]
theorem conjReflect_apply {N : ℕ} (x : ZMod N → ℂ) (m : ZMod N) :
    conjReflect x m = star (x (-m)) :=
  rfl

/-- The Hermitian conjugate `(Matrix.circulant x)ᴴ` equals `Matrix.circulant (conjReflect x)`. -/
theorem conjTranspose_circulant {N : ℕ} (x : ZMod N → ℂ) :
    (Matrix.circulant x)ᴴ = Matrix.circulant (conjReflect x) := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.circulant_apply, conjReflect_apply]

/-- Scalar multiple `ε • 1` as a circulant matrix on `ZMod N`. -/
theorem smul_one_eq_circulant {N : ℕ} {R : Type*} [Semiring R] (ε : R) :
    (ε • (1 : Matrix (ZMod N) (ZMod N) R)) =
      Matrix.circulant (fun m : ZMod N ↦ if m = 0 then ε else 0) := by
  ext i j
  simp [Matrix.circulant_apply, Matrix.one_apply, sub_eq_zero]

end ReflectionsAndUnits

private lemma star_stdAddChar (a : ZMod N) : star (stdAddChar a : ℂ) = stdAddChar (-a) := by
  have h1 : (stdAddChar (-a) : ℂ) * stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖(stdAddChar a : ℂ)‖ = 1 := by
    rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast, stdAddChar_coe]
    have hexp : (2 : ℂ) * Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (a.val : ℤ) / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul : star (stdAddChar a : ℂ) * stdAddChar a = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hnorm]
    norm_num
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hmul) (hmul.trans h1.symm)

/-- The DFT of `conjReflect x` is the pointwise complex conjugate `star (𝓕 x k)`. -/
@[simp]
theorem dft_conjReflect (x : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (conjReflect x) k = star (𝓕 x k) := by
  simp only [dft_apply, smul_eq_mul, conjReflect_apply, star_sum, star_mul']
  refine Fintype.sum_equiv (Equiv.neg (ZMod N) : ZMod N ≃ ZMod N) _ _ fun j ↦ ?_
  rw [Equiv.neg_apply, neg_mul, neg_neg, star_stdAddChar, mul_comm]

/-- Product of two circulant matrices is circulant with cyclic-convolved symbol:
`Matrix.circulant c₁ * Matrix.circulant c₂ = Matrix.circulant (cyclicConv c₁ c₂)`. -/
theorem circulant_mul_circulant (c₁ c₂ : ZMod N → ℂ) :
    Matrix.circulant c₁ * Matrix.circulant c₂ = Matrix.circulant (cyclicConv c₁ c₂) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.circulant_apply, cyclicConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun m ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_sub_cancel_left]

/-- Normal matrix `(Matrix.circulant x)ᴴ * Matrix.circulant x` as a circulant matrix. -/
theorem conjTranspose_circulant_mul_circulant (x : ZMod N → ℂ) :
    (Matrix.circulant x)ᴴ * Matrix.circulant x =
      Matrix.circulant (cyclicConv (conjReflect x) x) := by
  rw [conjTranspose_circulant, circulant_mul_circulant]

/-- DFT eigenvalues of the normal convolution kernel `cyclicConv (conjReflect x) x` equal
`‖𝓕 x k‖ ^ 2`. -/
@[simp]
theorem dft_cyclicConv_conjReflect_self (x : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (cyclicConv (conjReflect x) x) k = ((‖𝓕 x k‖ ^ 2 : ℝ) : ℂ) := by
  rw [dft_cyclicConv_apply, dft_conjReflect, ← starRingEnd_apply, Complex.conj_mul']
  push_cast
  rfl

/-- Equivalence between circulant linear system `(Matrix.circulant c) *ᵥ d = g` and pointwise
Fourier division `𝓕 d k = 𝓕 g k / 𝓕 c k` when `∀ k, 𝓕 c k ≠ 0`. -/
theorem circulant_mulVec_eq_iff_dft {c : ZMod N → ℂ} (hc : ∀ k : ZMod N, 𝓕 c k ≠ 0)
    (d g : ZMod N → ℂ) :
    (Matrix.circulant c).mulVec d = g ↔ ∀ k : ZMod N, 𝓕 d k = 𝓕 g k / 𝓕 c k := by
  constructor
  · intro h k
    have hdft := congrFun (congrArg 𝓕 h) k
    rw [dft_circulant_mulVec_apply] at hdft
    exact eq_div_of_mul_eq (hc k) (mul_comm (𝓕 d k) (𝓕 c k) ▸ hdft)
  · intro h
    apply dft.injective
    ext k
    rw [dft_circulant_mulVec_apply, h k, mul_div_cancel₀ _ (hc k)]

private noncomputable def circulantInvMatrix (c : ZMod N → ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.circulant (𝓕⁻ (fun k : ZMod N ↦ (𝓕 c k)⁻¹))

/-- Invertibility of `Matrix.circulant c` whenever every DFT eigenvalue `𝓕 c k` is nonzero. -/
theorem isUnit_circulant_of_dft_ne_zero {c : ZMod N → ℂ} (hc : ∀ k : ZMod N, 𝓕 c k ≠ 0) :
    IsUnit (Matrix.circulant c) := by
  have hker : cyclicConv c (𝓕⁻ (fun k : ZMod N ↦ (𝓕 c k)⁻¹)) =
      fun m : ZMod N ↦ if m = 0 then 1 else 0 := by
    apply dft.injective
    ext k
    rw [dft_cyclicConv_apply, dft.apply_symm_apply, mul_inv_cancel₀ (hc k), dft_apply]
    simp
  have hmul : Matrix.circulant c * circulantInvMatrix c = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    rw [circulantInvMatrix, circulant_mul_circulant, hker]
    ext a b
    simp [Matrix.circulant_apply, Matrix.one_apply, sub_eq_zero]
  have hmul' : circulantInvMatrix c * Matrix.circulant c = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    rw [circulantInvMatrix, circulant_mul_circulant, cyclicConv_comm, hker]
    ext a b
    simp [Matrix.circulant_apply, Matrix.one_apply, sub_eq_zero]
  exact ⟨⟨Matrix.circulant c, circulantInvMatrix c, hmul, hmul'⟩, rfl⟩

/-- Closed-form matrix inverse action `(Matrix.circulant c)⁻¹ *ᵥ g = 𝓕⁻ (fun k ↦ 𝓕 g k / 𝓕 c k)`
when every DFT eigenvalue `𝓕 c k` is nonzero. -/
theorem inv_circulant_mulVec_eq_invDFT {c : ZMod N → ℂ} (hc : ∀ k : ZMod N, 𝓕 c k ≠ 0)
    (g : ZMod N → ℂ) :
    (Matrix.circulant c)⁻¹.mulVec g = 𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / 𝓕 c k) := by
  have hdet : IsUnit (Matrix.circulant c).det :=
    isUnit_det_of_isUnit (isUnit_circulant_of_dft_ne_zero hc)
  have hspec : (Matrix.circulant c).mulVec (𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / 𝓕 c k)) = g := by
    rw [circulant_mulVec_eq_iff_dft hc]
    intro k
    rw [dft.apply_symm_apply]
  calc
    (Matrix.circulant c)⁻¹.mulVec g
        = (Matrix.circulant c)⁻¹.mulVec
            ((Matrix.circulant c).mulVec (𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / 𝓕 c k))) := by
          rw [hspec]
    _ = ((Matrix.circulant c)⁻¹ * Matrix.circulant c).mulVec
          (𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / 𝓕 c k)) := by
          rw [Matrix.mulVec_mulVec]
    _ = 𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / 𝓕 c k) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Regularized normal matrix `(Matrix.circulant x)ᴴ * Matrix.circulant x + ε • 1` as a single
circulant matrix with DFT eigenvalues `‖𝓕 x k‖ ^ 2 + ε`. -/
theorem conjTranspose_circulant_mul_add_eq_circulant (x : ZMod N → ℂ) (ε : ℂ) :
    (Matrix.circulant x)ᴴ * Matrix.circulant x + ε • (1 : Matrix (ZMod N) (ZMod N) ℂ) =
      Matrix.circulant
        (cyclicConv (conjReflect x) x + fun m : ZMod N ↦ if m = 0 then ε else 0) := by
  rw [conjTranspose_circulant_mul_circulant, smul_one_eq_circulant]
  ext i j
  simp [Matrix.circulant_apply]

/-- DFT eigenvalues of `(Matrix.circulant x)ᴴ * Matrix.circulant x + ε • 1` equal
`‖𝓕 x k‖ ^ 2 + ε`. -/
@[simp]
theorem dft_normalCirculant_add (x : ZMod N → ℂ) (ε : ℂ) (k : ZMod N) :
    𝓕 (cyclicConv (conjReflect x) x + fun m : ZMod N ↦ if m = 0 then ε else 0) k =
      ((‖𝓕 x k‖ ^ 2 : ℝ) : ℂ) + ε := by
  rw [LinearEquiv.map_add, Pi.add_apply, dft_cyclicConv_conjReflect_self]
  simp [dft_apply]

/-- Hermitian positive definiteness of `(Matrix.circulant x)ᴴ * Matrix.circulant x + (ε : ℂ) • 1`
for any `ε : ℝ` with `(0 : ℝ) < ‖𝓕 x k‖ ^ 2 + ε` for all `k` (in particular `0 < ε`). -/
theorem posDef_conjTranspose_circulant_mul_add (x : ZMod N → ℂ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 x k‖ ^ 2 + ε) :
    ((Matrix.circulant x)ᴴ * Matrix.circulant x +
      (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)).PosDef := by
  set H : Matrix (ZMod N) (ZMod N) ℂ :=
    (Matrix.circulant x)ᴴ * Matrix.circulant x + (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)
  have hHerm : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hv_dft : 𝓕 v ≠ 0 := fun h0 ↦ hv (dft.injective (h0.trans (map_zero 𝓕).symm))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ZMod N, 𝓕 v k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_dft (funext h)
  have hH_mul : H.mulVec v =
      (Matrix.circulant (cyclicConv (conjReflect x) x +
        fun m : ZMod N ↦ if m = 0 then (ε : ℂ) else 0)).mulVec v := by
    dsimp only [H]
    rw [conjTranspose_circulant_mul_add_eq_circulant]
  have hquad : star v ⬝ᵥ H.mulVec v =
      (((N : ℝ)⁻¹ * ∑ k : ZMod N, (‖𝓕 x k‖ ^ 2 + ε) * ‖𝓕 v k‖ ^ 2 : ℝ) : ℂ) := by
    have hparseval := sum_inner_dft_eq v (H.mulVec v)
    simp only [dotProduct, inner] at hparseval ⊢
    have hsum_dft : ∑ k : ZMod N, 𝓕 (H.mulVec v) k * star (𝓕 v k) =
        ∑ k : ZMod N, ((‖𝓕 x k‖ ^ 2 + ε : ℝ) : ℂ) * ((‖𝓕 v k‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hH_mul, dft_circulant_mulVec_apply, dft_normalCirculant_add,
        ← starRingEnd_apply, mul_assoc, Complex.mul_conj']
      push_cast
      ring
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hdiv : ∑ i : ZMod N, H.mulVec v i * star (v i) =
        ((N : ℝ)⁻¹ : ℂ) * ∑ k : ZMod N, ((‖𝓕 x k‖ ^ 2 + ε : ℝ) : ℂ) * ((‖𝓕 v k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hsum_dft, hparseval]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    have hcomm : ∑ i : ZMod N, star v i * H.mulVec v i =
        ∑ i : ZMod N, H.mulVec v i * star (v i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, hdiv]
    push_cast
    rfl
  rw [hquad, Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hterm_pos : 0 < (‖𝓕 x k₀‖ ^ 2 + ε) * ‖𝓕 v k₀‖ ^ 2 :=
    mul_pos (hε k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
  have hsum_pos : 0 < ∑ k : ZMod N, (‖𝓕 x k‖ ^ 2 + ε) * ‖𝓕 v k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hε k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
  exact mul_pos hNpos hsum_pos

/-- Exact closed-form inverse action of the regularized normal matrix
`H_ε = (Matrix.circulant x)ᴴ * Matrix.circulant x + (ε : ℂ) • 1` via DFT scalar division:
`H_ε⁻¹ *ᵥ g = 𝓕⁻ (fun k ↦ 𝓕 g k / (‖𝓕 x k‖ ^ 2 + ε))`. -/
theorem inv_normalCirculant_add_mulVec_eq_invDFT (x : ZMod N → ℂ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 x k‖ ^ 2 + ε) (g : ZMod N → ℂ) :
    ((Matrix.circulant x)ᴴ * Matrix.circulant x +
        (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ))⁻¹.mulVec g =
      𝓕⁻ (fun k : ZMod N ↦ 𝓕 g k / ((‖𝓕 x k‖ ^ 2 + ε : ℝ) : ℂ)) := by
  set c : ZMod N → ℂ :=
    cyclicConv (conjReflect x) x + fun m : ZMod N ↦ if m = 0 then (ε : ℂ) else 0
  have hc : ∀ k : ZMod N, 𝓕 c k ≠ 0 := fun k ↦ by
    rw [dft_normalCirculant_add]
    exact_mod_cast (hε k).ne'
  rw [conjTranspose_circulant_mul_add_eq_circulant]
  change (Matrix.circulant c)⁻¹.mulVec g = _
  rw [inv_circulant_mulVec_eq_invDFT hc g]
  congr 1
  ext k
  rw [dft_normalCirculant_add]
  push_cast
  rfl

end CirculantDFT

section RealCirculantDFT

variable {N : ℕ} [NeZero N]

/-- Real periodic cyclic convolution `(x * u)_i = ∑_{j : ZMod N} x (i - j) * u j`. -/
def realCyclicConv (x u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ j : ZMod N, x (i - j) * u j

/-- Definitional unfolding of `realCyclicConv`. -/
theorem realCyclicConv_def (x u : ZMod N → ℝ) (i : ZMod N) :
    realCyclicConv x u i = ∑ j : ZMod N, x (i - j) * u j :=
  rfl

/-- Real circulant matrix-vector product equals `realCyclicConv`. -/
theorem circulant_mulVec_eq_realCyclicConv (x u : ZMod N → ℝ) :
    (Matrix.circulant x).mulVec u = realCyclicConv x u := by
  ext i
  simp [Matrix.mulVec, dotProduct, realCyclicConv_def]

/-- Complex coercion of `realCyclicConv` equals complex `cyclicConv`. -/
theorem coe_realCyclicConv (x u : ZMod N → ℝ) (i : ZMod N) :
    ((realCyclicConv x u i : ℝ) : ℂ) =
      cyclicConv (fun j ↦ (x j : ℂ)) (fun j ↦ (u j : ℂ)) i := by
  simp only [realCyclicConv_def, cyclicConv_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Hermitian conjugate symmetry of the DFT of a real signal `f : ZMod N → ℝ`. -/
theorem dft_ofReal_neg (f : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k) = star (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k) := by
  have hcr : (fun j : ZMod N ↦ (f (-j) : ℂ)) = conjReflect (fun j : ZMod N ↦ (f j : ℂ)) := by
    ext j
    simp [conjReflect_apply]
  calc
    𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k)
        = ∑ j : ZMod N, stdAddChar (-(j * (-k))) • (f j : ℂ) := by rw [dft_apply]
    _ = ∑ j : ZMod N, stdAddChar (-((-j) * k)) • (f j : ℂ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_neg, neg_mul]
    _ = ∑ j : ZMod N, stdAddChar (-(j * k)) • (f (-j) : ℂ) := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod N) : ZMod N ≃ ZMod N) _ _ fun j ↦ ?_
        rw [Equiv.neg_apply, neg_neg]
    _ = 𝓕 (fun j : ZMod N ↦ (f (-j) : ℂ)) k := (dft_apply _ k).symm
    _ = star (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k) := by
        rw [hcr, dft_conjReflect]

/-- The inverse DFT of a Hermitian-symmetric spectrum `G (-k) = star (G k)` is real-valued. -/
theorem invDFT_im_eq_zero_of_conjSymm {G : ZMod N → ℂ}
    (hG : ∀ k : ZMod N, G (-k) = star (G k)) (j : ZMod N) :
    (𝓕⁻ G j).im = 0 := by
  have hstar : star (𝓕⁻ G j) = 𝓕⁻ G j := by
    simp only [invDFT_apply, smul_eq_mul]
    rw [star_mul', star_sum, ← starRingEnd_apply, Complex.conj_inv, Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod N) : ZMod N ≃ ZMod N) _ _ fun k ↦ ?_
    rw [Equiv.neg_apply, star_mul', star_stdAddChar, neg_mul, hG k, mul_comm]
  have him := congrArg Complex.im hstar
  rw [← starRingEnd_apply] at him
  change -(𝓕⁻ G j).im = (𝓕⁻ G j).im at him
  linarith

private theorem ofReal_map_normalCirculant (x : ZMod N → ℝ) (ε : ℝ) :
    ((Matrix.circulant x)ᵀ * Matrix.circulant x +
        ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).map Complex.ofReal =
      (Matrix.circulant (fun m : ZMod N ↦ (x m : ℂ)))ᴴ *
        Matrix.circulant (fun m : ZMod N ↦ (x m : ℂ)) +
        (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.circulant_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← starRingEnd_apply, Complex.conj_ofReal]
  · split_ifs <;> simp

/-- Symmetric positive definiteness of `(Matrix.circulant x)ᵀ * Matrix.circulant x + ε • 1` on `ℝ`
whenever `(0 : ℝ) < ‖𝓕 (fun m ↦ (x m : ℂ)) k‖ ^ 2 + ε` for all `k : ZMod N`. -/
theorem posDef_transpose_circulant_mul_add (x : ZMod N → ℝ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k‖ ^ 2 + ε) :
    ((Matrix.circulant x)ᵀ * Matrix.circulant x +
      ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosDef := by
  set Hℝ : Matrix (ZMod N) (ZMod N) ℝ :=
    (Matrix.circulant x)ᵀ * Matrix.circulant x + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)
  set xC : ZMod N → ℂ := fun m ↦ (x m : ℂ)
  set Hℂ : Matrix (ZMod N) (ZMod N) ℂ :=
    (Matrix.circulant xC)ᴴ * Matrix.circulant xC + (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)
  have hHerm : Hℝ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp [Hℝ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]
  have hH_map : Hℝ.map Complex.ofReal = Hℂ := ofReal_map_normalCirculant x ε
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let vC : ZMod N → ℂ := fun j ↦ (v j : ℂ)
  have hvC : vC ≠ 0 := fun h0 ↦ hv (funext fun j ↦ Complex.ofReal_eq_zero.mp (congrFun h0 j))
  have hposC := (posDef_conjTranspose_circulant_mul_add xC hε).dotProduct_mulVec_pos hvC
  have hdot : star vC ⬝ᵥ Hℂ.mulVec vC = ((star v ⬝ᵥ Hℝ.mulVec v : ℝ) : ℂ) := by
    rw [← hH_map]
    simp [dotProduct, Matrix.mulVec, vC]
  rw [hdot, Complex.lt_def, Complex.zero_re, Complex.ofReal_re] at hposC
  exact hposC.1

/-- Exact real normal-equation matrix inverse identity on `ZMod N → ℝ`:
for a kernel `x : ZMod N → ℝ`, regularization `ε : ℝ` with `(0 : ℝ) < ‖𝓕 x̂ k‖² + ε` for all
`k : ZMod N` (in particular `ε > 0`, or `ε = 0` when all `𝓕 x̂ k ≠ 0`), and `g : ZMod N → ℝ`,
`(C_xᵀ C_x + ε I_N)⁻¹ *ᵥ g` equals `Re (𝓕⁻ (𝓕 ĝ / (‖𝓕 x̂‖² + ε)))`. -/
theorem realInv_normalCirculant_add_mulVec_eq_re_invDFT (x : ZMod N → ℝ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k‖ ^ 2 + ε)
    (g : ZMod N → ℝ) :
    ((Matrix.circulant x)ᵀ * Matrix.circulant x +
        ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec g =
      fun j : ZMod N ↦
        (𝓕⁻ (fun k : ZMod N ↦
          𝓕 (fun m : ZMod N ↦ (g m : ℂ)) k /
            ((‖𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k‖ ^ 2 + ε : ℝ) : ℂ)) j).re := by
  set xC : ZMod N → ℂ := fun m ↦ (x m : ℂ)
  set gC : ZMod N → ℂ := fun m ↦ (g m : ℂ)
  set G : ZMod N → ℂ :=
    fun k ↦ 𝓕 gC k / ((‖𝓕 xC k‖ ^ 2 + ε : ℝ) : ℂ)
  have hG_symm : ∀ k : ZMod N, G (-k) = star (G k) := by
    intro k
    have hxnorm : ‖𝓕 xC (-k)‖ = ‖𝓕 xC k‖ := by
      dsimp only [xC]
      rw [dft_ofReal_neg, norm_star]
    have hgconj : 𝓕 gC (-k) = star (𝓕 gC k) := dft_ofReal_neg g k
    simp only [G, hxnorm, hgconj, map_div₀, ← starRingEnd_apply, Complex.conj_ofReal]
  have him : ∀ j : ZMod N, (𝓕⁻ G j).im = 0 := invDFT_im_eq_zero_of_conjSymm hG_symm
  let d : ZMod N → ℝ := fun j ↦ (𝓕⁻ G j).re
  have hdC : (fun j : ZMod N ↦ (d j : ℂ)) = 𝓕⁻ G := by
    ext j
    exact Complex.ext rfl (him j).symm
  set Hℝ : Matrix (ZMod N) (ZMod N) ℝ :=
    (Matrix.circulant x)ᵀ * Matrix.circulant x + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)
  set Hℂ : Matrix (ZMod N) (ZMod N) ℂ :=
    (Matrix.circulant xC)ᴴ * Matrix.circulant xC + (ε : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)
  have hH_map : Hℝ.map Complex.ofReal = Hℂ := ofReal_map_normalCirculant x ε
  have hspecC : Hℂ.mulVec (𝓕⁻ G) = gC := by
    have hinvC := inv_normalCirculant_add_mulVec_eq_invDFT xC hε gC
    have hdetC : IsUnit Hℂ.det :=
      isUnit_det_of_isUnit (posDef_conjTranspose_circulant_mul_add xC hε).isUnit
    calc
      Hℂ.mulVec (𝓕⁻ G)
          = Hℂ.mulVec (Hℂ⁻¹.mulVec gC) := by rw [hinvC]
      _ = (Hℂ * Hℂ⁻¹).mulVec gC := by rw [Matrix.mulVec_mulVec]
      _ = gC := by rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.one_mulVec]
  have hspecℝ : Hℝ.mulVec d = g := by
    ext i
    have hi := congrFun hspecC i
    have hi_re : (Hℂ.mulVec (fun j ↦ (d j : ℂ)) i).re = g i := by
      rw [hdC]
      exact congrArg Complex.re hi
    have hmul_eq : (Hℂ.mulVec (fun j ↦ (d j : ℂ)) i) = ((Hℝ.mulVec d i : ℝ) : ℂ) := by
      rw [← hH_map]
      simp [Matrix.mulVec, dotProduct]
    rw [hmul_eq, Complex.ofReal_re] at hi_re
    exact hi_re
  have hdetℝ : IsUnit Hℝ.det :=
    isUnit_det_of_isUnit (posDef_transpose_circulant_mul_add x hε).isUnit
  calc
    Hℝ⁻¹.mulVec g = Hℝ⁻¹.mulVec (Hℝ.mulVec d) := by rw [hspecℝ]
    _ = (Hℝ⁻¹ * Hℝ).mulVec d := by rw [Matrix.mulVec_mulVec]
    _ = d := by rw [Matrix.nonsing_inv_mul _ hdetℝ, Matrix.one_mulVec]

end RealCirculantDFT

end ZMod
