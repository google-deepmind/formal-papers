/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import PaperLib.LinearAlgebra.Matrix.ConjugateSymmetric

/-!
# Real and Imaginary Eigenspace Pairing of Complex Idempotent Matrices

For a complex square matrix `P : Matrix ι ι ℂ` decomposing as `P = A + I • B` with real matrices
`A = P.map Complex.re` and `B = P.map Complex.im`, idempotence `P * P = P` (`IsIdempotentElem P`)
is equivalent to the coupled real matrix equations `A * A - B * B = A` and `A * B + B * A = B`.
Consequently, for every `μ : ℝ`, left multiplication by `B` sends
`LinearMap.ker (A - μ • 1).mulVecLin` into `LinearMap.ker (A - (1 - μ) • 1).mulVecLin` and
satisfies `B *ᵥ (B *ᵥ x) = -(μ * (1 - μ)) • x`, defining an explicit `ℝ`-linear isomorphism
between these eigenspaces whenever `μ ≠ 0` and `μ ≠ 1` (in particular for all `μ ∈ Set.Ioo 0 1`).
Any vector in `LinearMap.ker (A - μ • 1).mulVecLin` with `μ ≠ 0` lies in
`LinearMap.range A.mulVecLin`; when `P` is Hermitian (`Pᴴ = P`) and `μ ∈ Set.Ioo 0 1` with
`μ ≠ 1 / 2`, the paired eigenspaces are mutually orthogonal subspaces of
`LinearMap.range A.mulVecLin` of equal dimension.

## Main definitions

* `PaperLib.Matrix.imPartKerMap`: the `ℝ`-linear map given by left multiplication by
  `P.map Complex.im` from `ker (P.map Complex.re - μ • 1)` to
  `ker (P.map Complex.re - (1 - μ) • 1)`.
* `PaperLib.Matrix.imPartKerEquiv`: the explicit `ℝ`-linear isomorphism between those eigenspaces
  for `μ ∉ {0, 1}`.

## Main results

* `PaperLib.Matrix.eq_map_ofReal_add_I_smul`, `PaperLib.Matrix.map_re_mul`,
  `PaperLib.Matrix.map_im_mul`, `PaperLib.Matrix.isIdempotentElem_complex_iff`,
  `PaperLib.Matrix.IsIdempotentElem.map_re_mul_self_sub_map_im_mul_self`,
  `PaperLib.Matrix.IsIdempotentElem.map_re_mul_map_im_add_map_im_mul_map_re`,
  `PaperLib.Matrix.IsHermitian.isSymm_map_re`, `PaperLib.Matrix.IsHermitian.transpose_map_im`:
  real–imaginary decomposition, coupled idempotence equations, and Hermitian symmetry/skew-symmetry.
* `PaperLib.Matrix.mulVec_map_im_mem_ker_sub_one_sub_smul`,
  `PaperLib.Matrix.mulVec_map_im_mulVec_map_im_of_mem_ker_sub`,
  `PaperLib.Matrix.injective_imPartKerMap`, `PaperLib.Matrix.imPartKerEquiv`,
  `PaperLib.Matrix.bijective_mulVec_ker_sub_smul_of_isIdempotentElem`,
  `PaperLib.Matrix.finrank_ker_map_re_sub_smul_eq`,
  `PaperLib.Matrix.mem_range_mulVecLin_of_mem_ker_sub_smul`,
  `PaperLib.Matrix.IsHermitian.dotProduct_eq_zero_of_mem_ker_sub_smul`:
  eigenspace pairing, dimension equality, range containment, and Hermitian orthogonality.

## References

* P. R. Halmos, *Two subspaces*, Transactions of the American Mathematical Society (1969),
  doi:10.1090/s0002-9947-1969-0251519-5.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*,
  Springer, New York, 2003, doi:10.1007/b97366.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
* Matthew Fickus, John Jasper, Dustin G. Mixon, *The Singer-Zauner gap for equiangular tight
  frames*, arXiv:2605.28738 (2026) (source licensed under CC BY 4.0).

## Tags

complex idempotent matrix, Hermitian projection, eigenspace pairing, real-imaginary decomposition
-/

public section

open Matrix

namespace PaperLib.Matrix

/-! ### 1. Real–Imaginary Matrix Decomposition and Idempotence Equations -/

section ReImDecomp

/-- Every complex matrix `P` splits as `P.map Complex.re + I • P.map Complex.im` over `ℂ`. -/
theorem eq_map_ofReal_add_I_smul {m n : Type*} (P : Matrix m n ℂ) :
    P = (P.map Complex.re).map Complex.ofReal +
      Complex.I • (P.map Complex.im).map Complex.ofReal := by
  ext i j
  exact Complex.ext (by simp) (by simp)

/-- Real part of a product of complex matrices:
`Re(M * N) = Re(M) * Re(N) - Im(M) * Im(N)`. -/
theorem map_re_mul {m n p : Type*} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n p ℂ) :
    (M * N).map Complex.re = M.map Complex.re * N.map Complex.re -
      M.map Complex.im * N.map Complex.im := by
  ext i j
  change Complex.reAddGroupHom ((M * N) i j) = _
  rw [Matrix.mul_apply, map_sum]
  change (∑ x, (M i x * N x j).re) = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.mul_re, Finset.sum_sub_distrib]

/-- Imaginary part of a product of complex matrices:
`Im(M * N) = Re(M) * Im(N) + Im(M) * Re(N)`. -/
theorem map_im_mul {m n p : Type*} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n p ℂ) :
    (M * N).map Complex.im = M.map Complex.re * N.map Complex.im +
      M.map Complex.im * N.map Complex.re := by
  ext i j
  change Complex.imAddGroupHom ((M * N) i j) = _
  rw [Matrix.mul_apply, map_sum]
  change (∑ x, (M i x * N x j).im) = _
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.mul_im, Finset.sum_add_distrib]

variable {ι : Type*}

private lemma map_re_ofReal_add_I_smul (A B : Matrix ι ι ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).map Complex.re = A := by
  ext i j
  simp

private lemma map_im_ofReal_add_I_smul (A B : Matrix ι ι ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).map Complex.im = B := by
  ext i j
  simp

section FintypeMul

variable [Fintype ι]

/-- A complex matrix `A + I • B` with real parts `A, B` is idempotent if and only if
`A * A - B * B = A` and `A * B + B * A = B`. -/
theorem isIdempotentElem_complex_iff (A B : Matrix ι ι ℝ) :
    IsIdempotentElem (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) ↔
      A * A - B * B = A ∧ A * B + B * A = B := by
  let P : Matrix ι ι ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  refine ⟨fun hP ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hP2 : P * P = P := hP.eq
    have h1 := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.re) hP2
    have h2 := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.im) hP2
    rw [map_re_mul, map_re_ofReal_add_I_smul, map_im_ofReal_add_I_smul] at h1
    rw [map_im_mul, map_re_ofReal_add_I_smul, map_im_ofReal_add_I_smul] at h2
    exact ⟨h1, h2⟩
  · rw [IsIdempotentElem]
    calc
      P * P = ((P * P).map Complex.re).map Complex.ofReal +
          Complex.I • ((P * P).map Complex.im).map Complex.ofReal :=
        eq_map_ofReal_add_I_smul (P * P)
      _ = P := by
        rw [map_re_mul, map_im_mul, map_re_ofReal_add_I_smul, map_im_ofReal_add_I_smul, hre, him]

/-- For an idempotent complex matrix `P`, the real part `A = P.map Complex.re` and imaginary part
`B = P.map Complex.im` satisfy `A * A - B * B = A`. -/
theorem IsIdempotentElem.map_re_mul_self_sub_map_im_mul_self {P : Matrix ι ι ℂ}
    (hP : IsIdempotentElem P) :
    P.map Complex.re * P.map Complex.re - P.map Complex.im * P.map Complex.im =
      P.map Complex.re := by
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.re) hP.eq
  rwa [map_re_mul] at h

/-- For an idempotent complex matrix `P`, the real part `A = P.map Complex.re` and imaginary part
`B = P.map Complex.im` satisfy `A * B + B * A = B`. -/
theorem IsIdempotentElem.map_re_mul_map_im_add_map_im_mul_map_re {P : Matrix ι ι ℂ}
    (hP : IsIdempotentElem P) :
    P.map Complex.re * P.map Complex.im + P.map Complex.im * P.map Complex.re =
      P.map Complex.im := by
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.im) hP.eq
  rwa [map_im_mul] at h

end FintypeMul

/-- The entrywise real part of a Hermitian complex matrix is symmetric. -/
theorem IsHermitian.isSymm_map_re {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    (P.map Complex.re).IsSymm := by
  ext i j
  have hij := congrFun (congrFun hP.eq j) i
  simpa [Matrix.conjTranspose_apply] using (congrArg Complex.re hij).symm

/-- The entrywise imaginary part of a Hermitian complex matrix is skew-symmetric. -/
theorem IsHermitian.transpose_map_im {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    (P.map Complex.im)ᵀ = -(P.map Complex.im) := by
  ext i j
  have hij := congrFun (congrFun hP.eq j) i
  simpa [Matrix.conjTranspose_apply, Complex.conj_im] using (congrArg Complex.im hij).symm

end ReImDecomp

/-! ### 2. Eigenspace Pairing Theorem -/

section EigenspacePairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mulVec_ker_sub_eq_smul {A : Matrix ι ι ℝ} {μ : ℝ} {x : ι → ℝ}
    (hx : x ∈ LinearMap.ker (A - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    A *ᵥ x = μ • x := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hx
  exact hx

private lemma mem_ker_sub_of_mulVec_eq_smul {A : Matrix ι ι ℝ} {μ : ℝ} {x : ι → ℝ}
    (hx : A *ᵥ x = μ • x) :
    x ∈ LinearMap.ker (A - μ • (1 : Matrix ι ι ℝ)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hx, sub_self]

/-- For an idempotent complex matrix `P`, left multiplication by `P.map Complex.im` maps
`LinearMap.ker (P.map Complex.re - μ • 1).mulVecLin` into
`LinearMap.ker (P.map Complex.re - (1 - μ) • 1).mulVecLin`. -/
theorem mulVec_map_im_mem_ker_sub_one_sub_smul {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P)
    (μ : ℝ) {x : ι → ℝ}
    (hx : x ∈ LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    P.map Complex.im *ᵥ x ∈
      LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin := by
  set A : Matrix ι ι ℝ := P.map Complex.re
  set B : Matrix ι ι ℝ := P.map Complex.im
  have hAB : A * B + B * A = B :=
    IsIdempotentElem.map_re_mul_map_im_add_map_im_mul_map_re hP
  have hAx : A *ᵥ x = μ • x := mulVec_ker_sub_eq_smul hx
  refine mem_ker_sub_of_mulVec_eq_smul ?_
  have hsum := congrArg (fun M : Matrix ι ι ℝ ↦ M *ᵥ x) hAB
  have hmul : A *ᵥ (B *ᵥ x) + B *ᵥ (A *ᵥ x) = B *ᵥ x := by
    simpa [Matrix.add_mulVec, Matrix.mulVec_mulVec] using hsum
  have hBAx : B *ᵥ (A *ᵥ x) = μ • (B *ᵥ x) := by
    rw [hAx, Matrix.mulVec_smul]
  rw [hBAx] at hmul
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq hmul

/-- For an idempotent complex matrix `P`, applying `P.map Complex.im` twice on
`LinearMap.ker (P.map Complex.re - μ • 1).mulVecLin` scales by `-(μ * (1 - μ))`. -/
theorem mulVec_map_im_mulVec_map_im_of_mem_ker_sub {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P)
    (μ : ℝ) {x : ι → ℝ}
    (hx : x ∈ LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    P.map Complex.im *ᵥ (P.map Complex.im *ᵥ x) = (-(μ * (1 - μ))) • x := by
  set A : Matrix ι ι ℝ := P.map Complex.re
  set B : Matrix ι ι ℝ := P.map Complex.im
  have hAA : A * A - B * B = A :=
    IsIdempotentElem.map_re_mul_self_sub_map_im_mul_self hP
  have hAx : A *ᵥ x = μ • x := mulVec_ker_sub_eq_smul hx
  have hB2 : B * B = A * A - A := eq_sub_of_add_eq' (eq_add_of_sub_eq hAA).symm
  calc
    B *ᵥ (B *ᵥ x) = (B * B) *ᵥ x := by rw [← Matrix.mulVec_mulVec]
    _ = (A * A - A) *ᵥ x := by rw [hB2]
    _ = A *ᵥ (A *ᵥ x) - A *ᵥ x := by rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    _ = (μ * μ) • x - μ • x := by rw [hAx, Matrix.mulVec_smul, hAx, smul_smul]
    _ = (-(μ * (1 - μ))) • x := by
      rw [← sub_smul]
      congr 1
      ring

/-- Left multiplication by `P.map Complex.im` restricted to a linear map
`ker (P.map Complex.re - μ • 1) →ₗ[ℝ] ker (P.map Complex.re - (1 - μ) • 1)`. -/
@[expose]
def imPartKerMap {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) (μ : ℝ) :
    LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin →ₗ[ℝ]
      LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin where
  toFun x := ⟨P.map Complex.im *ᵥ x.val, mulVec_map_im_mem_ker_sub_one_sub_smul hP μ x.property⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add _ x.val y.val)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ c x.val)

@[simp, grind =]
theorem coe_imPartKerMap_apply {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) (μ : ℝ)
    (x : LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    (imPartKerMap hP μ x : ι → ℝ) = P.map Complex.im *ᵥ x.val := rfl

/-- When `μ ≠ 0` and `μ ≠ 1`, `PaperLib.Matrix.imPartKerMap hP μ` is injective. -/
theorem injective_imPartKerMap {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) {μ : ℝ}
    (h0 : μ ≠ 0) (h1 : μ ≠ 1) : Function.Injective (imPartKerMap hP μ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hBx : P.map Complex.im *ᵥ x.val = 0 := congrArg Subtype.val hx
  have hB2 := mulVec_map_im_mulVec_map_im_of_mem_ker_sub hP μ x.property
  rw [hBx, Matrix.mulVec_zero] at hB2
  have hc : -(μ * (1 - μ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
  exact Subtype.ext (smul_eq_zero.mp hB2.symm |>.resolve_left hc)

/-- For any complex idempotent `P` and real scalar `μ ∉ {0, 1}`, left multiplication by
`P.map Complex.im` induces an explicit `ℝ`-linear isomorphism between
`ker (P.map Complex.re - μ • 1)` and `ker (P.map Complex.re - (1 - μ) • 1)`. -/
@[expose]
noncomputable def imPartKerEquiv {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) {μ : ℝ}
    (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin where
  toLinearMap := imPartKerMap hP μ
  invFun y :=
    let c : ℝ := -(μ * (1 - μ))
    ⟨c⁻¹ • (P.map Complex.im *ᵥ y.val), by
      have hy' : P.map Complex.im *ᵥ y.val ∈
          LinearMap.ker (P.map Complex.re - (1 - (1 - μ)) • (1 : Matrix ι ι ℝ)).mulVecLin :=
        mulVec_map_im_mem_ker_sub_one_sub_smul hP (1 - μ) y.property
      rw [sub_sub_cancel] at hy'
      exact Submodule.smul_mem _ _ hy'⟩
  left_inv x := Subtype.ext <| by
    change (-(μ * (1 - μ)))⁻¹ • (P.map Complex.im *ᵥ (imPartKerMap hP μ x : ι → ℝ)) = x.val
    rw [coe_imPartKerMap_apply, mulVec_map_im_mulVec_map_im_of_mem_ker_sub hP μ x.property,
      smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))),
      one_smul]
  right_inv y := Subtype.ext <| by
    change (imPartKerMap hP μ ⟨(-(μ * (1 - μ)))⁻¹ • (P.map Complex.im *ᵥ y.val), _⟩ : ι → ℝ) = y.val
    rw [coe_imPartKerMap_apply, Matrix.mulVec_smul,
      mulVec_map_im_mulVec_map_im_of_mem_ker_sub hP (1 - μ) y.property]
    have hc : -(μ * (1 - μ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
    have hc' : -((1 - μ) * (1 - (1 - μ))) = -(μ * (1 - μ)) := by ring
    rw [hc', smul_smul, inv_mul_cancel₀ hc, one_smul]

@[simp, grind =]
theorem coe_imPartKerEquiv_apply {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) {μ : ℝ}
    (h0 : μ ≠ 0) (h1 : μ ≠ 1)
    (x : LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    (imPartKerEquiv hP h0 h1 x : ι → ℝ) = P.map Complex.im *ᵥ x.val := rfl

@[simp, grind =]
theorem coe_imPartKerEquiv_symm_apply {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) {μ : ℝ}
    (h0 : μ ≠ 0) (h1 : μ ≠ 1)
    (y : LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin) :
    ((imPartKerEquiv hP h0 h1).symm y : ι → ℝ) =
      (-(μ * (1 - μ)))⁻¹ • (P.map Complex.im *ᵥ y.val) := rfl

/-- For `μ ∈ Set.Ioo (0 : ℝ) 1`, left multiplication by `P.map Complex.im` defines a bijection
between `LinearMap.ker (P.map Complex.re - μ • 1).mulVecLin` and
`LinearMap.ker (P.map Complex.re - (1 - μ) • 1).mulVecLin`. -/
theorem bijective_mulVec_ker_sub_smul_of_isIdempotentElem {P : Matrix ι ι ℂ}
    (hP : IsIdempotentElem P) {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Bijective (imPartKerMap hP μ) :=
  (imPartKerEquiv hP hμ.1.ne' hμ.2.ne).bijective

/-- For `μ ∈ Set.Ioo (0 : ℝ) 1`, the eigenspaces `ker (P.map Complex.re - μ • 1)` and
`ker (P.map Complex.re - (1 - μ) • 1)` have equal real dimension. -/
theorem finrank_ker_map_re_sub_smul_eq {P : Matrix ι ι ℂ} (hP : IsIdempotentElem P) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    Module.finrank ℝ (LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin) =
      Module.finrank ℝ
        (LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin) :=
  (imPartKerEquiv hP hμ.1.ne' hμ.2.ne).finrank_eq

/-- Any vector in `LinearMap.ker (A - μ • 1).mulVecLin` with `μ ≠ 0` lies in
`LinearMap.range A.mulVecLin`. -/
theorem mem_range_mulVecLin_of_mem_ker_sub_smul {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    {x : ι → ℝ} (hx : x ∈ LinearMap.ker (A - μ • (1 : Matrix ι ι ℝ)).mulVecLin) :
    x ∈ LinearMap.range A.mulVecLin := by
  refine ⟨μ⁻¹ • x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, mulVec_ker_sub_eq_smul hx, smul_smul,
    inv_mul_cancel₀ hμ, one_smul]

/-- For a Hermitian complex matrix `P` and `μ : ℝ` with `μ ≠ 1 / 2`, vectors in
`LinearMap.ker (P.map Complex.re - μ • 1).mulVecLin` and
`LinearMap.ker (P.map Complex.re - (1 - μ) • 1).mulVecLin` are orthogonal. -/
theorem IsHermitian.dotProduct_eq_zero_of_mem_ker_sub_smul {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) {μ : ℝ} (hμ : μ ≠ 1 / 2) {x y : ι → ℝ}
    (hx : x ∈ LinearMap.ker (P.map Complex.re - μ • (1 : Matrix ι ι ℝ)).mulVecLin)
    (hy : y ∈ LinearMap.ker (P.map Complex.re - (1 - μ) • (1 : Matrix ι ι ℝ)).mulVecLin) :
    x ⬝ᵥ y = 0 := by
  have hne : μ ≠ 1 - μ := fun heq ↦ hμ (by linarith)
  exact (IsHermitian.isSymm_map_re hP).dotProduct_eq_zero_of_mulVec_eq_smul
    (mulVec_ker_sub_eq_smul hx) (mulVec_ker_sub_eq_smul hy) hne

end EigenspacePairing

/-! ### 3. Two-by-Two Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Rank-1 Hermitian complex projection witness `(1/5) * [[1, 2*I], [-2*I, 4]]`. -/
@[expose]
noncomputable def hermIdemFinTwoWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 5 : ℂ)
    | 0, 1 => (2 / 5 : ℂ) * Complex.I
    | 1, 0 => (-2 / 5 : ℂ) * Complex.I
    | 1, 1 => (4 / 5 : ℂ)

/-- Non-Hermitian complex idempotent witness `(1/4) * [[1, I], [-3*I, 3]]`. -/
@[expose]
noncomputable def nonHermIdemFinTwoWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 4 : ℂ)
    | 0, 1 => (1 / 4 : ℂ) * Complex.I
    | 1, 0 => (-3 / 4 : ℂ) * Complex.I
    | 1, 1 => (3 / 4 : ℂ)

/-- Real projection witness `[[1, 0], [0, 0]]` over `ℂ`, illustrating failure at `μ ∈ {0, 1}`. -/
@[expose]
def realProjFinTwoWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | _, _ => 0

/-- Non-idempotent witness `diag(1/5 + I, 4/5 + I)`, illustrating necessity of `P * P = P`. -/
@[expose]
noncomputable def nonIdemFinTwoWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 5 : ℂ) + Complex.I
    | 1, 1 => (4 / 5 : ℂ) + Complex.I
    | _, _ => 0

/-- `hermIdemFinTwoWitness` is Hermitian. -/
theorem isHermitian_hermIdemFinTwoWitness : hermIdemFinTwoWitness.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    refine Complex.ext ?_ ?_ <;>
    simp [hermIdemFinTwoWitness] <;> norm_num

/-- `hermIdemFinTwoWitness` is idempotent. -/
theorem isIdempotentElem_hermIdemFinTwoWitness : IsIdempotentElem hermIdemFinTwoWitness := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    refine Complex.ext ?_ ?_ <;>
    simp [hermIdemFinTwoWitness, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma diag_two_ker_eq_span_fst {a b μ : ℝ} (ha : a = μ) (hb : b ≠ μ) :
    LinearMap.ker (Matrix.diagonal ![a, b] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin =
      Submodule.span ℝ {Pi.single 0 (1 : ℝ)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have h1 := congrFun (mulVec_ker_sub_eq_smul hx) 1
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul] at h1
    have hx1 : x 1 = 0 := mul_left_cancel₀ (sub_ne_zero.mpr hb) (by linarith)
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    ext k; fin_cases k <;> simp [hx1]
  · rintro x rfl
    refine mem_ker_sub_of_mulVec_eq_smul ?_
    ext k; fin_cases k <;> simp [ha]

private lemma diag_two_ker_eq_span_snd {a b μ : ℝ} (ha : a ≠ μ) (hb : b = μ) :
    LinearMap.ker (Matrix.diagonal ![a, b] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin =
      Submodule.span ℝ {Pi.single 1 (1 : ℝ)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have h0 := congrFun (mulVec_ker_sub_eq_smul hx) 0
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
    have hx0 : x 0 = 0 := mul_left_cancel₀ (sub_ne_zero.mpr ha) (by linarith)
    refine Submodule.mem_span_singleton.mpr ⟨x 1, ?_⟩
    ext k; fin_cases k <;> simp [hx0]
  · rintro x rfl
    refine mem_ker_sub_of_mulVec_eq_smul ?_
    ext k; fin_cases k <;> simp [hb]

/-- For `hermIdemFinTwoWitness`, the real part has `(1/5)`- and `(4/5)`-eigenspaces both of
dimension `1`, matching `finrank_ker_map_re_sub_smul_eq` on `μ = 1/5 ∈ (0, 1)`. -/
theorem finrank_ker_hermIdemFinTwoWitness :
    Module.finrank ℝ
        (LinearMap.ker (hermIdemFinTwoWitness.map Complex.re -
          (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin) = 1 ∧
      Module.finrank ℝ
        (LinearMap.ker (hermIdemFinTwoWitness.map Complex.re -
          (1 - 1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin) = 1 := by
  have hre : hermIdemFinTwoWitness.map Complex.re = Matrix.diagonal ![1 / 5, 4 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermIdemFinTwoWitness]
  have h15 : LinearMap.ker (hermIdemFinTwoWitness.map Complex.re -
      (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin =
      Submodule.span ℝ {Pi.single 0 (1 : ℝ)} := by
    rw [hre]; exact diag_two_ker_eq_span_fst rfl (by norm_num)
  have h45 : LinearMap.ker (hermIdemFinTwoWitness.map Complex.re -
      (1 - 1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin =
      Submodule.span ℝ {Pi.single 1 (1 : ℝ)} := by
    rw [hre]; exact diag_two_ker_eq_span_snd (by norm_num) (by norm_num)
  have hne0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hne1 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  rw [h15, h45, finrank_span_singleton hne0, finrank_span_singleton hne1]
  exact ⟨rfl, rfl⟩

/-- `nonHermIdemFinTwoWitness` is idempotent. -/
theorem isIdempotentElem_nonHermIdemFinTwoWitness :
    IsIdempotentElem nonHermIdemFinTwoWitness := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    refine Complex.ext ?_ ?_ <;>
    simp [nonHermIdemFinTwoWitness, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `nonHermIdemFinTwoWitness` is not Hermitian, showing Hermiticity is not required for
idempotence pairing. -/
theorem not_isHermitian_nonHermIdemFinTwoWitness :
    ¬ nonHermIdemFinTwoWitness.IsHermitian := by
  intro h
  have h01 := congrFun (congrFun h.eq 0) 1
  simp only [Matrix.conjTranspose_apply, nonHermIdemFinTwoWitness] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- `realProjFinTwoWitness` is idempotent. -/
theorem isIdempotentElem_realProjFinTwoWitness :
    IsIdempotentElem realProjFinTwoWitness := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realProjFinTwoWitness, Matrix.mul_apply, Fin.sum_univ_two]

/-- At `μ = 0`, `imPartKerMap` fails to be bijective on `realProjFinTwoWitness`. -/
theorem not_bijective_realProjFinTwoWitness_zero :
    ¬ Function.Bijective (imPartKerMap isIdempotentElem_realProjFinTwoWitness 0) := by
  intro hbij
  let x : LinearMap.ker (realProjFinTwoWitness.map Complex.re -
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin :=
    ⟨Pi.single 1 1, mem_ker_sub_of_mulVec_eq_smul <| by
      ext k; fin_cases k <;>
        simp [realProjFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hx0 : imPartKerMap isIdempotentElem_realProjFinTwoWitness 0 x = 0 := Subtype.ext <| by
    rw [coe_imPartKerMap_apply]
    ext k; fin_cases k <;>
      simp [realProjFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hzero : x = 0 := hbij.1 (hx0.trans (map_zero _).symm)
  have h1 := congrFun (congrArg Subtype.val hzero) 1
  simp [x] at h1

/-- At `μ = 1`, `imPartKerMap` fails to be bijective on `realProjFinTwoWitness`. -/
theorem not_bijective_realProjFinTwoWitness_one :
    ¬ Function.Bijective (imPartKerMap isIdempotentElem_realProjFinTwoWitness 1) := by
  intro hbij
  let x : LinearMap.ker (realProjFinTwoWitness.map Complex.re -
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin :=
    ⟨Pi.single 0 1, mem_ker_sub_of_mulVec_eq_smul <| by
      ext k; fin_cases k <;>
        simp [realProjFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hx0 : imPartKerMap isIdempotentElem_realProjFinTwoWitness 1 x = 0 := Subtype.ext <| by
    rw [coe_imPartKerMap_apply]
    ext k; fin_cases k <;>
      simp [realProjFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hzero : x = 0 := hbij.1 (hx0.trans (map_zero _).symm)
  have h0 := congrFun (congrArg Subtype.val hzero) 0
  simp [x] at h0

/-- For the zero idempotent `0 : Matrix (Fin 2) (Fin 2) ℂ`, `μ = 0` and `μ = 1` have unequal
eigenspace dimensions (`2 ≠ 0`), proving sharpness of `μ ∈ (0, 1)` for dimension equality. -/
theorem finrank_ker_zero_finTwo_ne :
    Module.finrank ℝ
        (LinearMap.ker ((0 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re -
          (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin) ≠
      Module.finrank ℝ
        (LinearMap.ker ((0 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re -
          (1 - 0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin) := by
  have h0 : ((0 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re -
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin = 0 := by
    ext x k; simp
  have h1 : LinearMap.ker ((0 : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re -
      (1 - 0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hkx := mulVec_ker_sub_eq_smul hx
    ext k
    have hk := congrFun hkx k
    simp only [Matrix.map_apply, Matrix.zero_apply, Complex.zero_re, Matrix.mulVec, dotProduct,
      zero_mul, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul, sub_zero, one_mul] at hk
    exact hk.symm
  rw [h0, LinearMap.ker_zero, finrank_top, h1, finrank_bot, Module.finrank_fin_fun]
  norm_num

/-- `nonIdemFinTwoWitness` is not idempotent and sends `e₀ ∈ ker (A - (1/5) • 1)` outside
`ker (A - (4/5) • 1)`. -/
theorem not_isIdempotentElem_nonIdemFinTwoWitness :
    ¬ IsIdempotentElem nonIdemFinTwoWitness ∧
      Pi.single 0 (1 : ℝ) ∈
        LinearMap.ker (nonIdemFinTwoWitness.map Complex.re -
          (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin ∧
      nonIdemFinTwoWitness.map Complex.im *ᵥ Pi.single 0 (1 : ℝ) ∉
        LinearMap.ker (nonIdemFinTwoWitness.map Complex.re -
          (1 - 1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin := by
  refine ⟨fun hid ↦ ?_, mem_ker_sub_of_mulVec_eq_smul ?_, fun hmem ↦ ?_⟩
  · have h00 := congrFun (congrFun hid.eq 0) 0
    simp only [nonIdemFinTwoWitness, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re] at hre
    norm_num at hre
  · ext k; fin_cases k <;> simp [nonIdemFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have h0 := congrFun (mulVec_ker_sub_eq_smul hmem) 0
    simp only [nonIdemFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h0
    norm_num at h0

end Witnesses

end PaperLib.Matrix
