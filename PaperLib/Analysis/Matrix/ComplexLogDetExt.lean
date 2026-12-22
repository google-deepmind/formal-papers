module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.NumericalRange
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Complex Log-Determinant Calculus, Shifted Gram Matrices, and Resolvent Stability

This module develops real Fréchet differential calculus for `M ↦ Real.log (RCLike.re M.det)`
around complex positive-definite matrices, spectral and determinant theory for shifted Gram
matrices `1 + B * Q * Bᴴ`, Frobenius/gradient chain rules on `Matrix.HermFrobenius`, rectangular
complex matrices, and `EuclideanSpace ℂ p` diagonals, mixed Frobenius–operator norm inequalities,
and resolvent Lipschitz bounds via the resolvent identity.

## Main declarations

- **Complex positive-definite determinants and shifted Gram matrices (`ComplexPosDefGram`)**:
  `Matrix.PosDef.re_det_pos_of_rclike`, `Matrix.PosDef.ofReal_re_det`, `Matrix.PosDef.det_ne_zero`,
  `Matrix.posSemidef_mul_mul_conjTranspose`, `Matrix.PosSemidef.posDef_one_add_of_rclike`,
  `Matrix.posDef_one_add_mul_mul_conjTranspose`, `Matrix.isUnit_one_add_mul_mul_conjTranspose`,
  `Matrix.re_det_one_add_mul_mul_conjTranspose_pos`,
  `Matrix.one_le_re_det_one_add_mul_mul_conjTranspose`,
  `Matrix.PosSemidef.l2_opNorm_inv_one_add_le_one`, `Matrix.l2_opNorm_inv_one_add_le_one`,
  `Matrix.one_le_minEigenvalue_one_add_of_posSemidef`.
- **Real Fréchet calculus of `log (re det)` (`ComplexLogDetDeriv`)**:
  `Matrix.reTraceMulCLM`, `Matrix.reTraceMulFrobCLM`, `Matrix.frobeniusRealDual`,
  `Matrix.hasFDerivAt_re_log_det_of_posDef`, `Matrix.fderiv_re_log_det_apply_of_posDef`,
  `Matrix.hasFDerivAt_re_log_det_of_posDef_frobenius`,
  `Matrix.fderiv_re_log_det_apply_of_posDef_frobenius`,
  `Matrix.hasDerivAt_re_log_det_add_smul_of_posDef`,
  `Matrix.hasFDerivAt_re_log_det_one_add_hermFrobenius`,
  `Matrix.hasFDerivAt_re_log_det_one_add_hermFrobenius_of_posSemidef`,
  `Matrix.hasGradientAt_re_log_det_one_add_hermFrobenius`,
  `Matrix.frobenius_real_inner_complex_eq_re_trace_mul`,
  `Matrix.hasFDerivAt_re_log_det_one_add_bilin`,
  `Matrix.hasFDerivAt_re_log_det_one_add_bilin_of_posSemidef`,
  `Matrix.hasGradientAt_re_log_det_one_add_bilin`,
  `Matrix.star_diag_eq_diag_conjTranspose`,
  `Matrix.hasFDerivAt_re_log_det_one_add_diagonal`,
  `Matrix.hasFDerivAt_re_log_det_one_add_diagonal_of_posSemidef`,
  `Matrix.hasGradientAt_re_log_det_one_add_diagonal`.
- **Mixed Frobenius–operator bounds and resolvent stability (`ResolventFrobenius`)**:
  `Matrix.l2_opNorm_mul_frobenius_norm_le`, `Matrix.frobenius_norm_mul_l2_opNorm_le`,
  `Matrix.PosSemidef.frobenius_norm_inv_one_add_sub_le`,
  `Matrix.frobenius_norm_inv_one_add_sub_le`,
  `Matrix.frobenius_norm_inv_one_add_sub_le_frobenius`,
  `Matrix.l2_opNorm_inv_one_add_sub_le`, `Matrix.frobenius_norm_inv_one_add_bilin_sub_le`.
- **Two-dimensional non-vacuity and sharpness witnesses (`FinTwoWitnesses`)**:
  `Matrix.re_det_pos_and_fderiv_witness_fin_two`,
  `Matrix.one_add_mul_mul_conjTranspose_witness_fin_two`,
  `Matrix.not_posDef_and_not_differentiableAt_re_log_det_fin_two`,
  `Matrix.not_l2_opNorm_inv_one_add_le_one_of_not_posSemidef_fin_two`.

## References

* Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam Ratnarajah,
  Symeon Chatzinotas, *Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted
  Holographic MIMO Communications*, arXiv:2402.16415 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Complex Positive-Definite Determinants and Shifted Gram Matrices -/

section ComplexPosDefGram

/-- For a positive-definite matrix `A : Matrix n n 𝕜` over `[RCLike 𝕜]`, the real part of its
determinant is strictly positive: `0 < RCLike.re A.det`. -/
theorem PosDef.re_det_pos_of_rclike {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : 0 < RCLike.re A.det := by
  have hdet : RCLike.re A.det = ∏ i : n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  rw [hdet]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- For a positive-definite matrix `A : Matrix n n 𝕜` over `[RCLike 𝕜]`, its determinant is
the coercion of its real part: `((RCLike.re A.det : ℝ) : 𝕜) = A.det`. -/
theorem PosDef.ofReal_re_det {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : ((RCLike.re A.det : ℝ) : 𝕜) = A.det :=
  hA.isHermitian.ofReal_re_det

/-- Every positive-definite matrix over `[RCLike 𝕜]` has nonzero determinant. -/
theorem PosDef.det_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : A.det ≠ 0 := by
  intro h0
  have hpos := hA.re_det_pos_of_rclike
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Congruence by a rectangular matrix `B` preserves positive semidefiniteness: if
`Q : Matrix m m 𝕜` is `PosSemidef`, then `B * Q * Bᴴ` is `PosSemidef`. -/
theorem posSemidef_mul_mul_conjTranspose {𝕜 r m : Type*} [RCLike 𝕜] [Fintype m]
    (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    (B * Q * Bᴴ).PosSemidef :=
  hQ.mul_mul_conjTranspose_same B

/-- Adding a positive-semidefinite matrix `P` to the identity yields a positive-definite matrix
`1 + P`. -/
theorem PosSemidef.posDef_one_add_of_rclike {𝕜 r : Type*} [RCLike 𝕜] [Finite r] [DecidableEq r]
    {P : Matrix r r 𝕜} (hP : P.PosSemidef) : (1 + P).PosDef := by
  have := Fintype.ofFinite r
  exact PosDef.one.add_posSemidef hP

/-- If `Q : Matrix m m 𝕜` is positive semidefinite, then the shifted Gram matrix
`1 + B * Q * Bᴴ` is positive definite. -/
theorem posDef_one_add_mul_mul_conjTranspose {𝕜 r m : Type*} [RCLike 𝕜] [Finite r]
    [DecidableEq r] [Fintype m] (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    (1 + B * Q * Bᴴ).PosDef :=
  (posSemidef_mul_mul_conjTranspose B hQ).posDef_one_add_of_rclike

/-- If `Q : Matrix m m 𝕜` is positive semidefinite, then `1 + B * Q * Bᴴ` is invertible. -/
theorem isUnit_one_add_mul_mul_conjTranspose {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype m] (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    IsUnit (1 + B * Q * Bᴴ) :=
  (posDef_one_add_mul_mul_conjTranspose B hQ).isUnit

/-- If `Q : Matrix m m 𝕜` is positive semidefinite, then `0 < RCLike.re (1 + B * Q * Bᴴ).det`. -/
theorem re_det_one_add_mul_mul_conjTranspose_pos {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype m] (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    0 < RCLike.re (1 + B * Q * Bᴴ).det :=
  (posDef_one_add_mul_mul_conjTranspose B hQ).re_det_pos_of_rclike

/-- If `Q : Matrix m m 𝕜` is positive semidefinite, then `1 ≤ RCLike.re (1 + B * Q * Bᴴ).det`. -/
theorem one_le_re_det_one_add_mul_mul_conjTranspose {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype m] (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    1 ≤ RCLike.re (1 + B * Q * Bᴴ).det := by
  have h1 : (1 : 𝕜) ≤ (1 + B * Q * Bᴴ).det :=
    (posSemidef_mul_mul_conjTranspose B hQ).one_le_det_one_add
  simpa using (RCLike.le_iff_re_im.mp h1).1

/-- On a nonempty finite index type, every eigenvalue of `1 + P` with `P.PosSemidef` satisfies
`1 ≤ λ_min(1 + P)`. -/
theorem one_le_minEigenvalue_one_add_of_posSemidef {𝕜 r : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Nonempty r] {P : Matrix r r 𝕜} (hP : P.PosSemidef) :
    1 ≤ Matrix.IsHermitian.minEigenvalue hP.posDef_one_add_of_rclike.isHermitian := by
  have hle := IsHermitian.le_minEigenvalue_add
    (isHermitian_one : (1 : Matrix r r 𝕜).IsHermitian) hP.isHermitian
  have h1 : (isHermitian_one : (1 : Matrix r r 𝕜).IsHermitian).minEigenvalue = 1 :=
    IsHermitian.minEigenvalue_one
  have hP0 : 0 ≤ hP.isHermitian.minEigenvalue :=
    hP.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP
  have hcongr : (isHermitian_one.add hP.isHermitian).minEigenvalue =
      Matrix.IsHermitian.minEigenvalue hP.posDef_one_add_of_rclike.isHermitian :=
    IsHermitian.minEigenvalue_congr rfl _ _
  linarith

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, if `P : Matrix r r 𝕜` is positive semidefinite, then
`‖(1 + P)⁻¹‖ ≤ 1`. -/
theorem PosSemidef.l2_opNorm_inv_one_add_le_one {𝕜 r : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] {P : Matrix r r 𝕜} (hP : P.PosSemidef) : ‖(1 + P)⁻¹‖ ≤ 1 := by
  have hacc : P.IsAccretive := isAccretive_iff_dotProduct.mpr fun v ↦ hP.re_dotProduct_nonneg v
  exact hacc.l2_opNorm_inv_one_add_le_one

/-- Under `Matrix.Norms.L2Operator`, if `Q : Matrix m m 𝕜` is positive semidefinite, then
`‖(1 + B * Q * Bᴴ)⁻¹‖ ≤ 1`. -/
theorem l2_opNorm_inv_one_add_le_one {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    [Fintype m] (B : Matrix r m 𝕜) {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
    ‖(1 + B * Q * Bᴴ)⁻¹‖ ≤ 1 :=
  (posSemidef_mul_mul_conjTranspose B hQ).l2_opNorm_inv_one_add_le_one

end L2OperatorBounds

end ComplexPosDefGram

/-! ### 2. Real Fréchet Differentiability of `M ↦ Real.log (RCLike.re M.det)` -/

section ComplexLogDetDeriv

section GeneralDetDeriv

private lemma re_trace_mul_smul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (C : Matrix m n 𝕜) (r : ℝ) (H : Matrix n m 𝕜) :
    RCLike.re (C * (r • H)).trace = r * RCLike.re (C * H).trace := by
  rw [Matrix.mul_smul, trace_smul, RCLike.smul_re]

section OperatorNormDet

open scoped Matrix.Norms.Operator

/-- Continuous `ℝ`-linear trace pairing `H ↦ RCLike.re (C * H).trace` under
`Matrix.Norms.Operator`. -/
def reTraceMulCLM {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (C : Matrix n n 𝕜) :
    Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ RCLike.re (C * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, trace_add, map_add]
      map_smul' := fun r H ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using re_trace_mul_smul C r H }

@[simp, grind =]
lemma reTraceMulCLM_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (C H : Matrix n n 𝕜) :
    reTraceMulCLM C H = RCLike.re (C * H).trace := rfl

private lemma re_log_det_isLittleO_linfty {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M in 𝓝 A,
      ‖Real.log (RCLike.re M.det) - Real.log (RCLike.re A.det) -
          RCLike.re (A⁻¹ * (M - A)).trace‖ ≤ c * ‖M - A‖ := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_ne_zero
  have hdet_real := (Matrix.hasFDerivAt_det hunit).restrictScalars ℝ
  have hre : HasFDerivAt (fun M : Matrix n n 𝕜 ↦ RCLike.re M.det)
      ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp _) A :=
    RCLike.reCLM.hasFDerivAt.comp A hdet_real
  have hlog := hre.log hA.re_det_pos_of_rclike.ne'
  have hiso := (Asymptotics.isLittleO_iff.mp hlog.isLittleO) hc
  refine hiso.mono fun M hM ↦ ?_
  change ‖Real.log (RCLike.re M.det) - Real.log (RCLike.re A.det) -
      (RCLike.re A.det)⁻¹ * RCLike.re (A.det * (A⁻¹ * (M - A)).trace)‖ ≤ c * ‖M - A‖ at hM
  have hterm : (RCLike.re A.det)⁻¹ * RCLike.re (A.det * (A⁻¹ * (M - A)).trace) =
      RCLike.re (A⁻¹ * (M - A)).trace := by
    have h1 : RCLike.re (((RCLike.re A.det : ℝ) : 𝕜) * (A⁻¹ * (M - A)).trace) =
        RCLike.re A.det * RCLike.re (A⁻¹ * (M - A)).trace := by
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
    calc (RCLike.re A.det)⁻¹ * RCLike.re (A.det * (A⁻¹ * (M - A)).trace)
        = (RCLike.re A.det)⁻¹ *
            RCLike.re (((RCLike.re A.det : ℝ) : 𝕜) * (A⁻¹ * (M - A)).trace) := by
          rw [hA.ofReal_re_det]
      _ = (RCLike.re A.det)⁻¹ * (RCLike.re A.det * RCLike.re (A⁻¹ * (M - A)).trace) := by
          rw [h1]
      _ = RCLike.re (A⁻¹ * (M - A)).trace := inv_mul_cancel_left₀ hA.re_det_pos_of_rclike.ne' _
  rw [hterm] at hM
  exact hM

/-- Under `Matrix.Norms.Operator`, at a positive-definite matrix `A : Matrix n n 𝕜` over
`[RCLike 𝕜]`, the function `M ↦ Real.log (RCLike.re M.det)` has real Fréchet derivative
`H ↦ RCLike.re (A⁻¹ * H).trace`. -/
theorem hasFDerivAt_re_log_det_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix n n 𝕜 ↦ Real.log (RCLike.re M.det))
      (reTraceMulCLM A⁻¹) A := by
  let := Matrix.linftyOpNormedAddCommGroup (m := n) (n := n) (α := 𝕜)
  let := Matrix.linftyOpNormedSpace (R := ℝ) (m := n) (n := n) (α := 𝕜)
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have h : ∀ᶠ M in 𝓝 A,
      ‖Real.log (RCLike.re M.det) - Real.log (RCLike.re A.det) -
          RCLike.re (A⁻¹ * (M - A)).trace‖ ≤ c * ‖M - A‖ :=
    re_log_det_isLittleO_linfty hA hc
  exact h

/-- Under `Matrix.Norms.Operator`, explicit evaluation of `fderiv ℝ (fun M ↦ Real.log (RCLike.re
M.det)) A H` at a positive-definite matrix `A : Matrix n n 𝕜`. -/
theorem fderiv_re_log_det_apply_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (H : Matrix n n 𝕜) :
    fderiv ℝ (fun M : Matrix n n 𝕜 ↦ Real.log (RCLike.re M.det)) A H =
      RCLike.re (A⁻¹ * H).trace :=
  DFunLike.congr_fun (hasFDerivAt_re_log_det_of_posDef hA).fderiv H

end OperatorNormDet

section FrobeniusNormDet

open scoped Matrix.Norms.Frobenius

/-- Continuous `ℝ`-linear trace pairing `H ↦ RCLike.re (C * H).trace` under
`Matrix.Norms.Frobenius`. -/
def reTraceMulFrobCLM {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (C : Matrix n n 𝕜) :
    Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ RCLike.re (C * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, trace_add, map_add]
      map_smul' := fun r H ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using re_trace_mul_smul C r H }

@[simp, grind =]
lemma reTraceMulFrobCLM_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (C H : Matrix n n 𝕜) :
    reTraceMulFrobCLM C H = RCLike.re (C * H).trace := rfl

open scoped NNReal in
private lemma linfty_opNorm_le_card_mul_frobenius_norm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (H : Matrix n n 𝕜) :
    @Norm.norm (Matrix n n 𝕜) Matrix.linftyOpNormedAddCommGroup.toNorm H ≤
      (Fintype.card n : ℝ) * ‖H‖ := by
  let frobNN : ℝ≥0 := ⟨‖H‖, norm_nonneg H⟩
  have hnn : (Finset.univ : Finset n).sup (fun i : n ↦ ∑ j : n, ‖H i j‖₊) ≤
      (Fintype.card n : ℝ≥0) * frobNN := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : n, ‖H i j‖₊
        ≤ ∑ _j : n, frobNN := Finset.sum_le_sum fun j _ ↦
            NNReal.coe_le_coe.mp (norm_apply_le_frobenius_norm H i j)
      _ = (Fintype.card n : ℝ≥0) * frobNN := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcoe := NNReal.coe_le_coe.mpr hnn
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hcoe
  have hdef : @Norm.norm (Matrix n n 𝕜) Matrix.linftyOpNormedAddCommGroup.toNorm H =
      (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖H i j‖₊ : ℝ≥0) : ℝ) := by
    let _ := Matrix.linftyOpNormedAddCommGroup (m := n) (n := n) (α := 𝕜)
    exact Matrix.linfty_opNorm_def H
  exact hdef.trans_le hcoe

/-- Under `Matrix.Norms.Frobenius`, at a positive-definite matrix `A : Matrix n n 𝕜` over
`[RCLike 𝕜]`, the function `M ↦ Real.log (RCLike.re M.det)` has real Fréchet derivative
`H ↦ RCLike.re (A⁻¹ * H).trace`. -/
theorem hasFDerivAt_re_log_det_of_posDef_frobenius {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix n n 𝕜 ↦ Real.log (RCLike.re M.det))
      (reTraceMulFrobCLM A⁻¹) A := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := n) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := n) (n := n) (α := 𝕜)
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  by_cases hn : IsEmpty n
  · filter_upwards with M
    have hMA : M = A := Subsingleton.elim M A
    subst hMA
    have h0 : ‖Real.log (RCLike.re M.det) - Real.log (RCLike.re M.det) -
        RCLike.re (M⁻¹ * (M - M)).trace‖ ≤ c * ‖M - M‖ := by
      simp [sub_self]
    exact h0
  · have : Nonempty n := not_isEmpty_iff.mp hn
    have hpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hOp' : ∀ᶠ M in 𝓝 A,
        ‖Real.log (RCLike.re M.det) - Real.log (RCLike.re A.det) -
            RCLike.re (A⁻¹ * (M - A)).trace‖ ≤
          (c / (Fintype.card n : ℝ)) *
            @Norm.norm (Matrix n n 𝕜) Matrix.linftyOpNormedAddCommGroup.toNorm (M - A) :=
      re_log_det_isLittleO_linfty hA (div_pos hc hpos)
    refine hOp'.mono fun M hM ↦ hM.trans ?_
    calc (c / (Fintype.card n : ℝ)) *
          @Norm.norm (Matrix n n 𝕜) Matrix.linftyOpNormedAddCommGroup.toNorm (M - A)
        ≤ (c / (Fintype.card n : ℝ)) * ((Fintype.card n : ℝ) * ‖M - A‖) :=
          mul_le_mul_of_nonneg_left (linfty_opNorm_le_card_mul_frobenius_norm (M - A))
            (div_pos hc hpos).le
      _ = c * ‖M - A‖ := by field_simp [hpos.ne']

/-- Under `Matrix.Norms.Frobenius`, explicit evaluation of `fderiv ℝ (fun M ↦ Real.log (RCLike.re
M.det)) A H` at a positive-definite matrix `A : Matrix n n 𝕜`. -/
theorem fderiv_re_log_det_apply_of_posDef_frobenius {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) (H : Matrix n n 𝕜) :
    fderiv ℝ (fun M : Matrix n n 𝕜 ↦ Real.log (RCLike.re M.det)) A H =
      RCLike.re (A⁻¹ * H).trace :=
  DFunLike.congr_fun (hasFDerivAt_re_log_det_of_posDef_frobenius hA).fderiv H

private lemma hasFDerivAt_const_add_matrix {𝕜 m n E : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix m n 𝕜} {f' : E →L[ℝ] Matrix m n 𝕜} {x : E} (c : Matrix m n 𝕜)
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ c + f y) f' x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := 𝕜)
  have hf' : HasFDerivAt f f' x := hf
  exact hf'.const_add c

private lemma hasFDerivAt_comp_matrix_right {𝕜 m n E G : Type*} [RCLike 𝕜] [Finite m]
    [Finite n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Matrix m n 𝕜 → G} {g' : Matrix m n 𝕜 →L[ℝ] G}
    {f : E → Matrix m n 𝕜} {f' : E →L[ℝ] Matrix m n 𝕜} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) :
    HasFDerivAt (g ∘ f) (g'.comp f') x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := 𝕜)
  exact hg.comp x hf

private lemma hasFDerivAt_comp_matrix_matrix {𝕜 m n p q G : Type*} [RCLike 𝕜]
    [Finite m] [Finite n] [Finite p] [Finite q]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Matrix p q 𝕜 → G} {g' : Matrix p q 𝕜 →L[ℝ] G}
    {f : Matrix m n 𝕜 → Matrix p q 𝕜} {f' : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜} {x : Matrix m n 𝕜}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) :
    HasFDerivAt (g ∘ f) (g'.comp f') x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := q) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := p) (n := q) (α := 𝕜)
  exact hg.comp x hf

private lemma hasFDerivAt_matrix_of_isLittleO {𝕜 m n p q : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {f : Matrix m n 𝕜 → Matrix p q 𝕜} {f' : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜} {x : Matrix m n 𝕜}
    (hf : (fun x' ↦ f x' - f x - f' (x' - x)) =o[𝓝 x] fun x' ↦ x' - x) :
    HasFDerivAt f f' x := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := 𝕜)
  let := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := q) (α := 𝕜)
  let := Matrix.frobeniusNormedSpace (R := ℝ) (m := p) (n := q) (α := 𝕜)
  exact HasFDerivAt.of_isLittleO hf

private lemma hasDerivAt_comp_add_smul_matrix {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {f : Matrix n n 𝕜 → ℝ} {f' : Matrix n n 𝕜 →L[ℝ] ℝ} (A H : Matrix n n 𝕜)
    (hf : HasFDerivAt f f' A) :
    HasDerivAt (fun t : ℝ ↦ f (A + t • H)) (f' H) 0 := by
  have := Fintype.ofFinite n
  let lineCLM : ℝ →L[ℝ] Matrix n n 𝕜 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) H
  have hline : HasFDerivAt (fun t : ℝ ↦ A + t • H) lineCLM 0 :=
    hasFDerivAt_const_add_matrix A lineCLM.hasFDerivAt
  have hf0 : HasFDerivAt f f' (A + (0 : ℝ) • H) := by simpa only [zero_smul, add_zero] using hf
  have hcomp := hasFDerivAt_comp_matrix_right hline hf0
  refine hcomp.hasDerivAt.congr_deriv ?_
  simp [lineCLM]

/-- Directional derivative along `t ↦ A + (t : 𝕜) • H` at `t = 0` for positive-definite
`A : Matrix n n 𝕜`. -/
theorem hasDerivAt_re_log_det_add_smul_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) (H : Matrix n n 𝕜) :
    HasDerivAt (fun t : ℝ ↦ Real.log (RCLike.re (A + (t : 𝕜) • H).det))
      (RCLike.re (A⁻¹ * H).trace) 0 := by
  have hsmul (t : ℝ) : A + (t : 𝕜) • H = A + t • H := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  simp_rw [hsmul]
  exact hasDerivAt_comp_add_smul_matrix A H (hasFDerivAt_re_log_det_of_posDef_frobenius hA)

end FrobeniusNormDet

end GeneralDetDeriv

/-! #### Chain rules on `Matrix.HermFrobenius`, bilinear Gram maps, and `EuclideanSpace ℂ p` -/

section ChainRules

open scoped Matrix.Norms.Frobenius

/-- Real Frobenius inner product on complex matrices equals `((Aᴴ * B).trace).re`. -/
theorem frobenius_real_inner_complex_eq_re_trace_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    inner ℝ A B = ((Aᴴ * B).trace).re := by
  calc inner ℝ A B = ∑ i : m, ∑ j : n, inner ℝ (A i j) (B i j) :=
        Matrix.frobenius_inner_def A B
    _ = ∑ i : m, ∑ j : n, (conj (A i j) * B i j).re := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.inner, mul_comm, ← Complex.star_def, RCLike.star_def]
    _ = (∑ i : m, ∑ j : n, conj (A i j) * B i j).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Complex.re_sum _ _).symm
    _ = ((Aᴴ * B).trace).re := by
        rw [← Matrix.frobenius_inner_eq_sum_conj_mul (𝕜 := ℂ),
          Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Real Fréchet derivative on `Matrix.HermFrobenius m` of
`Q ↦ Real.log (Complex.re (1 + B * Q.toMatrix * Bᴴ).det)` at any `Q` where
`1 + B * Q.toMatrix * Bᴴ` is positive definite. -/
theorem hasFDerivAt_re_log_det_one_add_hermFrobenius {r m : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] (B : Matrix r m ℂ) {Q : HermFrobenius m}
    (hQ : (1 + B * Q.toMatrix * Bᴴ).PosDef) :
    HasFDerivAt
      (fun Q' : HermFrobenius m ↦ Real.log (Complex.re (1 + B * Q'.toMatrix * Bᴴ).det))
      (innerSL ℝ (HermFrobenius.ofIsHermitian (Bᴴ * (1 + B * Q.toMatrix * Bᴴ)⁻¹ * B)
        (isHermitian_conjTranspose_mul_mul B hQ.inv.isHermitian))) Q := by
  let L : HermFrobenius m →L[ℝ] Matrix r r ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ΔQ ↦ B * ΔQ.toMatrix * Bᴴ
        map_add' := fun X Y ↦ by
          rw [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by
          simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hL (ΔQ : HermFrobenius m) : L ΔQ = B * ΔQ.toMatrix * Bᴴ := rfl
  have hinner : HasFDerivAt (fun Q' : HermFrobenius m ↦ (1 : Matrix r r ℂ) + B * Q'.toMatrix * Bᴴ)
      L Q :=
    hasFDerivAt_const_add_matrix (1 : Matrix r r ℂ) L.hasFDerivAt
  have hcomp := hasFDerivAt_comp_matrix_right hinner (hasFDerivAt_re_log_det_of_posDef_frobenius hQ)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ΔQ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, reTraceMulFrobCLM_apply, RCLike.re_to_complex,
    innerSL_apply_apply, HermFrobenius.inner_eq_re_trace_mul,
    HermFrobenius.toMatrix_ofIsHermitian, hL]
  have htr : ((1 + B * Q.toMatrix * Bᴴ)⁻¹ * (B * ΔQ.toMatrix * Bᴴ)).trace =
      ((Bᴴ * (1 + B * Q.toMatrix * Bᴴ)⁻¹ * B) * ΔQ.toMatrix).trace := by
    calc ((1 + B * Q.toMatrix * Bᴴ)⁻¹ * (B * ΔQ.toMatrix * Bᴴ)).trace
        = ((1 + B * Q.toMatrix * Bᴴ)⁻¹ * B * ΔQ.toMatrix * Bᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Bᴴ * ((1 + B * Q.toMatrix * Bᴴ)⁻¹ * B * ΔQ.toMatrix)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Bᴴ * (1 + B * Q.toMatrix * Bᴴ)⁻¹ * B) * ΔQ.toMatrix).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr]

/-- Real Fréchet derivative on `Matrix.HermFrobenius m` of
`Q ↦ Real.log (Complex.re (1 + B * Q.toMatrix * Bᴴ).det)` at any positive-semidefinite `Q`. -/
theorem hasFDerivAt_re_log_det_one_add_hermFrobenius_of_posSemidef {r m : Type*} [Fintype r]
    [DecidableEq r] [Fintype m] (B : Matrix r m ℂ) {Q : HermFrobenius m}
    (hQ : Q.toMatrix.PosSemidef) :
    HasFDerivAt
      (fun Q' : HermFrobenius m ↦ Real.log (Complex.re (1 + B * Q'.toMatrix * Bᴴ).det))
      (innerSL ℝ (HermFrobenius.ofIsHermitian (Bᴴ * (1 + B * Q.toMatrix * Bᴴ)⁻¹ * B)
        (isHermitian_conjTranspose_mul_mul B
          (posDef_one_add_mul_mul_conjTranspose B hQ).inv.isHermitian))) Q :=
  hasFDerivAt_re_log_det_one_add_hermFrobenius B (posDef_one_add_mul_mul_conjTranspose B hQ)

/-- Gradient formulation of `Matrix.hasFDerivAt_re_log_det_one_add_hermFrobenius`. -/
theorem hasGradientAt_re_log_det_one_add_hermFrobenius {r m : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] (B : Matrix r m ℂ) {Q : HermFrobenius m}
    (hQ : (1 + B * Q.toMatrix * Bᴴ).PosDef) :
    HasGradientAt
      (fun Q' : HermFrobenius m ↦ Real.log (Complex.re (1 + B * Q'.toMatrix * Bᴴ).det))
      (HermFrobenius.ofIsHermitian (Bᴴ * (1 + B * Q.toMatrix * Bᴴ)⁻¹ * B)
        (isHermitian_conjTranspose_mul_mul B hQ.inv.isHermitian)) Q :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_re_log_det_one_add_hermFrobenius B hQ)

section BilinearAndDiagonal

/-- Continuous `ℝ`-linear Frobenius inner-product functional `X ↦ ⟪M, X⟫_ℝ` on `Matrix m n ℂ`
under `Matrix.Norms.Frobenius`, using the canonical `Matrix.module` structure. -/
def frobeniusRealDual {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    Matrix m n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ((Mᴴ * X).trace).re
      map_add' := fun X₁ X₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul] }

/-- Definitional expansion of `Matrix.frobeniusRealDual`. -/
theorem frobeniusRealDual_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobeniusRealDual M = LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ ((Mᴴ * X).trace).re
        map_add' := fun X₁ X₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        map_smul' := fun r X ↦ by
          simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul] } := rfl

/-- Evaluation of `Matrix.frobeniusRealDual` as a real trace pairing. -/
@[simp, grind =]
lemma frobeniusRealDual_apply {m n : Type*} [Fintype m] [Fintype n] (M X : Matrix m n ℂ) :
    frobeniusRealDual M X = ((Mᴴ * X).trace).re := rfl

/-- Pointwise agreement between `Matrix.frobeniusRealDual` and `inner ℝ`. -/
lemma frobeniusRealDual_eq_inner_apply {m n : Type*} [Fintype m] [Fintype n]
    (M X : Matrix m n ℂ) :
    frobeniusRealDual M X = inner ℝ M X :=
  (frobenius_real_inner_complex_eq_re_trace_mul M X).symm

/-- Pointwise agreement between `Matrix.frobeniusRealDual` and `innerSL ℝ`. -/
lemma frobeniusRealDual_eq_innerSL_apply {m n : Type*} [Fintype m] [Fintype n]
    (M X : Matrix m n ℂ) :
    frobeniusRealDual M X = innerSL ℝ M X := by
  rw [frobeniusRealDual_eq_inner_apply, innerSL_apply_apply]

/-- Explicit trace evaluation of `innerSL ℝ (2 • Mᴴ) ΔX` under `Matrix.Norms.Frobenius`. -/
theorem innerSL_two_smul_conjTranspose_apply {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix q p ℂ) (ΔX : Matrix p q ℂ) :
    innerSL ℝ ((2 : ℕ) • Mᴴ) ΔX = 2 * ((M * ΔX).trace).re := by
  rw [innerSL_apply_apply, frobenius_real_inner_complex_eq_re_trace_mul,
    two_smul, conjTranspose_add, conjTranspose_conjTranspose, Matrix.add_mul, trace_add,
    Complex.add_re, two_mul]

/-- Explicit trace evaluation of `frobeniusRealDual (2 • Mᴴ) ΔX` under
`Matrix.Norms.Frobenius`. -/
theorem frobeniusRealDual_two_smul_conjTranspose_apply {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix q p ℂ) (ΔX : Matrix p q ℂ) :
    frobeniusRealDual ((2 : ℕ) • Mᴴ) ΔX = 2 * ((M * ΔX).trace).re := by
  rw [frobeniusRealDual_eq_innerSL_apply, innerSL_two_smul_conjTranspose_apply]

/-- Real Fréchet derivative on `X : Matrix p q ℂ` (equipped with `Matrix.Norms.Frobenius`) of
`X ↦ Real.log (Complex.re (1 + (A * X * B) * Q * (A * X * B)ᴴ).det)` for Hermitian `Q`,
equal to `frobeniusRealDual (2 • (B * Q * (A * X * B)ᴴ * K * A)ᴴ)` (agreeing pointwise with
`innerSL ℝ (2 • (B * Q * (A * X * B)ᴴ * K * A)ᴴ)`) where
`K = (1 + (A * X * B) * Q * (A * X * B)ᴴ)⁻¹`. -/
theorem hasFDerivAt_re_log_det_one_add_bilin {r p q t : Type*} [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype q] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix q t ℂ) {Q : Matrix t t ℂ} (hQ : Q.IsHermitian)
    {X : Matrix p q ℂ} (hX : (1 + (A * X * B) * Q * (A * X * B)ᴴ).PosDef) :
    let H := A * X * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    HasFDerivAt
      (fun X' : Matrix p q ℂ ↦
        Real.log (Complex.re (1 + (A * X' * B) * Q * (A * X' * B)ᴴ).det))
      (frobeniusRealDual (2 • (B * Q * Hᴴ * K * A)ᴴ)) X := by
  intro H K
  let Dgram : Matrix p q ℂ →L[ℝ] Matrix r r ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ΔX ↦ (A * ΔX * B) * Q * Hᴴ + H * Q * (A * ΔX * B)ᴴ
        map_add' := fun Δ₁ Δ₂ ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]
          abel
        map_smul' := fun c Δ ↦ by
          ext i j
          simp [Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul] }
  have hDgram (ΔX : Matrix p q ℂ) : Dgram ΔX = (A * ΔX * B) * Q * Hᴴ + H * Q * (A * ΔX * B)ᴴ :=
    rfl
  have hgram : HasFDerivAt
      (fun X' : Matrix p q ℂ ↦ (1 : Matrix r r ℂ) + (A * X' * B) * Q * (A * X' * B)ᴴ)
      Dgram X := by
    refine hasFDerivAt_matrix_of_isLittleO ?_
    have hrem (X' : Matrix p q ℂ) :
        ((1 : Matrix r r ℂ) + (A * X' * B) * Q * (A * X' * B)ᴴ) - (1 + H * Q * Hᴴ) -
            Dgram (X' - X) =
          (A * (X' - X) * B) * Q * (A * (X' - X) * B)ᴴ := by
      have hsplit : A * X' * B = H + A * (X' - X) * B := by
        simp only [H, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
      rw [hDgram, hsplit]
      simp only [Matrix.add_mul, Matrix.mul_add, conjTranspose_add]
      abel
    have hsq : (fun X' : Matrix p q ℂ ↦ ‖X' - X‖ ^ 2) =o[𝓝 X] fun X' ↦ X' - X :=
      (Asymptotics.isLittleO_norm_pow_id one_lt_two).comp_tendsto
        (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    refine (Asymptotics.IsBigO.of_bound ((‖A‖ * ‖B‖) ^ 2 * ‖Q‖)
      (Eventually.of_forall fun X' ↦ ?_)).trans_isLittleO hsq
    rw [hrem X', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hL : ‖A * (X' - X) * B‖ ≤ ‖A‖ * ‖B‖ * ‖X' - X‖ := by
      calc ‖A * (X' - X) * B‖ ≤ ‖A * (X' - X)‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖A‖ * ‖X' - X‖) * ‖B‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖A‖ * ‖B‖ * ‖X' - X‖ := by ring
    calc ‖(A * (X' - X) * B) * Q * (A * (X' - X) * B)ᴴ‖
        ≤ ‖(A * (X' - X) * B) * Q‖ * ‖(A * (X' - X) * B)ᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖A * (X' - X) * B‖ * ‖Q‖) * ‖A * (X' - X) * B‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖A‖ * ‖B‖ * ‖X' - X‖) * ‖Q‖) * (‖A‖ * ‖B‖ * ‖X' - X‖) := by
          gcongr
      _ = (‖A‖ * ‖B‖) ^ 2 * ‖Q‖ * ‖X' - X‖ ^ 2 := by ring
  have hcomp := hasFDerivAt_comp_matrix_matrix hgram (hasFDerivAt_re_log_det_of_posDef_frobenius hX)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ΔX ↦ ?_)
  rw [frobeniusRealDual_two_smul_conjTranspose_apply]
  simp only [ContinuousLinearMap.comp_apply, reTraceMulFrobCLM_apply, RCLike.re_to_complex,
    hDgram, Matrix.mul_add, trace_add, Complex.add_re]
  have hterm1 : (K * ((A * ΔX * B) * Q * Hᴴ)).trace =
      ((B * Q * Hᴴ * K * A) * ΔX).trace := by
    calc (K * ((A * ΔX * B) * Q * Hᴴ)).trace
        = ((K * A * ΔX) * (B * Q * Hᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((B * Q * Hᴴ) * (K * A * ΔX)).trace := Matrix.trace_mul_comm _ _
      _ = ((B * Q * Hᴴ * K * A) * ΔX).trace := by simp only [Matrix.mul_assoc]
  have hterm2_re : (K * (H * Q * (A * ΔX * B)ᴴ)).trace.re =
      ((B * Q * Hᴴ * K * A) * ΔX).trace.re := by
    have hK : Kᴴ = K := hX.inv.isHermitian.eq
    have hconj : (K * (H * Q * (A * ΔX * B)ᴴ))ᴴ = (A * ΔX * B) * Q * Hᴴ * K := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, hK, Matrix.mul_assoc]
    have hre : (K * (H * Q * (A * ΔX * B)ᴴ)).trace.re =
        ((K * (H * Q * (A * ΔX * B)ᴴ))ᴴ).trace.re := by
      rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
    rw [hre, hconj]
    congr 1
    calc (((A * ΔX * B) * Q * Hᴴ * K)).trace
        = ((A * ΔX) * (B * Q * Hᴴ * K)).trace := by simp only [Matrix.mul_assoc]
      _ = ((B * Q * Hᴴ * K) * (A * ΔX)).trace := Matrix.trace_mul_comm _ _
      _ = ((B * Q * Hᴴ * K * A) * ΔX).trace := by simp only [Matrix.mul_assoc]
  rw [hterm1, hterm2_re, two_mul]

/-- Positive-semidefinite specialization of `Matrix.hasFDerivAt_re_log_det_one_add_bilin`,
removing the positive-definiteness assumption on `1 + (A * X * B) * Q * (A * X * B)ᴴ`. -/
theorem hasFDerivAt_re_log_det_one_add_bilin_of_posSemidef {r p q t : Type*} [Fintype r]
    [DecidableEq r] [Fintype p] [Fintype q] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix q t ℂ) {Q : Matrix t t ℂ} (hQ : Q.PosSemidef)
    (X : Matrix p q ℂ) :
    let H := A * X * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    HasFDerivAt
      (fun X' : Matrix p q ℂ ↦
        Real.log (Complex.re (1 + (A * X' * B) * Q * (A * X' * B)ᴴ).det))
      (frobeniusRealDual (2 • (B * Q * Hᴴ * K * A)ᴴ)) X :=
  hasFDerivAt_re_log_det_one_add_bilin A B hQ.isHermitian
    (posDef_one_add_mul_mul_conjTranspose (A * X * B) hQ)

/-- Gradient formulation of `Matrix.hasFDerivAt_re_log_det_one_add_bilin`. -/
theorem hasGradientAt_re_log_det_one_add_bilin {r p q t : Type*} [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype q] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix q t ℂ) {Q : Matrix t t ℂ} (hQ : Q.IsHermitian)
    {X : Matrix p q ℂ} (hX : (1 + (A * X * B) * Q * (A * X * B)ᴴ).PosDef) :
    let H := A * X * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    HasGradientAt
      (fun X' : Matrix p q ℂ ↦
        Real.log (Complex.re (1 + (A * X' * B) * Q * (A * X' * B)ᴴ).det))
      (2 • (B * Q * Hᴴ * K * A)ᴴ) X := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h := (Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_re_log_det_one_add_bilin A B hQ hX).isLittleO) hc
  refine h.mono fun X' hX' ↦ ?_
  rw [← frobeniusRealDual_eq_inner_apply]
  exact hX'

/-- Entrywise conjugate of the diagonal of a square matrix equals the diagonal of its conjugate
transpose. -/
theorem star_diag_eq_diag_conjTranspose {R p : Type*} [Star R] (M : Matrix p p R) :
    star (Matrix.diag M) = Matrix.diag Mᴴ := by
  ext i
  rfl

private lemma innerSL_two_smul_star_diag_apply {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℂ) (Δv : EuclideanSpace ℂ p) :
    innerSL ℝ (WithLp.toLp 2 (2 • star (Matrix.diag M))) Δv =
      2 * ((M * Matrix.diagonal Δv.ofLp).trace).re := by
  rw [innerSL_apply_apply, PiLp.inner_apply]
  have hsum :
      ∑ i : p, inner ℝ ((WithLp.toLp 2 (2 • star (Matrix.diag M))) i) (Δv i) =
        ∑ i : p, 2 * (M i i * Δv.ofLp i).re := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ ((2 : ℕ) • star (M i i)) (Δv i) = _
    rw [two_smul, inner_add_left, ← two_mul, Complex.inner, ← Complex.star_def, star_star,
      mul_comm (Δv i) (M i i)]
  rw [hsum, ← Finset.mul_sum]
  simp_rw [Matrix.trace, Matrix.diag_apply]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Real Fréchet derivative on `v : EuclideanSpace ℂ p` of
`v ↦ Real.log (Complex.re (1 + (A * Matrix.diagonal v.ofLp * B) * Q * (A * Matrix.diagonal
v.ofLp * B)ᴴ).det)` for Hermitian `Q`, equal to
`innerSL ℝ (WithLp.toLp 2 (2 • star (Matrix.diag M)))` where `M = B * Q * Hᴴ * K * A`,
`H = A * Matrix.diagonal v.ofLp * B`, and `K = (1 + H * Q * Hᴴ)⁻¹`. -/
theorem hasFDerivAt_re_log_det_one_add_diagonal {r p t : Type*} [Fintype r] [DecidableEq r]
    [Fintype p] [DecidableEq p] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix p t ℂ) {Q : Matrix t t ℂ} (hQ : Q.IsHermitian)
    {v : EuclideanSpace ℂ p}
    (hv : (1 + (A * Matrix.diagonal v.ofLp * B) * Q *
      (A * Matrix.diagonal v.ofLp * B)ᴴ).PosDef) :
    let H := A * Matrix.diagonal v.ofLp * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    let M := B * Q * Hᴴ * K * A
    HasFDerivAt
      (fun w : EuclideanSpace ℂ p ↦
        Real.log (Complex.re (1 + (A * Matrix.diagonal w.ofLp * B) * Q *
          (A * Matrix.diagonal w.ofLp * B)ᴴ).det))
      (innerSL ℝ (WithLp.toLp 2 (2 • star (Matrix.diag M)))) v := by
  intro H K M
  let diagCLM : EuclideanSpace ℂ p →L[ℝ] Matrix p p ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Matrix.diagonal w.ofLp
        map_add' := fun w₁ w₂ ↦ by
          ext i j; by_cases hij : i = j <;> simp [hij]
        map_smul' := fun c w ↦ by
          ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul] }
  have hbil := hasFDerivAt_comp_matrix_right (diagCLM.hasFDerivAt (x := v))
    (hasFDerivAt_re_log_det_one_add_bilin A B hQ hv)
  refine hbil.congr_fderiv (ContinuousLinearMap.ext fun Δv ↦ ?_)
  rw [innerSL_two_smul_star_diag_apply]
  simp only [ContinuousLinearMap.comp_apply]
  change frobeniusRealDual ((2 : ℕ) • Mᴴ) (Matrix.diagonal Δv.ofLp) = _
  rw [frobeniusRealDual_two_smul_conjTranspose_apply]

/-- Positive-semidefinite specialization of `Matrix.hasFDerivAt_re_log_det_one_add_diagonal`. -/
theorem hasFDerivAt_re_log_det_one_add_diagonal_of_posSemidef {r p t : Type*} [Fintype r]
    [DecidableEq r] [Fintype p] [DecidableEq p] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix p t ℂ) {Q : Matrix t t ℂ} (hQ : Q.PosSemidef)
    (v : EuclideanSpace ℂ p) :
    let H := A * Matrix.diagonal v.ofLp * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    let M := B * Q * Hᴴ * K * A
    HasFDerivAt
      (fun w : EuclideanSpace ℂ p ↦
        Real.log (Complex.re (1 + (A * Matrix.diagonal w.ofLp * B) * Q *
          (A * Matrix.diagonal w.ofLp * B)ᴴ).det))
      (innerSL ℝ (WithLp.toLp 2 (2 • star (Matrix.diag M)))) v :=
  hasFDerivAt_re_log_det_one_add_diagonal A B hQ.isHermitian
    (posDef_one_add_mul_mul_conjTranspose (A * Matrix.diagonal v.ofLp * B) hQ)

/-- Gradient formulation of `Matrix.hasFDerivAt_re_log_det_one_add_diagonal`. -/
theorem hasGradientAt_re_log_det_one_add_diagonal {r p t : Type*} [Fintype r] [DecidableEq r]
    [Fintype p] [DecidableEq p] [Fintype t]
    (A : Matrix r p ℂ) (B : Matrix p t ℂ) {Q : Matrix t t ℂ} (hQ : Q.IsHermitian)
    {v : EuclideanSpace ℂ p}
    (hv : (1 + (A * Matrix.diagonal v.ofLp * B) * Q *
      (A * Matrix.diagonal v.ofLp * B)ᴴ).PosDef) :
    let H := A * Matrix.diagonal v.ofLp * B
    let K := (1 + H * Q * Hᴴ)⁻¹
    let M := B * Q * Hᴴ * K * A
    HasGradientAt
      (fun w : EuclideanSpace ℂ p ↦
        Real.log (Complex.re (1 + (A * Matrix.diagonal w.ofLp * B) * Q *
          (A * Matrix.diagonal w.ofLp * B)ᴴ).det))
      (WithLp.toLp 2 (2 • star (Matrix.diag M))) v :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_re_log_det_one_add_diagonal A B hQ hv)

end BilinearAndDiagonal

end ChainRules

end ComplexLogDetDeriv

/-! ### 3. Mixed Frobenius–Operator Bounds and Resolvent Stability -/

section ResolventFrobenius

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    0 ≤ @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A :=
  norm_nonneg A

private lemma l2OpNorm_conjTranspose_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    @Norm.norm (Matrix n m 𝕜) instL2OpNormedAddCommGroup.toNorm Aᴴ =
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A :=
  l2_opNorm_conjTranspose A

private lemma l2OpNorm_mul_le {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    @Norm.norm (Matrix m p 𝕜) instL2OpNormedAddCommGroup.toNorm (A * B) ≤
      @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix n p 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
  l2_opNorm_mul A B

private lemma l2OpNorm_inv_one_add_le_one_helper {𝕜 r : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] {P : Matrix r r 𝕜} (hP : P.PosSemidef) :
    @Norm.norm (Matrix r r 𝕜) instL2OpNormedAddCommGroup.toNorm (1 + P)⁻¹ ≤ 1 :=
  hP.l2_opNorm_inv_one_add_le_one

end L2OpHelpers

section MixedNormProduct

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Mixed operator–Frobenius submultiplicativity on the left for rectangular matrices over
`[RCLike 𝕜]`: `‖A * B‖_F ≤ ‖A‖_op * ‖B‖_F`. -/
theorem l2_opNorm_mul_frobenius_norm_le {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A * ‖B‖ := by
  let opA : ℝ := @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A
  have hop_nn : 0 ≤ opA := l2OpNorm_nonneg A
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop_nn (norm_nonneg B))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let colB : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun k ↦ B k j
  have hcolB : ∑ k : n, ‖B k j‖ ^ 2 = ‖colB‖ ^ 2 := (EuclideanSpace.norm_sq_eq colB).symm
  have hAB : ∑ i : m, ‖(A * B) i j‖ ^ 2 =
      ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ colB)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [colB, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hAB, hcolB, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec colB) 2

/-- Mixed Frobenius–operator submultiplicativity on the right for rectangular matrices over
`[RCLike 𝕜]`: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_op`. -/
theorem frobenius_norm_mul_l2_opNorm_le {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * @Norm.norm (Matrix n p 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
  classical
  have hop_conj : @Norm.norm (Matrix p n 𝕜) instL2OpNormedAddCommGroup.toNorm Bᴴ =
      @Norm.norm (Matrix n p 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
    l2OpNorm_conjTranspose_eq B
  calc ‖A * B‖ = ‖(A * B)ᴴ‖ := (frobenius_norm_conjTranspose (A * B)).symm
    _ = ‖Bᴴ * Aᴴ‖ := by rw [conjTranspose_mul]
    _ ≤ @Norm.norm (Matrix p n 𝕜) instL2OpNormedAddCommGroup.toNorm Bᴴ * ‖Aᴴ‖ :=
        l2_opNorm_mul_frobenius_norm_le Bᴴ Aᴴ
    _ = ‖A‖ * @Norm.norm (Matrix n p 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
        rw [hop_conj, frobenius_norm_conjTranspose, mul_comm]

end MixedNormProduct

section ResolventStability

open scoped Matrix.Norms.Frobenius

/-- **Frobenius resolvent contractivity**: for positive-semidefinite `P₁, P₂ : Matrix r r 𝕜`,
`‖(1 + P₁)⁻¹ - (1 + P₂)⁻¹‖_F ≤ ‖P₁ - P₂‖_F`. -/
theorem PosSemidef.frobenius_norm_inv_one_add_sub_le {𝕜 r : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] {P₁ P₂ : Matrix r r 𝕜} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    ‖(1 + P₁)⁻¹ - (1 + P₂)⁻¹‖ ≤ ‖P₁ - P₂‖ := by
  have hu₁ := hP₁.posDef_one_add_of_rclike.isUnit
  have hu₂ := hP₂.posDef_one_add_of_rclike.isUnit
  have hid : (1 + P₁)⁻¹ - (1 + P₂)⁻¹ = (1 + P₁)⁻¹ * (P₂ - P₁) * (1 + P₂)⁻¹ := by
    rw [Matrix.inv_sub_inv_eq hu₂ hu₁]
    congr 1
    rw [add_sub_add_left_eq_sub]
  have h1 : @Norm.norm (Matrix r r 𝕜) instL2OpNormedAddCommGroup.toNorm (1 + P₁)⁻¹ ≤ 1 :=
    l2OpNorm_inv_one_add_le_one_helper hP₁
  have h2 : @Norm.norm (Matrix r r 𝕜) instL2OpNormedAddCommGroup.toNorm (1 + P₂)⁻¹ ≤ 1 :=
    l2OpNorm_inv_one_add_le_one_helper hP₂
  rw [hid]
  calc ‖(1 + P₁)⁻¹ * (P₂ - P₁) * (1 + P₂)⁻¹‖
      ≤ ‖(1 + P₁)⁻¹ * (P₂ - P₁)‖ *
          @Norm.norm (Matrix r r 𝕜) instL2OpNormedAddCommGroup.toNorm (1 + P₂)⁻¹ :=
        frobenius_norm_mul_l2_opNorm_le _ _
    _ ≤ ‖(1 + P₁)⁻¹ * (P₂ - P₁)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖(1 + P₁)⁻¹ * (P₂ - P₁)‖ := mul_one _
    _ ≤ @Norm.norm (Matrix r r 𝕜) instL2OpNormedAddCommGroup.toNorm (1 + P₁)⁻¹ * ‖P₂ - P₁‖ :=
        l2_opNorm_mul_frobenius_norm_le _ _
    _ ≤ 1 * ‖P₂ - P₁‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖P₁ - P₂‖ := by rw [one_mul, norm_sub_rev]

/-- **Shifted-Gram resolvent Lipschitz bound (mixed operator–Frobenius form)**: for positive
semidefinite `Q₁, Q₂ : Matrix m m 𝕜`,
`‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖_F ≤ ‖B‖_op ^ 2 * ‖Q₁ - Q₂‖_F`. -/
theorem frobenius_norm_inv_one_add_sub_le {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype m] [DecidableEq m] (B : Matrix r m 𝕜) {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    ‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖ ≤
      @Norm.norm (Matrix r m 𝕜) instL2OpNormedAddCommGroup.toNorm B ^ 2 * ‖Q₁ - Q₂‖ := by
  have h1 := (posSemidef_mul_mul_conjTranspose B hQ₁).frobenius_norm_inv_one_add_sub_le
    (posSemidef_mul_mul_conjTranspose B hQ₂)
  have hdiff : B * Q₁ * Bᴴ - B * Q₂ * Bᴴ = B * (Q₁ - Q₂) * Bᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hop_conj : @Norm.norm (Matrix m r 𝕜) instL2OpNormedAddCommGroup.toNorm Bᴴ =
      @Norm.norm (Matrix r m 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
    l2OpNorm_conjTranspose_eq B
  refine h1.trans ?_
  rw [hdiff]
  calc ‖B * (Q₁ - Q₂) * Bᴴ‖
      ≤ ‖B * (Q₁ - Q₂)‖ * @Norm.norm (Matrix m r 𝕜) instL2OpNormedAddCommGroup.toNorm Bᴴ :=
        frobenius_norm_mul_l2_opNorm_le _ _
    _ ≤ (@Norm.norm (Matrix r m 𝕜) instL2OpNormedAddCommGroup.toNorm B * ‖Q₁ - Q₂‖) *
          @Norm.norm (Matrix r m 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
        rw [hop_conj]
        exact mul_le_mul_of_nonneg_right (l2_opNorm_mul_frobenius_norm_le B (Q₁ - Q₂))
          (l2OpNorm_nonneg B)
    _ = @Norm.norm (Matrix r m 𝕜) instL2OpNormedAddCommGroup.toNorm B ^ 2 * ‖Q₁ - Q₂‖ := by ring

/-- **Shifted-Gram resolvent Lipschitz bound (pure Frobenius form)**: for positive semidefinite
`Q₁, Q₂ : Matrix m m 𝕜`,
`‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖_F ≤ ‖B‖_F ^ 2 * ‖Q₁ - Q₂‖_F`. -/
theorem frobenius_norm_inv_one_add_sub_le_frobenius {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype m] [DecidableEq m] (B : Matrix r m 𝕜) {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    ‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖ ≤ ‖B‖ ^ 2 * ‖Q₁ - Q₂‖ := by
  refine (frobenius_norm_inv_one_add_sub_le B hQ₁ hQ₂).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (l2OpNorm_nonneg B) (l2_opNorm_le_frobenius_norm B) 2) (norm_nonneg _)

/-- **Bilinear shifted-Gram resolvent Lipschitz bound** in `Matrix.Norms.Frobenius`: for
positive-semidefinite `Q : Matrix t t 𝕜`, letting `H₁ = A * X₁ * B` and `H₂ = A * X₂ * B`,
the resolvent difference `‖(1 + H₁ * Q * H₁ᴴ)⁻¹ - (1 + H₂ * Q * H₂ᴴ)⁻¹‖_F` is bounded by
`‖A‖_op * ‖B‖_op * ‖Q‖_op * (‖H₁‖_op + ‖H₂‖_op) * ‖X₁ - X₂‖_F`. -/
theorem frobenius_norm_inv_one_add_bilin_sub_le {𝕜 r p q t : Type*} [RCLike 𝕜] [Fintype r]
    [DecidableEq r] [Fintype p] [DecidableEq p] [Fintype q] [Fintype t]
    [DecidableEq t] (A : Matrix r p 𝕜) (B : Matrix q t 𝕜) {Q : Matrix t t 𝕜}
    (hQ : Q.PosSemidef) (X₁ X₂ : Matrix p q 𝕜) :
    let H₁ := A * X₁ * B
    let H₂ := A * X₂ * B
    ‖(1 + H₁ * Q * H₁ᴴ)⁻¹ - (1 + H₂ * Q * H₂ᴴ)⁻¹‖ ≤
      @Norm.norm (Matrix r p 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix q t 𝕜) instL2OpNormedAddCommGroup.toNorm B *
        @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q *
        (@Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ +
          @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂) * ‖X₁ - X₂‖ := by
  classical
  intro H₁ H₂
  have h1 := (posSemidef_mul_mul_conjTranspose H₁ hQ).frobenius_norm_inv_one_add_sub_le
    (posSemidef_mul_mul_conjTranspose H₂ hQ)
  have hsplit : H₁ * Q * H₁ᴴ - H₂ * Q * H₂ᴴ =
      (H₁ - H₂) * Q * H₁ᴴ + H₂ * Q * (H₁ - H₂)ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub]
    abel
  have hHdiff : H₁ - H₂ = A * (X₁ - X₂) * B := by
    simp only [H₁, H₂, Matrix.mul_sub, Matrix.sub_mul]
  have hfrobHdiff : ‖H₁ - H₂‖ ≤
      @Norm.norm (Matrix r p 𝕜) instL2OpNormedAddCommGroup.toNorm A *
        @Norm.norm (Matrix q t 𝕜) instL2OpNormedAddCommGroup.toNorm B * ‖X₁ - X₂‖ := by
    rw [hHdiff]
    calc ‖A * (X₁ - X₂) * B‖
        ≤ ‖A * (X₁ - X₂)‖ * @Norm.norm (Matrix q t 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
          frobenius_norm_mul_l2_opNorm_le _ _
      _ ≤ (@Norm.norm (Matrix r p 𝕜) instL2OpNormedAddCommGroup.toNorm A * ‖X₁ - X₂‖) *
            @Norm.norm (Matrix q t 𝕜) instL2OpNormedAddCommGroup.toNorm B :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_frobenius_norm_le A (X₁ - X₂))
            (l2OpNorm_nonneg B)
      _ = _ := by ring
  have hopH₁ : @Norm.norm (Matrix t r 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ᴴ =
      @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ :=
    l2OpNorm_conjTranspose_eq H₁
  have hterm1 : ‖(H₁ - H₂) * Q * H₁ᴴ‖ ≤
      ‖H₁ - H₂‖ * @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q *
        @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ := by
    calc ‖(H₁ - H₂) * Q * H₁ᴴ‖
        ≤ ‖(H₁ - H₂) * Q‖ * @Norm.norm (Matrix t r 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ᴴ :=
          frobenius_norm_mul_l2_opNorm_le _ _
      _ ≤ (‖H₁ - H₂‖ * @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q) *
            @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ := by
          rw [hopH₁]
          exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_l2_opNorm_le _ Q)
            (l2OpNorm_nonneg H₁)
      _ = _ := by ring
  have hterm2 : ‖H₂ * Q * (H₁ - H₂)ᴴ‖ ≤
      @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂ *
        @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q * ‖H₁ - H₂‖ := by
    calc ‖H₂ * Q * (H₁ - H₂)ᴴ‖
        = ‖(H₂ * Q) * (H₁ - H₂)ᴴ‖ := rfl
      _ ≤ @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm (H₂ * Q) *
            ‖(H₁ - H₂)ᴴ‖ :=
          l2_opNorm_mul_frobenius_norm_le _ _
      _ ≤ (@Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂ *
            @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q) * ‖H₁ - H₂‖ := by
          rw [frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (l2OpNorm_mul_le H₂ Q) (norm_nonneg _)
  have htot : ‖H₁ * Q * H₁ᴴ - H₂ * Q * H₂ᴴ‖ ≤
      ‖H₁ - H₂‖ * @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q *
        (@Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ +
          @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  refine h1.trans (htot.trans ?_)
  have hQ_nn : 0 ≤ @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q :=
    l2OpNorm_nonneg Q
  have hH_nn : 0 ≤ @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ +
      @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂ :=
    add_nonneg (l2OpNorm_nonneg H₁) (l2OpNorm_nonneg H₂)
  calc ‖H₁ - H₂‖ * @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q *
        (@Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ +
          @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂)
      ≤ (@Norm.norm (Matrix r p 𝕜) instL2OpNormedAddCommGroup.toNorm A *
            @Norm.norm (Matrix q t 𝕜) instL2OpNormedAddCommGroup.toNorm B * ‖X₁ - X₂‖) *
          @Norm.norm (Matrix t t 𝕜) instL2OpNormedAddCommGroup.toNorm Q *
          (@Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₁ +
            @Norm.norm (Matrix r t 𝕜) instL2OpNormedAddCommGroup.toNorm H₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfrobHdiff hQ_nn) hH_nn
    _ = _ := by ring

end ResolventStability

section L2OperatorStability

open scoped Matrix.Norms.L2Operator

/-- **Shifted-Gram resolvent Lipschitz bound in `Matrix.Norms.L2Operator`**: for positive
semidefinite `Q₁, Q₂ : Matrix m m 𝕜`, `‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖ ≤ ‖B‖ ^ 2 *
‖Q₁ - Q₂‖`. -/
theorem l2_opNorm_inv_one_add_sub_le {𝕜 r m : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] (B : Matrix r m 𝕜) {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    ‖(1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹‖ ≤ ‖B‖ ^ 2 * ‖Q₁ - Q₂‖ := by
  have hu₁ := isUnit_one_add_mul_mul_conjTranspose B hQ₁
  have hu₂ := isUnit_one_add_mul_mul_conjTranspose B hQ₂
  have hid : (1 + B * Q₁ * Bᴴ)⁻¹ - (1 + B * Q₂ * Bᴴ)⁻¹ =
      (1 + B * Q₁ * Bᴴ)⁻¹ * (B * (Q₂ - Q₁) * Bᴴ) * (1 + B * Q₂ * Bᴴ)⁻¹ := by
    rw [Matrix.inv_sub_inv_eq hu₂ hu₁]
    congr 1; congr 1
    rw [add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := l2_opNorm_inv_one_add_le_one B hQ₁
  have h2 := l2_opNorm_inv_one_add_le_one B hQ₂
  rw [hid]
  calc ‖(1 + B * Q₁ * Bᴴ)⁻¹ * (B * (Q₂ - Q₁) * Bᴴ) * (1 + B * Q₂ * Bᴴ)⁻¹‖
      ≤ ‖(1 + B * Q₁ * Bᴴ)⁻¹ * (B * (Q₂ - Q₁) * Bᴴ)‖ * ‖(1 + B * Q₂ * Bᴴ)⁻¹‖ :=
        l2_opNorm_mul _ _
    _ ≤ ‖(1 + B * Q₁ * Bᴴ)⁻¹ * (B * (Q₂ - Q₁) * Bᴴ)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖(1 + B * Q₁ * Bᴴ)⁻¹ * (B * (Q₂ - Q₁) * Bᴴ)‖ := mul_one _
    _ ≤ ‖(1 + B * Q₁ * Bᴴ)⁻¹‖ * ‖B * (Q₂ - Q₁) * Bᴴ‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖B * (Q₂ - Q₁) * Bᴴ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖B * (Q₂ - Q₁) * Bᴴ‖ := one_mul _
    _ ≤ ‖B * (Q₂ - Q₁)‖ * ‖Bᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖B‖ * ‖Q₂ - Q₁‖) * ‖B‖ := by
        rw [l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (l2_opNorm_mul B (Q₂ - Q₁)) (norm_nonneg B)
    _ = ‖B‖ ^ 2 * ‖Q₁ - Q₂‖ := by rw [norm_sub_rev]; ring

end L2OperatorStability

end ResolventFrobenius

/-! ### 4. Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma finTwo_complex_hermitian_posDef {a d : ℝ} {b : ℂ} (htr : 0 < a + d)
    (hdet : 0 < a * d - Complex.normSq b) :
    (Matrix.of ![![(a : ℂ), b], ![star b, (d : ℂ)]]).PosDef := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), b], ![star b, (d : ℂ)]]
  have hH : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  refine hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr ⟨?_, ?_⟩
  · have htr_eq : A.trace = ((a + d : ℝ) : ℂ) := by
      simp [A, Matrix.trace_fin_two]
    rw [htr_eq]
    exact (RCLike.ofReal_pos (K := ℂ)).mpr htr
  · have hdet_eq : A.det = ((a * d - Complex.normSq b : ℝ) : ℂ) := by
      simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.star_def]
      rw [Complex.mul_conj]
      push_cast
      ring
    rw [hdet_eq]
    exact (RCLike.ofReal_pos (K := ℂ)).mpr hdet

/-- **Non-vacuity witness (`Fin 2`)**: the genuinely complex Hermitian matrix
`A = ![![2, I], ![-I, 2]]` is positive definite with `Complex.re A.det = 3 > 0`, and in the
non-Hermitian complex direction `H = ![![I, 1], ![1, 2]]` the real Fréchet derivative of
`M ↦ Real.log (Complex.re M.det)` equals `Complex.re (A⁻¹ * H).trace = 4 / 3` (in both
`Matrix.Norms.Operator` and `Matrix.Norms.Frobenius`). -/
theorem re_det_pos_and_fderiv_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 1], ![1, 2]]
    A.PosDef ∧ Complex.re A.det = 3 ∧ ((Complex.re A.det : ℝ) : ℂ) = A.det ∧
      (open scoped Matrix.Norms.Operator in
        fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A H =
          4 / 3) ∧
      (open scoped Matrix.Norms.Frobenius in
        fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A H =
          4 / 3) := by
  intro A H
  have hA : A.PosDef := by
    simpa [A, Complex.normSq_I] using
      finTwo_complex_hermitian_posDef (a := 2) (d := 2) (b := Complex.I)
        (by norm_num) (by norm_num [Complex.normSq_I])
  have hdetA : A.det = 3 := by
    simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have hinvA : A⁻¹ = Matrix.of ![![(2 / 3 : ℂ), -(Complex.I / 3)], ![Complex.I / 3, 2 / 3]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num
  have htr : Complex.re (A⁻¹ * H).trace = 4 / 3 := by
    rw [hinvA]
    simp [H, Matrix.trace_fin_two]
    norm_num
  refine ⟨hA, by rw [hdetA]; norm_num, hA.ofReal_re_det, ?_, ?_⟩
  · open scoped Matrix.Norms.Operator in
    simpa only [RCLike.re_to_complex] using (fderiv_re_log_det_apply_of_posDef hA H).trans htr
  · open scoped Matrix.Norms.Frobenius in
    simpa only [RCLike.re_to_complex] using
      (fderiv_re_log_det_apply_of_posDef_frobenius hA H).trans htr

/-- **Shifted-Gram non-vacuity witness (`Fin 2`)**: for the singular complex rank-one PSD matrix
`Q = ![![1, I], ![-I, 1]]` (`¬ Q.PosDef`) and diagonal unitary `B = ![![1, 0], ![0, I]]`, the
shifted matrix `1 + B * Q * Bᴴ` is positive definite with `‖(1 + B * Q * Bᴴ)⁻¹‖_op ≤ 1` and
`Complex.re (1 + B * Q * Bᴴ).det = 3`. -/
theorem one_add_mul_mul_conjTranspose_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, Complex.I]]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 1]]
    Q.PosSemidef ∧ ¬ Q.PosDef ∧ (1 + B * Q * Bᴴ).PosDef ∧
      Complex.re (1 + B * Q * Bᴴ).det = 3 ∧
      (open scoped Matrix.Norms.L2Operator in ‖(1 + B * Q * Bᴴ)⁻¹‖ ≤ 1) := by
  intro B Q
  have hQ_eq : Q = Matrix.vecMulVec ![1, -Complex.I] (star ![1, -Complex.I]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.vecMulVec_apply]
  have hQ_psd : Q.PosSemidef := hQ_eq ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hQ_det : Q.det = 0 := by
    simp [Q, Matrix.det_fin_two]
  have hQ_npd : ¬ Q.PosDef := fun hpd ↦ hpd.det_ne_zero hQ_det
  have hgram_pd : (1 + B * Q * Bᴴ).PosDef := posDef_one_add_mul_mul_conjTranspose B hQ_psd
  have hgram_det : (1 + B * Q * Bᴴ).det = 3 := by
    simp [B, Q, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring_nf
  refine ⟨hQ_psd, hQ_npd, hgram_pd, by rw [hgram_det]; norm_num, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  exact l2_opNorm_inv_one_add_le_one B hQ_psd

/-- **Sharpness witness (`PosDef` boundary)**: the nonzero complex Hermitian PSD matrix
`A = ![![1, I], ![-I, 1]]` satisfies `Complex.re A.det = 0`, is not positive definite, and fails
real Fréchet differentiability of `M ↦ Real.log (Complex.re M.det)` at `A` (under both
`Matrix.Norms.Operator` and `Matrix.Norms.Frobenius`). -/
theorem not_posDef_and_not_differentiableAt_re_log_det_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 1]]
    A ≠ 0 ∧ A.IsHermitian ∧ A.PosSemidef ∧ Complex.re A.det = 0 ∧ ¬ A.PosDef ∧
      (open scoped Matrix.Norms.Operator in
        ¬ DifferentiableAt ℝ
          (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A) ∧
      (open scoped Matrix.Norms.Frobenius in
        ¬ DifferentiableAt ℝ
          (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A) := by
  intro A
  have hAne : A ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [A] at h0
  have hA_eq : A = Matrix.vecMulVec ![1, -Complex.I] (star ![1, -Complex.I]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
  have hApsd : A.PosSemidef := hA_eq ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hAdet : A.det = 0 := by
    simp [A, Matrix.det_fin_two]
  have hAnpd : ¬ A.PosDef := fun hpd ↦ hpd.det_ne_zero hAdet
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1]]
  have hdet_line (t : ℝ) : Complex.re (A + t • D).det = t := by
    have heq : A + t • D = Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 1 + (t : ℂ)]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, D, Complex.real_smul]
    rw [heq]
    simp [Matrix.det_fin_two]
  have hnotcont_line : ¬ ContinuousAt (fun t : ℝ ↦ Real.log (Complex.re (A + t • D).det)) 0 := by
    simp only [hdet_line]
    intro hc
    have htend : Tendsto Real.log (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 0)) :=
      hc.continuousWithinAt
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (Real.log 0) htend
  have hline : ContinuousAt (fun t : ℝ ↦ A + t • D) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  refine ⟨hAne, hApsd.isHermitian, hApsd, by rw [hAdet]; norm_num, hAnpd, ?_, ?_⟩
  · open scoped Matrix.Norms.Operator in
    intro hdiff
    have hcont : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A :=
      hdiff.continuousAt
    exact hnotcont_line (hcont.comp_of_eq hline (by simp))
  · open scoped Matrix.Norms.Frobenius in
    intro hdiff
    have hcont : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.log (Complex.re M.det)) A :=
      hdiff.continuousAt
    exact hnotcont_line (hcont.comp_of_eq hline (by simp))

/-- **Sharpness witness (`Q.PosSemidef` in contraction bound)**: taking `B = 1` and the
indefinite Hermitian matrix `Q = diagonal ![-1 / 2, 0]` on `Fin 2`, `1 + B * Q * Bᴴ` remains
positive definite (`diagonal ![1 / 2, 1]`), yet `‖(1 + B * Q * Bᴴ)⁻¹‖ = 2 > 1` under
`Matrix.Norms.L2Operator`. -/
theorem not_l2_opNorm_inv_one_add_le_one_of_not_posSemidef_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 / 2 : ℂ), 0]
    Q.IsHermitian ∧ ¬ Q.PosSemidef ∧ (1 + B * Q * Bᴴ).PosDef ∧
      (open scoped Matrix.Norms.L2Operator in ‖(1 + B * Q * Bᴴ)⁻¹‖ = 2) ∧
      (open scoped Matrix.Norms.L2Operator in ¬ ‖(1 + B * Q * Bᴴ)⁻¹‖ ≤ 1) := by
  intro B Q
  have hQ_herm : Q.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  have hQ_npsd : ¬ Q.PosSemidef := by
    intro hpsd
    have h0 := (Matrix.posSemidef_diagonal_iff.mp hpsd) 0
    have hre := (RCLike.nonneg_iff.mp h0).1
    norm_num at hre
  have h1Q_eq : 1 + B * Q * Bᴴ = Matrix.diagonal ![(1 / 2 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Q]; norm_num
  have h1Q_pd : (1 + B * Q * Bᴴ).PosDef := by
    rw [h1Q_eq, posDef_diagonal_iff]
    intro i
    fin_cases i <;> rw [RCLike.pos_iff] <;> norm_num
  have hinv_eq : (1 + B * Q * Bᴴ)⁻¹ = Matrix.diagonal ![(2 : ℂ), 1] := by
    apply Matrix.inv_eq_right_inv
    rw [h1Q_eq, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hnorm : open scoped Matrix.Norms.L2Operator in ‖(1 + B * Q * Bᴴ)⁻¹‖ = 2 := by
    open scoped Matrix.Norms.L2Operator in
    rw [hinv_eq, l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![(2 : ℂ), 1]) 0
  refine ⟨hQ_herm, hQ_npsd, h1Q_pd, hnorm, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  rw [hnorm]
  norm_num

end FinTwoWitnesses

end Matrix
