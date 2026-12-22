module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# $p$-Regularized Quadratic Subproblems, Secular Equations, and Matrix Scaling

Formalization of the finite-dimensional $p$-regularized quadratic subproblem (`p > 2`,
`σ > 0`) in Euclidean and positive-definite scaled norms, the Hsia–Sheu–Yuan global optimality
characterization, congruence reduction via `CFC.sqrt`, spectral and radial secular equations for
SPD models, and sharpness counterexamples for indefinite curvature.

## Main declarations

- **Euclidean subproblem**: `Optimization.pRegObj`, `Optimization.continuous_pRegObj`,
  `Optimization.pRegObj_coercive_bound`, `Optimization.tendsto_pRegObj_atTop_cocompact`,
  `Optimization.exists_isMinOn_pRegObj`, `Optimization.hasDerivAt_pRegObj_line`,
  `Optimization.pRegObj_sub_eq_of_stationarity`, `Optimization.isMinOn_pRegObj_iff`,
  `Optimization.norm_eq_of_isMinOn_pRegObj`, `Optimization.unique_isMinOn_pRegObj_of_posDef`.
- **Scaled-norm subproblem**: `Optimization.scaledNorm`, `Optimization.scaledPRegObj`,
  `Optimization.isHermitian_inv_cfcSqrt_conjugate`, `Optimization.norm_toLp_cfcSqrt_mulVec`,
  `Optimization.scaledPRegObj_eq_pRegObj_cfcSqrt`, `Optimization.isMinOn_scaledPRegObj_iff_cfcSqrt`,
  `Optimization.tendsto_scaledPRegObj_atTop_cocompact`, `Optimization.exists_isMinOn_scaledPRegObj`,
  `Optimization.isMinOn_scaledPRegObj_iff`, `Optimization.scaledNorm_eq_of_isMinOn_scaledPRegObj`,
  `Optimization.unique_isMinOn_scaledPRegObj_of_posDef`,
  `Optimization.existsUnique_isMinOn_scaledPRegObj`.
- **Spectral secular equation**: `Optimization.pRegSecularFun`,
  `Optimization.continuousOn_pRegSecularFun`, `Optimization.strictAntiOn_pRegSecularFun`,
  `Optimization.tendsto_pRegSecularFun_atBot`,
  `Optimization.existsUnique_nonneg_pRegSecularFun_eq_zero`,
  `Optimization.pos_of_pRegSecularFun_eq_zero`,
  `Optimization.existsUnique_pos_pRegSecularFun_eq_zero`,
  `Optimization.isMinOn_scaledPRegObj_secular_explicit`,
  `Optimization.isMinOn_scaledPRegObj_iff_secular_of_spectral`,
  `Optimization.isMinOn_scaledPRegObj_iff_secular`.
- **Self-scaled SPD specialization**: `Optimization.pRegRadialFun`,
  `Optimization.continuousOn_pRegRadialFun`, `Optimization.strictMonoOn_pRegRadialFun`,
  `Optimization.tendsto_pRegRadialFun_atTop`,
  `Optimization.existsUnique_nonneg_pRegRadialFun_eq_zero`,
  `Optimization.pos_of_pRegRadialFun_eq_zero`, `Optimization.pRegRadialFun_eq_zero_iff_zero`,
  `Optimization.isMinOn_scaledPRegObj_self_iff`,
  `Optimization.scaledNorm_eq_of_isMinOn_scaledPRegObj_self`,
  `Optimization.existsUnique_isMinOn_scaledPRegObj_self`.
- **Witnesses & sharpness counterexamples**: `Optimization.pReg_finTwo_self_scaled_witness`,
  `Optimization.pReg_finTwo_euclidean_witness`, `Optimization.pReg_indefinite_hard_case_witness`,
  `Optimization.pReg_indefinite_multiple_roots_witness`.

## References

* Ting Zhao, Hongwei Liu, Zexian Liu, *New subspace minimization conjugate gradient methods
  based on regularization model for unconstrained optimization*, arXiv:2004.01455 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Optimization

/-! ### Private Euclidean, Matrix, Young, and Square-Root Helpers -/

section PrivateHelpers

private lemma norm_toLp_two_sq {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]

private lemma norm_toLp_two_eq_sqrt {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ = Real.sqrt (dotProduct z z) := by
  rw [← norm_toLp_two_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma dotProduct_mulVec_left {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (u v : m → ℝ) :
    dotProduct (A.mulVec u) v = dotProduct u (Aᵀ.mulVec v) := by
  rw [← vecMul_transpose, dotProduct_mulVec]

private lemma dotProduct_mulVec_comm_of_isHermitian {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) (u v : m → ℝ) :
    dotProduct u (B.mulVec v) = dotProduct v (B.mulVec u) := by
  have hBt : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  rw [dotProduct_comm u, dotProduct_mulVec_left, hBt]

private lemma dotProduct_mulVec_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (v : m → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  rw [dotProduct_mulVec_left, mulVec_mulVec, hU, one_mulVec]

private lemma isHermitian_spectral_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) :
    let U : Matrix m m ℝ := hB.eigenvectorUnitary
    Uᵀ * U = 1 ∧ B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
  intro U
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨by simpa [U, hstar] using Unitary.coe_star_mul_self hB.eigenvectorUnitary, ?_⟩
  simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hB.spectral_theorem

private lemma dotProduct_shifted_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (lam : ℝ) (v : m → ℝ) :
    dotProduct v ((B + lam • 1).mulVec v) =
      dotProduct v (B.mulVec v) + lam * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← norm_toLp_two_sq]

private lemma isHermitian_add_smul_one {m : Type*} [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) (lam : ℝ) :
    (H + lam • (1 : Matrix m m ℝ)).IsHermitian :=
  hH.add (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) isHermitian_one)

private lemma continuous_dotProduct {m : Type*} [Fintype m] (c : m → ℝ) :
    Continuous (fun x : m → ℝ ↦ dotProduct c x) := by
  simpa [dotProduct] using continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_apply i)

private lemma continuous_quadForm {m : Type*} [Fintype m] (H : Matrix m m ℝ) :
    Continuous (fun x : m → ℝ ↦ dotProduct x (H.mulVec x)) := by
  simp only [dotProduct, mulVec]
  refine continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul ?_
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma abs_dotProduct_le_norm {m : Type*} [Fintype m] (c x : m → ℝ) :
    |dotProduct c x| ≤ ‖WithLp.toLp 2 c‖ * ‖WithLp.toLp 2 x‖ := by
  have hinner : dotProduct c x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 c⟫_ℝ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; simp [dotProduct, mul_comm]
  rw [hinner, mul_comm ‖WithLp.toLp 2 c‖ ‖WithLp.toLp 2 x‖]
  exact abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 c)

private lemma abs_coord_le_norm_toLp {m : Type*} [Fintype m] (x : m → ℝ) (i : m) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [sq_abs, norm_toLp_two_sq, dotProduct]; simp_rw [← pow_two]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

private lemma abs_dotProduct_mulVec_le {m : Type*} [Fintype m] (H : Matrix m m ℝ) (x : m → ℝ) :
    |dotProduct x (H.mulVec x)| ≤ (∑ i, ∑ j, |H i j|) * ‖WithLp.toLp 2 x‖ ^ 2 := by
  set n : ℝ := ‖WithLp.toLp 2 x‖
  have hsum_eq : ∑ i, n * ∑ j, |H i j| * n = (∑ i, ∑ j, |H i j|) * n ^ 2 := by
    calc ∑ i, n * ∑ j, |H i j| * n
        = ∑ i, (∑ j, |H i j|) * (n * n) := Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_mul]; ring
      _ = (∑ i, ∑ j, |H i j|) * n ^ 2 := by rw [← Finset.sum_mul]; ring
  simp only [dotProduct, mulVec]
  calc |∑ i, x i * ∑ j, H i j * x j|
      ≤ ∑ i, |x i * ∑ j, H i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |x i| * ∑ j, |H i j * x j| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ i, n * ∑ j, |H i j| * n := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (abs_coord_le_norm_toLp x i) (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le_norm_toLp x j) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
    _ = (∑ i, ∑ j, |H i j|) * n ^ 2 := hsum_eq

private lemma holderConjugate_half_sub {p : ℝ} (hp : 2 < p) :
    Real.HolderConjugate (p / 2) (p / (p - 2)) where
  inv_add_inv_eq_inv := by
    have hp0 : p ≠ 0 := by linarith
    have hp2 : p - 2 ≠ 0 := by linarith
    field_simp [hp0, hp2]; ring
  left_pos := by linarith
  right_pos := div_pos (by linarith) (by linarith)

private lemma young_rpow_two_aux {p r z : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    (r ^ 2) ^ (p / 2) = r ^ p ∧ (z ^ (p - 2)) ^ (p / (p - 2)) = z ^ p ∧
      r ^ p / (p / 2) = (2 / p) * r ^ p ∧ z ^ p / (p / (p - 2)) = ((p - 2) / p) * z ^ p := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, by ring, by field_simp [hp0, hp2]⟩
  · rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num)]
  · rw [← Real.rpow_mul hz, mul_div_cancel₀ _ hp2]

private lemma young_rpow_two_ineq {p r z : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r ^ 2 * z ^ (p - 2) ≤ (2 / p) * r ^ p + ((p - 2) / p) * z ^ p := by
  have hy := Real.young_inequality_of_nonneg (sq_nonneg r) (Real.rpow_nonneg hz (p - 2))
    (holderConjugate_half_sub hp)
  obtain ⟨h1, h2, h3, h4⟩ := young_rpow_two_aux hp hr hz; rwa [h1, h2, h3, h4] at hy

private lemma young_rpow_two_eq_iff {p r z : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r ^ 2 * z ^ (p - 2) = (2 / p) * r ^ p + ((p - 2) / p) * z ^ p ↔ r = z := by
  have heq := Real.young_inequality_eq_iff_of_nonneg (sq_nonneg r) (Real.rpow_nonneg hz (p - 2))
    (holderConjugate_half_sub hp)
  obtain ⟨h1, h2, h3, h4⟩ := young_rpow_two_aux hp hr hz
  rw [h1, h2, h3, h4] at heq; exact heq.trans (Real.rpow_left_inj hr hz (by linarith))

private lemma isHermitian_transpose {m : Type*} {B : Matrix m m ℝ} (hB : B.IsHermitian) :
    Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq

private lemma cfcSqrt_inv_transpose {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,
    isHermitian_transpose (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian]

private lemma cfcSqrt_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma cfcSqrt_inv_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt A)
    ((Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp (cfcSqrt_isUnit hA))

private lemma cfcSqrt_mul_inv_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt A)
    ((Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp (cfcSqrt_isUnit hA))

private lemma cfcSqrt_conj_shift {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℝ) {A : Matrix m m ℝ} (hA : A.PosDef) (lam : ℝ) :
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹ + lam • (1 : Matrix m m ℝ)) *
      CFC.sqrt A = H + lam • A := by
  set S : Matrix m m ℝ := CFC.sqrt A
  have hSinv := cfcSqrt_inv_mul_self hA
  have hSinv' := cfcSqrt_mul_inv_self hA
  have hSsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc
    S * (S⁻¹ * H * S⁻¹ + lam • (1 : Matrix m m ℝ)) * S
        = (S * S⁻¹) * H * (S⁻¹ * S) + lam • (S * S) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = H + lam • A := by rw [hSinv', hSinv, Matrix.one_mul, Matrix.mul_one, hSsq]

private lemma posDef_inv_cfcSqrt_conjugate {m : Type*} [Fintype m] [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.PosDef) (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).PosDef := by
  have hstar : star (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      cfcSqrt_inv_transpose]
  nth_rewrite 1 [← hstar]
  have hunit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr (cfcSqrt_isUnit hA)
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hH

private lemma shifted_mulVec_spectralStep {m : Type*} [Fintype m] [DecidableEq m]
    {B U : Matrix m m ℝ} {μ c : m → ℝ} {lam : ℝ}
    (hU : Uᵀ * U = 1) (hB : B = U * Matrix.diagonal μ * Uᵀ)
    (hμ : ∀ i, 0 < μ i) (hlam : 0 ≤ lam) :
    (B + lam • 1).mulVec (-(U.mulVec fun i ↦ (Uᵀ.mulVec c) i / (μ i + lam))) = -c := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let a : m → ℝ := Uᵀ.mulVec c
  let v : m → ℝ := fun i ↦ a i / (μ i + lam)
  rw [mulVec_neg, neg_inj, hB, add_mulVec, smul_mulVec, one_mulVec]
  have h1 : (U * Matrix.diagonal μ * Uᵀ).mulVec (U.mulVec v) =
      U.mulVec (fun i ↦ μ i * v i) := by
    rw [mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal μ), hU, Matrix.mul_one,
      ← mulVec_mulVec]
    congr 1; ext i; exact mulVec_diagonal μ v i
  have h2 : lam • U.mulVec v = U.mulVec (fun i ↦ lam * v i) := by rw [← mulVec_smul]; rfl
  rw [h1, h2, ← mulVec_add]
  have hsum : (fun i ↦ μ i * v i) + (fun i ↦ lam * v i) = a := by
    ext i; have hpos : μ i + lam ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (hμ i) hlam)
    simp only [Pi.add_apply, v]; field_simp [hpos]
  rw [hsum, show U.mulVec a = (U * Uᵀ).mulVec c from mulVec_mulVec c U Uᵀ, hU', one_mulVec]

end PrivateHelpers

/-! ### Section 1: Euclidean $p$-Regularized Quadratic Subproblem -/

section EuclideanPReg

variable {m : Type*} [Fintype m]

/-- The Euclidean $p$-regularized quadratic subproblem objective
`x ↦ c ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ H *ᵥ x) + (σ / p) * ‖x‖₂ ^ p`. -/
noncomputable def pRegObj (H : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) : ℝ :=
  dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + (σ / p) * ‖WithLp.toLp 2 x‖ ^ p

lemma pRegObj_def (H : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    pRegObj H c σ p x =
      dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) +
        (σ / p) * ‖WithLp.toLp 2 x‖ ^ p := rfl

@[simp, grind =] lemma pRegObj_zero (H : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) :
    pRegObj H c σ p 0 = 0 := by by_cases hp : p = 0 <;> simp [pRegObj, hp, Real.zero_rpow]

@[simp, grind =] lemma pRegObj_zero_sigma (H : Matrix m m ℝ) (c : m → ℝ) (p : ℝ) (x : m → ℝ) :
    pRegObj H c 0 p x = dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) := by
  simp [pRegObj]

@[simp, grind =] lemma pRegObj_zero_grad (H : Matrix m m ℝ) (σ p : ℝ) (x : m → ℝ) :
    pRegObj H 0 σ p x =
      (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + (σ / p) * ‖WithLp.toLp 2 x‖ ^ p := by
  simp [pRegObj]

@[simp, grind =] lemma pRegObj_zero_matrix (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    pRegObj 0 c σ p x = dotProduct c x + (σ / p) * ‖WithLp.toLp 2 x‖ ^ p := by simp [pRegObj]

/-- Continuity of `pRegObj H c σ p` for `0 ≤ p`. -/
theorem continuous_pRegObj (H : Matrix m m ℝ) (c : m → ℝ) (σ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (pRegObj H c σ p) := by
  have hrpow : Continuous (fun x : m → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ p) :=
    (Real.continuous_rpow_const hp).comp
      (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)))
  exact ((continuous_dotProduct c).add (continuous_const.mul (continuous_quadForm H))).add
    (continuous_const.mul hrpow)

/-- Explicit radial coercivity lower bound for `pRegObj H c σ p`. -/
theorem pRegObj_coercive_bound (H : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    (σ / p) * ‖WithLp.toLp 2 x‖ ^ p -
        (1 / 2 : ℝ) * (∑ i, ∑ j, |H i j|) * ‖WithLp.toLp 2 x‖ ^ 2 -
        ‖WithLp.toLp 2 c‖ * ‖WithLp.toLp 2 x‖ ≤
      pRegObj H c σ p x := by
  have hc := (abs_le.mp (abs_dotProduct_le_norm c x)).1
  have hH := (abs_le.mp (abs_dotProduct_mulVec_le H x)).1
  rw [pRegObj_def]; linarith

/-- For `0 < σ` and `2 < p`, `pRegObj H c σ p` tends to `+∞` along `cocompact (m → ℝ)`. -/
theorem tendsto_pRegObj_atTop_cocompact (H : Matrix m m ℝ) (c : m → ℝ) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) :
    Tendsto (pRegObj H c σ p) (cocompact (m → ℝ)) atTop := by
  have hnorm_ge : ∀ x : m → ℝ, ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := fun x ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using abs_coord_le_norm_toLp x i
  have hnorm_top : Tendsto (fun x : m → ℝ ↦ ‖WithLp.toLp 2 x‖) (cocompact (m → ℝ)) atTop :=
    tendsto_atTop_mono hnorm_ge tendsto_norm_cocompact_atTop
  set a : ℝ := (1 / 2 : ℝ) * ∑ i, ∑ j, |H i j|
  set b : ℝ := ‖WithLp.toLp 2 c‖
  have hpoly : Tendsto (fun r : ℝ ↦ (σ / p) * r ^ p - a * r ^ 2 - b * r) atTop atTop := by
    have hpow_sub : Tendsto (fun r : ℝ ↦ (σ / p) * r ^ (p - 2) - (a + b)) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop
        (div_pos hσ (by linarith))).atTop_add tendsto_const_nhds
    have hprod := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_mul_atTop₀ hpow_sub
    refine tendsto_atTop_mono' _ ?_ hprod
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hrp : r ^ 2 * r ^ (p - 2) = r ^ p := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add (by linarith)]; ring_nf
    have hbr : b * r ≤ b * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
    calc
      r ^ 2 * ((σ / p) * r ^ (p - 2) - (a + b))
          = (σ / p) * (r ^ 2 * r ^ (p - 2)) - a * r ^ 2 - b * r ^ 2 := by ring
      _ = (σ / p) * r ^ p - a * r ^ 2 - b * r ^ 2 := by rw [hrp]
      _ ≤ (σ / p) * r ^ p - a * r ^ 2 - b * r := by linarith
  exact tendsto_atTop_mono (pRegObj_coercive_bound H c σ p) (hpoly.comp hnorm_top)

/-- Existence of a global minimizer of `pRegObj H c σ p` for `0 < σ` and `2 < p`. -/
theorem exists_isMinOn_pRegObj (H : Matrix m m ℝ) (c : m → ℝ) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) :
    ∃ x : m → ℝ, IsMinOn (pRegObj H c σ p) Set.univ x := by
  obtain ⟨x, hx⟩ := (continuous_pRegObj H c σ (by linarith)).exists_forall_le
    (tendsto_pRegObj_atTop_cocompact H c hσ hp)
  exact ⟨x, fun y _ ↦ hx y⟩

/-- Exact second-order plus Young-slack excess identity for `pRegObj H c σ p` at a first-order
stationary point `x`. -/
theorem pRegObj_sub_eq_of_stationarity [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) {c : m → ℝ} {σ p : ℝ}
    (hp : 2 < p) {x : m → ℝ}
    (hstat : (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c)
    (y : m → ℝ) :
    pRegObj H c σ p y - pRegObj H c σ p x =
      (1 / 2 : ℝ) * dotProduct (y - x)
        ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec (y - x)) +
      (σ / 2) * ((2 / p) * ‖WithLp.toLp 2 y‖ ^ p + ((p - 2) / p) * ‖WithLp.toLp 2 x‖ ^ p -
        ‖WithLp.toLp 2 y‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ (p - 2)) := by
  set z : ℝ := ‖WithLp.toLp 2 x‖
  set r : ℝ := ‖WithLp.toLp 2 y‖
  set lam : ℝ := σ * z ^ (p - 2)
  have hcomm_yx : dotProduct (H.mulVec x) y = dotProduct x (H.mulVec y) := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_isHermitian hH x y]
  have hcomm_xy : dotProduct x (H.mulVec y) = dotProduct y (H.mulVec x) :=
    dotProduct_mulVec_comm_of_isHermitian hH x y
  have hcomm_xx : dotProduct (H.mulVec x) x = dotProduct x (H.mulVec x) := dotProduct_comm _ _
  have hgrad : H.mulVec x + c = -(lam • x) := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hstat
    ext i; have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢; linarith
  have hdiff_quad :
      dotProduct c y + (1 / 2 : ℝ) * dotProduct y (H.mulVec y) -
        (dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x)) =
      dotProduct (H.mulVec x + c) (y - x) +
        (1 / 2 : ℝ) * dotProduct (y - x) (H.mulVec (y - x)) := by
    simp only [add_dotProduct, dotProduct_sub, sub_dotProduct, mulVec_sub,
      hcomm_yx, hcomm_xy, hcomm_xx]; ring
  have hsq : ‖WithLp.toLp 2 (y - x)‖ ^ 2 = r ^ 2 - 2 * dotProduct x y + z ^ 2 := by
    rw [norm_toLp_two_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x,
      ← norm_toLp_two_sq x, ← norm_toLp_two_sq y]; ring
  have hdot : dotProduct (H.mulVec x + c) (y - x) = -lam * dotProduct x y + lam * z ^ 2 := by
    rw [hgrad, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub,
      ← norm_toLp_two_sq x]; ring
  have hz_pow : z ^ (p - 2) * z ^ 2 = z ^ p := by
    have hz0 : 0 ≤ z := norm_nonneg _
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add' hz0 (by linarith)]; congr 1; norm_num
  have hp0 : p ≠ 0 := by linarith
  have hz_eq : ‖WithLp.toLp 2 x‖ = z := rfl
  have hr_eq : ‖WithLp.toLp 2 y‖ = r := rfl
  calc
    pRegObj H c σ p y - pRegObj H c σ p x
        = (dotProduct c y + (1 / 2 : ℝ) * dotProduct y (H.mulVec y) -
            (dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x))) +
            ((σ / p) * r ^ p - (σ / p) * z ^ p) := by
          simp only [pRegObj_def, hr_eq, hz_eq]; ring
    _ = (1 / 2 : ℝ) * (dotProduct (y - x) (H.mulVec (y - x)) +
          lam * ‖WithLp.toLp 2 (y - x)‖ ^ 2) +
          (1 / 2 : ℝ) * (lam * z ^ 2 - lam * r ^ 2) +
          ((σ / p) * r ^ p - (σ / p) * z ^ p) := by rw [hdiff_quad, hsq, hdot]; ring
    _ = (1 / 2 : ℝ) * dotProduct (y - x) ((H + lam • (1 : Matrix m m ℝ)).mulVec (y - x)) +
          (σ / 2) * ((2 / p) * r ^ p + ((p - 2) / p) * z ^ p - r ^ 2 * z ^ (p - 2)) := by
        rw [dotProduct_shifted_mulVec, show lam * z ^ 2 = σ * z ^ p by
          dsimp [lam]; rw [mul_assoc, hz_pow]]
        dsimp [lam]; field_simp [hp0]; ring

/-- Directional derivative of `pRegObj H c σ p` along any ray `t ↦ x + t • v` at `t = 0` for
symmetric `H` and `2 < p`. -/
theorem hasDerivAt_pRegObj_line
    {H : Matrix m m ℝ} (hH : H.IsHermitian) (c : m → ℝ) (σ : ℝ) {p : ℝ} (hp : 2 < p)
    (x v : m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ pRegObj H c σ p (x + t • v))
      (dotProduct (c + H.mulVec x + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • x) v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ dotProduct c (x + t • v)) (dotProduct c v) 0 := by
    have hfun : (fun t : ℝ ↦ dotProduct c (x + t • v)) =
        fun t ↦ dotProduct c x + dotProduct c v * t := by
      ext t; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]
    rw [hfun]; simpa using (hasDerivAt_const 0 (dotProduct c x)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (dotProduct c v))
  have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * dotProduct (x + t • v) (H.mulVec (x + t • v)))
      (dotProduct (H.mulVec x) v) 0 := by
    have hcomm₁ : dotProduct v (H.mulVec x) = dotProduct (H.mulVec x) v := dotProduct_comm _ _
    have hcomm₂ : dotProduct x (H.mulVec v) = dotProduct (H.mulVec x) v := by
      rw [dotProduct_mulVec_comm_of_isHermitian hH x v, dotProduct_comm]
    have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * dotProduct (x + t • v) (H.mulVec (x + t • v))) =
        fun t ↦ (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + dotProduct (H.mulVec x) v * t +
          ((1 / 2 : ℝ) * dotProduct v (H.mulVec v)) * t ^ 2 := by
      ext t; simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hcomm₁, hcomm₂]; ring
    rw [hfun]; simpa using ((hasDerivAt_const 0 _).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (dotProduct (H.mulVec x) v))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * dotProduct v (H.mulVec v)))
  have hq : HasDerivAt (fun t : ℝ ↦ dotProduct (x + t • v) (x + t • v))
      (2 * dotProduct x v) 0 := by
    have hfun : (fun t : ℝ ↦ dotProduct (x + t • v) (x + t • v)) =
        fun t ↦ dotProduct x x + (2 * dotProduct x v) * t + dotProduct v v * t ^ 2 := by
      ext t; simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_comm v x]; ring
    rw [hfun]; simpa using ((hasDerivAt_const 0 (dotProduct x x)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * dotProduct x v))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (dotProduct v v))
  have hnorm_pow : ∀ t : ℝ, (dotProduct (x + t • v) (x + t • v)) ^ (p / 2) =
      ‖WithLp.toLp 2 (x + t • v)‖ ^ p := fun t ↦ by
    rw [norm_toLp_two_eq_sqrt, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by rw [← norm_toLp_two_sq]; exact sq_nonneg _)]; ring_nf
  have hreg : HasDerivAt (fun t : ℝ ↦ (σ / p) * ‖WithLp.toLp 2 (x + t • v)‖ ^ p)
      (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2) * dotProduct x v) 0 := by
    have hp0 : p ≠ 0 := by linarith
    have hexp : (dotProduct x x) ^ (p / 2 - 1) = ‖WithLp.toLp 2 x‖ ^ (p - 2) := by
      rw [← norm_toLp_two_sq, ← Real.rpow_natCast ‖WithLp.toLp 2 x‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    have hpow := (hq.rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ p / 2))).const_mul (σ / p)
    rw [show (fun y : ℝ ↦ σ / p * (dotProduct (x + y • v) (x + y • v)) ^ (p / 2)) =
        fun t : ℝ ↦ (σ / p) * ‖WithLp.toLp 2 (x + t • v)‖ ^ p from funext fun t ↦ by
      rw [hnorm_pow t], zero_smul, add_zero, hexp] at hpow
    exact (show (σ / p) * (2 * dotProduct x v * (p / 2) * ‖WithLp.toLp 2 x‖ ^ (p - 2)) =
      σ * ‖WithLp.toLp 2 x‖ ^ (p - 2) * dotProduct x v by field_simp [hp0]) ▸ hpow
  exact (show dotProduct c v + dotProduct (H.mulVec x) v +
      σ * ‖WithLp.toLp 2 x‖ ^ (p - 2) * dotProduct x v =
      dotProduct (c + H.mulVec x + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • x) v by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]) ▸ (hlin.fun_add hquad).fun_add hreg

private lemma sphere_chord_quad_nonneg [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) {c : m → ℝ} {σ p : ℝ} (hp : 2 < p)
    {x : m → ℝ} (hmin : IsMinOn (pRegObj H c σ p) Set.univ x)
    (hstat : (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c)
    {w : m → ℝ} (hxw : dotProduct x w ≠ 0) :
    0 ≤ dotProduct w
      ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec w) := by
  have hw0 : w ≠ 0 := fun h ↦ hxw (by simp [h])
  have hww : 0 < dotProduct w w := by
    rw [← norm_toLp_two_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa [WithLp.toLp_eq_zero] using hw0))
  set t : ℝ := -2 * dotProduct x w / dotProduct w w
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hxw) hww.ne')
  set y : m → ℝ := x + t • w
  have hnorm_eq : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ := by
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [norm_toLp_two_sq, norm_toLp_two_sq]
      simp only [y, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_comm w x]
      have hww0 : dotProduct w w ≠ 0 := hww.ne'
      dsimp [t]; field_simp [hww0]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 y), norm_nonneg (WithLp.toLp 2 x)]
  have hdiff := pRegObj_sub_eq_of_stationarity hH hp hstat y
  have hyoung : (2 / p) * ‖WithLp.toLp 2 y‖ ^ p + ((p - 2) / p) * ‖WithLp.toLp 2 x‖ ^ p -
      ‖WithLp.toLp 2 y‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ (p - 2) = 0 := by
    rw [hnorm_eq]
    exact sub_eq_zero.mpr ((young_rpow_two_eq_iff hp (norm_nonneg _) (norm_nonneg _)).mpr rfl).symm
  rw [hyoung, mul_zero, add_zero, show y - x = t • w by simp [y], mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdiff
  have hnonneg : 0 ≤ ((1 / 2 : ℝ) * (t * t)) * dotProduct w
      ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec w) := by
    linarith [sub_nonneg.mpr (hmin (Set.mem_univ y))]
  exact nonneg_of_mul_nonneg_right hnonneg (by nlinarith [ht2])

/-- **Hsia–Sheu–Yuan global optimality theorem**: for symmetric `H`, `0 < σ`, and `2 < p`,
`x` globally minimizes `pRegObj H c σ p` on `m → ℝ` if and only if
`(H + (σ * ‖x‖₂ ^ (p - 2)) • 1) *ᵥ x = -c` and `H + (σ * ‖x‖₂ ^ (p - 2)) • 1` is positive
semidefinite. -/
theorem isMinOn_pRegObj_iff [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) (c : m → ℝ) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (x : m → ℝ) :
    IsMinOn (pRegObj H c σ p) Set.univ x ↔
      (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c ∧
      (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).PosSemidef := by
  constructor
  · intro hmin
    have hstat :
        (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c := by
      have hloc : IsLocalMin (fun t : ℝ ↦ pRegObj H c σ p (x + t •
          (c + H.mulVec x + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • x))) 0 :=
        Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ _)
      have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_pRegObj_line hH c σ hp x _)
      rw [← norm_toLp_two_sq, sq_eq_zero_iff, norm_eq_zero, WithLp.toLp_eq_zero] at hzero
      ext i; have hi := congrFun hzero i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_mulVec, smul_mulVec,
        one_mulVec, Pi.neg_apply, smul_eq_mul] at hi ⊢; linarith
    refine ⟨hstat, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_add_smul_one hH _) fun v ↦ ?_⟩
    simp only [star_trivial]
    rcases eq_or_ne x 0 with rfl | hx0
    · have hp2 : p - 2 ≠ 0 := by linarith
      have hc0 : c = 0 := by simpa [Real.zero_rpow hp2, mulVec_zero, eq_comm] using hstat
      rw [WithLp.toLp_zero, norm_zero, Real.zero_rpow hp2, mul_zero, zero_smul, add_zero]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have hpos_lim : ∀ t ∈ Ioi (0 : ℝ),
            0 ≤ (1 / 2 : ℝ) * dotProduct v (H.mulVec v) +
              (σ / p) * ‖WithLp.toLp 2 v‖ ^ p * t ^ (p - 2) := by
          intro t (ht : 0 < t)
          have hval : pRegObj H c σ p 0 ≤ pRegObj H c σ p (t • v) := hmin (Set.mem_univ (t • v))
          rw [pRegObj_zero, hc0, pRegObj_zero_grad, mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.le,
            Real.mul_rpow ht.le (norm_nonneg _), show t ^ p = t ^ 2 * t ^ (p - 2) by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; ring_nf] at hval
          have hfact : t ^ 2 * ((1 / 2 : ℝ) * dotProduct v (H.mulVec v) +
              (σ / p) * ‖WithLp.toLp 2 v‖ ^ p * t ^ (p - 2)) =
              (1 / 2 : ℝ) * (t * (t * dotProduct v (H.mulVec v))) +
              σ / p * (t ^ 2 * t ^ (p - 2) * ‖WithLp.toLp 2 v‖ ^ p) := by ring
          exact nonneg_of_mul_nonneg_right (hfact ▸ hval) (sq_pos_of_pos ht)
        have hpow : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow hp2] using ((Real.continuous_rpow_const (by linarith :
            0 ≤ p - 2)).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
        have hconst : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ) * dotProduct v (H.mulVec v))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * dotProduct v (H.mulVec v))) := tendsto_const_nhds
        have htend := hconst.add (hpow.const_mul ((σ / p) * ‖WithLp.toLp 2 v‖ ^ p))
        rw [mul_zero, add_zero] at htend
        linarith [ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun _ ht ↦ hpos_lim _ ht)]
    · by_cases hxv : dotProduct x v = 0
      · have hxx : 0 < dotProduct x x := by
          rw [← norm_toLp_two_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa [WithLp.toLp_eq_zero] using hx0))
        have hpos_eps : ∀ ε ∈ Ioi (0 : ℝ), 0 ≤ dotProduct (v + ε • x)
            ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec
              (v + ε • x)) := fun ε hε ↦ sphere_chord_quad_nonneg hH hp hmin hstat <| by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxv, zero_add]
          exact ne_of_gt (mul_pos hε hxx)
        have hcont : Continuous fun ε : ℝ ↦ dotProduct (v + ε • x)
            ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec
              (v + ε • x)) := by
          have hlin_v : ∀ i, Continuous (fun ε : ℝ ↦ (v + ε • x) i) := fun i ↦
            continuous_const.add (continuous_id.mul continuous_const)
          simp only [dotProduct, mulVec]
          exact continuous_finsetSum Finset.univ fun i _ ↦ (hlin_v i).mul
            (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hlin_v j))
        have htend : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) :=
          (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
        simpa using ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun _ hε ↦ hpos_eps _ hε)
      · exact sphere_chord_quad_nonneg hH hp hmin hstat hxv
  · rintro ⟨hstat, hpsd⟩ y _
    have hdiff := pRegObj_sub_eq_of_stationarity hH hp hstat y
    have hquad : 0 ≤ dotProduct (y - x)
        ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec (y - x)) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (y - x)
    have hyoung := sub_nonneg.mpr (young_rpow_two_ineq hp (norm_nonneg (WithLp.toLp 2 y))
      (norm_nonneg (WithLp.toLp 2 x)))
    exact sub_nonneg.mp (hdiff ▸ add_nonneg (mul_nonneg (by norm_num) hquad)
      (mul_nonneg (div_nonneg hσ.le (by norm_num)) hyoung))

/-- Any two global minimizers of `pRegObj H c σ p` (for symmetric `H`, `0 < σ`, `2 < p`) have the
same Euclidean norm. -/
theorem norm_eq_of_isMinOn_pRegObj {H : Matrix m m ℝ} (hH : H.IsHermitian) {c : m → ℝ}
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {x y : m → ℝ}
    (hx : IsMinOn (pRegObj H c σ p) Set.univ x)
    (hy : IsMinOn (pRegObj H c σ p) Set.univ y) :
    ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ := by
  classical
  obtain ⟨hstat, hpsd⟩ := (isMinOn_pRegObj_iff hH c hσ hp x).mp hx
  have hdiff := pRegObj_sub_eq_of_stationarity hH hp hstat y
  have heq0 : pRegObj H c σ p y - pRegObj H c σ p x = 0 :=
    le_antisymm (sub_nonpos.mpr (hy (Set.mem_univ x))) (sub_nonneg.mpr (hx (Set.mem_univ y)))
  have hquad : 0 ≤ dotProduct (y - x)
      ((H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec (y - x)) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (y - x)
  have hyoung := sub_nonneg.mpr (young_rpow_two_ineq hp (norm_nonneg (WithLp.toLp 2 y))
    (norm_nonneg (WithLp.toLp 2 x)))
  have hprod0 : (σ / 2) * ((2 / p) * ‖WithLp.toLp 2 y‖ ^ p + ((p - 2) / p) *
      ‖WithLp.toLp 2 x‖ ^ p - ‖WithLp.toLp 2 y‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ (p - 2)) = 0 := by
    nlinarith
  have hslack0 := (mul_eq_zero.mp hprod0).resolve_left (by linarith)
  exact ((young_rpow_two_eq_iff hp (norm_nonneg _) (norm_nonneg _)).mp
    (sub_eq_zero.mp hslack0).symm).symm

/-- Strict second-order definiteness implies uniqueness: if `x` is stationary for
`pRegObj H c σ p` and `H + (σ * ‖x‖₂ ^ (p - 2)) • 1` is positive definite, then `x` is the
unique global minimizer of `pRegObj H c σ p`. -/
theorem unique_isMinOn_pRegObj_of_posDef [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) (c : m → ℝ) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) {x : m → ℝ}
    (hstat : (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c)
    (hpd : (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).PosDef) :
    IsMinOn (pRegObj H c σ p) Set.univ x ∧
      ∀ y : m → ℝ, IsMinOn (pRegObj H c σ p) Set.univ y → y = x := by
  have hmin := (isMinOn_pRegObj_iff hH c hσ hp x).mpr ⟨hstat, hpd.posSemidef⟩
  refine ⟨hmin, fun y hy ↦ ?_⟩
  have hnorm := norm_eq_of_isMinOn_pRegObj hH hσ hp hy hmin
  have hstat_y := ((isMinOn_pRegObj_iff hH c hσ hp y).mp hy).1
  rw [hnorm, ← hstat] at hstat_y
  exact hpd.mulVec_injective hstat_y

end EuclideanPReg

/-! ### Section 2: Scaled-Norm $p$-Regularized Quadratic Subproblem -/

section ScaledPReg

variable {m : Type*} [Fintype m]

/-- The matrix-scaled norm `x ↦ √(x ⬝ᵥ A *ᵥ x)` induced by `A : Matrix m m ℝ`. -/
noncomputable def scaledNorm (A : Matrix m m ℝ) (x : m → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (A.mulVec x))

lemma scaledNorm_def (A : Matrix m m ℝ) (x : m → ℝ) :
    scaledNorm A x = Real.sqrt (dotProduct x (A.mulVec x)) := rfl

@[simp, grind =] lemma scaledNorm_zero (A : Matrix m m ℝ) : scaledNorm A 0 = 0 := by
  simp [scaledNorm]

@[simp, grind =] lemma scaledNorm_zero_matrix (x : m → ℝ) : scaledNorm 0 x = 0 := by
  simp [scaledNorm]

@[simp, grind =] lemma scaledNorm_neg (A : Matrix m m ℝ) (x : m → ℝ) :
    scaledNorm A (-x) = scaledNorm A x := by simp [scaledNorm, mulVec_neg]

@[simp, grind =] lemma scaledNorm_one [DecidableEq m] (x : m → ℝ) :
    scaledNorm (1 : Matrix m m ℝ) x = ‖WithLp.toLp 2 x‖ := by
  rw [scaledNorm, one_mulVec, norm_toLp_two_eq_sqrt]

lemma scaledNorm_nonneg (A : Matrix m m ℝ) (x : m → ℝ) : 0 ≤ scaledNorm A x := Real.sqrt_nonneg _

lemma scaledNorm_sq {A : Matrix m m ℝ} (hA : A.PosSemidef) (x : m → ℝ) :
    scaledNorm A x ^ 2 = dotProduct x (A.mulVec x) :=
  Real.sq_sqrt (by simpa using hA.dotProduct_mulVec_nonneg x)

lemma scaledNorm_smul (A : Matrix m m ℝ) (t : ℝ) (x : m → ℝ) :
    scaledNorm A (t • x) = |t| * scaledNorm A x := by
  rw [scaledNorm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, scaledNorm]

@[simp, grind =] lemma scaledNorm_eq_zero_iff {A : Matrix m m ℝ} (hA : A.PosDef) (x : m → ℝ) :
    scaledNorm A x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  nlinarith [scaledNorm_sq hA.posSemidef x,
    show 0 < dotProduct x (A.mulVec x) by simpa using hA.dotProduct_mulVec_pos hx]

/-- Continuity of `scaledNorm A`. -/
theorem continuous_scaledNorm (A : Matrix m m ℝ) :
    Continuous (scaledNorm A) := Real.continuous_sqrt.comp (continuous_quadForm A)

/-- The scaled-norm $p$-regularized quadratic subproblem objective
`x ↦ c ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ H *ᵥ x) + (σ / p) * (scaledNorm A x) ^ p`. -/
noncomputable def scaledPRegObj (H A : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) : ℝ :=
  dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + (σ / p) * (scaledNorm A x) ^ p

lemma scaledPRegObj_def (H A : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    scaledPRegObj H A c σ p x = dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) +
      (σ / p) * (scaledNorm A x) ^ p := rfl

@[simp, grind =] lemma scaledPRegObj_zero (H A : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ) :
    scaledPRegObj H A c σ p 0 = 0 := by
  by_cases hp : p = 0 <;> simp [scaledPRegObj, hp, Real.zero_rpow]

@[simp, grind =] lemma scaledPRegObj_zero_sigma (H A : Matrix m m ℝ) (c : m → ℝ) (p : ℝ)
    (x : m → ℝ) :
    scaledPRegObj H A c 0 p x = dotProduct c x + (1 / 2 : ℝ) * dotProduct x (H.mulVec x) := by
  simp [scaledPRegObj]

@[simp, grind =] lemma scaledPRegObj_zero_grad (H A : Matrix m m ℝ) (σ p : ℝ) (x : m → ℝ) :
    scaledPRegObj H A 0 σ p x =
      (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + (σ / p) * (scaledNorm A x) ^ p := by
  simp [scaledPRegObj]

@[simp, grind =] lemma scaledPRegObj_zero_matrix (A : Matrix m m ℝ) (c : m → ℝ) (σ p : ℝ)
    (x : m → ℝ) :
    scaledPRegObj 0 A c σ p x = dotProduct c x + (σ / p) * (scaledNorm A x) ^ p := by
  simp [scaledPRegObj]

@[simp, grind =] lemma scaledPRegObj_one [DecidableEq m] (H : Matrix m m ℝ) (c : m → ℝ)
    (σ p : ℝ) (x : m → ℝ) :
    scaledPRegObj H (1 : Matrix m m ℝ) c σ p x = pRegObj H c σ p x := by
  simp [scaledPRegObj, pRegObj]

/-- Continuity of `scaledPRegObj H A c σ p` for `0 ≤ p`. -/
theorem continuous_scaledPRegObj (H A : Matrix m m ℝ) (c : m → ℝ) (σ : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    Continuous (scaledPRegObj H A c σ p) :=
  ((continuous_dotProduct c).add (continuous_const.mul (continuous_quadForm H))).add
    (continuous_const.mul ((Real.continuous_rpow_const hp).comp (continuous_scaledNorm A)))

/-- Symmetry of the whitened matrix `(CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹` when `H` is
symmetric. -/
theorem isHermitian_inv_cfcSqrt_conjugate [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.IsHermitian) :
    ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian := by
  have hstar : star (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      cfcSqrt_inv_transpose]
  nth_rewrite 1 [← hstar]; exact isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hH

/-- For positive semidefinite `A`, the Euclidean norm of `(CFC.sqrt A) *ᵥ x` equals
`scaledNorm A x`. -/
theorem norm_toLp_cfcSqrt_mulVec {A : Matrix m m ℝ} (hA : A.PosSemidef) (x : m → ℝ) :
    ‖WithLp.toLp 2 ((open scoped Classical in CFC.sqrt A).mulVec x)‖ = scaledNorm A x := by
  classical
  rw [norm_toLp_two_eq_sqrt, scaledNorm, dotProduct_mulVec_left,
    isHermitian_transpose (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian,
    mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Congruence reduction of `scaledPRegObj` to `pRegObj` along `CFC.sqrt A` for positive
definite `A`. -/
theorem scaledPRegObj_eq_pRegObj_cfcSqrt [DecidableEq m]
    (H : Matrix m m ℝ) {A : Matrix m m ℝ} (hA : A.PosDef) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    scaledPRegObj H A c σ p x =
      pRegObj ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹) ((CFC.sqrt A)⁻¹.mulVec c)
        σ p ((CFC.sqrt A).mulVec x) := by
  set S : Matrix m m ℝ := CFC.sqrt A
  have hSinv := cfcSqrt_inv_mul_self hA
  have hSinv' := cfcSqrt_mul_inv_self hA
  have hlin : dotProduct (S⁻¹.mulVec c) (S.mulVec x) = dotProduct c x := by
    rw [dotProduct_mulVec_left, cfcSqrt_inv_transpose, mulVec_mulVec, hSinv, one_mulVec]
  have hmat : S⁻¹ * H * S⁻¹ * S = S⁻¹ * H := by
    rw [Matrix.mul_assoc (S⁻¹ * H) S⁻¹ S, hSinv, Matrix.mul_one]
  have hquad : dotProduct (S.mulVec x) ((S⁻¹ * H * S⁻¹).mulVec (S.mulVec x)) =
      dotProduct x (H.mulVec x) := by
    rw [mulVec_mulVec, hmat, dotProduct_mulVec_left,
      isHermitian_transpose (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian,
      mulVec_mulVec, ← Matrix.mul_assoc S S⁻¹ H, hSinv', Matrix.one_mul]
  rw [scaledPRegObj_def, pRegObj_def, hlin, hquad, norm_toLp_cfcSqrt_mulVec hA.posSemidef]

/-- Global minimizer equivalence between `scaledPRegObj H A c σ p` at `x` and its whitened
Euclidean counterpart at `(CFC.sqrt A) *ᵥ x` for positive definite `A`. -/
theorem isMinOn_scaledPRegObj_iff_cfcSqrt [DecidableEq m]
    (H : Matrix m m ℝ) {A : Matrix m m ℝ} (hA : A.PosDef) (c : m → ℝ) (σ p : ℝ) (x : m → ℝ) :
    IsMinOn (scaledPRegObj H A c σ p) Set.univ x ↔
      IsMinOn (pRegObj ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹) ((CFC.sqrt A)⁻¹.mulVec c) σ p)
        Set.univ ((CFC.sqrt A).mulVec x) := by
  have hSinv' := cfcSqrt_mul_inv_self hA
  refine ⟨fun hx y _ ↦ ?_, fun hx y _ ↦ ?_⟩
  · have hle : scaledPRegObj H A c σ p x ≤ scaledPRegObj H A c σ p ((CFC.sqrt A)⁻¹.mulVec y) :=
      hx (Set.mem_univ _)
    rwa [scaledPRegObj_eq_pRegObj_cfcSqrt H hA c σ p x,
      scaledPRegObj_eq_pRegObj_cfcSqrt H hA c σ p ((CFC.sqrt A)⁻¹.mulVec y),
      mulVec_mulVec, hSinv', one_mulVec] at hle
  · have hle :
        pRegObj ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹) ((CFC.sqrt A)⁻¹.mulVec c) σ p
            ((CFC.sqrt A).mulVec x) ≤
          pRegObj ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹) ((CFC.sqrt A)⁻¹.mulVec c) σ p
            ((CFC.sqrt A).mulVec y) := hx (Set.mem_univ _)
    rwa [← scaledPRegObj_eq_pRegObj_cfcSqrt H hA c σ p x,
      ← scaledPRegObj_eq_pRegObj_cfcSqrt H hA c σ p y] at hle

/-- For `A.PosDef`, `0 < σ`, and `2 < p`, `scaledPRegObj H A c σ p` tends to `+∞` along
`cocompact (m → ℝ)`. -/
theorem tendsto_scaledPRegObj_atTop_cocompact (H : Matrix m m ℝ) {A : Matrix m m ℝ}
    (hA : A.PosDef) (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    Tendsto (scaledPRegObj H A c σ p) (cocompact (m → ℝ)) atTop := by
  classical
  let S : Matrix m m ℝ := CFC.sqrt A
  have hSinv := cfcSqrt_inv_mul_self hA
  have hSinv' := cfcSqrt_mul_inv_self hA
  let e : (m → ℝ) ≃ₜ (m → ℝ) :=
    { toFun := S.mulVec
      invFun := S⁻¹.mulVec
      left_inv := fun x ↦ by rw [mulVec_mulVec, hSinv, one_mulVec]
      right_inv := fun y ↦ by rw [mulVec_mulVec, hSinv', one_mulVec]
      continuous_toFun := continuous_pi fun i ↦ continuous_dotProduct (S i)
      continuous_invFun := continuous_pi fun i ↦ continuous_dotProduct (S⁻¹ i) }
  have hfun : scaledPRegObj H A c σ p =
      (pRegObj (S⁻¹ * H * S⁻¹) (S⁻¹.mulVec c) σ p) ∘ e := by
    ext x; exact scaledPRegObj_eq_pRegObj_cfcSqrt H hA c σ p x
  rw [hfun]
  exact (tendsto_pRegObj_atTop_cocompact (S⁻¹ * H * S⁻¹) (S⁻¹.mulVec c) hσ hp).comp
    e.isClosedEmbedding.tendsto_cocompact

/-- Existence of a global minimizer of `scaledPRegObj H A c σ p` for `A.PosDef`, `0 < σ`, and
`2 < p`. -/
theorem exists_isMinOn_scaledPRegObj (H : Matrix m m ℝ) {A : Matrix m m ℝ} (hA : A.PosDef)
    (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃ x : m → ℝ, IsMinOn (scaledPRegObj H A c σ p) Set.univ x := by
  obtain ⟨x, hx⟩ := (continuous_scaledPRegObj H A c σ (by linarith)).exists_forall_le
    (tendsto_scaledPRegObj_atTop_cocompact H hA c hσ hp)
  exact ⟨x, fun y _ ↦ hx y⟩

/-- **Scaled Hsia–Sheu–Yuan global optimality theorem**: for symmetric `H`, `A.PosDef`, `0 < σ`,
and `2 < p`, `x` globally minimizes `scaledPRegObj H A c σ p` on `m → ℝ` if and only if
`(H + (σ * (scaledNorm A x) ^ (p - 2)) • A) *ᵥ x = -c` and
`H + (σ * (scaledNorm A x) ^ (p - 2)) • A` is positive semidefinite. -/
theorem isMinOn_scaledPRegObj_iff {H A : Matrix m m ℝ} (hH : H.IsHermitian)
    (hA : A.PosDef) (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) (x : m → ℝ) :
    IsMinOn (scaledPRegObj H A c σ p) Set.univ x ↔
      (H + (σ * (scaledNorm A x) ^ (p - 2)) • A).mulVec x = -c ∧
      (H + (σ * (scaledNorm A x) ^ (p - 2)) • A).PosSemidef := by
  classical
  set S : Matrix m m ℝ := CFC.sqrt A
  set H' : Matrix m m ℝ := S⁻¹ * H * S⁻¹
  set c' : m → ℝ := S⁻¹.mulVec c
  have hSunit : IsUnit S := cfcSqrt_isUnit hA
  have hSinv' := cfcSqrt_mul_inv_self hA
  have hH' : H'.IsHermitian := isHermitian_inv_cfcSqrt_conjugate hH
  set lam : ℝ := σ * (scaledNorm A x) ^ (p - 2)
  have hmat_conj := cfcSqrt_conj_shift H hA lam
  have hstat_iff : (H' + lam • (1 : Matrix m m ℝ)).mulVec (S.mulVec x) = -c' ↔
      (H + lam • A).mulVec x = -c := by
    have hmul : S.mulVec ((H' + lam • (1 : Matrix m m ℝ)).mulVec (S.mulVec x)) =
        (H + lam • A).mulVec x := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc S (H' + lam • 1) S,
        ← Matrix.mul_assoc S (H' + lam • 1) S, hmat_conj]
    have hrhs : S.mulVec (-c') = -c := by
      rw [mulVec_neg, neg_inj]; dsimp [c']; rw [mulVec_mulVec, hSinv', one_mulVec]
    exact ⟨fun h ↦ by rw [← hmul, h, hrhs],
      fun h ↦ mulVec_injective_of_isUnit hSunit (by rw [hmul, h, hrhs])⟩
  have hpsd_iff : (H' + lam • (1 : Matrix m m ℝ)).PosSemidef ↔ (H + lam • A).PosSemidef := by
    have hstar : star (CFC.sqrt A) = CFC.sqrt A := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        isHermitian_transpose (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian]
    rw [← hmat_conj]
    nth_rewrite 1 [← hstar]
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hSunit).symm
  rw [isMinOn_scaledPRegObj_iff_cfcSqrt H hA c σ p x, isMinOn_pRegObj_iff hH' c' hσ hp (S.mulVec x),
    norm_toLp_cfcSqrt_mulVec hA.posSemidef]
  exact and_congr hstat_iff hpsd_iff

/-- Any two global minimizers of `scaledPRegObj H A c σ p` (for symmetric `H`, `A.PosDef`,
`0 < σ`, `2 < p`) have the same `A`-scaled norm. -/
theorem scaledNorm_eq_of_isMinOn_scaledPRegObj {H A : Matrix m m ℝ} (hH : H.IsHermitian)
    (hA : A.PosDef) {c : m → ℝ} {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {x y : m → ℝ}
    (hx : IsMinOn (scaledPRegObj H A c σ p) Set.univ x)
    (hy : IsMinOn (scaledPRegObj H A c σ p) Set.univ y) :
    scaledNorm A x = scaledNorm A y := by
  classical
  have hH' := isHermitian_inv_cfcSqrt_conjugate (A := A) hH
  have heq := norm_eq_of_isMinOn_pRegObj hH' hσ hp
    ((isMinOn_scaledPRegObj_iff_cfcSqrt H hA c σ p x).mp hx)
    ((isMinOn_scaledPRegObj_iff_cfcSqrt H hA c σ p y).mp hy)
  rwa [norm_toLp_cfcSqrt_mulVec hA.posSemidef, norm_toLp_cfcSqrt_mulVec hA.posSemidef] at heq

/-- Strict second-order definiteness implies uniqueness in the `A`-scaled norm: if `x` is
stationary for `scaledPRegObj H A c σ p` and `H + (σ * (scaledNorm A x) ^ (p - 2)) • A` is
positive definite, then `x` is the unique global minimizer of `scaledPRegObj H A c σ p`. -/
theorem unique_isMinOn_scaledPRegObj_of_posDef
    {H A : Matrix m m ℝ} (hH : H.IsHermitian) (hA : A.PosDef) (c : m → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {x : m → ℝ}
    (hstat : (H + (σ * (scaledNorm A x) ^ (p - 2)) • A).mulVec x = -c)
    (hpd : (H + (σ * (scaledNorm A x) ^ (p - 2)) • A).PosDef) :
    IsMinOn (scaledPRegObj H A c σ p) Set.univ x ∧
      ∀ y : m → ℝ, IsMinOn (scaledPRegObj H A c σ p) Set.univ y → y = x := by
  have hmin := (isMinOn_scaledPRegObj_iff hH hA c hσ hp x).mpr ⟨hstat, hpd.posSemidef⟩
  refine ⟨hmin, fun y hy ↦ ?_⟩
  have hnorm := scaledNorm_eq_of_isMinOn_scaledPRegObj hH hA hσ hp hy hmin
  have hstat_y := ((isMinOn_scaledPRegObj_iff hH hA c hσ hp y).mp hy).1
  rw [hnorm, ← hstat] at hstat_y
  exact hpd.mulVec_injective hstat_y

/-- Existence and uniqueness of the global minimizer of `scaledPRegObj H A c σ p` when
`H.PosDef`, `A.PosDef`, `0 < σ`, and `2 < p`. -/
theorem existsUnique_isMinOn_scaledPRegObj {H A : Matrix m m ℝ} (hH : H.PosDef)
    (hA : A.PosDef) (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃! x : m → ℝ, IsMinOn (scaledPRegObj H A c σ p) Set.univ x := by
  obtain ⟨x, hx⟩ := exists_isMinOn_scaledPRegObj H hA c hσ hp
  have hstat := ((isMinOn_scaledPRegObj_iff hH.isHermitian hA c hσ hp x).mp hx).1
  have hpd := hH.add_posSemidef (hA.posSemidef.smul (mul_nonneg hσ.le
    (Real.rpow_nonneg (scaledNorm_nonneg A x) (p - 2))))
  exact ⟨x, hx, (unique_isMinOn_scaledPRegObj_of_posDef hH.isHermitian hA c hσ hp hstat hpd).2⟩

end ScaledPReg

/-! ### Section 3: Spectral Secular Equation and SPD Specialization -/

section SecularEquation

variable {m : Type*} [Fintype m]

/-- The spectral secular function for the $p$-regularized quadratic subproblem:
`z ↦ (∑ i, (β i)² / (μ i + σ * z ^ (p - 2))²) - z²`. -/
noncomputable def pRegSecularFun (μ β : m → ℝ) (σ p z : ℝ) : ℝ :=
  (∑ i, (β i) ^ 2 / (μ i + σ * z ^ (p - 2)) ^ 2) - z ^ 2

lemma pRegSecularFun_def (μ β : m → ℝ) (σ p z : ℝ) :
    pRegSecularFun μ β σ p z = (∑ i, (β i) ^ 2 / (μ i + σ * z ^ (p - 2)) ^ 2) - z ^ 2 := rfl

@[simp, grind =]
lemma pRegSecularFun_zero_coeff (μ : m → ℝ) (σ p z : ℝ) :
    pRegSecularFun μ 0 σ p z = -z ^ 2 := by simp [pRegSecularFun]

@[simp, grind =]
lemma pRegSecularFun_zero_sigma (μ β : m → ℝ) (p z : ℝ) :
    pRegSecularFun μ β 0 p z = (∑ i, (β i) ^ 2 / (μ i) ^ 2) - z ^ 2 := by simp [pRegSecularFun]

@[simp, grind =]
lemma pRegSecularFun_at_zero (μ β : m → ℝ) (σ : ℝ) {p : ℝ} (hp : p ≠ 2) :
    pRegSecularFun μ β σ p 0 = ∑ i, (β i) ^ 2 / (μ i) ^ 2 := by
  simp [pRegSecularFun, Real.zero_rpow (sub_ne_zero.mpr hp)]

/-- Continuity of `pRegSecularFun μ β σ p` on `[0, ∞)` when all eigenvalues `μ i` are positive,
`0 ≤ σ`, and `2 < p`. -/
theorem continuousOn_pRegSecularFun {μ : m → ℝ} (hμ : ∀ i, 0 < μ i) (β : m → ℝ)
    {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) :
    ContinuousOn (pRegSecularFun μ β σ p) (Ici 0) := by
  have hrpow : Continuous (fun z : ℝ ↦ z ^ (p - 2)) := Real.continuous_rpow_const (by linarith)
  refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).sub (continuous_pow 2).continuousOn
  refine continuousOn_const.div ((continuousOn_const.add
    (continuousOn_const.mul hrpow.continuousOn)).pow 2) fun z hz ↦ ?_
  exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg (hμ i)
    (mul_nonneg hσ (Real.rpow_nonneg hz _))))

/-- Strict antitonicity of `pRegSecularFun μ β σ p` on `[0, ∞)` when all eigenvalues `μ i` are
positive, `0 ≤ σ`, and `2 < p`. -/
theorem strictAntiOn_pRegSecularFun {μ : m → ℝ} (hμ : ∀ i, 0 < μ i) (β : m → ℝ)
    {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) :
    StrictAntiOn (pRegSecularFun μ β σ p) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  unfold pRegSecularFun
  have hsum : ∑ i, (β i) ^ 2 / (μ i + σ * y ^ (p - 2)) ^ 2 ≤
      ∑ i, (β i) ^ 2 / (μ i + σ * x ^ (p - 2)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx_pos : 0 < μ i + σ * x ^ (p - 2) :=
      add_pos_of_pos_of_nonneg (hμ i) (mul_nonneg hσ (Real.rpow_nonneg hx0 _))
    have hpow : x ^ (p - 2) ≤ y ^ (p - 2) := Real.rpow_le_rpow hx0 hxy.le (by linarith)
    have hle : μ i + σ * x ^ (p - 2) ≤ μ i + σ * y ^ (p - 2) := by gcongr
    exact div_le_div_of_nonneg_left (sq_nonneg (β i)) (sq_pos_of_pos hx_pos)
      (sq_le_sq' (by linarith) hle)
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  linarith

/-- As `z → +∞`, `pRegSecularFun μ β σ p z` diverges to `-∞` when all `μ i > 0` and `0 ≤ σ`. -/
theorem tendsto_pRegSecularFun_atBot {μ : m → ℝ} (hμ : ∀ i, 0 < μ i) (β : m → ℝ)
    {σ : ℝ} (p : ℝ) (hσ : 0 ≤ σ) :
    Tendsto (pRegSecularFun μ β σ p) atTop atBot := by
  set C : ℝ := ∑ i, (β i) ^ 2 / (μ i) ^ 2
  have hbound : Tendsto (fun z : ℝ ↦ C - z ^ 2) atTop atBot := by
    have hneg : Tendsto (fun z : ℝ ↦ -(z ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop C hneg
  refine tendsto_atBot_mono' _ ?_ hbound
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z (hz : 0 ≤ z)
  have hsum : ∑ i, (β i) ^ 2 / (μ i + σ * z ^ (p - 2)) ^ 2 ≤ C :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg (β i))
      (sq_pos_of_pos (hμ i)) (pow_le_pow_left₀ (hμ i).le
        (le_add_of_nonneg_right (mul_nonneg hσ (Real.rpow_nonneg hz _))) 2)
  dsimp [pRegSecularFun]; linarith

/-- Existence and uniqueness of a nonnegative root of `pRegSecularFun μ β σ p z = 0` when
all eigenvalues `μ i` are positive, `0 ≤ σ`, and `2 < p`. -/
theorem existsUnique_nonneg_pRegSecularFun_eq_zero {μ : m → ℝ} (hμ : ∀ i, 0 < μ i)
    (β : m → ℝ) {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) :
    ∃! z : ℝ, 0 ≤ z ∧ pRegSecularFun μ β σ p z = 0 := by
  set C : ℝ := ∑ i, (β i) ^ 2 / (μ i) ^ 2
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  set M : ℝ := Real.sqrt (C + 1)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hM_sq : M ^ 2 = C + 1 := Real.sq_sqrt (by linarith)
  have h0_ge : 0 ≤ pRegSecularFun μ β σ p 0 := by
    rw [pRegSecularFun_at_zero μ β σ (by linarith)]; exact hC0
  have hM_le : pRegSecularFun μ β σ p M ≤ 0 := by
    have hsum : ∑ i, (β i) ^ 2 / (μ i + σ * M ^ (p - 2)) ^ 2 ≤ C :=
      Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg (β i))
        (sq_pos_of_pos (hμ i)) (pow_le_pow_left₀ (hμ i).le
          (le_add_of_nonneg_right (mul_nonneg hσ (Real.rpow_nonneg hM_pos.le _))) 2)
    unfold pRegSecularFun; linarith
  have hcont : ContinuousOn (pRegSecularFun μ β σ p) (Icc 0 M) :=
    (continuousOn_pRegSecularFun hμ β hσ hp).mono fun z hz ↦ hz.1
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hM_pos.le hcont ⟨hM_le, h0_ge⟩
  refine ⟨z, ⟨hz_mem.1, hz_eq⟩, fun z' ⟨hz'_nonneg, hz'_eq⟩ ↦ ?_⟩
  have hanti := strictAntiOn_pRegSecularFun hμ β hσ hp
  rcases lt_trichotomy z' z with hlt | heq | hgt
  · have := hanti hz'_nonneg hz_mem.1 hlt; linarith
  · exact heq
  · have := hanti hz_mem.1 hz'_nonneg hgt; linarith

lemma pRegSecularFun_eq_zero_iff_zero_of_zero_coeff (μ : m → ℝ) (σ p z : ℝ) :
    pRegSecularFun μ 0 σ p z = 0 ↔ z = 0 := by
  rw [pRegSecularFun_zero_coeff, neg_eq_zero, sq_eq_zero_iff]

/-- When `β ≠ 0`, every nonnegative root of `pRegSecularFun μ β σ p z = 0` is strictly
positive. -/
theorem pos_of_pRegSecularFun_eq_zero {μ β : m → ℝ} (hμ : ∀ i, 0 < μ i) (hβ : β ≠ 0)
    {σ p z : ℝ} (hp : 2 < p) (hz : 0 ≤ z) (hroot : pRegSecularFun μ β σ p z = 0) :
    0 < z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · obtain ⟨i₀, hi₀⟩ : ∃ i, β i ≠ 0 := by
      by_contra h; push Not at h; exact hβ (funext h)
    rw [pRegSecularFun_at_zero μ β σ (by linarith)] at hroot
    have hpos_sum : 0 < ∑ i, (β i) ^ 2 / (μ i) ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero hi₀) (sq_pos_of_pos (hμ i₀))⟩
    linarith
  · exact hpos

/-- When `β ≠ 0`, `pRegSecularFun μ β σ p z = 0` has a unique strictly positive root. -/
theorem existsUnique_pos_pRegSecularFun_eq_zero {μ β : m → ℝ} (hμ : ∀ i, 0 < μ i) (hβ : β ≠ 0)
    {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) :
    ∃! z : ℝ, 0 < z ∧ pRegSecularFun μ β σ p z = 0 := by
  obtain ⟨z, ⟨hz0, hz_eq⟩, huniq⟩ := existsUnique_nonneg_pRegSecularFun_eq_zero hμ β hσ hp
  exact ⟨z, ⟨pos_of_pRegSecularFun_eq_zero hμ hβ hp hz0 hz_eq, hz_eq⟩,
    fun z' ⟨hz'0, hz'_eq⟩ ↦ huniq z' ⟨hz'0.le, hz'_eq⟩⟩

/-- Explicit spectral minimizer formula and norm recovery for `scaledPRegObj H A c σ p` when
`H.PosDef`, `A.PosDef`, and `z ≥ 0` solves the spectral secular equation. -/
theorem isMinOn_scaledPRegObj_secular_explicit [DecidableEq m]
    {H A U : Matrix m m ℝ} {μ : m → ℝ} (hH : H.PosDef) (hA : A.PosDef)
    (hU : Uᵀ * U = 1)
    (hspec : (CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹ = U * Matrix.diagonal μ * Uᵀ)
    (c : m → ℝ) {σ p z : ℝ} (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : pRegSecularFun μ (Uᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c)) σ p z = 0) :
    let β := Uᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c)
    let xStar := (CFC.sqrt A)⁻¹.mulVec (-(U.mulVec fun i ↦ β i / (μ i + σ * z ^ (p - 2))))
    IsMinOn (scaledPRegObj H A c σ p) Set.univ xStar ∧
      scaledNorm A xStar = z ∧
      (H + (σ * z ^ (p - 2)) • A).mulVec xStar = -c := by
  intro β x₀
  set S : Matrix m m ℝ := CFC.sqrt A
  set H' : Matrix m m ℝ := S⁻¹ * H * S⁻¹
  set c' : m → ℝ := S⁻¹.mulVec c
  have hSinv' := cfcSqrt_mul_inv_self hA
  have hH' : H'.PosDef := posDef_inv_cfcSqrt_conjugate hH hA
  have hμ : ∀ i, 0 < μ i := fun i ↦ by
    let e : m → ℝ := Pi.single i 1
    have he_ne : e ≠ 0 := fun h ↦ by have hi := congrFun h i; simp [e] at hi
    have hUe_ne : U.mulVec e ≠ 0 := fun h ↦ he_ne <| by
      have hmul := congrArg Uᵀ.mulVec h; rwa [mulVec_mulVec, hU, one_mulVec, mulVec_zero] at hmul
    have hpos : 0 < dotProduct (U.mulVec e) (H'.mulVec (U.mulVec e)) := by
      simpa using hH'.dotProduct_mulVec_pos hUe_ne
    have hmatU : Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U = Matrix.diagonal μ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, Matrix.mul_one]
    have hval : dotProduct (U.mulVec e) (H'.mulVec (U.mulVec e)) = μ i := by
      rw [hspec, dotProduct_mulVec_left, mulVec_mulVec, mulVec_mulVec, hmatU,
        show (Matrix.diagonal μ).mulVec e = fun j ↦ μ j * e j from funext (mulVec_diagonal μ e)]
      simp only [dotProduct]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [e, hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [e]
    rwa [hval] at hpos
  set lam : ℝ := σ * z ^ (p - 2)
  have hlam : 0 ≤ lam := mul_nonneg hσ.le (Real.rpow_nonneg hz _)
  set y₀ : m → ℝ := -(U.mulVec fun i ↦ β i / (μ i + lam))
  have hy₀_stat : (H' + lam • (1 : Matrix m m ℝ)).mulVec y₀ = -c' :=
    shifted_mulVec_spectralStep (c := c') hU hspec hμ hlam
  have hy₀_norm : ‖WithLp.toLp 2 y₀‖ = z := by
    have hsq : ‖WithLp.toLp 2 y₀‖ ^ 2 = z ^ 2 := by
      rw [show y₀ = -(U.mulVec fun i ↦ β i / (μ i + lam)) from rfl, WithLp.toLp_neg, norm_neg,
        norm_toLp_two_sq, dotProduct_mulVec_orthogonal hU]
      simp only [dotProduct, ← pow_two, div_pow]
      linarith [show (∑ i, (β i) ^ 2 / (μ i + lam) ^ 2) - z ^ 2 = 0 from hsec]
    nlinarith [norm_nonneg (WithLp.toLp 2 y₀), hz]
  have hSx₀ : S.mulVec x₀ = y₀ := by dsimp [x₀, y₀]; rw [mulVec_mulVec, hSinv', one_mulVec]
  have hx₀_scaled : scaledNorm A x₀ = z := by
    rw [← norm_toLp_cfcSqrt_mulVec hA.posSemidef x₀, hSx₀, hy₀_norm]
  have hx₀_stat : (H + lam • A).mulVec x₀ = -c := by
    rw [← cfcSqrt_conj_shift H hA lam, ← mulVec_mulVec, ← mulVec_mulVec, hSx₀, hy₀_stat,
      mulVec_neg, neg_inj]
    dsimp [c']; rw [mulVec_mulVec, hSinv', one_mulVec]
  have hshift_pd : (H + lam • A).PosDef := hH.add_posSemidef (hA.posSemidef.smul hlam)
  exact ⟨(isMinOn_scaledPRegObj_iff hH.isHermitian hA c hσ hp x₀).mpr
    ⟨by simpa [hx₀_scaled, lam] using hx₀_stat,
      by simpa [hx₀_scaled, lam] using hshift_pd.posSemidef⟩, hx₀_scaled, hx₀_stat⟩

/-- Spectral secular characterization of the unique global minimizer of `scaledPRegObj H A c σ p`
for positive definite `H` and `A`, given an explicit orthogonal diagonalization `U` of
`(CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹`. -/
theorem isMinOn_scaledPRegObj_iff_secular_of_spectral [DecidableEq m]
    {H A U : Matrix m m ℝ} {μ : m → ℝ} (hH : H.PosDef) (hA : A.PosDef)
    (hU : Uᵀ * U = 1)
    (hspec : (CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹ = U * Matrix.diagonal μ * Uᵀ)
    (c : m → ℝ) {σ p z : ℝ} (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : pRegSecularFun μ (Uᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c)) σ p z = 0)
    (x : m → ℝ) :
    IsMinOn (scaledPRegObj H A c σ p) Set.univ x ↔
      (H + (σ * z ^ (p - 2)) • A).mulVec x = -c := by
  obtain ⟨hx₀_min, hx₀_scaled, hx₀_stat⟩ :=
    isMinOn_scaledPRegObj_secular_explicit hH hA hU hspec c hσ hp hz hsec
  have hshift_pd : (H + (σ * z ^ (p - 2)) • A).PosDef :=
    hH.add_posSemidef (hA.posSemidef.smul (mul_nonneg hσ.le (Real.rpow_nonneg hz _)))
  refine ⟨fun hmin ↦ ?_, fun hstat ↦ ?_⟩
  · have hnorm := scaledNorm_eq_of_isMinOn_scaledPRegObj hH.isHermitian hA hσ hp hmin hx₀_min
    have hstat := ((isMinOn_scaledPRegObj_iff hH.isHermitian hA c hσ hp x).mp hmin).1
    rwa [hnorm, hx₀_scaled] at hstat
  · exact hshift_pd.mulVec_injective (hstat.trans hx₀_stat.symm) ▸ hx₀_min

/-- Spectral secular characterization of the unique global minimizer of `scaledPRegObj H A c σ p`
for positive definite `H` and `A` using the canonical eigenbasis of
`(CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹`. -/
theorem isMinOn_scaledPRegObj_iff_secular [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.PosDef) (hA : A.PosDef) (c : m → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {z : ℝ} (hz : 0 ≤ z)
    (hsec : ∀ hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian,
      pRegSecularFun hH'.eigenvalues
        ((hH'.eigenvectorUnitary : Matrix m m ℝ)ᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c))
        σ p z = 0)
    (x : m → ℝ) :
    IsMinOn (scaledPRegObj H A c σ p) Set.univ x ↔
      (H + (σ * z ^ (p - 2)) • A).mulVec x = -c := by
  have hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian :=
    isHermitian_inv_cfcSqrt_conjugate hH.isHermitian
  obtain ⟨hU, hspec⟩ := isHermitian_spectral_real hH'
  exact isMinOn_scaledPRegObj_iff_secular_of_spectral hH hA hU hspec c hσ hp hz (hsec hH') x

end SecularEquation

/-! ### Section 4: Self-Scaled SPD Specialization (`A = H`, `H.PosDef`) -/

section SelfScaled

/-- The radial secular equation function `z ↦ σ * z ^ (p - 1) + z - q` for the self-scaled
$p$-regularized quadratic subproblem (`A = H`, `H.PosDef`). -/
noncomputable def pRegRadialFun (σ p q z : ℝ) : ℝ :=
  σ * z ^ (p - 1) + z - q

lemma pRegRadialFun_def (σ p q z : ℝ) :
    pRegRadialFun σ p q z = σ * z ^ (p - 1) + z - q := rfl

@[simp, grind =]
lemma pRegRadialFun_zero_sigma (p q z : ℝ) :
    pRegRadialFun 0 p q z = z - q := by simp [pRegRadialFun]

@[simp, grind =]
lemma pRegRadialFun_zero_rhs (σ p z : ℝ) :
    pRegRadialFun σ p 0 z = σ * z ^ (p - 1) + z := by simp [pRegRadialFun]

lemma pRegRadialFun_at_zero (σ : ℝ) {p : ℝ} (hp : p ≠ 1) (q : ℝ) :
    pRegRadialFun σ p q 0 = -q := by
  simp [pRegRadialFun, Real.zero_rpow (sub_ne_zero.mpr hp)]

/-- Continuity of `pRegRadialFun σ p q` on `ℝ` for `1 ≤ p`. -/
theorem continuous_pRegRadialFun (σ : ℝ) {p : ℝ} (hp : 1 ≤ p) (q : ℝ) :
    Continuous (pRegRadialFun σ p q) :=
  ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).add continuous_id).sub
    continuous_const

/-- Continuity of `pRegRadialFun σ p q` on `[0, ∞)` for `1 ≤ p`. -/
theorem continuousOn_pRegRadialFun (σ : ℝ) {p : ℝ} (hp : 1 ≤ p) (q : ℝ) :
    ContinuousOn (pRegRadialFun σ p q) (Ici 0) :=
  (continuous_pRegRadialFun σ hp q).continuousOn

/-- Strict monotonicity of `pRegRadialFun σ p q` on `[0, ∞)` for `0 ≤ σ` and `1 ≤ p`. -/
theorem strictMonoOn_pRegRadialFun {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 1 ≤ p) (q : ℝ) :
    StrictMonoOn (pRegRadialFun σ p q) (Ici 0) := by
  intro x hx y _ hxy; unfold pRegRadialFun
  have hmul : σ * x ^ (p - 1) ≤ σ * y ^ (p - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith)) hσ
  linarith

/-- As `z → +∞`, `pRegRadialFun σ p q z` diverges to `+∞` for `0 ≤ σ`. -/
theorem tendsto_pRegRadialFun_atTop {σ : ℝ} (p q : ℝ) (hσ : 0 ≤ σ) :
    Tendsto (pRegRadialFun σ p q) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-q) tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  have hterm : 0 ≤ σ * z ^ (p - 1) := mul_nonneg hσ (Real.rpow_nonneg hz _)
  dsimp [pRegRadialFun]; linarith

/-- Existence and uniqueness of a nonnegative root of `pRegRadialFun σ p q z = 0` for `0 ≤ σ`,
`2 < p`, and `0 ≤ q`. -/
theorem existsUnique_nonneg_pRegRadialFun_eq_zero {σ p q : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p)
    (hq : 0 ≤ q) :
    ∃! z : ℝ, 0 ≤ z ∧ pRegRadialFun σ p q z = 0 := by
  have h0 : pRegRadialFun σ p q 0 ≤ 0 := by
    rw [pRegRadialFun_at_zero σ (by linarith)]; linarith
  have hq_ge : 0 ≤ pRegRadialFun σ p q q := by
    rw [pRegRadialFun_def]
    linarith [mul_nonneg hσ (Real.rpow_nonneg hq (p - 1))]
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hq
    (continuous_pRegRadialFun σ (by linarith) q).continuousOn ⟨h0, hq_ge⟩
  refine ⟨z, ⟨hz_mem.1, hz_eq⟩, fun z' ⟨hz'_nonneg, hz'_eq⟩ ↦ ?_⟩
  have hmono : StrictMonoOn (pRegRadialFun σ p q) (Ici 0) :=
    strictMonoOn_pRegRadialFun hσ (by linarith) q
  rcases lt_trichotomy z' z with hlt | heq | hgt
  · linarith [hmono hz'_nonneg hz_mem.1 hlt]
  · exact heq
  · linarith [hmono hz_mem.1 hz'_nonneg hgt]

/-- When `0 < q`, every nonnegative root of `pRegRadialFun σ p q z = 0` is strictly positive. -/
theorem pos_of_pRegRadialFun_eq_zero {σ p q z : ℝ} (hp : 2 < p) (hq : 0 < q) (hz : 0 ≤ z)
    (hroot : pRegRadialFun σ p q z = 0) :
    0 < z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · rw [pRegRadialFun_at_zero σ (by linarith)] at hroot; linarith
  · exact hpos

lemma pRegRadialFun_eq_zero_iff_zero {σ p z : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hz : 0 ≤ z) :
    pRegRadialFun σ p 0 z = 0 ↔ z = 0 := by
  rw [pRegRadialFun_zero_rhs]
  have hterm : 0 ≤ σ * z ^ (p - 1) := mul_nonneg hσ (Real.rpow_nonneg hz _)
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h, Real.zero_rpow (by linarith : p - 1 ≠ 0)]⟩

private lemma scaledNorm_self_step {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) {c : m → ℝ} {σ p z : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : pRegRadialFun σ p (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) z = 0) :
    scaledNorm H (-(1 / (1 + σ * z ^ (p - 2))) • H⁻¹.mulVec c) = z := by
  set q : ℝ := Real.sqrt (dotProduct c (H⁻¹.mulVec c))
  set α : ℝ := 1 + σ * z ^ (p - 2)
  have hα_pos : 0 < α := by linarith [mul_nonneg hσ.le (Real.rpow_nonneg hz (p - 2))]
  have hHHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hq_sq : q ^ 2 = dotProduct c (H⁻¹.mulVec c) :=
    Real.sq_sqrt (by simpa using hH.inv.posSemidef.dotProduct_mulVec_nonneg c)
  have hz_mul_pow : z * z ^ (p - 2) = z ^ (p - 1) := by
    rcases eq_or_lt_of_le hz with rfl | hpos
    · rw [zero_mul, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · nth_rewrite 1 [← Real.rpow_one z]; rw [← Real.rpow_add hpos]; ring_nf
  have hq_eq : q = z * α := by
    rw [pRegRadialFun_def] at hrad
    linarith [show σ * z ^ (p - 1) = σ * (z * z ^ (p - 2)) by rw [hz_mul_pow]]
  have hsq : scaledNorm H (-(1 / α) • H⁻¹.mulVec c) ^ 2 = z ^ 2 := by
    rw [scaledNorm_sq hH.posSemidef, mulVec_smul, mulVec_mulVec, hHHinv, one_mulVec,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (H⁻¹.mulVec c) c, ← hq_sq, hq_eq]
    field_simp [hα_pos.ne']
  nlinarith [scaledNorm_nonneg H (-(1 / α) • H⁻¹.mulVec c), hz]

/-- Exact closed-form global minimizer characterization for the self-scaled SPD problem
`scaledPRegObj H H c σ p` (`H.PosDef`, `0 < σ`, `2 < p`): `x` is the global minimizer iff
`x = -(1 / (1 + σ * z ^ (p - 2))) • H⁻¹ *ᵥ c`, where `z ≥ 0` solves the radial equation
`pRegRadialFun σ p √(c ⬝ᵥ H⁻¹ *ᵥ c) z = 0`. -/
theorem isMinOn_scaledPRegObj_self_iff {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) (c : m → ℝ) {σ p z : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : pRegRadialFun σ p (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) z = 0)
    (x : m → ℝ) :
    IsMinOn (scaledPRegObj H H c σ p) Set.univ x ↔
      x = -(1 / (1 + σ * z ^ (p - 2))) • H⁻¹.mulVec c := by
  set α : ℝ := 1 + σ * z ^ (p - 2)
  have hα_pos : 0 < α := by linarith [mul_nonneg hσ.le (Real.rpow_nonneg hz (p - 2))]
  set x₀ : m → ℝ := -(1 / α) • H⁻¹.mulVec c
  have hHHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hx₀_norm : scaledNorm H x₀ = z := scaledNorm_self_step hH hσ hp hz hrad
  have hshift_eq : H + (σ * z ^ (p - 2)) • H = α • H := by dsimp [α]; rw [add_smul, one_smul]
  have hshift_pd : (α • H).PosDef := hH.smul hα_pos
  have hx₀_stat : (H + (σ * z ^ (p - 2)) • H).mulVec x₀ = -c := by
    rw [hshift_eq]; dsimp [x₀]
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, hHHinv, one_mulVec, smul_smul,
      show α * -(1 / α) = -1 by field_simp [hα_pos.ne'], neg_smul, one_smul]
  have hx₀_min : IsMinOn (scaledPRegObj H H c σ p) Set.univ x₀ :=
    (isMinOn_scaledPRegObj_iff hH.isHermitian hH c hσ hp x₀).mpr
      ⟨by simpa [hx₀_norm] using hx₀_stat,
        by simpa [hx₀_norm, hshift_eq] using hshift_pd.posSemidef⟩
  refine ⟨fun hmin ↦ ?_, fun heq ↦ heq ▸ hx₀_min⟩
  have hnorm := scaledNorm_eq_of_isMinOn_scaledPRegObj hH.isHermitian hH hσ hp hmin hx₀_min
  have hstat := ((isMinOn_scaledPRegObj_iff hH.isHermitian hH c hσ hp x).mp hmin).1
  rw [hnorm, hx₀_norm, hshift_eq, ← show (α • H).mulVec x₀ = -c by
    simpa [hshift_eq] using hx₀_stat] at hstat
  exact hshift_pd.mulVec_injective hstat

/-- For `H.PosDef`, `0 < σ`, `2 < p`, and radial root `z ≥ 0`, the unique global minimizer `x` of
`scaledPRegObj H H c σ p` satisfies `scaledNorm H x = z`. -/
theorem scaledNorm_eq_of_isMinOn_scaledPRegObj_self {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) {c : m → ℝ} {σ p z : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : pRegRadialFun σ p (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) z = 0)
    {x : m → ℝ} (hx : IsMinOn (scaledPRegObj H H c σ p) Set.univ x) :
    scaledNorm H x = z := by
  rw [(isMinOn_scaledPRegObj_self_iff hH c hσ hp hz hrad x).mp hx]
  exact scaledNorm_self_step hH hσ hp hz hrad

/-- Existence and uniqueness of the global minimizer of the self-scaled SPD problem
`scaledPRegObj H H c σ p` (`H.PosDef`, `0 < σ`, `2 < p`). -/
theorem existsUnique_isMinOn_scaledPRegObj_self {m : Type*} [Fintype m]
    {H : Matrix m m ℝ} (hH : H.PosDef) (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃! x : m → ℝ, IsMinOn (scaledPRegObj H H c σ p) Set.univ x :=
  existsUnique_isMinOn_scaledPRegObj hH hH c hσ hp

end SelfScaled

/-! ### Section 5: Concrete Witnesses and Indefinite Sharpness Counterexamples -/

section Witnesses

private lemma posDef_diag_two_four :
    (Matrix.diagonal (![(2 : ℝ), 4])).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩

private lemma fin1_secular_eq_zero (z : ℝ) (hden : -3 + z ≠ 0)
    (hmul : (-3 + z) * z = -1 ∨ (-3 + z) * z = 1) :
    pRegSecularFun ![-3] ![1] 1 3 z = 0 := by
  have h2 : ((-3 + z) * z) ^ 2 = 1 := by rcases hmul with h | h <;> rw [h] <;> norm_num
  have hpow : z ^ (3 - 2 : ℝ) = z := by norm_num
  rw [pRegSecularFun_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, one_pow, one_mul, hpow]
  field_simp [hden]; linarith

/-- Positive `Fin 2` self-scaled witness (`H = A = diag(2, 4)`, `c = (8, 4)`, `σ = 1`, `p = 3`):
`z = 2` is the unique nonnegative root of `pRegRadialFun`, `x = (-4/3, -1/3)` is the unique
global minimizer of `scaledPRegObj H H c 1 3`, with `scaledNorm H x = 2` and optimal objective
value `-22/3`. -/
theorem pReg_finTwo_self_scaled_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![8, 4]
    let x : Fin 2 → ℝ := ![-4 / 3, -1 / 3]
    H.PosDef ∧
      pRegRadialFun 1 3 (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) 2 = 0 ∧
      IsMinOn (scaledPRegObj H H c 1 3) Set.univ x ∧
      scaledNorm H x = 2 ∧
      scaledPRegObj H H c 1 3 x = -22 / 3 := by
  intro H c x
  have hHinv : H⁻¹ = Matrix.diagonal ![1 / 2, 1 / 4] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt : Real.sqrt (dotProduct c (H⁻¹.mulVec c)) = 6 := by
    rw [hHinv, show dotProduct c ((Matrix.diagonal ![1 / 2, 1 / 4]).mulVec c) = (6 : ℝ) ^ 2 by
      simp [c, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrad : pRegRadialFun 1 3 (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) 2 = 0 := by
    rw [hsqrt, pRegRadialFun_def]; norm_num
  have hx_eq : x = -(1 / (1 + 1 * (2 : ℝ) ^ (3 - 2 : ℝ))) • H⁻¹.mulVec c := by
    rw [hHinv]; ext i; fin_cases i <;> simp [x, c, Matrix.mulVec_diagonal] <;> norm_num
  have hmin := (isMinOn_scaledPRegObj_self_iff posDef_diag_two_four c (by norm_num) (by norm_num)
    (by norm_num) hrad x).mpr hx_eq
  have hquad : dotProduct x (H.mulVec x) = (2 : ℝ) ^ 2 := by
    simp [H, x, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num
  have hnorm : scaledNorm H x = 2 := by rw [scaledNorm_def, hquad, Real.sqrt_sq (by norm_num)]
  have hval : scaledPRegObj H H c 1 3 x = -22 / 3 := by
    rw [scaledPRegObj_def, hnorm, hquad, show dotProduct c x = -12 by
      simp [c, x, dotProduct, Fin.sum_univ_two]; norm_num]; norm_num
  exact ⟨posDef_diag_two_four, hrad, hmin, hnorm, hval⟩

/-- Positive `Fin 2` Euclidean-norm witness (`H = diag(2, 4)`, `A = 1`, `c = (-21, -36)`,
`σ = 1`, `p = 3`): `z = 5` solves the spectral secular equation, `x = (3, 4)` is the unique
global minimizer of both `scaledPRegObj H 1 c 1 3` and `pRegObj H c 1 3`, and `‖x‖₂ = 5`. -/
theorem pReg_finTwo_euclidean_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![-21, -36]
    let x : Fin 2 → ℝ := ![3, 4]
    H.PosDef ∧ pRegSecularFun ![2, 4] c 1 3 5 = 0 ∧
      IsMinOn (scaledPRegObj H 1 c 1 3) Set.univ x ∧
      IsMinOn (pRegObj H c 1 3) Set.univ x ∧ ‖WithLp.toLp 2 x‖ = 5 := by
  intro H c x
  have hsec : pRegSecularFun ![2, 4] c 1 3 5 = 0 := by
    rw [pRegSecularFun_def]; simp [c, Fin.sum_univ_two]; norm_num
  have hnorm : ‖WithLp.toLp 2 x‖ = 5 := by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 25 := by
      rw [norm_toLp_two_sq]; simp [x, dotProduct, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  have hstat : (H + (1 * ‖WithLp.toLp 2 x‖ ^ (3 - 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
      x = -c := by
    rw [hnorm]; ext i
    fin_cases i <;> simp [H, c, x, add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal] <;>
      norm_num
  have hpsd : (H + (1 * ‖WithLp.toLp 2 x‖ ^ (3 - 2 : ℝ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [hnorm, show H + (1 * (5 : ℝ) ^ (3 - 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![7, 9] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num,
      Matrix.posSemidef_diagonal_iff]
    exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hmin_euc := (isMinOn_pRegObj_iff posDef_diag_two_four.isHermitian c
    (by norm_num) (by norm_num) x).mpr ⟨hstat, hpsd⟩
  exact ⟨posDef_diag_two_four, hsec, fun y _ ↦ by
    simpa only [scaledPRegObj_one] using hmin_euc (Set.mem_univ y), hmin_euc, hnorm⟩

/-- Sharpness counterexample for indefinite `H` on `Fin 1` (`H = diag(-1)`, `A = 1`, `c = 0`,
`σ = 1`, `p = 3`): `z = 0` is the unique nonnegative root of `pRegSecularFun`, and `x = 0` solves
`(H + σ z^(p-2) A) *ᵥ x = -c`, yet `x = 0` is not a global minimizer because both `![1]` and
`![-1]` are global minimizers with objective value `-1 / 6 < 0`. -/
theorem pReg_indefinite_hard_case_witness :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := 0
    (∃! z : ℝ, 0 ≤ z ∧ pRegSecularFun ![-1] 0 1 3 z = 0) ∧
      pRegSecularFun ![-1] 0 1 3 0 = 0 ∧
      (H + (1 * (0 : ℝ) ^ (3 - 2 : ℝ)) • A).mulVec 0 = -c ∧
      scaledPRegObj H A c 1 3 ![1] = -1 / 6 ∧
      IsMinOn (scaledPRegObj H A c 1 3) Set.univ ![1] ∧
      IsMinOn (scaledPRegObj H A c 1 3) Set.univ ![-1] ∧
      ¬ IsMinOn (scaledPRegObj H A c 1 3) Set.univ 0 := by
  intro H A c
  have huniq : ∃! z : ℝ, 0 ≤ z ∧ pRegSecularFun ![-1] 0 1 3 z = 0 :=
    ⟨0, ⟨le_rfl, by simp⟩, fun z ⟨_, hz_eq⟩ ↦ by simpa [pRegSecularFun_zero_coeff] using hz_eq⟩
  have hval : scaledPRegObj H A c 1 3 ![1] = -1 / 6 := by
    have hnorm : scaledNorm A ![1] = 1 := by
      simp [A, scaledNorm_one, norm_toLp_two_eq_sqrt, dotProduct]
    have hquad : dotProduct ![1] (H.mulVec ![1]) = -1 := by
      simp [H, dotProduct, Matrix.mulVec_diagonal]
    rw [scaledPRegObj_def, hnorm, hquad]; simp [c]; norm_num
  have hmin_pm : ∀ s : ℝ, s ^ 2 = 1 → IsMinOn (scaledPRegObj H A c 1 3) Set.univ ![s] := by
    intro s hs2
    refine (isMinOn_scaledPRegObj_iff (isHermitian_diagonal ![-1]) Matrix.PosDef.one c
      (by norm_num) (by norm_num) ![s]).mpr ?_
    have hnorm : scaledNorm A ![s] = 1 := by
      rw [scaledNorm_def]; simp [A, dotProduct, one_mulVec, ← pow_two, hs2]
    have hmat : H + (1 * scaledNorm A ![s] ^ (3 - 2 : ℝ)) • A = 0 := by
      rw [hnorm]; ext i j; fin_cases i; fin_cases j; simp [H, A]
    rw [hmat]; exact ⟨by simp [c], Matrix.PosSemidef.zero⟩
  have hnot_min : ¬ IsMinOn (scaledPRegObj H A c 1 3) Set.univ 0 := fun hmin ↦ by
    have hle : scaledPRegObj H A c 1 3 0 ≤ scaledPRegObj H A c 1 3 ![1] := hmin (Set.mem_univ _)
    rw [scaledPRegObj_zero, hval] at hle; norm_num at hle
  exact ⟨huniq, by simp, by simp [c], hval, hmin_pm 1 (by norm_num),
    hmin_pm (-1) (by norm_num), hnot_min⟩

/-- Sharpness counterexample for indefinite `H` on `Fin 1` (`H = diag(-3)`, `A = 1`, `c = ![1]`,
`σ = 1`, `p = 3`): `pRegSecularFun ![-3] ![1] 1 3` admits three distinct strictly positive roots
`z₂ = (3 - √5)/2 < z₃ = (3 + √5)/2 < z₁ = (3 + √13)/2`, where the sub-critical root `z₂` fails
second-order positive semidefiniteness and hence does not yield a global minimizer. -/
theorem pReg_indefinite_multiple_roots_witness :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-3]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := ![1]
    let z₂ : ℝ := (3 - Real.sqrt 5) / 2
    let z₃ : ℝ := (3 + Real.sqrt 5) / 2
    let z₁ : ℝ := (3 + Real.sqrt 13) / 2
    let x₂ : Fin 1 → ℝ := ![-1 / (-3 + z₂)]
    0 < z₂ ∧ z₂ < z₃ ∧ z₃ < z₁ ∧
      pRegSecularFun ![-3] c 1 3 z₂ = 0 ∧
      pRegSecularFun ![-3] c 1 3 z₃ = 0 ∧
      pRegSecularFun ![-3] c 1 3 z₁ = 0 ∧
      (H + (1 * z₂ ^ (3 - 2 : ℝ)) • A).mulVec x₂ = -c ∧
      ¬ IsMinOn (scaledPRegObj H A c 1 3) Set.univ x₂ := by
  intro H A c z₂ z₃ z₁ x₂
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h13_gt3 : 3 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hz₂_pos : 0 < z₂ := by dsimp [z₂]; linarith
  have hz₂_lt_z₃ : z₂ < z₃ := by dsimp [z₂, z₃]; linarith
  have hz₃_lt_z₁ : z₃ < z₁ := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 13)
    dsimp [z₃, z₁]; linarith
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsec_z₂ := fin1_secular_eq_zero z₂ (by dsimp [z₂]; linarith)
    (Or.inl (by dsimp [z₂]; nlinarith [h5_sq]))
  have hsec_z₃ := fin1_secular_eq_zero z₃ (by dsimp [z₃]; linarith)
    (Or.inl (by dsimp [z₃]; nlinarith [h5_sq]))
  have hsec_z₁ := fin1_secular_eq_zero z₁ (by dsimp [z₁]; linarith)
    (Or.inr (by dsimp [z₁]; nlinarith [h13_sq]))
  have hden : -3 + z₂ ≠ 0 := by dsimp [z₂]; linarith
  have hx₂_norm : scaledNorm A x₂ = z₂ := by
    have hprod : (-3 + z₂) * z₂ = -1 := by dsimp [z₂]; nlinarith [h5_sq]
    have hden_sq : (-3 + z₂) ^ 2 = 1 / z₂ ^ 2 := by
      field_simp [hz₂_pos.ne']; nlinarith [hprod]
    have hsq : scaledNorm A x₂ ^ 2 = z₂ ^ 2 := by
      rw [scaledNorm_one, norm_toLp_two_sq]
      simp only [x₂, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      have h1 : (-1 / (-3 + z₂)) * (-1 / (-3 + z₂)) = 1 / (-3 + z₂) ^ 2 := by field_simp [hden]
      rw [h1, hden_sq]; field_simp [hz₂_pos.ne']
    nlinarith [scaledNorm_nonneg A x₂, hz₂_pos]
  have hpow : z₂ ^ (3 - 2 : ℝ) = z₂ := by norm_num
  have hx₂_stat : (H + (1 * z₂ ^ (3 - 2 : ℝ)) • A).mulVec x₂ = -c := by
    rw [hpow]; ext i; fin_cases i
    simp [H, A, c, x₂, add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal]
    field_simp [hden]; ring
  have hx₂_not_min : ¬ IsMinOn (scaledPRegObj H A c 1 3) Set.univ x₂ := fun hmin ↦ by
    have hpsd := ((isMinOn_scaledPRegObj_iff (isHermitian_diagonal ![-3]) Matrix.PosDef.one
      c (by norm_num) (by norm_num) x₂).mp hmin).2
    rw [hx₂_norm, hpow] at hpsd
    have hdiag0 := hpsd.diag_nonneg (i := 0)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, one_mul, Matrix.cons_val_zero] at hdiag0
    dsimp [z₂] at hdiag0; linarith
  exact ⟨hz₂_pos, hz₂_lt_z₃, hz₃_lt_z₁, hsec_z₂, hsec_z₃, hsec_z₁, hx₂_stat, hx₂_not_min⟩

end Witnesses

end Optimization
