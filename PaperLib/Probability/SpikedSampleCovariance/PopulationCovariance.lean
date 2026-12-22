module

public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Spiked Population Covariance Operators and Linear Coloring

This module develops the algebraic, spectral, operator-norm, and probabilistic theory of rank-one
and finite-rank spiked population covariance matrices (`Matrix.spikedCovariance`,
`Matrix.multiSpikedCovariance`) and their symmetric square-root coloring operators
(`Matrix.spikedColoring`): collinear products, Sherman–Morrison inverses, unconditional rank-one
determinants, sharp `PosSemidef`/`PosDef` characterizations, exact decreasingly sorted eigenvalues
`Matrix.IsHermitian.eigenvalues₀` and Euclidean `L2Operator` norms, finite-rank spectral measure
interlacing, and linear equivariance and unbiasedness of `Matrix.sampleCovariance` and
`TauCeti.covMatrix`.

## Main declarations

* `Matrix.spikedCovariance`, `Matrix.spikedColoring`, `Matrix.multiSpikedCovariance`: rank-one
  spiked covariance, symmetric coloring matrix, and finite-rank multi-spiked covariance.
* `Matrix.spikedCovariance_mul_spikedCovariance`, `Matrix.spikedColoring_mul_self`,
  `Matrix.spikedColoring_mul_conjTranspose`: collinear product law and coloring factorization.
* `Matrix.inv_spikedCovariance`, `Matrix.inv_spikedColoring`, `Matrix.det_spikedCovariance`:
  explicit Sherman–Morrison inverses and unconditional rank-one determinant formula.
* `Matrix.posSemidef_spikedCovariance_iff`, `Matrix.posDef_spikedCovariance_iff`: sharp positivity
  characterizations when `v ≠ 0` and `2 ≤ Fintype.card p`.
* `Matrix.eigenvalues₀_spikedCovariance_zero`, `Matrix.eigenvalues₀_spikedCovariance_of_pos`,
  `Matrix.eigenvalues₀_spikedCovariance_gap`: exact sorted eigenvalues and outlier-bulk gap.
* `Matrix.l2_opNorm_spikedCovariance`, `Matrix.l2_opNorm_spikedColoring_le`,
  `Matrix.l2_opNorm_spikedColoring`, `Matrix.l2_opNorm_spikedColoring_of_card_eq_one`,
  `Matrix.l2_opNorm_spikedColoring_of_nonneg`: Euclidean operator norms.
* `Matrix.eigenvalues₀_multiSpikedCovariance_eq_of_le`,
  `Matrix.abs_spectralMeasure_multiSpikedCovariance_Iic_sub_le`: multi-spike bulk rigidity and
  spectral distribution stability.
* `Matrix.sampleCovariance_mul_left`, `ProbabilityTheory.memLp_spikedColoring_toEuclideanLin`,
  `ProbabilityTheory.integral_sampleCovariance_spikedColoring_apply`,
  `ProbabilityTheory.covMatrix_map_spikedColoring`: coloring equivariance, `L²` preservation, and
  unbiasedness.
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### Rank-one and multi-spike population covariance definitions -/

section CoreDefs
variable {𝕜 p : Type*} [RCLike 𝕜]

/-- The rank-one spiked population covariance matrix `σSq • 1 + θ • vecMulVec v (star v)`. -/
noncomputable def spikedCovariance (σSq θ : ℝ) (v : p → 𝕜) : Matrix p p 𝕜 :=
  have := Classical.decEq p
  (σSq : 𝕜) • 1 + (θ : 𝕜) • vecMulVec v (star v)

/-- The symmetric rank-one coloring matrix `√σSq • 1 + (√(σSq + θ) - √σSq) • vecMulVec v (star v)`,
whose square is `Matrix.spikedCovariance σSq θ v` for `0 ≤ σSq`, `0 ≤ σSq + θ`, and unit `v`. -/
noncomputable def spikedColoring (σSq θ : ℝ) (v : p → 𝕜) : Matrix p p 𝕜 :=
  spikedCovariance (Real.sqrt σSq) (Real.sqrt (σSq + θ) - Real.sqrt σSq) v

/-- Definitional expansion of `Matrix.spikedColoring` in terms of `Matrix.spikedCovariance`. -/
theorem spikedColoring_def (σSq θ : ℝ) (v : p → 𝕜) :
    spikedColoring σSq θ v =
      spikedCovariance (Real.sqrt σSq) (Real.sqrt (σSq + θ) - Real.sqrt σSq) v := (rfl)

/-- The multi-spiked covariance matrix `σSq • 1 + V * diagonal (fun k ↦ (θ k : 𝕜)) * Vᴴ`. -/
noncomputable def multiSpikedCovariance {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) : Matrix p p 𝕜 :=
  have := Classical.decEq p
  (σSq : 𝕜) • 1 + V * diagonal (fun k ↦ (θ k : 𝕜)) * Vᴴ
end CoreDefs

section Defs
variable {𝕜 p : Type*} [RCLike 𝕜] [DecidableEq p]

/-- Definitional expansion of `Matrix.spikedCovariance`. -/
theorem spikedCovariance_def (σSq θ : ℝ) (v : p → 𝕜) :
    spikedCovariance σSq θ v = (σSq : 𝕜) • 1 + (θ : 𝕜) • vecMulVec v (star v) := by
  ext i j; simp [spikedCovariance, Matrix.one_apply, vecMulVec_apply]

/-- Entrywise evaluation of `Matrix.spikedCovariance`. -/
@[simp, grind =]
theorem spikedCovariance_apply (σSq θ : ℝ) (v : p → 𝕜) (i j : p) :
    spikedCovariance σSq θ v i j =
      (if i = j then (σSq : 𝕜) else 0) + (θ : 𝕜) * (v i * star (v j)) := by
  simp [spikedCovariance_def, Matrix.one_apply, vecMulVec_apply, Algebra.smul_def]

/-- With zero spike amplitude, `Matrix.spikedCovariance` reduces to `(σSq : 𝕜) • 1`. -/
@[simp]
theorem spikedCovariance_zero_spike (σSq : ℝ) (v : p → 𝕜) :
    spikedCovariance σSq 0 v = (σSq : 𝕜) • 1 := by simp [spikedCovariance_def]

/-- Along the zero spike vector, `Matrix.spikedCovariance` reduces to `(σSq : 𝕜) • 1`. -/
@[simp]
theorem spikedCovariance_zero_vec (σSq θ : ℝ) :
    spikedCovariance σSq θ (0 : p → 𝕜) = (σSq : 𝕜) • 1 := by simp [spikedCovariance_def]

/-- Entrywise evaluation of `Matrix.spikedColoring`. -/
@[simp, grind =]
theorem spikedColoring_apply (σSq θ : ℝ) (v : p → 𝕜) (i j : p) :
    spikedColoring σSq θ v i j = (if i = j then (Real.sqrt σSq : 𝕜) else 0) +
      ((Real.sqrt (σSq + θ) : 𝕜) - (Real.sqrt σSq : 𝕜)) * (v i * star (v j)) := by
  simp [spikedColoring_def]

/-- With zero spike amplitude, `Matrix.spikedColoring` reduces to `√σSq • 1`. -/
@[simp]
theorem spikedColoring_zero_spike (σSq : ℝ) (v : p → 𝕜) :
    spikedColoring σSq 0 v = (Real.sqrt σSq : 𝕜) • 1 := by simp [spikedColoring_def]

/-- Along the zero spike vector, `Matrix.spikedColoring` reduces to `√σSq • 1`. -/
@[simp]
theorem spikedColoring_zero_vec (σSq θ : ℝ) :
    spikedColoring σSq θ (0 : p → 𝕜) = (Real.sqrt σSq : 𝕜) • 1 := by simp [spikedColoring_def]

/-- Definitional expansion of `Matrix.multiSpikedCovariance`. -/
theorem multiSpikedCovariance_def {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) :
    multiSpikedCovariance σSq θ V = (σSq : 𝕜) • 1 + V * diagonal (fun k ↦ (θ k : 𝕜)) * Vᴴ := by
  ext i j; simp [multiSpikedCovariance, Matrix.one_apply]

/-- Entrywise evaluation of `Matrix.multiSpikedCovariance`. -/
@[simp, grind =]
theorem multiSpikedCovariance_apply {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) (i j : p) :
    multiSpikedCovariance σSq θ V i j =
      (if i = j then (σSq : 𝕜) else 0) + ∑ k, (θ k : 𝕜) * (V i k * star (V j k)) := by
  rw [multiSpikedCovariance_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_diagonal,
    Matrix.conjTranspose_apply]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- With identically zero spike amplitudes, `Matrix.multiSpikedCovariance` reduces to `σSq • 1`. -/
@[simp]
theorem multiSpikedCovariance_zero_spike {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (V : Matrix p r 𝕜) :
    multiSpikedCovariance σSq 0 V = (σSq : 𝕜) • 1 := by simp [multiSpikedCovariance_def]

/-- With zero spike factor matrix, `Matrix.multiSpikedCovariance` reduces to `σSq • 1`. -/
@[simp]
theorem multiSpikedCovariance_zero_mat {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) :
    multiSpikedCovariance σSq θ (0 : Matrix p r 𝕜) = (σSq : 𝕜) • 1 := by
  simp [multiSpikedCovariance_def]
end Defs

section BasicHermitian
variable {𝕜 p : Type*} [RCLike 𝕜]

/-- Over `[Unique r]`, `multiSpikedCovariance` reduces to `spikedCovariance` on `V`'s column. -/
theorem multiSpikedCovariance_unique {r : Type*} [Unique r] [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) :
    multiSpikedCovariance σSq θ V = spikedCovariance σSq (θ default) (fun i ↦ V i default) := by
  classical
  ext i j; simp

/-- Every rank-one spiked population covariance matrix is Hermitian. -/
theorem isHermitian_spikedCovariance (σSq θ : ℝ) (v : p → 𝕜) :
    (spikedCovariance σSq θ v).IsHermitian := by
  classical
  rw [spikedCovariance_def]
  refine (isHermitian_one.smul (RCLike.conj_ofReal (K := 𝕜) σSq)).add ?_
  exact (IsHermitian.ext fun i j ↦ by simp [vecMulVec_apply, mul_comm]).smul
    (RCLike.conj_ofReal (K := 𝕜) θ)

/-- Every symmetric rank-one coloring matrix is Hermitian. -/
theorem isHermitian_spikedColoring (σSq θ : ℝ) (v : p → 𝕜) :
    (spikedColoring σSq θ v).IsHermitian := isHermitian_spikedCovariance _ _ _

/-- Every finite-rank multi-spiked population covariance matrix is Hermitian. -/
theorem isHermitian_multiSpikedCovariance {r : Type*} [Fintype r] [DecidableEq r]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) :
    (multiSpikedCovariance σSq θ V).IsHermitian := by
  classical
  rw [multiSpikedCovariance_def]
  refine (isHermitian_one.smul (RCLike.conj_ofReal (K := 𝕜) σSq)).add ?_
  exact isHermitian_mul_mul_conjTranspose V
    (isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ RCLike.conj_ofReal (K := 𝕜) (θ k)))
end BasicHermitian

section FinitePosSemidef
variable {𝕜 p : Type*} [RCLike 𝕜] [Finite p]

omit [Finite p] in
private lemma posSemidef_ofReal_smul_vecMulVec {θ : ℝ} (hθ : 0 ≤ θ) (v : p → 𝕜) :
    ((θ : 𝕜) • vecMulVec v (star v)).PosSemidef := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact (posSemidef_vecMulVec_self_star v).smul hθ

omit [Finite p] in
private lemma posSemidef_multiSpike_perturbation {r : Type*} [Fintype r] [DecidableEq r]
    {θ : r → ℝ} (hθ : ∀ j, 0 ≤ θ j) (V : Matrix p r 𝕜) :
    (V * diagonal (fun j ↦ (θ j : 𝕜)) * Vᴴ).PosSemidef :=
  (PosSemidef.diagonal fun j ↦ RCLike.ofReal_nonneg.mpr (hθ j)).mul_mul_conjTranspose_same V

/-- For `0 ≤ σSq` and `∀ j, 0 ≤ θ j`, `multiSpikedCovariance σSq θ V` is positive semidefinite. -/
theorem posSemidef_multiSpikedCovariance {r : Type*} [Fintype r] [DecidableEq r]
    {σSq : ℝ} {θ : r → ℝ} (hσ : 0 ≤ σSq) (hθ : ∀ j, 0 ≤ θ j) (V : Matrix p r 𝕜) :
    (multiSpikedCovariance σSq θ V).PosSemidef := by
  have := ‹Finite p›
  classical
  rw [multiSpikedCovariance_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (PosSemidef.one.smul hσ).add (posSemidef_multiSpike_perturbation hθ V)
end FinitePosSemidef

/-! ### Algebraic calculus, Sherman–Morrison inverse, and exact determinant -/

section AlgebraicCalculus
variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]

/-- The Hermitian self-pairing `star v ⬝ᵥ v` equals the cast to `𝕜` of `∑ i, ‖v i‖ ^ 2`. -/
theorem star_dotProduct_self_eq_sum_norm_sq (v : p → 𝕜) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

omit [Fintype p] in
private lemma rank_smul_vecMulVec_le_one [Finite p] (θ : ℝ) (v : p → 𝕜) :
    ((θ : 𝕜) • vecMulVec v (star v)).rank ≤ 1 := by
  rw [← smul_vecMulVec]; exact rank_vecMulVec_le _ _

private lemma norm_star_dotProduct_sq_le (v x : p → 𝕜) :
    ‖star v ⬝ᵥ x‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := by
  let vE : EuclideanSpace 𝕜 p := WithLp.toLp 2 v; let xE : EuclideanSpace 𝕜 p := WithLp.toLp 2 x
  have hip : ⟪vE, xE⟫_𝕜 = star v ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hsq : ‖star v ⬝ᵥ x‖ ^ 2 ≤ (‖vE‖ * ‖xE‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hip ▸ norm_inner_le_norm vE xE) 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq

private lemma sum_norm_sq_pos_of_ne_zero {x : p → 𝕜} (hx : x ≠ 0) : 0 < ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖x j‖)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

/-- Exact trace of `Matrix.spikedCovariance σSq θ v`. -/
theorem trace_spikedCovariance (σSq θ : ℝ) (v : p → 𝕜) :
    (spikedCovariance σSq θ v).trace =
      (Fintype.card p : 𝕜) * (σSq : 𝕜) + (θ : 𝕜) * ∑ i, v i * star (v i) := by
  classical
  simp only [trace, diag_apply, spikedCovariance_apply, ↓reduceIte,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- Trace of `Matrix.spikedCovariance σSq θ v` as the scalar cast of
`Fintype.card p * σSq + θ * ∑ i, ‖v i‖ ^ 2`. -/
theorem trace_spikedCovariance_eq_ofReal (σSq θ : ℝ) (v : p → 𝕜) :
    (spikedCovariance σSq θ v).trace = (((Fintype.card p * σSq + θ * ∑ i, ‖v i‖ ^ 2) : ℝ) : 𝕜) := by
  have hsum : (∑ i, v i * star (v i)) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_sum, RCLike.ofReal_pow]
  rw [trace_spikedCovariance, hsum]; push_cast; rfl

/-- Real part of the trace of `Matrix.spikedCovariance σSq θ v`. -/
theorem re_trace_spikedCovariance (σSq θ : ℝ) (v : p → 𝕜) :
    RCLike.re (spikedCovariance σSq θ v).trace = Fintype.card p * σSq + θ * ∑ i, ‖v i‖ ^ 2 := by
  rw [trace_spikedCovariance_eq_ofReal, RCLike.ofReal_re]

/-- Matrix-vector action of `Matrix.spikedCovariance σSq θ v` on an arbitrary vector `u`. -/
theorem spikedCovariance_mulVec (σSq θ : ℝ) (v u : p → 𝕜) :
    spikedCovariance σSq θ v *ᵥ u = (σSq : 𝕜) • u + ((θ : 𝕜) * (star v ⬝ᵥ u)) • v := by
  classical
  rw [spikedCovariance_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- Eigenvector action of `Matrix.spikedCovariance σSq θ v` along its spike vector `v`. -/
theorem spikedCovariance_mulVec_self (σSq θ : ℝ) (v : p → 𝕜) :
    spikedCovariance σSq θ v *ᵥ v = (((σSq + θ * ∑ i, ‖v i‖ ^ 2) : ℝ) : 𝕜) • v := by
  rw [spikedCovariance_mulVec, star_dotProduct_self_eq_sum_norm_sq, ← add_smul]; push_cast; rfl

/-- On vectors `u` with `star v ⬝ᵥ u = 0`, `spikedCovariance σSq θ v` acts by `σSq • u`. -/
theorem spikedCovariance_mulVec_of_dotProduct_eq_zero (σSq θ : ℝ) {v u : p → 𝕜}
    (hu : star v ⬝ᵥ u = 0) : spikedCovariance σSq θ v *ᵥ u = (σSq : 𝕜) • u := by
  rw [spikedCovariance_mulVec, hu, mul_zero, zero_smul, add_zero]

/-- Collinear product law for two `Matrix.spikedCovariance` matrices along the same vector `v`. -/
theorem spikedCovariance_mul_spikedCovariance (a₁ b₁ a₂ b₂ : ℝ) (v : p → 𝕜) :
    spikedCovariance a₁ b₁ v * spikedCovariance a₂ b₂ v =
      spikedCovariance (a₁ * a₂) (a₁ * b₂ + a₂ * b₁ + b₁ * b₂ * ∑ i, ‖v i‖ ^ 2) v := by
  classical
  rw [spikedCovariance_def, spikedCovariance_def, spikedCovariance_def, add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    vecMulVec_mul_vecMulVec, star_dotProduct_self_eq_sum_norm_sq, vecMulVec_smul, smul_smul]
  push_cast; module

/-- Square factorization `(spikedColoring σSq θ v) ^ 2 = spikedCovariance σSq θ v` for unit `v`. -/
theorem spikedColoring_mul_self {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    spikedColoring σSq θ v * spikedColoring σSq θ v = spikedCovariance σSq θ v := by
  rw [spikedColoring_def, spikedCovariance_mul_spikedCovariance, hv, mul_one,
    Real.mul_self_sqrt hσ]
  congr 1
  calc _ = Real.sqrt (σSq + θ) * Real.sqrt (σSq + θ) - Real.sqrt σSq * Real.sqrt σSq := by ring
    _ = θ := by rw [Real.mul_self_sqrt hσθ, Real.mul_self_sqrt hσ]; ring

/-- Gram factorization `C * Cᴴ = spikedCovariance σSq θ v` for `C = spikedColoring σSq θ v`. -/
theorem spikedColoring_mul_conjTranspose {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    spikedColoring σSq θ v * (spikedColoring σSq θ v)ᴴ = spikedCovariance σSq θ v := by
  rw [(isHermitian_spikedColoring σSq θ v).eq, spikedColoring_mul_self hσ hσθ hv]
end AlgebraicCalculus

section InverseAndDet
variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- Right Sherman–Morrison inverse identity for `Matrix.spikedCovariance`. -/
theorem spikedCovariance_mul_inv_eq_one {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : σSq ≠ 0) (hden : σSq + θ * ∑ i, ‖v i‖ ^ 2 ≠ 0) :
    spikedCovariance σSq θ v *
        spikedCovariance σSq⁻¹ (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) v = 1 := by
  rw [spikedCovariance_mul_spikedCovariance, mul_inv_cancel₀ hσ]
  have hzero : σSq * (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) + σSq⁻¹ * θ +
      θ * (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) * ∑ i, ‖v i‖ ^ 2 = 0 := by
    field_simp [hσ, hden]; ring
  rw [hzero, spikedCovariance_zero_spike, RCLike.ofReal_one, one_smul]

/-- Left Sherman–Morrison inverse identity for `Matrix.spikedCovariance`. -/
theorem inv_mul_spikedCovariance_eq_one {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : σSq ≠ 0) (hden : σSq + θ * ∑ i, ‖v i‖ ^ 2 ≠ 0) :
    spikedCovariance σSq⁻¹ (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) v *
        spikedCovariance σSq θ v = 1 := by
  rw [spikedCovariance_mul_spikedCovariance, inv_mul_cancel₀ hσ]
  have hzero : σSq⁻¹ * θ + σSq * (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) +
      (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) * θ * ∑ i, ‖v i‖ ^ 2 = 0 := by
    field_simp [hσ, hden]; ring
  rw [hzero, spikedCovariance_zero_spike, RCLike.ofReal_one, one_smul]

/-- `spikedCovariance σSq θ v` is a unit when `σSq ≠ 0` and `σSq + θ * ∑ i, ‖v i‖ ^ 2 ≠ 0`. -/
theorem isUnit_spikedCovariance {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : σSq ≠ 0) (hden : σSq + θ * ∑ i, ‖v i‖ ^ 2 ≠ 0) :
    IsUnit (spikedCovariance σSq θ v) :=
  ⟨⟨spikedCovariance σSq θ v,
      spikedCovariance σSq⁻¹ (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) v,
      spikedCovariance_mul_inv_eq_one hσ hden, inv_mul_spikedCovariance_eq_one hσ hden⟩, rfl⟩

/-- Explicit Sherman–Morrison inverse formula for `Matrix.spikedCovariance`. -/
theorem inv_spikedCovariance {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : σSq ≠ 0) (hden : σSq + θ * ∑ i, ‖v i‖ ^ 2 ≠ 0) :
    (spikedCovariance σSq θ v)⁻¹ =
      spikedCovariance σSq⁻¹ (-θ / (σSq * (σSq + θ * ∑ i, ‖v i‖ ^ 2))) v :=
  inv_eq_right_inv (spikedCovariance_mul_inv_eq_one hσ hden)

/-- Inverse formula for `Matrix.spikedColoring` when `0 < σSq`, `0 < σSq + θ`, and unit `v`. -/
theorem inv_spikedColoring {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 < σSq) (hσθ : 0 < σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (spikedColoring σSq θ v)⁻¹ =
      spikedCovariance (Real.sqrt σSq)⁻¹ ((Real.sqrt (σSq + θ))⁻¹ - (Real.sqrt σSq)⁻¹) v := by
  have hsqσ : Real.sqrt σSq ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hsqσθ : Real.sqrt (σSq + θ) ≠ 0 := (Real.sqrt_pos.mpr hσθ).ne'
  have hden : Real.sqrt σSq + (Real.sqrt (σSq + θ) - Real.sqrt σSq) * ∑ i, ‖v i‖ ^ 2 ≠ 0 := by
    simpa [hv] using hsqσθ
  rw [spikedColoring_def, inv_spikedCovariance hsqσ hden]
  congr 1; rw [hv, mul_one, add_sub_cancel]; field_simp [hsqσ, hsqσθ]; ring

private lemma det_smul_vecMulVec_eq_zero_of_two_le_card (c : 𝕜) (u w : p → 𝕜)
    (hp : 2 ≤ Fintype.card p) : (c • vecMulVec u w).det = 0 := by
  by_contra hdet
  have hrank_le : (c • vecMulVec u w).rank ≤ 1 := by
    rw [← smul_vecMulVec]; exact rank_vecMulVec_le _ _
  have := rank_of_det_ne_zero hdet; omega

/-- Unconditional determinant formula for `Matrix.spikedCovariance` on a nonempty finite index
type, valid for all real parameters `σSq` and `θ` including `σSq = 0`. -/
theorem det_spikedCovariance [Nonempty p] (σSq θ : ℝ) (v : p → 𝕜) :
    (spikedCovariance σSq θ v).det =
      (σSq : 𝕜) ^ (Fintype.card p - 1) * (((σSq + θ * ∑ i, ‖v i‖ ^ 2) : ℝ) : 𝕜) := by
  have hcard_pos : 1 ≤ Fintype.card p := Fintype.card_pos
  by_cases hσ : σSq = 0
  · subst hσ
    by_cases hp1 : Fintype.card p = 1
    · have hu : Unique p := Fintype.card_eq_one_iff_nonempty_unique.mp hp1 |>.some
      rw [hp1, Nat.sub_self, pow_zero, one_mul, zero_add, det_unique, spikedCovariance_apply]
      simp only [↓reduceIte, RCLike.ofReal_zero, zero_add, Fintype.sum_unique, RCLike.ofReal_mul,
        RCLike.ofReal_pow]
      rw [mul_comm (v default), RCLike.star_def, RCLike.conj_mul]
    · rw [spikedCovariance_def, RCLike.ofReal_zero, zero_smul, zero_add,
        det_smul_vecMulVec_eq_zero_of_two_le_card _ _ _ (by omega), zero_pow (by omega), zero_mul]
  · have hσK : (σSq : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hσ
    have hrew : spikedCovariance σSq θ v =
        (σSq : 𝕜) • (1 - vecMulVec (-((θ / σSq : ℝ) : 𝕜) • v) (star v)) := by
      ext i j
      simp only [spikedCovariance_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        vecMulVec_apply, Pi.star_apply, RCLike.ofReal_div]
      dsimp only [Pi.neg_apply, Pi.smul_apply]; simp only [smul_eq_mul]
      split_ifs <;> field_simp [hσK] <;> ring
    rw [hrew, det_smul, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_sum_norm_sq]
    have hpow : (σSq : 𝕜) ^ Fintype.card p = (σSq : 𝕜) ^ (Fintype.card p - 1) * (σSq : 𝕜) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
    rw [hpow, mul_assoc]; congr 1; push_cast; field_simp [hσK]; ring
end InverseAndDet

/-! ### Positivity criteria, exact sorted eigenvalues, and Euclidean operator norms -/

section Positivity
variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]

private lemma star_dotProduct_spikedCovariance_mulVec (σSq θ : ℝ) (v x : p → 𝕜) :
    star x ⬝ᵥ (spikedCovariance σSq θ v *ᵥ x) =
      ((σSq * ∑ i, ‖x i‖ ^ 2 + θ * ‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : 𝕜) := by
  have hswap : star x ⬝ᵥ v = star (star v ⬝ᵥ x) := by rw [star_dotProduct, dotProduct_comm]
  have hnorm_ip : (star v ⬝ᵥ x) * (star x ⬝ᵥ v) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hswap, mul_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [spikedCovariance_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    star_dotProduct_self_eq_sum_norm_sq, smul_eq_mul, smul_eq_mul, mul_assoc, hnorm_ip]
  push_cast; rfl

private lemma exists_ne_zero_and_star_dotProduct_eq_zero (v : p → 𝕜) (hp : 2 ≤ Fintype.card p) :
    ∃ u : p → 𝕜, u ≠ 0 ∧ star v ⬝ᵥ u = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hp
  by_cases hvi : v i = 0
  · exact ⟨Pi.single i 1, fun h0 ↦ by simpa using congrFun h0 i, by simp [hvi]⟩
  · refine ⟨Pi.single i (-star (v j)) + Pi.single j (star (v i)), fun h0 ↦ ?_, ?_⟩
    · have hj := congrFun h0 j
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, zero_add,
        Pi.zero_apply, star_eq_zero] at hj
      exact hvi hj
    · simp only [dotProduct_add, dotProduct_single, mul_neg, Pi.star_apply]; ring

/-- Sufficient condition for positive semidefiniteness of `Matrix.spikedCovariance`: both `σSq` and
`σSq + θ * ∑ i, ‖v i‖ ^ 2` are nonnegative. -/
theorem posSemidef_spikedCovariance {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ * ∑ i, ‖v i‖ ^ 2) :
    (spikedCovariance σSq θ v).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_spikedCovariance σSq θ v) fun x ↦ ?_
  rw [star_dotProduct_spikedCovariance_mulVec, RCLike.ofReal_nonneg]
  have hx_nonneg : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖
  by_cases hθ : 0 ≤ θ
  · positivity
  · push Not at hθ
    have hmul : θ * ((∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2) ≤ θ * ‖star v ⬝ᵥ x‖ ^ 2 :=
      mul_le_mul_of_nonpos_left (norm_star_dotProduct_sq_le v x) hθ.le
    calc
      0 ≤ (σSq + θ * ∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := mul_nonneg hσθ hx_nonneg
      _ = σSq * ∑ i, ‖x i‖ ^ 2 + θ * ((∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2) := by ring
      _ ≤ σSq * ∑ i, ‖x i‖ ^ 2 + θ * ‖star v ⬝ᵥ x‖ ^ 2 := by linarith

/-- For any unit vector `v`, `Matrix.spikedColoring σSq θ v` is positive semidefinite. -/
theorem posSemidef_spikedColoring (σSq θ : ℝ) {v : p → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (spikedColoring σSq θ v).PosSemidef := by
  rw [spikedColoring_def]; refine posSemidef_spikedCovariance (Real.sqrt_nonneg σSq) ?_
  rw [hv, mul_one, add_sub_cancel]; exact Real.sqrt_nonneg (σSq + θ)

/-- Sufficient condition for positive definiteness of `Matrix.spikedCovariance`: both `σSq` and
`σSq + θ * ∑ i, ‖v i‖ ^ 2` are strictly positive. -/
theorem posDef_spikedCovariance {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 < σSq) (hσθ : 0 < σSq + θ * ∑ i, ‖v i‖ ^ 2) :
    (spikedCovariance σSq θ v).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_spikedCovariance σSq θ v) fun x hx ↦ ?_
  rw [star_dotProduct_spikedCovariance_mulVec, RCLike.ofReal_pos]
  have hx_pos : 0 < ∑ i, ‖x i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hx
  by_cases hθ : 0 ≤ θ
  · linarith [mul_pos hσ hx_pos, show 0 ≤ θ * ‖star v ⬝ᵥ x‖ ^ 2 by positivity]
  · push Not at hθ
    have hmul : θ * ((∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2) ≤ θ * ‖star v ⬝ᵥ x‖ ^ 2 :=
      mul_le_mul_of_nonpos_left (norm_star_dotProduct_sq_le v x) hθ.le
    calc
      0 < (σSq + θ * ∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := mul_pos hσθ hx_pos
      _ = σSq * ∑ i, ‖x i‖ ^ 2 + θ * ((∑ i, ‖v i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2) := by ring
      _ ≤ σSq * ∑ i, ‖x i‖ ^ 2 + θ * ‖star v ⬝ᵥ x‖ ^ 2 := by linarith

/-- Sharp characterization of positive semidefiniteness for `Matrix.spikedCovariance` when `v ≠ 0`
and `2 ≤ Fintype.card p`. -/
theorem posSemidef_spikedCovariance_iff {σSq θ : ℝ} {v : p → 𝕜}
    (hv : v ≠ 0) (hp : 2 ≤ Fintype.card p) :
    (spikedCovariance σSq θ v).PosSemidef ↔ 0 ≤ σSq ∧ 0 ≤ σSq + θ * ∑ i, ‖v i‖ ^ 2 := by
  refine ⟨fun hP ↦ ⟨?_, ?_⟩, fun ⟨hσ, hσθ⟩ ↦ posSemidef_spikedCovariance hσ hσθ⟩
  · obtain ⟨u, hu_ne, hu_orth⟩ := exists_ne_zero_and_star_dotProduct_eq_zero v hp
    have hu_pos : 0 < ∑ i, ‖u i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hu_ne
    have hquad := hP.re_dotProduct_nonneg u
    rw [star_dotProduct_spikedCovariance_mulVec, hu_orth, norm_zero, sq, mul_zero, mul_zero,
      add_zero, RCLike.ofReal_re] at hquad
    exact nonneg_of_mul_nonneg_left hquad hu_pos
  · have hv_pos : 0 < ∑ i, ‖v i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hv
    have hquad := hP.re_dotProduct_nonneg v
    rw [star_dotProduct_spikedCovariance_mulVec, star_dotProduct_self_eq_sum_norm_sq,
      RCLike.norm_ofReal, abs_of_pos hv_pos, RCLike.ofReal_re] at hquad
    exact nonneg_of_mul_nonneg_left (by linarith) hv_pos

/-- Sharp characterization of positive definiteness for `Matrix.spikedCovariance` when `v ≠ 0` and
`2 ≤ Fintype.card p`. -/
theorem posDef_spikedCovariance_iff {σSq θ : ℝ} {v : p → 𝕜}
    (hv : v ≠ 0) (hp : 2 ≤ Fintype.card p) :
    (spikedCovariance σSq θ v).PosDef ↔ 0 < σSq ∧ 0 < σSq + θ * ∑ i, ‖v i‖ ^ 2 := by
  refine ⟨fun hD ↦ ⟨?_, ?_⟩, fun ⟨hσ, hσθ⟩ ↦ posDef_spikedCovariance hσ hσθ⟩
  · obtain ⟨u, hu_ne, hu_orth⟩ := exists_ne_zero_and_star_dotProduct_eq_zero v hp
    have hu_pos : 0 < ∑ i, ‖u i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hu_ne
    have hquad := hD.re_dotProduct_pos hu_ne
    rw [star_dotProduct_spikedCovariance_mulVec, hu_orth, norm_zero, sq, mul_zero, mul_zero,
      add_zero, RCLike.ofReal_re] at hquad
    exact pos_of_mul_pos_left hquad hu_pos.le
  · have hv_pos : 0 < ∑ i, ‖v i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hv
    have hquad := hD.re_dotProduct_pos hv
    rw [star_dotProduct_spikedCovariance_mulVec, star_dotProduct_self_eq_sum_norm_sq,
      RCLike.norm_ofReal, abs_of_pos hv_pos, RCLike.ofReal_re] at hquad
    exact pos_of_mul_pos_left (by linarith) hv_pos.le
end Positivity

/-! ### Sorted eigenvalues of scalar-shifted Hermitian matrices and rank-one spikes -/

section SpectrumAndOperatorNorm
variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

private lemma eigenvalues₀_congr {A B : Matrix p p 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card p)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by subst h; rfl

private lemma eigenvalues₀_ofReal_smul_one (σSq : ℝ) (k : Fin (Fintype.card p)) :
    ((isHermitian_one (α := 𝕜) (n := p)).smul
      (RCLike.conj_ofReal (K := 𝕜) σSq)).eigenvalues₀ k = σSq := by
  let hA : ((σSq : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian :=
    (isHermitian_one (α := 𝕜) (n := p)).smul (RCLike.conj_ofReal (K := 𝕜) σSq)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  rw [← hA.eigenvalues_apply_equivOfCardEq k, hA.eigenvalues_eq]
  have hnorm : ‖hA.eigenvectorBasis (e k)‖ = 1 := hA.eigenvectorBasis.orthonormal.1 (e k)
  have hdot : star (hA.eigenvectorBasis (e k)).ofLp ⬝ᵥ (hA.eigenvectorBasis (e k)).ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hnorm]; norm_num
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hdot, mul_one, RCLike.ofReal_re]

private lemma eigenvalues₀_ofReal_smul_one_add {B : Matrix p p 𝕜} (σSq : ℝ) (hB : B.IsHermitian)
    (k : Fin (Fintype.card p)) :
    (((isHermitian_one (α := 𝕜) (n := p)).smul
      (RCLike.conj_ofReal (K := 𝕜) σSq)).add hB).eigenvalues₀ k = σSq + hB.eigenvalues₀ k := by
  have hcard_pos : 0 < Fintype.card p := Nat.zero_lt_of_lt k.isLt
  let hA : ((σSq : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian :=
    (isHermitian_one (α := 𝕜) (n := p)).smul (RCLike.conj_ofReal (K := 𝕜) σSq)
  apply le_antisymm
  · have hle := hA.eigenvalues₀_add_le hB (i := ⟨0, hcard_pos⟩) (j := k) (k := k) (by simp)
    rwa [eigenvalues₀_ofReal_smul_one] at hle
  · have hge := hA.le_eigenvalues₀_add hB
      (i := ⟨Fintype.card p - 1, Nat.sub_lt hcard_pos zero_lt_one⟩) (j := k) (k := k)
      (by change (k : ℕ) + Fintype.card p ≤ Fintype.card p - 1 + k + 1; omega)
    rwa [eigenvalues₀_ofReal_smul_one] at hge

/-- For a nonnegative spike `0 ≤ θ`, every positive-index sorted eigenvalue (`0 < k`) of
`Matrix.spikedCovariance σSq θ v` equals the bulk variance `σSq`. -/
theorem eigenvalues₀_spikedCovariance_of_pos (σSq : ℝ) {θ : ℝ} {v : p → 𝕜}
    (hθ : 0 ≤ θ) (k : Fin (Fintype.card p)) (hk : 0 < (k : ℕ)) :
    (isHermitian_spikedCovariance σSq θ v).eigenvalues₀ k = σSq := by
  have hpsd := posSemidef_ofReal_smul_vecMulVec hθ v
  have hzero : hpsd.isHermitian.eigenvalues₀ k = 0 :=
    hpsd.eigenvalues₀_eq_zero_of_rank_le (rank_smul_vecMulVec_le_one θ v) k hk
  have heq := eigenvalues₀_congr (spikedCovariance_def σSq θ v)
    (isHermitian_spikedCovariance σSq θ v)
    (((isHermitian_one (α := 𝕜) (n := p)).smul
      (RCLike.conj_ofReal (K := 𝕜) σSq)).add hpsd.isHermitian) k
  rw [heq, eigenvalues₀_ofReal_smul_one_add σSq hpsd.isHermitian k, hzero, add_zero]

/-- For `0 ≤ θ` and `∑ i, ‖v i‖ ^ 2 = 1`, the top sorted eigenvalue of
`Matrix.spikedCovariance σSq θ v` equals `σSq + θ`. -/
theorem eigenvalues₀_spikedCovariance_zero [Nonempty p] (σSq : ℝ) {θ : ℝ} {v : p → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hθ : 0 ≤ θ) :
    (isHermitian_spikedCovariance σSq θ v).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = σSq + θ := by
  let hH := isHermitian_spikedCovariance σSq θ v
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  have htr : RCLike.re (spikedCovariance σSq θ v).trace = ∑ k, hH.eigenvalues₀ k := by
    rw [hH.trace_eq_sum_eigenvalues, map_sum]; simp_rw [RCLike.ofReal_re]
    exact (Equiv.sum_comp e hH.eigenvalues).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ hH.eigenvalues_apply_equivOfCardEq k)
  let i₀ : Fin (Fintype.card p) := ⟨0, Fintype.card_pos⟩
  have hsplit : ∑ k, hH.eigenvalues₀ k =
      hH.eigenvalues₀ i₀ + ∑ k ∈ Finset.univ.erase i₀, hH.eigenvalues₀ k :=
    (Finset.add_sum_erase Finset.univ hH.eigenvalues₀ (Finset.mem_univ i₀)).symm
  have hrest : ∑ k ∈ Finset.univ.erase i₀, hH.eigenvalues₀ k =
      ((Fintype.card p - 1 : ℕ) : ℝ) * σSq := by
    have hcongr : ∀ k ∈ Finset.univ.erase i₀, hH.eigenvalues₀ k = σSq := fun k hk ↦
      eigenvalues₀_spikedCovariance_of_pos σSq hθ k
        (Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hk (Fin.ext h0))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [re_trace_spikedCovariance, hv, mul_one, hsplit, hrest] at htr
  have hcard : (Fintype.card p : ℝ) = ((Fintype.card p - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel Fintype.card_pos).symm
  rw [hcard, add_one_mul] at htr; linarith

/-- For `0 ≤ θ` and `∑ i, ‖v i‖ ^ 2 = 1`, the spectral gap between the top sorted eigenvalue and
every bulk eigenvalue `k ≠ 0` of `Matrix.spikedCovariance σSq θ v` equals `θ`. -/
theorem eigenvalues₀_spikedCovariance_gap [Nonempty p] (σSq : ℝ) {θ : ℝ} {v : p → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hθ : 0 ≤ θ)
    (k : Fin (Fintype.card p)) (hk : k ≠ ⟨0, Fintype.card_pos⟩) :
    |(isHermitian_spikedCovariance σSq θ v).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        (isHermitian_spikedCovariance σSq θ v).eigenvalues₀ k| = θ := by
  have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
  rw [eigenvalues₀_spikedCovariance_zero σSq hv hθ,
    eigenvalues₀_spikedCovariance_of_pos σSq hθ k hk_pos, add_sub_cancel_left, abs_of_nonneg hθ]

/-! ### Euclidean `L2Operator` norms -/

section OperatorNorm
open scoped Matrix.Norms.L2Operator

/-- For any finite index type `p`, when `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, the
Euclidean operator norm of `Matrix.spikedCovariance σSq θ v` is at most `max σSq (σSq + θ)`. -/
theorem l2_opNorm_spikedCovariance_le_max {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖spikedCovariance σSq θ v‖ ≤ max σSq (σSq + θ) := by
  rcases isEmpty_or_nonempty p with _ | _
  · simp [Finset.univ_eq_empty] at hv
  have hpsd : (spikedCovariance σSq θ v).PosSemidef :=
    posSemidef_spikedCovariance hσ (by simpa [hv] using hσθ)
  rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero]
  by_cases hθ : 0 ≤ θ
  · have heig : hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = σSq + θ :=
      eigenvalues₀_spikedCovariance_zero σSq hv hθ
    rw [heig]; exact le_max_right σSq (σSq + θ)
  · push Not at hθ
    have hB_psd : (((-θ : ℝ) : 𝕜) • vecMulVec v (star v)).PosSemidef :=
      posSemidef_ofReal_smul_vecMulVec (neg_nonneg.mpr hθ.le) v
    have hsum : spikedCovariance σSq θ v + ((-θ : ℝ) : 𝕜) • vecMulVec v (star v) =
        (σSq : 𝕜) • 1 := by simp [spikedCovariance_def, RCLike.ofReal_neg, neg_smul]
    let j_last : Fin (Fintype.card p) :=
      ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    have hweyl := hpsd.isHermitian.le_eigenvalues₀_add hB_psd.isHermitian
      (i := ⟨0, Fintype.card_pos⟩) (j := j_last) (k := ⟨0, Fintype.card_pos⟩)
      (by change 0 + Fintype.card p ≤ 0 + (Fintype.card p - 1) + 1; omega)
    have hA : (hpsd.isHermitian.add hB_psd.isHermitian).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        σSq := by
      rw [eigenvalues₀_congr hsum (hpsd.isHermitian.add hB_psd.isHermitian)
        ((isHermitian_one (α := 𝕜) (n := p)).smul (RCLike.conj_ofReal (K := 𝕜) σSq))]
      exact eigenvalues₀_ofReal_smul_one σSq _
    have hB_nonneg := hB_psd.eigenvalues₀_nonneg j_last
    exact (by linarith : hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ σSq).trans
      (le_max_left σSq (σSq + θ))

/-- In dimension `2 ≤ Fintype.card p`, when `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, the
Euclidean operator norm of `Matrix.spikedCovariance σSq θ v` equals `max σSq (σSq + θ)`. -/
theorem l2_opNorm_spikedCovariance_eq_max {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hp : 2 ≤ Fintype.card p) :
    ‖spikedCovariance σSq θ v‖ = max σSq (σSq + θ) := by
  have : Nonempty p := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm (l2_opNorm_spikedCovariance_le_max hσ hσθ hv)
  have hpsd : (spikedCovariance σSq θ v).PosSemidef :=
    posSemidef_spikedCovariance hσ (by simpa [hv] using hσθ)
  rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero]
  by_cases hθ : 0 ≤ θ
  · have heig : hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = σSq + θ :=
      eigenvalues₀_spikedCovariance_zero σSq hv hθ
    rw [heig, max_eq_right (by linarith)]
  · push Not at hθ; rw [max_eq_left (by linarith)]
    have hB_psd : (((-θ : ℝ) : 𝕜) • vecMulVec v (star v)).PosSemidef :=
      posSemidef_ofReal_smul_vecMulVec (neg_nonneg.mpr hθ.le) v
    have hB_rank := rank_smul_vecMulVec_le_one (-θ) v
    have hsum : spikedCovariance σSq θ v + ((-θ : ℝ) : 𝕜) • vecMulVec v (star v) =
        (σSq : 𝕜) • 1 := by simp [spikedCovariance_def, RCLike.ofReal_neg, neg_smul]
    let i₁ : Fin (Fintype.card p) := ⟨1, hp⟩
    have hweyl := hpsd.isHermitian.eigenvalues₀_add_le hB_psd.isHermitian
      (i := ⟨0, Fintype.card_pos⟩) (j := i₁) (k := i₁) (by simp)
    have hA : (hpsd.isHermitian.add hB_psd.isHermitian).eigenvalues₀ i₁ = σSq := by
      rw [eigenvalues₀_congr hsum (hpsd.isHermitian.add hB_psd.isHermitian)
        ((isHermitian_one (α := 𝕜) (n := p)).smul (RCLike.conj_ofReal (K := 𝕜) σSq))]
      exact eigenvalues₀_ofReal_smul_one σSq _
    have hB_zero := hB_psd.eigenvalues₀_eq_zero_of_rank_le hB_rank i₁ le_rfl
    linarith

/-- For `0 ≤ σSq`, `0 ≤ θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, the Euclidean operator norm of
`Matrix.spikedCovariance σSq θ v` equals `σSq + θ`. -/
theorem l2_opNorm_spikedCovariance [Nonempty p] {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖spikedCovariance σSq θ v‖ = σSq + θ := by
  have hpsd : (spikedCovariance σSq θ v).PosSemidef :=
    posSemidef_spikedCovariance hσ (by rw [hv, mul_one]; positivity)
  rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero]; exact eigenvalues₀_spikedCovariance_zero σSq hv hθ

private lemma norm_spikedColoring_sq_eq {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖spikedColoring σSq θ v‖ ^ 2 = ‖spikedCovariance σSq θ v‖ := by
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, (isHermitian_spikedColoring σSq θ v).eq,
    spikedColoring_mul_self hσ hσθ hv]

/-- When `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, the Euclidean operator norm of
`Matrix.spikedColoring σSq θ v` is at most `max (Real.sqrt σSq) (Real.sqrt (σSq + θ))`. -/
theorem l2_opNorm_spikedColoring_le {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖spikedColoring σSq θ v‖ ≤ max (Real.sqrt σSq) (Real.sqrt (σSq + θ)) := by
  rw [← Real.sqrt_sq (norm_nonneg (spikedColoring σSq θ v)), norm_spikedColoring_sq_eq hσ hσθ hv,
    ← Real.sqrt_monotone.map_max]
  exact Real.sqrt_le_sqrt (l2_opNorm_spikedCovariance_le_max hσ hσθ hv)

/-- When `2 ≤ Fintype.card p`, `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, we have
`‖Matrix.spikedColoring σSq θ v‖ = max (Real.sqrt σSq) (Real.sqrt (σSq + θ))`. -/
theorem l2_opNorm_spikedColoring {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hp : 2 ≤ Fintype.card p) :
    ‖spikedColoring σSq θ v‖ = max (Real.sqrt σSq) (Real.sqrt (σSq + θ)) := by
  rw [← Real.sqrt_sq (norm_nonneg (spikedColoring σSq θ v)), norm_spikedColoring_sq_eq hσ hσθ hv,
    l2_opNorm_spikedCovariance_eq_max hσ hσθ hv hp, Real.sqrt_monotone.map_max]

/-- In dimension `Fintype.card p = 1`, for any unit vector `v`, the Euclidean operator norm of
`Matrix.spikedColoring σSq θ v` equals `Real.sqrt (σSq + θ)`. -/
theorem l2_opNorm_spikedColoring_of_card_eq_one (σSq θ : ℝ) {v : p → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hp : Fintype.card p = 1) :
    ‖spikedColoring σSq θ v‖ = Real.sqrt (σSq + θ) := by
  have hu : Unique p := (Fintype.card_eq_one_iff_nonempty_unique.mp hp).some
  have hv0 : v default * star (v default) = 1 := by
    have h1 : ‖v default‖ ^ 2 = 1 := by simpa only [Fintype.sum_unique] using hv
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, h1, RCLike.ofReal_one]
  have hdiag : spikedColoring σSq θ v = diagonal fun _ ↦ (Real.sqrt (σSq + θ) : 𝕜) := by
    ext i j; rw [Unique.eq_default i, Unique.eq_default j]
    simp only [spikedColoring_apply, ↓reduceIte, hv0, mul_one, add_sub_cancel, diagonal_apply_eq]
  rw [hdiag, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun _ ↦ ?_) ?_
  · rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simpa only [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)] using
      norm_le_pi_norm (fun _ : p ↦ (Real.sqrt (σSq + θ) : 𝕜)) default

/-- For `0 ≤ σSq`, `0 ≤ θ`, and `∑ i, ‖v i‖ ^ 2 = 1`, the Euclidean operator norm of
`Matrix.spikedColoring σSq θ v` on any nonempty carrier equals `Real.sqrt (σSq + θ)`. -/
theorem l2_opNorm_spikedColoring_of_nonneg [Nonempty p] {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖spikedColoring σSq θ v‖ = Real.sqrt (σSq + θ) := by
  have hσθ : 0 ≤ σSq + θ := add_nonneg hσ hθ
  rw [← Real.sqrt_sq (norm_nonneg (spikedColoring σSq θ v)), norm_spikedColoring_sq_eq hσ hσθ hv,
    l2_opNorm_spikedCovariance hσ hθ hv]
end OperatorNorm

/-! ### Multi-spike positivity, rank bound, eigenvalue interlacing, and spectral measure -/

section MultiSpike
variable {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype p] in
/-- `multiSpikedCovariance σSq θ V - (σSq : 𝕜) • 1` has rank at most `Fintype.card r`. -/
theorem rank_multiSpikedCovariance_sub_smul_one_le [Finite p] (σSq : ℝ) (θ : r → ℝ)
    (V : Matrix p r 𝕜) :
    (multiSpikedCovariance σSq θ V - (σSq : 𝕜) • 1).rank ≤ Fintype.card r := by
  rw [multiSpikedCovariance_def, add_sub_cancel_left]
  exact (rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (by simpa using V.rank_le_card_width))

/-- When all spike amplitudes `θ j` are nonnegative, every sorted eigenvalue of
`Matrix.multiSpikedCovariance σSq θ V` is bounded below by `σSq`. -/
theorem le_eigenvalues₀_multiSpikedCovariance (σSq : ℝ) {θ : r → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (V : Matrix p r 𝕜) (k : Fin (Fintype.card p)) :
    σSq ≤ (isHermitian_multiSpikedCovariance σSq θ V).eigenvalues₀ k := by
  have hpsd := posSemidef_multiSpike_perturbation hθ V
  have hnonneg : 0 ≤ hpsd.isHermitian.eigenvalues₀ k := hpsd.eigenvalues₀_nonneg k
  have heq := eigenvalues₀_congr (multiSpikedCovariance_def σSq θ V)
    (isHermitian_multiSpikedCovariance σSq θ V)
    (((isHermitian_one (α := 𝕜) (n := p)).smul
      (RCLike.conj_ofReal (K := 𝕜) σSq)).add hpsd.isHermitian) k
  rw [heq, eigenvalues₀_ofReal_smul_one_add σSq hpsd.isHermitian k]; linarith

/-- When all spike amplitudes `θ j` are nonnegative, every sorted eigenvalue of
`Matrix.multiSpikedCovariance σSq θ V` from index `Fintype.card r` onward equals `σSq`. -/
theorem eigenvalues₀_multiSpikedCovariance_eq_of_le (σSq : ℝ) {θ : r → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (V : Matrix p r 𝕜) (k : Fin (Fintype.card p)) (hk : Fintype.card r ≤ (k : ℕ)) :
    (isHermitian_multiSpikedCovariance σSq θ V).eigenvalues₀ k = σSq := by
  have hpsd := posSemidef_multiSpike_perturbation hθ V
  have hrank : (V * diagonal (fun j ↦ (θ j : 𝕜)) * Vᴴ).rank ≤ Fintype.card r := by
    simpa [multiSpikedCovariance_def] using rank_multiSpikedCovariance_sub_smul_one_le σSq θ V
  have hzero : hpsd.isHermitian.eigenvalues₀ k = 0 :=
    hpsd.eigenvalues₀_eq_zero_of_rank_le hrank k hk
  have heq := eigenvalues₀_congr (multiSpikedCovariance_def σSq θ V)
    (isHermitian_multiSpikedCovariance σSq θ V)
    (((isHermitian_one (α := 𝕜) (n := p)).smul
      (RCLike.conj_ofReal (K := 𝕜) σSq)).add hpsd.isHermitian) k
  rw [heq, eigenvalues₀_ofReal_smul_one_add σSq hpsd.isHermitian k, hzero, add_zero]

/-- Uniform Kolmogorov rank bound for the empirical spectral measure of
`Matrix.multiSpikedCovariance σSq θ V` relative to `(σSq : 𝕜) • 1`. -/
theorem abs_spectralMeasure_multiSpikedCovariance_Iic_sub_le [Nonempty p]
    (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r 𝕜) (t : ℝ) :
    |((multiSpikedCovariance σSq θ V).spectralMeasure
          (isHermitian_multiSpikedCovariance σSq θ V) : Measure ℝ).real (Set.Iic t) -
        (((σSq : 𝕜) • (1 : Matrix p p 𝕜)).spectralMeasure
          ((isHermitian_one (α := 𝕜) (n := p)).smul
            (RCLike.conj_ofReal (K := 𝕜) σSq)) : Measure ℝ).real (Set.Iic t)| ≤
      (Fintype.card r : ℝ) / Fintype.card p := by
  refine (IsHermitian.abs_spectralMeasure_Iic_sub_le_rank_div_card _ _ t).trans ?_
  gcongr; exact_mod_cast rank_multiSpikedCovariance_sub_smul_one_le σSq θ V
end MultiSpike
end SpectrumAndOperatorNorm

/-! ### Linear equivariance of `Matrix.sampleCovariance` and `Fin 2` witnesses -/

/-- Left linear equivariance: `sampleCovariance (A * Z) = A * sampleCovariance Z * Aᴴ`. -/
theorem sampleCovariance_mul_left {𝕜 p q n : Type*} [RCLike 𝕜] [Fintype q] [Fintype n]
    (A : Matrix p q 𝕜) (Z : Matrix q n 𝕜) :
    sampleCovariance (A * Z) = A * sampleCovariance Z * Aᴴ := by
  rw [sampleCovariance_def, sampleCovariance_def, conjTranspose_mul, Matrix.mul_smul,
    Matrix.smul_mul]; simp only [Matrix.mul_assoc]

/-- Positive non-vacuity witness on `Fin 2`: there exists `v ≠ 0` such that
`Matrix.spikedCovariance 1 2 v` is strictly positive definite. -/
theorem exists_ne_zero_posDef_spikedCovariance_fin_two :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (spikedCovariance 1 2 v).PosDef := by
  refine ⟨Pi.single 0 1, fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
  refine posDef_spikedCovariance zero_lt_one ?_
  have hsum : (∑ i : Fin 2, ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i‖ ^ 2) = 1 := by
    simp [Fin.sum_univ_two]
  linarith

/-- Negative non-tautology witness on `Fin 2`: there exists `v ≠ 0` for which
`Matrix.spikedCovariance 1 (-2) v` fails to be positive semidefinite. -/
theorem exists_ne_zero_not_posSemidef_spikedCovariance_fin_two :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ¬ (spikedCovariance 1 (-2) v).PosSemidef := by
  have hv_ne : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  refine ⟨Pi.single 0 1, hv_ne, ?_⟩
  rw [posSemidef_spikedCovariance_iff hv_ne (by decide)]
  have hsum : (∑ i : Fin 2, ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i‖ ^ 2) = 1 := by
    simp [Fin.sum_univ_two]
  rw [hsum]; norm_num

/-- Sharpness of `v ≠ 0` in `Matrix.posDef_spikedCovariance_iff`: on `Fin 2`,
`Matrix.spikedCovariance 1 (-5) 0` is positive definite despite `1 + (-5) = -4 < 0`. -/
theorem posDef_spikedCovariance_zero_vec_fin_two :
    (spikedCovariance 1 (-5) (0 : Fin 2 → ℝ)).PosDef :=
  posDef_spikedCovariance zero_lt_one (by simp)

/-- Sharpness of `2 ≤ Fintype.card p` in `Matrix.posDef_spikedCovariance_iff`: on `Fin 1`,
`Matrix.spikedCovariance (-1) 3 (fun _ ↦ 1)` is positive definite despite `σSq = -1 < 0`. -/
theorem posDef_spikedCovariance_neg_bulk_fin_one :
    (spikedCovariance (-1) 3 (fun _ : Fin 1 ↦ (1 : ℝ))).PosDef := by
  have heq : spikedCovariance (-1) 3 (fun _ : Fin 1 ↦ (1 : ℝ)) =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [spikedCovariance_apply, ↓reduceIte, RCLike.ofReal_alg, star_trivial,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; norm_num
  rw [heq]; exact PosDef.one.smul (by norm_num : (0 : ℝ) < 2)

open scoped Matrix.Norms.L2Operator in
/-- Sharpness of `2 ≤ Fintype.card p` in `Matrix.l2_opNorm_spikedColoring`: on `Fin 1`,
`‖Matrix.spikedColoring 4 (-3) (fun _ ↦ 1)‖ = 1` whereas `max (Real.sqrt 4) (Real.sqrt 1) = 2`. -/
theorem l2_opNorm_spikedColoring_fin_one :
    ‖spikedColoring 4 (-3) (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
  have hv : ∑ i : Fin 1, ‖(fun _ : Fin 1 ↦ (1 : ℝ)) i‖ ^ 2 = 1 := by simp
  rw [l2_opNorm_spikedColoring_of_card_eq_one 4 (-3) hv (Fintype.card_fin 1),
    (by norm_num : (4 : ℝ) + -3 = 1), Real.sqrt_one]
end Matrix

/-! ### Probabilistic unbiasedness of linearly colored sample covariances and Euclidean laws -/

namespace ProbabilityTheory

/-- Entrywise unbiasedness of `Matrix.sampleCovariance` after left multiplication by `A`, for any
random `q × n` ensemble `Z` with integrable pairwise products and unit column second moments. -/
theorem integral_sampleCovariance_mul_left_apply {Ω p q n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype q] [DecidableEq q] [Fintype n] [Nonempty n] {Z : Ω → Matrix q n ℝ}
    (hInt : ∀ a b k, Integrable (fun ω ↦ Z ω a k * Z ω b k) μ)
    (hUnit : ∀ a b k, ∫ ω, Z ω a k * Z ω b k ∂μ = if a = b then 1 else 0) (A : Matrix p q ℝ)
    (i j : p) : ∫ ω, Matrix.sampleCovariance (A * Z ω) i j ∂μ = (A * Aᵀ) i j := by
  have hn_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ_fun (a b : q) : (fun ω ↦ Matrix.sampleCovariance (Z ω) a b) =
      fun ω ↦ (1 / (Fintype.card n : ℝ)) * ∑ k, Z ω a k * Z ω b k := by
    funext ω; simp [Matrix.sampleCovariance_apply]
  have hZ_int (a b : q) : Integrable (fun ω ↦ Matrix.sampleCovariance (Z ω) a b) μ :=
    hZ_fun a b ▸ (integrable_finsetSum Finset.univ fun k _ ↦ hInt a b k).const_mul _
  have hZ_exp (a b : q) : ∫ ω, Matrix.sampleCovariance (Z ω) a b ∂μ = if a = b then 1 else 0 := by
    rw [hZ_fun a b, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hInt a b k]
    simp only [hUnit a b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_ne]
  have hexp (ω : Ω) : Matrix.sampleCovariance (A * Z ω) i j =
      ∑ a, ∑ b, A i a * A j b * Matrix.sampleCovariance (Z ω) a b := by
    rw [Matrix.sampleCovariance_mul_left]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hZ_int a b).const_mul _]
  have hrow (a : q) :
      ∫ ω, ∑ b, A i a * A j b * Matrix.sampleCovariance (Z ω) a b ∂μ = A i a * A j a := by
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hZ_int a b).const_mul _]
    simp only [integral_const_mul, hZ_exp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow, Matrix.mul_apply, Matrix.transpose_apply]

/-- Entrywise unbiasedness of `Matrix.sampleCovariance` for a spiked colored ensemble
`Matrix.spikedColoring σSq θ v * Z ω` when `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`. -/
theorem integral_sampleCovariance_spikedColoring_apply {Ω p n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype p] [DecidableEq p] [Fintype n] [Nonempty n] {σSq θ : ℝ} {v : p → ℝ}
    (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) {Z : Ω → Matrix p n ℝ}
    (hInt : ∀ a b k, Integrable (fun ω ↦ Z ω a k * Z ω b k) μ)
    (hUnit : ∀ a b k, ∫ ω, Z ω a k * Z ω b k ∂μ = if a = b then 1 else 0) (i j : p) :
    ∫ ω, Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω) i j ∂μ =
      Matrix.spikedCovariance σSq θ v i j := by
  have htr : (Matrix.spikedColoring σSq θ v)ᵀ = (Matrix.spikedColoring σSq θ v)ᴴ := by ext; simp
  rw [integral_sampleCovariance_mul_left_apply hInt hUnit (Matrix.spikedColoring σSq θ v) i j,
    htr, Matrix.spikedColoring_mul_conjTranspose hσ hσθ hv]

/-- `MemLp · 2 μ` is preserved under linear coloring by `Matrix.spikedColoring σSq θ v`. -/
theorem memLp_spikedColoring_toEuclideanLin {Ω p : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype p] [DecidableEq p] {W : Ω → EuclideanSpace ℝ p} (hW : MemLp W 2 μ) (σSq θ : ℝ)
    (v : p → ℝ) : MemLp (fun ω ↦ (Matrix.spikedColoring σSq θ v).toEuclideanLin (W ω)) 2 μ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.spikedColoring σSq θ v)
  have hcomp : (fun ω ↦ (Matrix.spikedColoring σSq θ v).toEuclideanLin (W ω)) = L ∘ W := by
    funext ω; simp [L]
  exact hcomp ▸ L.comp_memLp' hW

/-- Pushforward covariance identity: coloring `W` with `TauCeti.covMatrix (μ.map W) = 1` by
`Matrix.spikedColoring σSq θ v` yields covariance matrix `Matrix.spikedCovariance σSq θ v`. -/
theorem covMatrix_map_spikedColoring {Ω p : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype p] [DecidableEq p] {W : Ω → EuclideanSpace ℝ p} (hW : MemLp W 2 μ)
    (hcov : TauCeti.covMatrix (μ.map W) = 1) {σSq θ : ℝ} {v : p → ℝ} (hσ : 0 ≤ σSq)
    (hσθ : 0 ≤ σSq + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    TauCeti.covMatrix (μ.map fun ω ↦ (Matrix.spikedColoring σSq θ v).toEuclideanLin (W ω)) =
      Matrix.spikedCovariance σSq θ v := by
  let C : Matrix p p ℝ := Matrix.spikedColoring σSq θ v
  let L : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ p := Matrix.toEuclideanCLM (𝕜 := ℝ) C
  have hWm : AEMeasurable W μ := hW.aestronglyMeasurable.aemeasurable
  have hν : MemLp id 2 (μ.map W) := (memLp_map_measure_iff aestronglyMeasurable_id hWm).mpr hW
  have hcomp : (fun ω ↦ C.toEuclideanLin (W ω)) = L ∘ W := by funext ω; simp [L]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hWm]
  have hLν : MemLp id 2 ((μ.map W).map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id L.measurable.aemeasurable).mpr
      (L.comp_memLp' hν)
  apply Matrix.toEuclideanLin.injective; ext y : 1; apply ext_inner_left ℝ; intro x
  have hone (z : EuclideanSpace ℝ p) : (1 : Matrix p p ℝ).toEuclideanLin z = z := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [← TauCeti.covarianceBilin_eq_covMatrix _ hLν x y, covarianceBilin_map hν L x y,
    TauCeti.covarianceBilin_eq_covMatrix _ hν (L.adjoint x) (L.adjoint y), hcov, hone,
    Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
  have hcong := Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) C 1 x y
  dsimp only [C] at hcong ⊢
  simp only [Matrix.mul_one, Matrix.spikedColoring_mul_conjTranspose hσ hσθ hv,
    Matrix.toEuclideanCLM_apply, hone] at hcong; exact hcong.symm
end ProbabilityTheory
