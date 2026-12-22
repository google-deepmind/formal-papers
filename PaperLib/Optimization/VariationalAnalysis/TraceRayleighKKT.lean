module

public import PaperLib.Analysis.Matrix.DeflatedKyFan
public import PaperLib.LinearAlgebra.Matrix.GeneralizedRayleigh
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Generalized Trace Optimization, KKT Stationarity, and Affine Quadratic Minimization

This module develops real matrix generalized trace optimization, orthogonal-rotation KKT
stationarity equivalences, and positive-definite affine-hyperplane quadratic minimization inside
`namespace Matrix` under standard Lean axioms, building directly on `PaperLib.Analysis.Matrix`
(`DeflatedKyFan`, `Interlacing`, `KyFan`) and
`PaperLib.LinearAlgebra.Matrix.GeneralizedRayleigh`.

## Main declarations

* `Matrix.sum_genEigenvaluesInc_le_trace_transpose_mul`,
  `Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc`,
  `Matrix.trace_transpose_mul_le_sum_genEigenvalues₀`,
  `Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvalues₀`: generalized Ky Fan trace
  minimization and maximization bounds and attainment under `Pᵀ * B * P = 1` for real Hermitian
  `A` and positive-definite `B`, expressed via the whitened Hermitian matrix
  `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`.
* `Matrix.genOrthonormalCols_mul_unitary`, `Matrix.trace_transpose_mul_unitary`,
  `Matrix.genTrace_kkt_iff_exists_unitary_genEigen`,
  `Matrix.genTrace_feasible_kkt_iff_exists_unitary_genEigen`: unitary right-invariance and exact
  KKT stationarity equivalence `(∃ Λ, 2 • (A * P) = B * P * (Λ + Λᵀ))` modulo orthogonal rotation
  into a generalized eigenvector frame.
* `Matrix.PosDef.dotProduct_inv_mulVec_pos`, `Matrix.affineQuadMinimizer`,
  `Matrix.affineQuadMinimizer_def`, `Matrix.dotProduct_affineQuadMinimizer`,
  `Matrix.mulVec_affineQuadMinimizer`, `Matrix.affineQuadMinimizer_le`,
  `Matrix.affineQuadMinimizer_eq_iff`, `Matrix.affineQuadMinimizer_kkt_iff`: closed-form quadratic
  minimization on the affine hyperplane `u ⬝ᵥ w = 1` (`u ≠ 0`) for positive-definite `G`.
* `Matrix.symmTwoWitness`, `Matrix.symmTwoWitness_def`, `Matrix.symmTwoWitness_apply`,
  `Matrix.posDef_symmTwoWitness`, `Matrix.affineQuadMinimizer_symmTwoWitness`,
  `Matrix.symmTwoWitness_quad_lower_bound`, `Matrix.symmTwoAntiWitness`,
  `Matrix.symmTwoAntiWitness_def`, `Matrix.symmTwoAntiWitness_apply`,
  `Matrix.isHermitian_symmTwoAntiWitness`,
  `Matrix.genEigenvaluesInc_symmTwoAntiWitness_symmTwoWitness_zero`,
  `Matrix.genTrace_min_symmTwoAntiWitness_symmTwoWitness`: concrete non-diagonal `2 × 2` symmetric
  positive-definite witnesses instantiating affine quadratic minimization and generalized trace
  minimization.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *Higher order multi-dimension reduction
  methods via Einstein product*, arXiv:2403.18171 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

section Helpers

private lemma unitary_transpose_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup κ ℝ) :
    (U : Matrix κ κ ℝ)ᵀ * (U : Matrix κ κ ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mul_self_of_mem U.property

private lemma unitary_mul_transpose_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup κ ℝ) :
    (U : Matrix κ κ ℝ) * (U : Matrix κ κ ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.mul_star_self_of_mem U.property

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma toEuclideanLin_toLp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (x y : ι → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma posDef_inv_sqrt_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} : ((CFC.sqrt B)⁻¹)ᵀ = (CFC.sqrt B)⁻¹ := by
  have hS : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.inv.eq

private lemma posDef_sqrt_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B))

private lemma posDef_inv_sqrt_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) : (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B))

private lemma inv_sqrt_mul_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) : (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1 := by
  let S := CFC.sqrt B
  have hsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  calc S⁻¹ * B * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDef_inv_sqrt_mul_sqrt hB, posDef_sqrt_mul_inv_sqrt hB, Matrix.one_mul]

private lemma whiten_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {A B : Matrix ι ι ℝ} (hB : B.PosDef) {P : Matrix ι (Fin d) ℝ} (hP : Pᵀ * B * P = 1) :
    (CFC.sqrt B * P)ᵀ * (CFC.sqrt B * P) = 1 ∧
      (CFC.sqrt B * P)ᵀ * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * P) =
        Pᵀ * A * P := by
  have hST : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  refine ⟨?_, ?_⟩
  · calc (CFC.sqrt B * P)ᵀ * (CFC.sqrt B * P)
        = Pᵀ * (CFC.sqrt B * CFC.sqrt B) * P := by
          simp only [transpose_mul, hST, Matrix.mul_assoc]
      _ = Pᵀ * B * P := by rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      _ = 1 := hP
  · simp only [transpose_mul, hST, Matrix.mul_assoc]
    calc Pᵀ * (CFC.sqrt B * ((CFC.sqrt B)⁻¹ * (A * ((CFC.sqrt B)⁻¹ * (CFC.sqrt B * P)))))
        = Pᵀ * ((CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * (((CFC.sqrt B)⁻¹ * CFC.sqrt B) * P)) := by
            simp only [Matrix.mul_assoc]
      _ = Pᵀ * (A * P) := by
            rw [posDef_sqrt_mul_inv_sqrt hB, posDef_inv_sqrt_mul_sqrt hB,
              Matrix.one_mul, Matrix.one_mul]

private lemma unwhiten {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {A B : Matrix ι ι ℝ} (hB : B.PosDef) {Q : Matrix ι (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    ((CFC.sqrt B)⁻¹ * Q)ᵀ * B * ((CFC.sqrt B)⁻¹ * Q) = 1 ∧
      ((CFC.sqrt B)⁻¹ * Q)ᵀ * A * ((CFC.sqrt B)⁻¹ * Q) =
        Qᵀ * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * Q := by
  refine ⟨?_, ?_⟩
  · calc ((CFC.sqrt B)⁻¹ * Q)ᵀ * B * ((CFC.sqrt B)⁻¹ * Q)
        = Qᵀ * ((CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹) * Q := by
            simp only [transpose_mul, posDef_inv_sqrt_transpose, Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [inv_sqrt_mul_mul_inv_sqrt hB, Matrix.mul_one]
      _ = 1 := hQ
  · simp only [transpose_mul, posDef_inv_sqrt_transpose, Matrix.mul_assoc]

end Helpers

/-! ### 1. Generalized Symmetric–Definite Trace Optimization -/

section GeneralizedTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Generalized trace minimization bound.** For real Hermitian `A`, positive-definite `B`, and
`P` satisfying `Pᵀ * B * P = 1`, `tr (Pᵀ A P)` is at least the sum of the `d` smallest eigenvalues
of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem sum_genEigenvaluesInc_le_trace_transpose_mul {d : ℕ} (hd : d ≤ Fintype.card ι)
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) {P : Matrix ι (Fin d) ℝ}
    (hP : Pᵀ * B * P = 1) :
    ∑ r : Fin d, (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvaluesInc
        (Fin.castLE hd r) ≤
      (Pᵀ * A * P).trace := by
  obtain ⟨hQ, hquad⟩ := whiten_gram (A := A) hB hP
  rw [← hquad]
  have hM := PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)
  exact hM.sum_eigenvaluesInc_le_trace_transpose_mul hd hQ

/-- **Generalized trace minimization attainment.** For real Hermitian `A`, positive-definite `B`,
and `d ≤ Fintype.card ι`, there exists `P : Matrix ι (Fin d) ℝ` with `Pᵀ * B * P = 1` whose
columns solve `A pᵣ = λᵣ B pᵣ` for the `d` smallest generalized eigenvalues and whose trace
`tr (Pᵀ A P)` attains their sum. -/
theorem exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ P : Matrix ι (Fin d) ℝ, Pᵀ * B * P = 1 ∧
      (∀ r : Fin d, A *ᵥ (fun i ↦ P i r) =
        (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvaluesInc (Fin.castLE hd r) •
          (B *ᵥ (fun i ↦ P i r))) ∧
      (Pᵀ * A * P).trace =
        ∑ r : Fin d, (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvaluesInc
          (Fin.castLE hd r) := by
  have hM := PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)
  obtain ⟨Q, hQ, heig, htr⟩ := hM.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc hd
  obtain ⟨hPB, hquad⟩ := unwhiten (A := A) hB hQ
  refine ⟨(CFC.sqrt B)⁻¹ * Q, hPB, fun r ↦ ?_, by rw [hquad, htr]⟩
  have hcol : (fun i ↦ ((CFC.sqrt B)⁻¹ * Q) i r) = (CFC.sqrt B)⁻¹ *ᵥ (fun i ↦ Q i r) := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  have hScol : CFC.sqrt B *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ (fun i ↦ Q i r)) = fun i ↦ Q i r := by
    rw [mulVec_mulVec, posDef_sqrt_mul_inv_sqrt hB, one_mulVec]
  rw [hcol]
  exact (PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec A hB
    ((CFC.sqrt B)⁻¹ *ᵥ fun i ↦ Q i r) _).mpr (by rw [hScol]; exact heig r)

/-- **Generalized trace maximization bound.** For real Hermitian `A`, positive-definite `B`, and
`P` satisfying `Pᵀ * B * P = 1`, `tr (Pᵀ A P)` is at most the sum of the `d` largest eigenvalues
of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem trace_transpose_mul_le_sum_genEigenvalues₀ {d : ℕ} (hd : d ≤ Fintype.card ι)
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) {P : Matrix ι (Fin d) ℝ}
    (hP : Pᵀ * B * P = 1) :
    (Pᵀ * A * P).trace ≤
      ∑ r : Fin d, (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvalues₀
        (Fin.castLE hd r) := by
  obtain ⟨hQ, hquad⟩ := whiten_gram (A := A) hB hP
  rw [← hquad]
  have hU : (CFC.sqrt B * P) ∈ stiefelMatrixSet ι (Fin d) :=
    mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr hQ)
  have hM := PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)
  exact hM.trace_transpose_mul_le_sum_eigenvalues₀ hd hU

/-- **Generalized trace maximization attainment.** For real Hermitian `A`, positive-definite `B`,
and `d ≤ Fintype.card ι`, there exists `P : Matrix ι (Fin d) ℝ` with `Pᵀ * B * P = 1` whose
columns solve `A pᵣ = λᵣ B pᵣ` for the `d` largest generalized eigenvalues and whose trace
`tr (Pᵀ A P)` attains their sum. -/
theorem exists_genOrthonormalCols_trace_eq_sum_genEigenvalues₀ {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ P : Matrix ι (Fin d) ℝ, Pᵀ * B * P = 1 ∧
      (∀ r : Fin d, A *ᵥ (fun i ↦ P i r) =
        (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvalues₀ (Fin.castLE hd r) •
          (B *ᵥ (fun i ↦ P i r))) ∧
      (Pᵀ * A * P).trace =
        ∑ r : Fin d, (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)).eigenvalues₀
          (Fin.castLE hd r) := by
  have hM := PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := B)
  obtain ⟨Q, hQ, heig, htr⟩ := hM.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ hd
  obtain ⟨hPB, hquad⟩ := unwhiten (A := A) hB hQ
  refine ⟨(CFC.sqrt B)⁻¹ * Q, hPB, fun r ↦ ?_, by rw [hquad, htr]⟩
  have hcol : (fun i ↦ ((CFC.sqrt B)⁻¹ * Q) i r) = (CFC.sqrt B)⁻¹ *ᵥ (fun i ↦ Q i r) := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  have hScol : CFC.sqrt B *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ (fun i ↦ Q i r)) = fun i ↦ Q i r := by
    rw [mulVec_mulVec, posDef_sqrt_mul_inv_sqrt hB, one_mulVec]
  rw [hcol]
  exact (PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec A hB
    ((CFC.sqrt B)⁻¹ *ᵥ fun i ↦ Q i r) _).mpr (by rw [hScol]; exact heig r)

end GeneralizedTrace

/-! ### 2. Unitary Invariance and KKT Stationarity -/

section KKTStationarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Right multiplication by a real orthogonal (unitary) matrix `Q` preserves the generalized
orthonormality constraint `Pᵀ * B * P = 1`. -/
theorem genOrthonormalCols_mul_unitary {B : Matrix ι ι ℝ} {P : Matrix ι κ ℝ}
    (hP : Pᵀ * B * P = 1) (Q : unitaryGroup κ ℝ) :
    (P * (Q : Matrix κ κ ℝ))ᵀ * B * (P * (Q : Matrix κ κ ℝ)) = 1 := by
  calc (P * (Q : Matrix κ κ ℝ))ᵀ * B * (P * (Q : Matrix κ κ ℝ))
      = (Q : Matrix κ κ ℝ)ᵀ * (Pᵀ * B * P) * (Q : Matrix κ κ ℝ) := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (Q : Matrix κ κ ℝ)ᵀ * (Q : Matrix κ κ ℝ) := by rw [hP, Matrix.mul_one]
    _ = 1 := unitary_transpose_mul_self Q

/-- Right multiplication by a real orthogonal (unitary) matrix `Q` preserves the trace objective
`tr (Pᵀ A P)`. -/
theorem trace_transpose_mul_unitary (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ)
    (Q : unitaryGroup κ ℝ) :
    ((P * (Q : Matrix κ κ ℝ))ᵀ * A * (P * (Q : Matrix κ κ ℝ))).trace = (Pᵀ * A * P).trace := by
  calc ((P * (Q : Matrix κ κ ℝ))ᵀ * A * (P * (Q : Matrix κ κ ℝ))).trace
      = ((Q : Matrix κ κ ℝ)ᵀ * (Pᵀ * A * P) * (Q : Matrix κ κ ℝ)).trace := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = ((Q : Matrix κ κ ℝ) * (Q : Matrix κ κ ℝ)ᵀ * (Pᵀ * A * P)).trace := by
          rw [trace_mul_cycle]
    _ = (Pᵀ * A * P).trace := by rw [unitary_mul_transpose_self Q, Matrix.one_mul]

/-- **KKT stationarity equivalence.** A matrix `P` satisfies `(2 : ℝ) • (A * P) = B * P * (Λ + Λᵀ)`
for some multiplier matrix `Λ` if and only if right-rotating `P` by some real orthogonal matrix `Q`
yields columns solving the generalized eigenvalue system `A * (P * Q) = B * (P * Q) * diagonal lam`.
-/
theorem genTrace_kkt_iff_exists_unitary_genEigen {A B : Matrix ι ι ℝ} {P : Matrix ι κ ℝ} :
    (∃ Λ : Matrix κ κ ℝ, (2 : ℝ) • (A * P) = B * P * (Λ + Λᵀ)) ↔
      (∃ (Q : unitaryGroup κ ℝ) (lam : κ → ℝ),
        A * (P * (Q : Matrix κ κ ℝ)) = B * (P * (Q : Matrix κ κ ℝ)) * diagonal lam) := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    let Λhat : Matrix κ κ ℝ := ((1 : ℝ) / 2) • (Λ + Λᵀ)
    have hΛH : Λhat.IsHermitian := by
      rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp [Λhat, add_comm]
    let Q : unitaryGroup κ ℝ := hΛH.eigenvectorUnitary
    let lam : κ → ℝ := hΛH.eigenvalues
    have hspec : Λhat = (Q : Matrix κ κ ℝ) * diagonal lam * (Q : Matrix κ κ ℝ)ᵀ := by
      simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hΛH.spectral_theorem
    have hAP : A * P = B * P * Λhat := by
      have hsm : ((1 : ℝ) / 2) • ((2 : ℝ) • (A * P)) =
          ((1 : ℝ) / 2) • (B * P * (Λ + Λᵀ)) := congrArg (((1 : ℝ) / 2) • ·) hΛ
      rw [smul_smul] at hsm
      norm_num at hsm
      rw [← Matrix.mul_smul] at hsm
      simpa only [Λhat, one_div] using hsm
    refine ⟨Q, lam, ?_⟩
    calc A * (P * (Q : Matrix κ κ ℝ))
        = B * P * ((Q : Matrix κ κ ℝ) * diagonal lam *
            ((Q : Matrix κ κ ℝ)ᵀ * (Q : Matrix κ κ ℝ))) := by
          rw [← Matrix.mul_assoc A, hAP, hspec]; simp only [Matrix.mul_assoc]
      _ = B * (P * (Q : Matrix κ κ ℝ)) * diagonal lam := by
          rw [unitary_transpose_mul_self Q, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · rintro ⟨Q, lam, hQ⟩
    let Λ : Matrix κ κ ℝ := (Q : Matrix κ κ ℝ) * diagonal lam * (Q : Matrix κ κ ℝ)ᵀ
    have hΛT : Λᵀ = Λ := by
      simp only [Λ, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hAP : A * P = B * P * Λ := by
      calc A * P = (A * (P * (Q : Matrix κ κ ℝ))) * (Q : Matrix κ κ ℝ)ᵀ := by
            rw [Matrix.mul_assoc A, Matrix.mul_assoc P, unitary_mul_transpose_self Q,
              Matrix.mul_one]
        _ = B * P * Λ := by rw [hQ]; simp only [Λ, Matrix.mul_assoc]
    refine ⟨Λ, ?_⟩
    rw [hΛT, ← two_smul ℝ Λ, Matrix.mul_smul, hAP]

/-- **Feasible KKT stationarity equivalence.** When `A` is Hermitian and `P` is feasible
(`Pᵀ * B * P = 1`), the existence of any multiplier matrix `Λ` with `A * P = B * P * Λ` forces
`Λ = Pᵀ * A * P` to be symmetric and is equivalent to an orthogonal rotation `P * Q` preserving
`B`-orthonormality, solving the generalized eigenvalue system, diagonalizing `Pᵀ * A * P`, and
having `(Pᵀ * A * P).trace = ∑ r, lam r`. -/
theorem genTrace_feasible_kkt_iff_exists_unitary_genEigen {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {P : Matrix ι κ ℝ} (hP : Pᵀ * B * P = 1) :
    (∃ Λ : Matrix κ κ ℝ, A * P = B * P * Λ) ↔
      (∃ (Q : unitaryGroup κ ℝ) (lam : κ → ℝ),
        (P * (Q : Matrix κ κ ℝ))ᵀ * B * (P * (Q : Matrix κ κ ℝ)) = 1 ∧
        A * (P * (Q : Matrix κ κ ℝ)) =
          B * (P * (Q : Matrix κ κ ℝ)) * diagonal lam ∧
        (P * (Q : Matrix κ κ ℝ))ᵀ * A * (P * (Q : Matrix κ κ ℝ)) = diagonal lam ∧
        (Pᵀ * A * P).trace = ∑ r : κ, lam r) := by
  constructor
  · rintro ⟨Λ, hAP⟩
    have hΛeq : Λ = Pᵀ * A * P := by
      calc Λ = (Pᵀ * B * P) * Λ := by rw [hP, Matrix.one_mul]
        _ = Pᵀ * (B * P * Λ) := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * A * P := by rw [← hAP, Matrix.mul_assoc]
    have hAT : Aᵀ = A := by
      simpa [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    have hΛsymm : Λᵀ = Λ := by
      rw [hΛeq, transpose_mul, transpose_mul, transpose_transpose, hAT, Matrix.mul_assoc]
    have h2 : (2 : ℝ) • (A * P) = B * P * (Λ + Λᵀ) := by
      rw [hΛsymm, ← two_smul ℝ Λ, Matrix.mul_smul, hAP]
    obtain ⟨Q, lam, hQ⟩ := genTrace_kkt_iff_exists_unitary_genEigen.mp ⟨Λ, h2⟩
    have hPQB := genOrthonormalCols_mul_unitary hP Q
    have hdiag : (P * (Q : Matrix κ κ ℝ))ᵀ * A * (P * (Q : Matrix κ κ ℝ)) = diagonal lam := by
      calc (P * (Q : Matrix κ κ ℝ))ᵀ * A * (P * (Q : Matrix κ κ ℝ))
          = ((P * (Q : Matrix κ κ ℝ))ᵀ * B * (P * (Q : Matrix κ κ ℝ))) * diagonal lam := by
            rw [Matrix.mul_assoc, hQ]; simp only [Matrix.mul_assoc]
        _ = diagonal lam := by rw [hPQB, Matrix.one_mul]
    have htr : (Pᵀ * A * P).trace = ∑ r : κ, lam r := by
      rw [← trace_transpose_mul_unitary A P Q, hdiag, Matrix.trace_diagonal]
    exact ⟨Q, lam, hPQB, hQ, hdiag, htr⟩
  · rintro ⟨Q, lam, -, hQ, -, -⟩
    obtain ⟨Λ, h2⟩ := genTrace_kkt_iff_exists_unitary_genEigen.mpr ⟨Q, lam, hQ⟩
    refine ⟨((1 : ℝ) / 2) • (Λ + Λᵀ), ?_⟩
    have hsm := congrArg (((1 : ℝ) / 2) • ·) h2
    rw [smul_smul] at hsm
    norm_num at hsm
    rw [← Matrix.mul_smul] at hsm
    simpa only [one_div] using hsm

end KKTStationarity

/-! ### 3. Positive-Definite Affine-Hyperplane Quadratic Minimization -/

section AffineQuadMin

/-- For a positive-definite real matrix `G` and nonzero `u : ι → ℝ`, `u ⬝ᵥ G⁻¹ *ᵥ u > 0`. -/
theorem PosDef.dotProduct_inv_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ G⁻¹ *ᵥ u := by
  simpa using hG.inv.dotProduct_mulVec_pos hu

/-- Closed-form minimizer `(u ⬝ᵥ G⁻¹ *ᵥ u)⁻¹ • (G⁻¹ *ᵥ u)` of `w ↦ w ⬝ᵥ G *ᵥ w` over the affine
hyperplane `u ⬝ᵥ w = 1`. -/
noncomputable def affineQuadMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  (u ⬝ᵥ G⁻¹ *ᵥ u)⁻¹ • (G⁻¹ *ᵥ u)

/-- Definitional expansion of `Matrix.affineQuadMinimizer`. -/
theorem affineQuadMinimizer_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (u : ι → ℝ) :
    affineQuadMinimizer G u = (u ⬝ᵥ G⁻¹ *ᵥ u)⁻¹ • (G⁻¹ *ᵥ u) := by rfl

/-- For positive-definite `G` and nonzero `u`, `Matrix.affineQuadMinimizer G u` lies on the affine
hyperplane `u ⬝ᵥ w = 1`. -/
theorem dotProduct_affineQuadMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u : ι → ℝ} (hu : u ≠ 0) :
    u ⬝ᵥ affineQuadMinimizer G u = 1 := by
  rw [affineQuadMinimizer_def, dotProduct_smul, smul_eq_mul,
    inv_mul_cancel₀ (hG.dotProduct_inv_mulVec_pos hu).ne']

/-- Stationarity equation `G *ᵥ affineQuadMinimizer G u = (u ⬝ᵥ G⁻¹ *ᵥ u)⁻¹ • u` for
positive-definite `G`. -/
theorem mulVec_affineQuadMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (u : ι → ℝ) :
    G *ᵥ affineQuadMinimizer G u = (u ⬝ᵥ G⁻¹ *ᵥ u)⁻¹ • u := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  rw [affineQuadMinimizer_def, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv G hdet,
    one_mulVec]

private lemma affineQuad_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u w : ι → ℝ} (hu : u ≠ 0) (hw : u ⬝ᵥ w = 1) :
    w ⬝ᵥ (G *ᵥ w) =
      affineQuadMinimizer G u ⬝ᵥ (G *ᵥ affineQuadMinimizer G u) +
        (w - affineQuadMinimizer G u) ⬝ᵥ (G *ᵥ (w - affineQuadMinimizer G u)) := by
  let w0 := affineQuadMinimizer G u
  let δ := w - w0
  have hw_eq : w = w0 + δ := by simp [δ]
  have hδ1 : u ⬝ᵥ δ = 0 := by
    rw [dotProduct_sub, hw, dotProduct_affineQuadMinimizer hG hu, sub_self]
  have hcross1 : δ ⬝ᵥ (G *ᵥ w0) = 0 := by
    rw [mulVec_affineQuadMinimizer hG u, dotProduct_smul, smul_eq_mul, dotProduct_comm δ, hδ1,
      mul_zero]
  have hGT : Gᵀ = G := by
    simpa [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian
  have hcross2 : w0 ⬝ᵥ (G *ᵥ δ) = 0 := by rw [dotProduct_mulVec_symm hGT, hcross1]
  conv_lhs => rw [hw_eq]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2]; ring

/-- **Global optimality on the affine hyperplane.** For positive-definite `G`, nonzero `u`, and
any `w` with `u ⬝ᵥ w = 1`, `affineQuadMinimizer G u` minimizes `w ↦ w ⬝ᵥ G *ᵥ w`. -/
theorem affineQuadMinimizer_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u w : ι → ℝ} (hu : u ≠ 0) (hw : u ⬝ᵥ w = 1) :
    affineQuadMinimizer G u ⬝ᵥ (G *ᵥ affineQuadMinimizer G u) ≤ w ⬝ᵥ (G *ᵥ w) := by
  rw [affineQuad_expand hG hu hw]
  have hnn : 0 ≤ (w - affineQuadMinimizer G u) ⬝ᵥ (G *ᵥ (w - affineQuadMinimizer G u)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (w - affineQuadMinimizer G u)
  linarith

/-- **Uniqueness of the affine quadratic minimizer.** A feasible `w` (`u ⬝ᵥ w = 1`) attains the
minimum quadratic value for positive-definite `G` and nonzero `u` if and only if
`w = affineQuadMinimizer G u`. -/
theorem affineQuadMinimizer_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u w : ι → ℝ} (hu : u ≠ 0) (hw : u ⬝ᵥ w = 1) :
    w ⬝ᵥ (G *ᵥ w) = affineQuadMinimizer G u ⬝ᵥ (G *ᵥ affineQuadMinimizer G u) ↔
      w = affineQuadMinimizer G u := by
  constructor
  · intro heq; rw [affineQuad_expand hG hu hw] at heq
    by_contra hne
    have hpos : 0 < (w - affineQuadMinimizer G u) ⬝ᵥ (G *ᵥ (w - affineQuadMinimizer G u)) := by
      simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl; rfl

/-- **KKT characterization of the affine quadratic minimizer.** For positive-definite `G` and
nonzero `u`, `w` satisfies `u ⬝ᵥ w = 1` and `G *ᵥ w = λ • u` for some `λ ∈ ℝ` if and only if
`w = affineQuadMinimizer G u`. -/
theorem affineQuadMinimizer_kkt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {u : ι → ℝ} (hu : u ≠ 0) (w : ι → ℝ) :
    (u ⬝ᵥ w = 1 ∧ ∃ lam : ℝ, G *ᵥ w = lam • u) ↔ w = affineQuadMinimizer G u := by
  constructor
  · rintro ⟨hw1, lam, hGw⟩
    have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    have hw : w = lam • (G⁻¹ *ᵥ u) := by
      have h := congrArg (G⁻¹ *ᵥ ·) hGw
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, one_mulVec, mulVec_smul] at h; exact h
    have hlam : lam * (u ⬝ᵥ G⁻¹ *ᵥ u) = 1 := by
      have h := congrArg (u ⬝ᵥ ·) hw
      rw [hw1, dotProduct_smul, smul_eq_mul] at h; exact h.symm
    rw [hw, eq_inv_of_mul_eq_one_left hlam, affineQuadMinimizer_def]
  · rintro rfl
    exact ⟨dotProduct_affineQuadMinimizer hG hu, _, mulVec_affineQuadMinimizer hG u⟩

end AffineQuadMin

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma onesFinTwo_ne_zero : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := by
  intro h; have h0 := congr_fun h 0; simp at h0

/-- Concrete non-diagonal `2 × 2` symmetric positive-definite witness `[[2, 1], [1, 2]]`. -/
def symmTwoWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional expansion of `Matrix.symmTwoWitness`. -/
theorem symmTwoWitness_def :
    symmTwoWitness = Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1 := by rfl

/-- Entrywise evaluation of `Matrix.symmTwoWitness`. -/
@[simp, grind =]
theorem symmTwoWitness_apply (i j : Fin 2) :
    symmTwoWitness i j = if i = j then 2 else 1 := by rfl

/-- `Matrix.symmTwoWitness` is positive definite. -/
theorem posDef_symmTwoWitness : symmTwoWitness.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hsum : star x ⬝ᵥ symmTwoWitness *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hsum]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]

/-- Exact affine quadratic minimizer of `Matrix.symmTwoWitness` along `(1, 1)`: `(1/2, 1/2)`. -/
theorem affineQuadMinimizer_symmTwoWitness :
    affineQuadMinimizer symmTwoWitness (fun _ ↦ 1) = fun _ ↦ (1 : ℝ) / 2 := by
  symm
  refine (affineQuadMinimizer_kkt_iff posDef_symmTwoWitness onesFinTwo_ne_zero _).mp
    ⟨?_, (3 : ℝ) / 2, ?_⟩
  · simp [dotProduct]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Sharp quadratic lower bound `3 / 2 ≤ w ⬝ᵥ symmTwoWitness *ᵥ w` for every `w` with
`(1, 1) ⬝ᵥ w = 1`. -/
theorem symmTwoWitness_quad_lower_bound {w : Fin 2 → ℝ}
    (hw : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ w = 1) :
    (3 : ℝ) / 2 ≤ w ⬝ᵥ symmTwoWitness *ᵥ w := by
  have h := affineQuadMinimizer_le posDef_symmTwoWitness onesFinTwo_ne_zero hw
  rw [affineQuadMinimizer_symmTwoWitness] at h
  have hval : (fun _ : Fin 2 ↦ (1 : ℝ) / 2) ⬝ᵥ
      symmTwoWitness *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ) / 2) = (3 : ℝ) / 2 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  linarith

/-- Concrete non-diagonal `2 × 2` real symmetric matrix `[[2, -1], [-1, 2]]`. -/
def symmTwoAntiWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Definitional expansion of `Matrix.symmTwoAntiWitness`. -/
theorem symmTwoAntiWitness_def :
    symmTwoAntiWitness = Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1 := by rfl

/-- Entrywise evaluation of `Matrix.symmTwoAntiWitness`. -/
@[simp, grind =]
theorem symmTwoAntiWitness_apply (i j : Fin 2) :
    symmTwoAntiWitness i j = if i = j then 2 else -1 := by rfl

/-- `Matrix.symmTwoAntiWitness` is Hermitian. -/
theorem isHermitian_symmTwoAntiWitness : symmTwoAntiWitness.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The smallest generalized eigenvalue of `(symmTwoAntiWitness, symmTwoWitness)` is `1 / 3`. -/
theorem genEigenvaluesInc_symmTwoAntiWitness_symmTwoWitness_zero :
    (PaperLib.Matrix.IsHermitian.invSqrtMul isHermitian_symmTwoAntiWitness
      (B := symmTwoWitness)).eigenvaluesInc ⟨0, by simp⟩ = (1 : ℝ) / 3 := by
  let A := symmTwoAntiWitness
  let B := symmTwoWitness
  let hB := posDef_symmTwoWitness
  let S := CFC.sqrt B
  have hSsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hST : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  let p0 : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 6)⁻¹
  let p1 : Fin 2 → ℝ := ![ (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹ ]
  have hp0_eig : A *ᵥ p0 = ((1 : ℝ) / 3) • (B *ᵥ p0) := by
    ext i; fin_cases i <;> simp [A, B, p0, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hp1_eig : A *ᵥ p1 = (3 : ℝ) • (B *ᵥ p1) := by
    ext i; fin_cases i <;> simp [A, B, p1, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hBinner : ∀ x y : Fin 2 → ℝ,
      ⟪WithLp.toLp 2 (S *ᵥ x), WithLp.toLp 2 (S *ᵥ y)⟫_ℝ = x ⬝ᵥ (B *ᵥ y) := fun x y ↦ by
    rw [inner_toLp_eq_dotProduct, dotProduct_mulVec_symm hST, mulVec_mulVec, hSsq,
      dotProduct_mulVec_symm (by simpa [IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian)]
  have hp0_norm : p0 ⬝ᵥ (B *ᵥ p0) = 1 := by
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    rw [show p0 ⬝ᵥ (B *ᵥ p0) = 6 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) by
      simp [B, p0, mulVec, dotProduct, Fin.sum_univ_two]; ring, ← mul_inv, h6]; norm_num
  have hp1_norm : p1 ⬝ᵥ (B *ᵥ p1) = 1 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show p1 ⬝ᵥ (B *ᵥ p1) = 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) by
      simp [B, p1, mulVec, dotProduct, Fin.sum_univ_two]; ring, ← mul_inv, h2]; norm_num
  have hp01 : p0 ⬝ᵥ (B *ᵥ p1) = 0 := by simp [B, p0, p1, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hp10 : p1 ⬝ᵥ (B *ᵥ p0) = 0 := by simp [B, p0, p1, mulVec, dotProduct, Fin.sum_univ_two]; ring
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let qVec : Fin 2 → (Fin 2 → ℝ) := ![S *ᵥ p1, S *ᵥ p0]
  let qFun : Fin (Fintype.card (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 (qVec (e k))
  have hqOrth : Orthonormal ℝ qFun := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    obtain ⟨b, rfl⟩ := e.symm.surjective j
    have heq : e.symm a = e.symm b ↔ a = b := e.symm.apply_eq_iff_eq
    simp only [qFun, e.apply_symm_apply, heq]
    fin_cases a <;> fin_cases b <;> dsimp only <;> split_ifs with h
    · exact (hBinner p1 p1).trans hp1_norm
    · exact absurd rfl h
    · exact absurd h (by decide)
    · exact (hBinner p1 p0).trans hp10
    · exact absurd h (by decide)
    · exact (hBinner p0 p1).trans hp01
    · exact (hBinner p0 p0).trans hp0_norm
    · exact absurd rfl h
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range qFun) := by
    have hcard : Fintype.card (Fin (Fintype.card (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [Fintype.card_fin, finrank_euclideanSpace]
    exact (hqOrth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk hqOrth hspan
  let μFin : Fin 2 → ℝ := ![3, (1 : ℝ) / 3]
  have hμFin_anti : Antitone μFin := fun i j hij ↦ by
    change i.val ≤ j.val at hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    all_goals first
      | (norm_num [μFin]; done)
      | omega
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ μFin (e k)
  have hμ_anti : Antitone μ := fun i j hij ↦ hμFin_anti hij
  have hRedEig : ∀ k : Fin (Fintype.card (Fin 2)),
      ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).toEuclideanLin (b k) = (μ k : ℝ) • b k := fun k ↦ by
    obtain ⟨a, rfl⟩ := e.symm.surjective k
    simp only [b, OrthonormalBasis.coe_mk, qFun, μ, e.apply_symm_apply]
    fin_cases a
    · have h1 : ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (S *ᵥ p1) = (3 : ℝ) • (S *ᵥ p1) :=
        (PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec A hB p1 3).mp hp1_eig
      simpa [qVec, μFin, toEuclideanLin_toLp_eq, Matrix.mul_assoc] using
        congrArg (WithLp.toLp 2) h1
    · have h0 : ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (S *ᵥ p0) =
          ((1 : ℝ) / 3) • (S *ᵥ p0) :=
        (PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec A hB p0 ((1 : ℝ) / 3)).mp hp0_eig
      simpa [qVec, μFin, toEuclideanLin_toLp_eq, Matrix.mul_assoc] using
        congrArg (WithLp.toLp 2) h0
  have hspec := (isSymmetric_toEuclideanLin_iff.mpr
    (PaperLib.Matrix.IsHermitian.invSqrtMul isHermitian_symmTwoAntiWitness
      (B := B))).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace b.toBasis hμ_anti hRedEig
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀,
    congr_fun hspec (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev]
  have hrev : e (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev = 1 := Fin.ext rfl
  change μFin (e (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))).rev) = (1 : ℝ) / 3
  rw [hrev]
  simp [μFin]

/-- Concrete generalized trace minimization witness for `(symmTwoAntiWitness, symmTwoWitness)`:
every `P : Matrix (Fin 2) (Fin 1) ℝ` with `Pᵀ * symmTwoWitness * P = 1` satisfies
`1 / 3 ≤ (Pᵀ * symmTwoAntiWitness * P).trace`, and this minimum is attained. -/
theorem genTrace_min_symmTwoAntiWitness_symmTwoWitness :
    (∀ P : Matrix (Fin 2) (Fin 1) ℝ, Pᵀ * symmTwoWitness * P = 1 →
      (1 : ℝ) / 3 ≤ (Pᵀ * symmTwoAntiWitness * P).trace) ∧
    ∃ P : Matrix (Fin 2) (Fin 1) ℝ, Pᵀ * symmTwoWitness * P = 1 ∧
      (Pᵀ * symmTwoAntiWitness * P).trace = (1 : ℝ) / 3 := by
  have h0 := genEigenvaluesInc_symmTwoAntiWitness_symmTwoWitness_zero
  have hcast : ∀ hd : 1 ≤ Fintype.card (Fin 2), Fin.castLE hd (0 : Fin 1) = ⟨0, by simp⟩ :=
    fun _ ↦ Fin.ext rfl
  constructor
  · intro P hP
    have h := sum_genEigenvaluesInc_le_trace_transpose_mul (show 1 ≤ Fintype.card (Fin 2) by simp)
      isHermitian_symmTwoAntiWitness posDef_symmTwoWitness hP
    rw [Fin.sum_univ_one, hcast _, h0] at h
    exact h
  · obtain ⟨P, hP, -, htr⟩ := exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc
      (show 1 ≤ Fintype.card (Fin 2) by simp) isHermitian_symmTwoAntiWitness
      posDef_symmTwoWitness
    rw [Fin.sum_univ_one, hcast _, h0] at htr
    exact ⟨P, hP, htr⟩

end Witnesses

end Matrix
