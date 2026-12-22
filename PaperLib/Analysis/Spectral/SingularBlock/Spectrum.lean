module

public import PaperLib.Analysis.Spectral.SingularBlock.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Singular Cut-Cell Block Matrices: Asymptotic Eigenvalue Perturbation

Asymptotic eigenvalue perturbation theory as $\alpha \to 0^+$ for singular cut-cell block
matrices
\[
  A_\alpha =
  \begin{pmatrix}
    -\alpha^{-p} \Gamma + R_\alpha & B_\alpha \\
    C_\alpha & Q_\alpha
  \end{pmatrix}.
\]

## Main declarations

* `Matrix.SingularBlockFamily.exists_unboundedEigenvalues_tendsto`: under
  `IsAsymptoticCutCell`, `m` eigenvalues `μ α k` satisfy `((α ^ p : ℝ) : ℂ) * μ α k → -γ k`
  for an enumeration `γ` of `S.Gamma.charpoly.roots`, while the remaining `n` eigenvalues remain
  uniformly bounded (`‖z‖ ≤ M₀`).
* `Matrix.SingularBlockFamily.exists_unboundedEigenvalues_sub_isBigO`: when in addition
  `Matrix.IsDiagonalizable S.Gamma` and `(fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))`,
  the unbounded eigenvalue branches satisfy
  `(fun α : ℝ ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * γ k) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))`.
* `Matrix.SingularBlockFamily.unboundedSubspace`: the Riesz invariant subspace outside the disk
  `‖z‖ < r * α ^ (-p)`, together with shared asymptotic scaling helpers `scaledMat`,
  `scaledMat_def`, `complex_rpow_mul_neg_rpow`, `norm_complex_rpow`, and
  `det_add_ne_zero_and_norm_inv_le`.

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Metric Polynomial Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Matrix.SingularBlockFamily

section InternalScaling

private lemma complex_rpow_mul_rpow {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    ((α ^ a : ℝ) : ℂ) * ((α ^ b : ℝ) : ℂ) = ((α ^ (a + b) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add hα]

/-- Multiplicative cancellation `α^a * α^(-a) = 1` in `ℂ` for `α > 0`. -/
lemma complex_rpow_mul_neg_rpow {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ((α ^ a : ℝ) : ℂ) * ((α ^ (-a) : ℝ) : ℂ) = 1 := by
  rw [complex_rpow_mul_rpow hα, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]

private lemma complex_neg_rpow_mul_rpow {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ((α ^ (-a) : ℝ) : ℂ) * ((α ^ a : ℝ) : ℂ) = 1 := by
  rw [complex_rpow_mul_rpow hα, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]

/-- Norm of the real power `((α ^ a : ℝ) : ℂ)` for `α > 0`. -/
lemma norm_complex_rpow {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ‖((α ^ a : ℝ) : ℂ)‖ = α ^ a := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα.le a)]

/-- Rescaled matrix `((α ^ p : ℝ) : ℂ) • S.matrix α` used to analyze the unbounded spectrum. -/
def scaledMat {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  ((α ^ p : ℝ) : ℂ) • S.matrix α

/-- Definitional expansion of `Matrix.SingularBlockFamily.scaledMat`. -/
@[simp]
lemma scaledMat_def {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    scaledMat S α = ((α ^ p : ℝ) : ℂ) • S.matrix α :=
  rfl

private def diagScale {m n : ℕ} (p α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
    0 (((α ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))

@[simp]
private lemma diagScale_def {m n : ℕ} (p α : ℝ) :
    diagScale (m := m) (n := n) p α =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
        0 (((α ^ (p / 2) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  rfl

private def diagScaleInv {m n : ℕ} (p α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
    0 (((α ^ (-(p / 2)) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))

@[simp]
private lemma diagScaleInv_def {m n : ℕ} (p α : ℝ) :
    diagScaleInv (m := m) (n := n) p α =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
        0 (((α ^ (-(p / 2)) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  rfl

private def balancedMat {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks
    (-S.Gamma + ((α ^ p : ℝ) : ℂ) • S.R α)
    (((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α)
    (((α ^ (p / 2) : ℝ) : ℂ) • S.C α)
    (((α ^ p : ℝ) : ℂ) • S.Q α)

@[simp]
private lemma balancedMat_def {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    balancedMat S α =
      Matrix.fromBlocks
        (-S.Gamma + ((α ^ p : ℝ) : ℂ) • S.R α)
        (((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α)
        (((α ^ (p / 2) : ℝ) : ℂ) • S.C α)
        (((α ^ p : ℝ) : ℂ) • S.Q α) :=
  rfl

private def diagApproxMat {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (-S.Gamma + ((α ^ p : ℝ) : ℂ) • S.R α)
    (0 : Matrix (Fin m) (Fin n) ℂ) 0 (((α ^ p : ℝ) : ℂ) • S.Q α)

@[simp]
private lemma diagApproxMat_def {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p) (α : ℝ) :
    diagApproxMat S α =
      Matrix.fromBlocks (-S.Gamma + ((α ^ p : ℝ) : ℂ) • S.R α)
        (0 : Matrix (Fin m) (Fin n) ℂ) 0 (((α ^ p : ℝ) : ℂ) • S.Q α) :=
  rfl

private def limitMat {m n : ℕ} (Gamma : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (-Gamma) (0 : Matrix (Fin m) (Fin n) ℂ)
    0 (0 : Matrix (Fin n) (Fin n) ℂ)

@[simp]
private lemma limitMat_def {m n : ℕ} (Gamma : Matrix (Fin m) (Fin m) ℂ) :
    limitMat (n := n) Gamma =
      Matrix.fromBlocks (-Gamma) (0 : Matrix (Fin m) (Fin n) ℂ)
        0 (0 : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

private lemma diagScale_mul_inv {m n : ℕ} {p α : ℝ} (hα : 0 < α) :
    diagScale (m := m) (n := n) p α * diagScaleInv p α = 1 ∧
      diagScaleInv (m := m) (n := n) p α * diagScale p α = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [diagScale, diagScaleInv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_one, Matrix.mul_smul, smul_smul, smul_zero]
    rw [complex_neg_rpow_mul_rpow hα, one_smul, Matrix.fromBlocks_one]
  · simp only [diagScale, diagScaleInv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_one, Matrix.mul_smul, smul_smul, smul_zero]
    rw [complex_rpow_mul_neg_rpow hα, one_smul, Matrix.fromBlocks_one]

private lemma scaledMat_eq_conj {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p)
    {α : ℝ} (hα : 0 < α) :
    scaledMat S α = diagScale p α * balancedMat S α * diagScaleInv p α := by
  rw [scaledMat, S.matrix_def, Matrix.fromBlocks_smul]
  simp only [diagScale, balancedMat, diagScaleInv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_zero]
  have h11 : ((α ^ p : ℝ) : ℂ) * -((α ^ (-p) : ℝ) : ℂ) = -1 := by
    rw [mul_neg, complex_rpow_mul_neg_rpow hα]
  have h12 : ((α ^ (-(p / 2)) : ℝ) : ℂ) * ((α ^ (3 * p / 2) : ℝ) : ℂ) = ((α ^ p : ℝ) : ℂ) := by
    rw [complex_rpow_mul_rpow hα]; congr 2; ring
  have h21 : ((α ^ (p / 2) : ℝ) : ℂ) * ((α ^ (p / 2) : ℝ) : ℂ) = ((α ^ p : ℝ) : ℂ) := by
    rw [complex_rpow_mul_rpow hα]; congr 2; ring
  have h22 : ((α ^ (-(p / 2)) : ℝ) : ℂ) * (((α ^ p : ℝ) : ℂ) * ((α ^ (p / 2) : ℝ) : ℂ)) =
      ((α ^ p : ℝ) : ℂ) := by
    rw [complex_rpow_mul_rpow hα, complex_rpow_mul_rpow hα]; congr 2; ring
  rw [h11, neg_one_smul, h12, h21, h22]

private lemma isBigO_rpow_smul {r s : ℕ} (M : ℝ → Matrix (Fin r) (Fin s) ℂ) {q t : ℝ}
    (hM : (fun α : ℝ ↦ ‖M α‖) =O[𝓝[>] 0] (fun α ↦ α ^ t)) :
    (fun α : ℝ ↦ ‖((α ^ q : ℝ) : ℂ) • M α‖) =O[𝓝[>] 0] (fun α ↦ α ^ (q + t)) := by
  obtain ⟨C, hC⟩ := hM.bound
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with α (hα : 0 < α) hMα
  rw [norm_smul, norm_complex_rpow hα, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα.le _)
    (norm_nonneg _)), Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)] at hMα
  have hM' : ‖M α‖ ≤ max C 0 * α ^ t :=
    hMα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le _))
  calc α ^ q * ‖M α‖ ≤ α ^ q * (max C 0 * α ^ t) :=
        mul_le_mul_of_nonneg_left hM' (Real.rpow_nonneg hα.le _)
    _ = max C 0 * (α ^ q * α ^ t) := by ring
    _ = max C 0 * α ^ (q + t) := by rw [← Real.rpow_add hα]

private lemma isBigO_norm_one_iff_rpow_zero (f : ℝ → ℝ) :
    f =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ↔ f =O[𝓝[>] 0] (fun α ↦ α ^ (0 : ℝ)) := by
  simp

private lemma tendsto_balancedMat {m n : ℕ} {p : ℝ} {S : SingularBlockFamily m n p}
    (hS : S.IsAsymptoticCutCell) :
    Filter.Tendsto (balancedMat S) (𝓝[>] 0) (𝓝 (limitMat S.Gamma)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α‖) (𝓝[>] 0) (𝓝 0) :=
    ((isBigO_rpow_smul S.B hS.isBigO_B).congr_right fun α ↦ by
      rw [show 3 * p / 2 + -p = p / 2 by ring]).trans_tendsto
      (TauCeti.tendsto_rpow_nhdsGT_zero (half_pos hS.p_pos))
  have hC : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ (p / 2) : ℝ) : ℂ) • S.C α‖) (𝓝[>] 0) (𝓝 0) :=
    ((isBigO_rpow_smul S.C ((isBigO_norm_one_iff_rpow_zero _).mp hS.isBigO_C)).congr_right
      fun α ↦ by rw [add_zero]).trans_tendsto (TauCeti.tendsto_rpow_nhdsGT_zero (half_pos hS.p_pos))
  have hQ : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.Q α‖) (𝓝[>] 0) (𝓝 0) :=
    ((isBigO_rpow_smul S.Q ((isBigO_norm_one_iff_rpow_zero _).mp hS.isBigO_Q)).congr_right
      fun α ↦ by rw [add_zero]).trans_tendsto (TauCeti.tendsto_rpow_nhdsGT_zero hS.p_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.R α‖ +
      ‖((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α‖ +
      ‖((α ^ (p / 2) : ℝ) : ℂ) • S.C α‖ +
      ‖((α ^ p : ℝ) : ℂ) • S.Q α‖)
    (Eventually.of_forall fun α ↦ ?_) ?_
  · have hsub : balancedMat S α - limitMat S.Gamma =
        Matrix.fromBlocks (((α ^ p : ℝ) : ℂ) • S.R α) (((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α)
          (((α ^ (p / 2) : ℝ) : ℂ) • S.C α) (((α ^ p : ℝ) : ℂ) • S.Q α) := by
      ext (i | i) (j | j) <;> simp [balancedMat, limitMat, add_comm]
    rw [hsub]
    exact l2_opNorm_fromBlocks_le _ _ _ _
  · simpa using ((hS.tendsto_R.add hB).add hC).add hQ

private lemma tendsto_diagApproxMat {m n : ℕ} {p : ℝ} {S : SingularBlockFamily m n p}
    (hS : S.IsAsymptoticCutCell) :
    Filter.Tendsto (diagApproxMat S) (𝓝[>] 0) (𝓝 (limitMat S.Gamma)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hQ : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.Q α‖) (𝓝[>] 0) (𝓝 0) :=
    ((isBigO_rpow_smul S.Q ((isBigO_norm_one_iff_rpow_zero _).mp hS.isBigO_Q)).congr_right
      fun α ↦ by rw [add_zero]).trans_tendsto (TauCeti.tendsto_rpow_nhdsGT_zero hS.p_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) • S.R α‖ + ‖((α ^ p : ℝ) : ℂ) • S.Q α‖)
    (Eventually.of_forall fun α ↦ ?_) ?_
  · have hsub : diagApproxMat S α - limitMat S.Gamma =
        Matrix.fromBlocks (((α ^ p : ℝ) : ℂ) • S.R α) (0 : Matrix (Fin m) (Fin n) ℂ)
          0 (((α ^ p : ℝ) : ℂ) • S.Q α) := by
      ext (i | i) (j | j) <;> simp [diagApproxMat, limitMat, add_comm]
    rw [hsub]
    simpa using l2_opNorm_fromBlocks_le (((α ^ p : ℝ) : ℂ) • S.R α)
      (0 : Matrix (Fin m) (Fin n) ℂ) 0 (((α ^ p : ℝ) : ℂ) • S.Q α)
  · simpa using hS.tendsto_R.add hQ

private lemma isBigO_balancedMat_sub_diagApproxMat {m n : ℕ} {p : ℝ}
    {S : SingularBlockFamily m n p} (hS : S.IsAsymptoticCutCell) :
    (fun α : ℝ ↦ ‖balancedMat S α - diagApproxMat S α‖) =O[𝓝[>] 0] (fun α ↦ α ^ (p / 2)) := by
  have hB : (fun α : ℝ ↦ ‖((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α‖) =O[𝓝[>] 0]
      (fun α ↦ α ^ (p / 2)) :=
    (isBigO_rpow_smul S.B hS.isBigO_B).congr_right fun α ↦ by
      rw [show 3 * p / 2 + -p = p / 2 by ring]
  have hC : (fun α : ℝ ↦ ‖((α ^ (p / 2) : ℝ) : ℂ) • S.C α‖) =O[𝓝[>] 0]
      (fun α ↦ α ^ (p / 2)) :=
    (isBigO_rpow_smul S.C ((isBigO_norm_one_iff_rpow_zero _).mp hS.isBigO_C)).congr_right
      fun α ↦ by rw [add_zero]
  obtain ⟨CB, hCB⟩ := hB.bound
  obtain ⟨CC, hCC⟩ := hC.bound
  refine Asymptotics.isBigO_iff.mpr ⟨max CB 0 + max CC 0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hCB, hCC] with α (hα : 0 < α) hBα hCα
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)]
  simp only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)]
    at hBα hCα
  have hsub : balancedMat S α - diagApproxMat S α =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) (((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α)
        (((α ^ (p / 2) : ℝ) : ℂ) • S.C α) (0 : Matrix (Fin n) (Fin n) ℂ) := by
    ext (i | i) (j | j) <;> simp [balancedMat, diagApproxMat]
  have h1 : ‖((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α‖ ≤ max CB 0 * α ^ (p / 2) :=
    hBα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le _))
  have h2 : ‖((α ^ (p / 2) : ℝ) : ℂ) • S.C α‖ ≤ max CC 0 * α ^ (p / 2) :=
    hCα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le _))
  calc ‖balancedMat S α - diagApproxMat S α‖
      ≤ ‖(0 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖((α ^ (3 * p / 2) : ℝ) : ℂ) • S.B α‖ +
          ‖((α ^ (p / 2) : ℝ) : ℂ) • S.C α‖ + ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ := by
        rw [hsub]; exact l2_opNorm_fromBlocks_le _ _ _ _
    _ ≤ (max CB 0 + max CC 0) * α ^ (p / 2) := by
        simp only [norm_zero, zero_add, add_zero]; linarith

/-- Perturbation invertibility and `‖(G + E)⁻¹‖ ≤ 2 * ‖G⁻¹‖` when `‖G⁻¹‖ * ‖E‖ ≤ 1 / 2`. -/
lemma det_add_ne_zero_and_norm_inv_le {m : ℕ} (G E : Matrix (Fin m) (Fin m) ℂ)
    (hG : G.det ≠ 0) (hGE : ‖G⁻¹‖ * ‖E‖ ≤ 1 / 2) :
    (G + E).det ≠ 0 ∧ ‖(G + E)⁻¹‖ ≤ 2 * ‖G⁻¹‖ := by
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG)
  have hGE_norm : ‖-G⁻¹ * E‖ ≤ 1 / 2 := by
    have hmul : ‖-G⁻¹ * E‖ ≤ ‖G⁻¹‖ * ‖E‖ := by
      simpa [norm_neg] using Matrix.l2_opNorm_mul (-G⁻¹) E
    exact hmul.trans hGE
  let u := Units.oneSub (-G⁻¹ * E) (hGE_norm.trans_lt (by norm_num))
  have hfac : G + E = G * (u : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Units.val_oneSub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG),
      Matrix.one_mul, sub_neg_eq_add]
  have hunit : IsUnit (G + E) := hfac ▸ hG_unit.mul u.isUnit
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero, ?_⟩
  let Y : Matrix (Fin m) (Fin m) ℂ := ((u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : _)
  have hinv_eq : (G + E)⁻¹ = Y * G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin m) (Fin m) ℂ) Y,
      Units.mul_inv, Matrix.one_mul, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)]
  have hY_norm : ‖Y‖ ≤ 2 := by
    have h1 : (1 - (-G⁻¹ * E)) * Y = 1 := by
      simpa [u, Y, Units.val_oneSub] using u.mul_inv
    have h2 : Y = 1 + (-G⁻¹ * E) * Y := by
      rw [Matrix.sub_mul, Matrix.one_mul] at h1
      exact eq_add_of_sub_eq h1
    have h3 : ‖Y‖ ≤ 1 + (1 / 2) * ‖Y‖ := calc
      ‖Y‖ = ‖1 + (-G⁻¹ * E) * Y‖ := congrArg norm h2
      _ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖(-G⁻¹ * E) * Y‖ := norm_add_le _ _
      _ ≤ 1 + ‖-G⁻¹ * E‖ * ‖Y‖ := add_le_add Matrix.l2_opNorm_one_le (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 + (1 / 2) * ‖Y‖ := by gcongr
    linarith
  calc ‖(G + E)⁻¹‖ = ‖Y * G⁻¹‖ := congrArg norm hinv_eq
    _ ≤ ‖Y‖ * ‖G⁻¹‖ := Matrix.l2_opNorm_mul Y G⁻¹
    _ ≤ 2 * ‖G⁻¹‖ := mul_le_mul_of_nonneg_right hY_norm (norm_nonneg _)

private lemma det_scalar_sub_ne_zero_and_norm_inv_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    {M_Q : ℝ} (hM_Q : 0 ≤ M_Q) (hQ : ‖Q‖ ≤ M_Q) {z : ℂ} (hz : 2 * M_Q + 2 ≤ ‖z‖) :
    (Matrix.scalar (Fin n) z - Q).det ≠ 0 ∧ ‖(Matrix.scalar (Fin n) z - Q)⁻¹‖ ≤ 2 / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have h1_det : (1 : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by simp
  have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)⁻¹‖ ≤ 1 := by
    simpa using (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℂ))
  have hGE : ‖(1 : Matrix (Fin n) (Fin n) ℂ)⁻¹‖ * ‖-z⁻¹ • Q‖ ≤ 1 / 2 := by
    have hle1 : ‖-z⁻¹ • Q‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_neg, norm_inv]
      calc ‖z‖⁻¹ * ‖Q‖ ≤ ‖z‖⁻¹ * M_Q := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ ≤ (2 * M_Q + 2)⁻¹ * M_Q :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hz) hM_Q
        _ ≤ 1 / 2 := by
            rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    calc ‖(1 : Matrix (Fin n) (Fin n) ℂ)⁻¹‖ * ‖-z⁻¹ • Q‖
        ≤ 1 * (1 / 2) := mul_le_mul hnorm1 hle1 (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  obtain ⟨hdet1, hinv1⟩ := det_add_ne_zero_and_norm_inv_le (1 : Matrix (Fin n) (Fin n) ℂ)
    (-z⁻¹ • Q) h1_det hGE
  have hfac : Matrix.scalar (Fin n) z - Q = z • ((1 : Matrix (Fin n) (Fin n) ℂ) + (-z⁻¹ • Q)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
      calc z - Q i i = z + (-(z * z⁻¹) * Q i i) := by rw [mul_inv_cancel₀ hz_ne]; ring
        _ = z * (1 + -z⁻¹ * Q i i) := by ring
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij, smul_eq_mul, zero_add,
        zero_sub]
      calc -Q i j = -((z * z⁻¹) * Q i j) := by rw [mul_inv_cancel₀ hz_ne, one_mul]
        _ = z * (-z⁻¹ * Q i j) := by ring
  have hdet_eq : (Matrix.scalar (Fin n) z - Q).det =
      z ^ n * ((1 : Matrix (Fin n) (Fin n) ℂ) + (-z⁻¹ • Q)).det := by
    rw [hfac, Matrix.det_smul, Fintype.card_fin]
  refine ⟨hdet_eq ▸ mul_ne_zero (pow_ne_zero n hz_ne) hdet1, ?_⟩
  have hinv_eq : (Matrix.scalar (Fin n) z - Q)⁻¹ =
      z⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℂ) + (-z⁻¹ • Q))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1)]
  rw [hinv_eq, norm_smul, norm_inv]
  calc ‖z‖⁻¹ * ‖((1 : Matrix (Fin n) (Fin n) ℂ) + (-z⁻¹ • Q))⁻¹‖
      ≤ ‖z‖⁻¹ * (2 * ‖(1 : Matrix (Fin n) (Fin n) ℂ)⁻¹‖) :=
        mul_le_mul_of_nonneg_left hinv1 (by positivity)
    _ ≤ ‖z‖⁻¹ * (2 * 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 / ‖z‖ := by rw [mul_one, inv_mul_eq_div]

private lemma charpoly_limitMat {m n : ℕ} (Gamma : Matrix (Fin m) (Fin m) ℂ) :
    (limitMat (n := n) Gamma).charpoly = (-Gamma).charpoly * X ^ n := by
  rw [limitMat, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin]

private lemma roots_charpoly_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    (c • M).charpoly.roots = M.charpoly.roots.map (c * ·) := by
  let Q : ℂ[X] := ((M.charpoly.roots.map (c * ·)).map (fun a ↦ X - Polynomial.C a)).prod
  have hdeg : M.charpoly.roots.card = Fintype.card ι := by
    rw [(IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim]
  have hQ_eq : Q = (c • M).charpoly := by
    refine Polynomial.funext fun w ↦ ?_
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hfac : (M.charpoly.roots.map fun x ↦ w - c * x) =
        M.charpoly.roots.map fun x ↦ c * (c⁻¹ * w - x) :=
      Multiset.map_congr rfl fun x _ ↦ by field_simp
    have hsub : (M.charpoly.roots.map fun x ↦ c⁻¹ * w - x).prod =
        ((M.charpoly.roots.map fun a ↦ X - Polynomial.C a).prod).eval (c⁻¹ * w) := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    rw [Multiset.map_map]
    change (M.charpoly.roots.map fun x ↦ w - c * x).prod = _
    have hsplit_prod := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits M.charpoly)
    rw [M.charpoly_monic.leadingCoeff, map_one, one_mul] at hsplit_prod
    have hdet_mul : c ^ Fintype.card ι * ((Matrix.scalar ι) (c⁻¹ * w) - M).det =
        (c • ((Matrix.scalar ι) (c⁻¹ * w) - M)).det := by
      rw [Matrix.det_smul]
    rw [hfac, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hdeg,
      hsub, ← hsplit_prod, Matrix.eval_charpoly, Matrix.eval_charpoly, hdet_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [mul_sub, mul_inv_cancel_left₀ hc]
    · simp [hij]
  rw [← hQ_eq]
  exact Polynomial.roots_multiset_prod_X_sub_C _

private lemma charpoly_scaledMat_eq_balancedMat {m n : ℕ} {p : ℝ}
    (S : SingularBlockFamily m n p) {α : ℝ} (hα : 0 < α) :
    (scaledMat S α).charpoly = (balancedMat S α).charpoly := by
  rw [scaledMat_eq_conj S hα, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    (diagScale_mul_inv hα).2, Matrix.one_mul]

private lemma continuous_charpoly_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ℕ) :
    Continuous (fun M : Matrix ι ι ℂ ↦ M.charpoly.coeff i) := by
  have hentry : ∀ k j : ι, Continuous (fun M : Matrix ι ι ℂ ↦ M k j) := fun k j ↦ by
    rw [Metric.continuous_iff]
    intro M ε hε
    exact ⟨ε, hε, fun M' hM' ↦ by
      rw [dist_eq_norm]
      exact (Matrix.norm_apply_le_l2_opNorm (M' - M) k j).trans_lt
        (by simpa [dist_eq_norm] using hM')⟩
  have hsmul : ∀ (u : ℤˣ) (p : ℂ[X]), (u • p).coeff i = ((u : ℤ) : ℂ) * p.coeff i := fun u p ↦ by
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
  have hcoeff : ∀ M : Matrix ι ι ℂ, M.charpoly.coeff i =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ s : Finset ι, (∏ k ∈ s, (if σ k = k then X else (0 : ℂ[X]))).coeff i *
          ∏ k ∈ Finset.univ \ s, (-M (σ k) k) := fun M ↦ by
    let A : ι → ι → ℂ := fun a b ↦ M a b
    let N : ι → ι → ℂ[X] := fun a b ↦ (if a = b then X else 0) - Polynomial.C (A a b)
    have hM_eq : M.charmatrix = Matrix.of N := by
      ext a b
      by_cases hab : a = b <;> simp [N, A, hab]
    change M.charmatrix.det.coeff i =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ s : Finset ι, (∏ k ∈ s, (if σ k = k then X else (0 : ℂ[X]))).coeff i *
          ∏ k ∈ Finset.univ \ s, (-A (σ k) k)
    rw [hM_eq, Matrix.det_apply]
    simp only [Matrix.of_apply]
    rw [← Polynomial.lcoeff_apply (R := ℂ), map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hsmul]
    congr 1
    have hprod : (∏ k : ι, N (σ k) k) =
        ∑ s : Finset ι, (∏ k ∈ s, (if σ k = k then X else (0 : ℂ[X]))) *
          Polynomial.C (∏ k ∈ Finset.univ \ s, (-A (σ k) k)) := by
      have hterm : ∀ k : ι, N (σ k) k =
          (if σ k = k then X else (0 : ℂ[X])) + Polynomial.C (-A (σ k) k) := fun k ↦ by
        simp [N, sub_eq_add_neg]
      simp_rw [hterm, Finset.prod_add, map_prod, Finset.powerset_univ]
    rw [hprod, ← Polynomial.lcoeff_apply (R := ℂ), map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Polynomial.coeff_mul_C _ i _
  simp_rw [hcoeff]
  fun_prop

private lemma exists_gamma_min_norm {m : ℕ} (Gamma : Matrix (Fin m) (Fin m) ℂ)
    (hdet : Gamma.det ≠ 0) :
    ∃ dmin : ℝ, 0 < dmin ∧ ∀ γ ∈ Gamma.charpoly.roots, dmin ≤ ‖γ‖ := by
  by_cases hne : Gamma.charpoly.roots.toFinset.Nonempty
  · refine ⟨Gamma.charpoly.roots.toFinset.inf' hne (fun γ ↦ ‖γ‖), ?_, fun γ hγ ↦
      Finset.inf'_le _ (Multiset.mem_toFinset.mpr hγ)⟩
    rw [Finset.lt_inf'_iff]
    intro γ hγ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots Gamma.charpoly_monic.ne_zero,
      Polynomial.IsRoot, Matrix.eval_charpoly] at hγ
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      have h0 : (-Gamma).det = 0 := by simpa using hγ
      rw [Matrix.det_neg] at h0
      exact hdet ((mul_eq_zero.mp h0).resolve_left
        (pow_ne_zero (Fintype.card (Fin m)) (by norm_num)))
    exact norm_pos_iff.mpr hγ0
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun γ hγ ↦ ?_⟩
    have hmem : γ ∈ Gamma.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr hγ
    rw [hne] at hmem
    exact (Finset.notMem_empty γ hmem).elim

private lemma exists_bounded_root_bound {m n : ℕ} {p : ℝ} {S : SingularBlockFamily m n p}
    (hS : S.IsAsymptoticCutCell) :
    ∃ r₀ M₀ : ℝ, 0 < r₀ ∧ 0 < M₀ ∧
      (∀ γ ∈ S.Gamma.charpoly.roots, 2 * r₀ ≤ ‖γ‖) ∧
      ∀ᶠ α in 𝓝[>] 0, ∀ z ∈ (S.matrix α).charpoly.roots,
        ‖((α ^ p : ℝ) : ℂ) * z‖ < r₀ → ‖z‖ ≤ M₀ := by
  let r₁ : ℝ := 1 / (2 * (‖S.Gamma⁻¹‖ + 1))
  have hr₁ : 0 < r₁ := by positivity
  obtain ⟨dmin, hdmin_pos, hdmin_le⟩ := exists_gamma_min_norm S.Gamma hS.det_ne_zero
  let r₀ : ℝ := min (r₁ / 3) (dmin / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (half_pos hdmin_pos)
  have hr₀_le : r₀ ≤ r₁ / 3 := min_le_left _ _
  have hr₀_roots : ∀ γ ∈ S.Gamma.charpoly.roots, 2 * r₀ ≤ ‖γ‖ := fun γ hγ ↦ by
    dsimp only [r₀]
    linarith [hdmin_le γ hγ, min_le_right (r₁ / 3) (dmin / 2)]
  obtain ⟨CB, hCB⟩ := hS.isBigO_B.bound
  obtain ⟨CC, hCC⟩ := hS.isBigO_C.bound
  obtain ⟨CQ, hCQ⟩ := hS.isBigO_Q.bound
  let M_Q : ℝ := max CQ 0
  let C_B : ℝ := max CB 0
  let C_C : ℝ := max CC 0
  let M₀ : ℝ := max (2 * M_Q + 2) (6 * C_B * C_C / r₀ + 1)
  have hM_Q : 0 ≤ M_Q := le_max_right _ _
  have hC_B : 0 ≤ C_B := le_max_right _ _
  have hC_C : 0 ≤ C_C := le_max_right _ _
  have hM₀_pos : 0 < M₀ := by positivity
  refine ⟨r₀, M₀, hr₀_pos, hM₀_pos, hr₀_roots, ?_⟩
  have hR_lt : ∀ᶠ α in 𝓝[>] 0, ‖((α ^ p : ℝ) : ℂ) • S.R α‖ < r₀ :=
    hS.tendsto_R.eventually (gt_mem_nhds hr₀_pos)
  filter_upwards [self_mem_nhdsWithin, hR_lt, hCB, hCC, hCQ] with
    α (hα : 0 < α) hRα hBα hCα hQα z hz hzw
  by_contra! hgt
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)] at hBα
  simp only [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one] at hCα hQα
  have hQ_le : ‖S.Q α‖ ≤ M_Q := hQα.trans (le_max_left _ _)
  have hB_le : ‖S.B α‖ ≤ C_B * α ^ (-p) :=
    hBα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le _))
  have hC_le : ‖S.C α‖ ≤ C_C := hCα.trans (le_max_left _ _)
  obtain ⟨hQ_det, hQ_inv⟩ := det_scalar_sub_ne_zero_and_norm_inv_le (S.Q α) hM_Q hQ_le
    ((le_max_left _ _).trans hgt.le)
  let c : ℂ := ((α ^ p : ℝ) : ℂ)
  let E : Matrix (Fin m) (Fin m) ℂ :=
    (c * z) • 1 - c • S.R α - (c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α
  have hE_norm : ‖E‖ < r₁ := by
    have hterm1 : ‖(c * z) • (1 : Matrix (Fin m) (Fin m) ℂ)‖ < r₀ := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le).trans_lt hzw
    have hterm2 : ‖c • S.R α‖ < r₀ := hRα
    have hterm3 : ‖(c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α‖ < r₀ := by
      have hcB : ‖c • S.B α‖ ≤ C_B := by
        rw [norm_smul, norm_complex_rpow hα]
        calc α ^ p * ‖S.B α‖ ≤ α ^ p * (C_B * α ^ (-p)) :=
              mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg hα.le _)
          _ = C_B * (α ^ p * α ^ (-p)) := by ring
          _ = C_B := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, mul_one]
      have hmul1 : ‖(c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α‖ ≤
          C_B * (2 / ‖z‖) * C_C :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hcB hQ_inv (norm_nonneg _) hC_B))
          hC_le (norm_nonneg _) (by positivity))
      have hlt_z : C_B * (2 / ‖z‖) * C_C < r₀ := by
        have hM₀_gt : 6 * C_B * C_C / r₀ < ‖z‖ := by
          linarith [le_max_right (2 * M_Q + 2) (6 * C_B * C_C / r₀ + 1)]
        have hz_pos : 0 < ‖z‖ := by linarith
        have h1 : 6 * C_B * C_C < ‖z‖ * r₀ := (div_lt_iff₀ hr₀_pos).mp hM₀_gt
        have h2 : C_B * (2 / ‖z‖) * C_C = (2 * C_B * C_C) / ‖z‖ := by ring
        rw [h2, div_lt_iff₀ hz_pos]
        nlinarith
      exact hmul1.trans_lt hlt_z
    have hsub1 : ‖(c * z) • (1 : Matrix (Fin m) (Fin m) ℂ) - c • S.R α‖ ≤
        ‖(c * z) • (1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖c • S.R α‖ := norm_sub_le _ _
    have hsub2 : ‖E‖ ≤ ‖(c * z) • (1 : Matrix (Fin m) (Fin m) ℂ) - c • S.R α‖ +
        ‖(c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α‖ := norm_sub_le _ _
    linarith
  have hGE_le : ‖S.Gamma⁻¹‖ * ‖E‖ ≤ 1 / 2 := by
    have h1 : ‖S.Gamma⁻¹‖ * ‖E‖ ≤ ‖S.Gamma⁻¹‖ * r₁ :=
      mul_le_mul_of_nonneg_left hE_norm.le (norm_nonneg _)
    have h2 : ‖S.Gamma⁻¹‖ * r₁ ≤ 1 / 2 := by
      simp only [r₁, mul_one_div]
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    exact h1.trans h2
  obtain ⟨hGE_det, _⟩ := det_add_ne_zero_and_norm_inv_le S.Gamma E hS.det_ne_zero hGE_le
  have hschur_eq : c • (Matrix.scalar (Fin m) z + ((α ^ (-p) : ℝ) : ℂ) • S.Gamma - S.R α -
      (-S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * (-S.C α)) = S.Gamma + E := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [E, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        smul_eq_mul]
      calc c * (z + ((α ^ (-p) : ℝ) : ℂ) * S.Gamma i i - S.R α i i -
              (S.B α * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i i)
          = (c * ((α ^ (-p) : ℝ) : ℂ)) * S.Gamma i i + (c * z - c * S.R α i i -
              c * (S.B α * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i i) := by ring
        _ = S.Gamma i i + (c * z * 1 - c * S.R α i i -
              ((c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i i) := by
            rw [complex_rpow_mul_neg_rpow hα, one_mul, mul_one, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.smul_apply, smul_eq_mul]
    · simp only [E, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, smul_eq_mul, mul_zero, zero_sub]
      calc c * (0 + ((α ^ (-p) : ℝ) : ℂ) * S.Gamma i j - S.R α i j -
              (S.B α * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i j)
          = (c * ((α ^ (-p) : ℝ) : ℂ)) * S.Gamma i j + (-(c * S.R α i j) -
              c * (S.B α * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i j) := by ring
        _ = S.Gamma i j + (-(c * S.R α i j) -
              ((c • S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * S.C α) i j) := by
            rw [complex_rpow_mul_neg_rpow hα, one_mul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.smul_apply, smul_eq_mul]
  have hschur_det : (Matrix.scalar (Fin m) z + ((α ^ (-p) : ℝ) : ℂ) • S.Gamma - S.R α -
      (-S.B α) * (Matrix.scalar (Fin n) z - S.Q α)⁻¹ * (-S.C α)).det ≠ 0 := by
    intro h0
    have h1 : (S.Gamma + E).det = 0 := by
      rw [← hschur_eq, Matrix.det_smul, h0, mul_zero]
    exact hGE_det h1
  let _ : Invertible (Matrix.scalar (Fin n) z - S.Q α) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hQ_det)
  have hblk : Matrix.scalar (Fin m ⊕ Fin n) z - S.matrix α =
      Matrix.fromBlocks (Matrix.scalar (Fin m) z + ((α ^ (-p) : ℝ) : ℂ) • S.Gamma - S.R α)
        (-S.B α) (-S.C α) (Matrix.scalar (Fin n) z - S.Q α) := by
    rw [S.matrix_def]
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_left_comm, add_comm]
    · simp
    · simp
    · by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
  have hroot := (Polynomial.mem_roots (S.matrix α).charpoly_monic.ne_zero).mp hz
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, hblk, Matrix.det_fromBlocks₂₂,
    invOf_eq_nonsing_inv] at hroot
  exact mul_ne_zero hQ_det hschur_det hroot

private lemma multiset_rel_ofFn {m : ℕ} {R : ℂ → ℂ → Prop} {f : Fin m → ℂ} {U : Multiset ℂ}
    (h : (Multiset.ofList (List.ofFn f)).Rel R U) :
    ∃ ν : Fin m → ℂ, Multiset.ofList (List.ofFn ν) = U ∧ ∀ k : Fin m, R (f k) (ν k) := by
  induction m generalizing U with
  | zero =>
    rw [List.ofFn_zero, Multiset.coe_nil, Multiset.rel_zero_left] at h
    subst h
    exact ⟨Fin.elim0, rfl, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, Multiset.rel_cons_left] at h
    obtain ⟨y, U', hy, hU', hU⟩ := h
    obtain ⟨ν', hν', hR'⟩ := ih hU'
    refine ⟨Fin.cons y ν', ?_, fun k ↦ ?_⟩
    · rw [List.ofFn_cons, ← Multiset.cons_coe, hν', hU]
    · refine Fin.cases hy (fun i ↦ ?_) k
      simpa using hR' i

end InternalScaling

section SpectralTheorems

variable {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p)

/-- **Unbounded spectrum generated by the leading cut-cell block (Theorem 1, general case).**
Under `S.IsAsymptoticCutCell`, for any enumeration `γ : Fin m → ℂ` of `S.Gamma.charpoly.roots`,
there exist a uniform bound `M₀ > 0` and eigenvalue branches `μ : ℝ → Fin m → ℂ` such that
eventually as `α → 0+`, `(S.matrix α).charpoly.roots` splits as
`Multiset.ofList (List.ofFn (μ α)) + ρ_rem` with every root in `ρ_rem` bounded by `‖z‖ ≤ M₀`,
while `((α ^ p : ℝ) : ℂ) * μ α k → -γ k` for every `k : Fin m`. -/
theorem exists_unboundedEigenvalues_tendsto (hS : S.IsAsymptoticCutCell)
    {γ : Fin m → ℂ} (hγ : Multiset.ofList (List.ofFn γ) = S.Gamma.charpoly.roots) :
    ∃ (M₀ : ℝ) (μ : ℝ → Fin m → ℂ), 0 < M₀ ∧
      (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        (S.matrix α).charpoly.roots = Multiset.ofList (List.ofFn (μ α)) + ρ_rem ∧
          ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ∀ k : Fin m,
        Filter.Tendsto (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) * μ α k) (𝓝[>] 0) (𝓝 (-γ k)) := by
  classical
  obtain ⟨r₀, M₀, hr₀_pos, hM₀_pos, hr₀_roots, hbdd_ev⟩ := exists_bounded_root_bound hS
  let F : ℝ → ℂ[X] := fun α ↦
    if 0 < α then (balancedMat S α).charpoly else (limitMat (n := n) S.Gamma).charpoly
  have hF0 : F 0 = (limitMat (n := n) S.Gamma).charpoly := by simp [F]
  have hF_cont : ∀ i ≤ m + n, ContinuousAt (fun α ↦ (F α).coeff i) 0 := fun i _ ↦ by
    have htend : Filter.Tendsto (fun α ↦ (F α).coeff i) (𝓝[>] 0)
        (𝓝 ((limitMat (n := n) S.Gamma).charpoly.coeff i)) := by
      have h1 := ((continuous_charpoly_coeff (ι := Fin m ⊕ Fin n) i).tendsto
        (limitMat (n := n) S.Gamma)).comp (tendsto_balancedMat hS)
      exact h1.congr' (eventually_mem_nhdsWithin.mono fun α (hα : 0 < α) ↦ by
        simp [F, hα])
    rw [ContinuousAt, hF0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds _ hε))
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun α hα_dist ↦ ?_⟩
    by_cases hα : 0 < α
    · exact hδ_ball ⟨hα_dist, hα⟩
    · have hFα : F α = (limitMat (n := n) S.Gamma).charpoly := by simp [F, hα]
      rw [hFα, dist_self]
      exact hε
  have hF_deg : ∀ᶠ α in 𝓝 (0 : ℝ), (F α).degree = (m + n : ℕ) :=
    Eventually.of_forall fun α ↦ by
      by_cases hα : 0 < α
      · simp [F, hα, Matrix.charpoly_degree_eq_dim]
      · simp [F, hα, Matrix.charpoly_degree_eq_dim]
  have hrel_eps : ∀ ε : ℝ, 0 < ε → ∀ᶠ α in 𝓝[>] 0,
      (limitMat (n := n) S.Gamma).charpoly.roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        (scaledMat S α).charpoly.roots := fun ε hε ↦ by
    have hrel :=
      (Polynomial.eventually_rel_roots_norm_sub_lt (K := ℂ) hF_cont hF_deg hε).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin, hrel] with α (hα : 0 < α) hα_rel
    simp only [F, hF0, hα, ↓reduceIte] at hα_rel
    rw [charpoly_scaledMat_eq_balancedMat S hα]
    exact hα_rel
  have hlim_roots : (limitMat (n := n) S.Gamma).charpoly.roots =
      Multiset.ofList (List.ofFn fun k : Fin m ↦ -γ k) + Multiset.replicate n 0 := by
    rw [charpoly_limitMat, Polynomial.roots_mul
      (mul_ne_zero (-S.Gamma).charpoly_monic.ne_zero (pow_ne_zero n X_ne_zero)),
      Polynomial.roots_pow _ n, Polynomial.roots_X, Multiset.nsmul_singleton,
      show -S.Gamma = (-1 : ℂ) • S.Gamma from neg_one_smul ℂ S.Gamma ▸ rfl,
      roots_charpoly_smul S.Gamma (by norm_num), ← hγ]
    congr 1
    change Multiset.ofList (List.map (fun x : ℂ ↦ (-1 : ℂ) * x) (List.ofFn γ)) = _
    rw [List.map_ofFn]
    simp only [Function.comp_def, neg_one_mul]
  let U : ℝ → Multiset ℂ := fun α ↦ (scaledMat S α).charpoly.roots.filter (fun w ↦ r₀ ≤ ‖w‖)
  let V : ℝ → Multiset ℂ := fun α ↦ (scaledMat S α).charpoly.roots.filter (fun w ↦ ‖w‖ < r₀)
  have hUV_add : ∀ α, (scaledMat S α).charpoly.roots = U α + V α := fun α ↦ by
    simpa [U, V, not_le] using (Multiset.filter_add_not (fun w : ℂ ↦ r₀ ≤ ‖w‖)
      (scaledMat S α).charpoly.roots).symm
  have hmatch_eps : ∀ ε : ℝ, 0 < ε → ε ≤ r₀ → ∀ᶠ α in 𝓝[>] 0,
      ∃ ν₀ : Fin m → ℂ, Multiset.ofList (List.ofFn ν₀) = U α ∧
        ∀ k : Fin m, ‖-γ k - ν₀ k‖ < ε := fun ε hε hεr₀ ↦ by
    filter_upwards [hrel_eps ε hε] with α hrel
    rw [hlim_roots] at hrel
    obtain ⟨U₀, V₀, hU₀_rel, hV₀_rel, hsplit⟩ := Multiset.rel_add_left.mp hrel
    obtain ⟨ν₀, hν₀_eq, hν₀_rel⟩ := multiset_rel_ofFn hU₀_rel
    have hU₀_filt : U₀.filter (fun w : ℂ ↦ r₀ ≤ ‖w‖) = U₀ := by
      rw [Multiset.filter_eq_self]
      intro w hw
      rw [← hν₀_eq, Multiset.mem_coe, List.mem_ofFn] at hw
      obtain ⟨k, rfl⟩ := hw
      have hk_mem : γ k ∈ S.Gamma.charpoly.roots :=
        hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
      have h2r₀ : 2 * r₀ ≤ ‖-γ k‖ := by simpa using hr₀_roots (γ k) hk_mem
      have h1 : ‖-γ k‖ - ‖ν₀ k‖ ≤ ‖-γ k - ν₀ k‖ := norm_sub_norm_le (-γ k) (ν₀ k)
      linarith [hν₀_rel k]
    have hV₀_filt : V₀.filter (fun w : ℂ ↦ r₀ ≤ ‖w‖) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro w hw hle
      obtain ⟨z, hz, hzw⟩ : ∃ z ∈ Multiset.replicate n (0 : ℂ), ‖z - w‖ < ε := by
        obtain ⟨d, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp hV₀_rel
        rw [hb, Multiset.mem_map] at hw
        obtain ⟨i, _, rfl⟩ := hw
        exact ⟨a i, ha ▸ Multiset.mem_map_of_mem a (Finset.mem_univ i), hab i⟩
      have hz0 : z = 0 := Multiset.eq_of_mem_replicate hz
      have hw_lt : ‖w‖ < r₀ := (by simpa [hz0] using hzw : ‖w‖ < ε).trans_le hεr₀
      linarith
    have hU₀_eq : U₀ = U α := by
      dsimp only [U]
      rw [hsplit, Multiset.filter_add, hU₀_filt, hV₀_filt, add_zero]
    exact ⟨ν₀, hν₀_eq.trans hU₀_eq, hν₀_rel⟩
  let cands : ℝ → Finset (Fin m → ℂ) := fun α ↦
    (Fintype.piFinset fun _ : Fin m ↦ (U α).toFinset).filter
      (fun ν₀ ↦ Multiset.ofList (List.ofFn ν₀) = U α)
  have hmem_cands_fn : ∀ {α : ℝ} {ν₀ : Fin m → ℂ},
      Multiset.ofList (List.ofFn ν₀) = U α → ν₀ ∈ cands α := fun {α ν₀} hν₀_eq ↦ by
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, hν₀_eq⟩
    rw [Multiset.mem_toFinset, ← hν₀_eq]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
  let ν : ℝ → Fin m → ℂ := fun α ↦
    if h : (cands α).Nonempty then
      (cands α).exists_min_image (fun ν₀ ↦ Finset.univ.sup fun k ↦ ‖-γ k - ν₀ k‖₊) h |>.choose
    else fun _ ↦ 0
  let μ : ℝ → Fin m → ℂ := fun α k ↦ ((α ^ (-p) : ℝ) : ℂ) * ν α k
  refine ⟨M₀, μ, hM₀_pos, ?_, fun k ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hmatch_eps r₀ hr₀_pos le_rfl, hbdd_ev] with
      α (hα : 0 < α) ⟨ν₀, hν₀_eq, _⟩ hbdd
    have hne : (cands α).Nonempty := ⟨ν₀, hmem_cands_fn hν₀_eq⟩
    have hν_spec : ν α ∈ cands α := by
      simp only [ν, hne, ↓reduceDIte]
      exact ((cands α).exists_min_image (fun ν₀ ↦ Finset.univ.sup fun k ↦ ‖-γ k - ν₀ k‖₊)
        hne).choose_spec.1
    have hU_eq : Multiset.ofList (List.ofFn (ν α)) = U α := (Finset.mem_filter.mp hν_spec).2
    let c : ℂ := ((α ^ p : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hα p).ne'
    have hroots_map : (S.matrix α).charpoly.roots =
        (scaledMat S α).charpoly.roots.map (fun w ↦ ((α ^ (-p) : ℝ) : ℂ) * w) := by
      rw [scaledMat, roots_charpoly_smul (S.matrix α) hc_ne, Multiset.map_map]
      have hid : ((fun w : ℂ ↦ ((α ^ (-p) : ℝ) : ℂ) * w) ∘ fun x : ℂ ↦ c * x) = id := by
        ext x; simp only [Function.comp_apply, id_eq]
        rw [← mul_assoc, complex_neg_rpow_mul_rpow hα, one_mul]
      rw [hid, Multiset.map_id]
    refine ⟨(V α).map (fun w ↦ ((α ^ (-p) : ℝ) : ℂ) * w), ?_, fun z hz ↦ ?_⟩
    · rw [hroots_map, hUV_add α, Multiset.map_add, ← hU_eq]
      change Multiset.ofList (List.map (fun w ↦ ((α ^ (-p) : ℝ) : ℂ) * w)
        (List.ofFn (ν α))) + _ = _
      rw [List.map_ofFn]
      rfl
    · rw [Multiset.mem_map] at hz
      obtain ⟨w, hwV, rfl⟩ := hz
      have hw_lt : ‖w‖ < r₀ := (Multiset.mem_filter.mp hwV).2
      have hcw : ((α ^ p : ℝ) : ℂ) * (((α ^ (-p) : ℝ) : ℂ) * w) = w := by
        rw [← mul_assoc, complex_rpow_mul_neg_rpow hα, one_mul]
      have hz_root : ((α ^ (-p) : ℝ) : ℂ) * w ∈ (S.matrix α).charpoly.roots := by
        rw [hroots_map]
        exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mp hwV).1
      exact hbdd _ hz_root (hcw.symm ▸ hw_lt)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ε', hε'_pos, hε'_lt, hε'_r₀⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ε' ≤ r₀ :=
      ⟨min (ε / 2) r₀, lt_min (half_pos hε) hr₀_pos, (min_le_left _ _).trans_lt (half_lt_self hε),
        min_le_right _ _⟩
    filter_upwards [self_mem_nhdsWithin, hmatch_eps ε' hε'_pos hε'_r₀] with
      α (hα : 0 < α) ⟨ν₀, hν₀_eq, hν₀_dist⟩
    have hmem_cands : ν₀ ∈ cands α := hmem_cands_fn hν₀_eq
    have hne : (cands α).Nonempty := ⟨ν₀, hmem_cands⟩
    have hmin_spec := ((cands α).exists_min_image
      (fun ν₁ ↦ Finset.univ.sup fun j ↦ ‖-γ j - ν₁ j‖₊) hne).choose_spec.2 ν₀ hmem_cands
    have hν_eq : ν α = ((cands α).exists_min_image
        (fun ν₁ ↦ Finset.univ.sup fun j ↦ ‖-γ j - ν₁ j‖₊) hne).choose := by
      simp only [ν, hne, ↓reduceDIte]
    have hk_le : ‖-γ k - ν α k‖₊ ≤ Finset.univ.sup (fun j ↦ ‖-γ j - ν α j‖₊) :=
      Finset.le_sup (f := fun j ↦ ‖-γ j - ν α j‖₊) (Finset.mem_univ k)
    have hsup_lt : Finset.univ.sup (fun j ↦ ‖-γ j - ν₀ j‖₊) < Real.toNNReal ε' := by
      rw [Finset.sup_lt_iff (Real.toNNReal_pos.mpr hε'_pos)]
      intro j _
      exact Real.lt_toNNReal_iff_coe_lt.mpr (hν₀_dist j)
    have hdist_lt : ‖ν α k - (-γ k)‖ < ε := by
      rw [norm_sub_rev]
      have hnn : ‖-γ k - ν α k‖₊ < Real.toNNReal ε' :=
        (hk_le.trans (hν_eq ▸ hmin_spec)).trans_lt hsup_lt
      exact (Real.lt_toNNReal_iff_coe_lt.mp hnn).trans hε'_lt
    have hmul : ((α ^ p : ℝ) : ℂ) * μ α k = ν α k := by
      simp only [μ, ← mul_assoc, complex_rpow_mul_neg_rpow hα, one_mul]
    rwa [dist_eq_norm, hmul]

/-- **Unbounded spectrum generated by the leading cut-cell block (Theorem 1, diagonalizable case).**
If in addition `Matrix.IsDiagonalizable S.Gamma` and `(fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ 1)`,
then the eigenvalue branches `μ : ℝ → Fin m → ℂ` satisfy
`(fun α : ℝ ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * γ k) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))` for every
`k : Fin m`. -/
theorem exists_unboundedEigenvalues_sub_isBigO (hS : S.IsAsymptoticCutCell)
    (hdiag : Matrix.IsDiagonalizable S.Gamma)
    (hR : (fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    {γ : Fin m → ℂ} (hγ : Multiset.ofList (List.ofFn γ) = S.Gamma.charpoly.roots) :
    ∃ (M₀ : ℝ) (μ : ℝ → Fin m → ℂ), 0 < M₀ ∧
      (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        (S.matrix α).charpoly.roots = Multiset.ofList (List.ofFn (μ α)) + ρ_rem ∧
          ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ∀ k : Fin m,
        (fun α : ℝ ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * γ k) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M₀, μ, hM₀_pos, hsplit_ev, htend⟩ := S.exists_unboundedEigenvalues_tendsto hS hγ
  refine ⟨M₀, μ, hM₀_pos, hsplit_ev, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 k
  obtain ⟨u, d, hu⟩ := (Matrix.isDiagonalizable_iff (A := S.Gamma)).mp hdiag
  let U : Matrix (Fin m) (Fin m) ℂ := (u : Matrix (Fin m) (Fin m) ℂ)
  let Uinv : Matrix (Fin m) (Fin m) ℂ := ((u⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  have hU_inv : U * Uinv = 1 ∧ Uinv * U = 1 :=
    ⟨by simp [U, Uinv], by simp [U, Uinv]⟩
  have hGamma_eq : S.Gamma = U * Matrix.diagonal d * Uinv := by
    calc S.Gamma = (U * Uinv) * S.Gamma * (U * Uinv) := by
          rw [hU_inv.1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uinv * S.Gamma * U) * Uinv := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uinv := by rw [hu]
  have hd_mem : ∀ i : Fin m, ∃ l : Fin m, d i = γ l := fun i ↦ by
    have hcp : S.Gamma.charpoly = (Matrix.diagonal d).charpoly := by
      rw [← hu, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      have h1 : (u : Matrix (Fin m) (Fin m) ℂ) * ((u⁻¹ : GL (Fin m) ℂ) : _) = 1 :=
        Units.mul_inv u
      rw [h1, Matrix.one_mul]
    have hroot : (Matrix.diagonal d).charpoly.IsRoot (d i) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      have hdiag_sub : Matrix.scalar (Fin m) (d i) - Matrix.diagonal d =
          Matrix.diagonal (fun j ↦ d i - d j) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag_sub, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (d i))
    have hmem : d i ∈ S.Gamma.charpoly.roots :=
      hcp ▸ (Polynomial.mem_roots (Matrix.diagonal d).charpoly_monic.ne_zero).mpr hroot
    rw [← hγ, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨l, hl⟩ := hmem
    exact ⟨l, hl.symm⟩
  obtain ⟨dmin, hdmin_pos, hdmin_le⟩ := exists_gamma_min_norm S.Gamma hS.det_ne_zero
  let r₀ : ℝ := dmin / 2
  have hr₀_pos : 0 < r₀ := half_pos hdmin_pos
  have hr₀_roots : ∀ l : Fin m, 2 * r₀ ≤ ‖γ l‖ := fun l ↦ by
    have hmem : γ l ∈ S.Gamma.charpoly.roots :=
      hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨l, rfl⟩)
    dsimp only [r₀]
    linarith [hdmin_le (γ l) hmem]
  have hsep_ex : ∃ δ₁ > 0, ∀ i j : Fin m, ‖γ i - γ j‖ < 2 * δ₁ → γ i = γ j := by
    let S_diff := Finset.univ.filter (fun q : Fin m × Fin m ↦ γ q.1 ≠ γ q.2)
    by_cases hne : S_diff.Nonempty
    · let dsep := S_diff.inf' hne (fun q ↦ ‖γ q.1 - γ q.2‖)
      have hdsep_pos : 0 < dsep := by
        rw [Finset.lt_inf'_iff]
        rintro ⟨i, j⟩ hij
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hij).2)
      refine ⟨dsep / 2, half_pos hdsep_pos, fun i j hij ↦ ?_⟩
      by_contra hne_ij
      have hle : dsep ≤ ‖γ i - γ j‖ :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne_ij⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun i j _ ↦ ?_⟩
      by_contra hne_ij
      have hmem : (i, j) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne_ij⟩
      rw [hne] at hmem
      exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨δ₁, hδ₁_pos, hsep⟩ := hsep_ex
  obtain ⟨CR, hCR⟩ := hR.bound
  obtain ⟨CB, hCB⟩ := hS.isBigO_B.bound
  obtain ⟨CC, hCC⟩ := hS.isBigO_C.bound
  obtain ⟨CQ, hCQ⟩ := hS.isBigO_Q.bound
  let M_Q : ℝ := max CQ 0
  let C_R : ℝ := max CR 0
  let C_B : ℝ := max CB 0
  let C_C : ℝ := max CC 0
  have hM_Q : 0 ≤ M_Q := le_max_right _ _
  have hC_R : 0 ≤ C_R := le_max_right _ _
  have hC_B : 0 ≤ C_B := le_max_right _ _
  have hC_C : 0 ≤ C_C := le_max_right _ _
  let κ : ℝ := ‖U‖ * ‖Uinv‖
  let C_H : ℝ := C_R + 2 * C_B * C_C / r₀
  let C₁ : ℝ := 2 * (κ + 1) * (C_H + 1)
  have hκ : 0 ≤ κ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC_H : 0 ≤ C_H := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have h_rpow_Q : ∀ᶠ α in 𝓝[>] 0, α ^ p * (2 * M_Q + 2) ≤ r₀ := by
    have ht : Filter.Tendsto (fun α : ℝ ↦ α ^ p * (2 * M_Q + 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (TauCeti.tendsto_rpow_nhdsGT_zero hS.p_pos).mul_const (2 * M_Q + 2)
    exact (ht.eventually (gt_mem_nhds hr₀_pos)).mono fun _ h ↦ h.le
  have h_rpow_C₁ : ∀ᶠ α in 𝓝[>] 0, α ^ p * C₁ < δ₁ := by
    have ht : Filter.Tendsto (fun α : ℝ ↦ α ^ p * C₁) (𝓝[>] 0) (𝓝 0) := by
      simpa using (TauCeti.tendsto_rpow_nhdsGT_zero hS.p_pos).mul_const C₁
    exact ht.eventually (gt_mem_nhds hδ₁_pos)
  have hk_close : ∀ᶠ α in 𝓝[>] 0, ‖((α ^ p : ℝ) : ℂ) * μ α k - (-γ k)‖ < min r₀ δ₁ := by
    simpa only [dist_eq_norm] using
      (htend k).eventually (Metric.ball_mem_nhds (-γ k) (lt_min hr₀_pos hδ₁_pos))
  have hk_root : ∀ᶠ α in 𝓝[>] 0, μ α k ∈ (S.matrix α).charpoly.roots := by
    filter_upwards [hsplit_ev] with α ⟨ρ_rem, hroots, _⟩
    rw [hroots, Multiset.mem_add]
    exact Or.inl (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  refine Asymptotics.isBigO_iff.mpr ⟨C₁, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hCR, hCB, hCC, hCQ, h_rpow_Q, h_rpow_C₁, hk_close,
    hk_root] with α (hα : 0 < α) hRα hBα hCα hQα hrQ hrC₁ hk_ball hk_mem
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_one, mul_one] at hRα hCα hQα ⊢
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hα.le _)] at hBα
  have hR_le : ‖S.R α‖ ≤ C_R := hRα.trans (le_max_left _ _)
  have hB_le : ‖S.B α‖ ≤ C_B * α ^ (-p) :=
    hBα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le _))
  have hC_le : ‖S.C α‖ ≤ C_C := hCα.trans (le_max_left _ _)
  have hQ_le : ‖S.Q α‖ ≤ M_Q := hQα.trans (le_max_left _ _)
  have hαp_pos : 0 < α ^ p := Real.rpow_pos_of_pos hα p
  have h_scaled_ge : r₀ ≤ ‖((α ^ p : ℝ) : ℂ) * μ α k‖ := by
    have h1 : ‖-γ k‖ - ‖((α ^ p : ℝ) : ℂ) * μ α k‖ ≤
        ‖-γ k - ((α ^ p : ℝ) : ℂ) * μ α k‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    have h2 : ‖((α ^ p : ℝ) : ℂ) * μ α k - (-γ k)‖ < r₀ :=
      hk_ball.trans_le (min_le_left _ _)
    have h3 : 2 * r₀ ≤ ‖-γ k‖ := by simpa using hr₀_roots k
    linarith
  have hμ_ge : 2 * M_Q + 2 ≤ ‖μ α k‖ := by
    rw [norm_mul, norm_complex_rpow hα] at h_scaled_ge
    have hle : α ^ p * (2 * M_Q + 2) ≤ α ^ p * ‖μ α k‖ := hrQ.trans h_scaled_ge
    exact (mul_le_mul_iff_right₀ hαp_pos).mp hle
  obtain ⟨hQ_det, hQ_inv⟩ := det_scalar_sub_ne_zero_and_norm_inv_le (S.Q α) hM_Q hQ_le hμ_ge
  have h_exists_l : ∃ l : Fin m, ‖μ α k + ((α ^ (-p) : ℝ) : ℂ) * γ l‖ ≤ C₁ := by
    by_contra! hfar
    let M₀_mat : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.scalar (Fin m) (μ α k) + ((α ^ (-p) : ℝ) : ℂ) • S.Gamma
    have hd_ne : ∀ i : Fin m, μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i ≠ 0 := fun i ↦ by
      obtain ⟨l, hl⟩ := hd_mem i
      rw [hl]
      exact norm_pos_iff.mp (lt_trans hC₁ (hfar l))
    let Dinv : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal (fun i ↦ (μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i)⁻¹)
    have hM₀_eq :
        M₀_mat = U * Matrix.diagonal (fun i ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) * Uinv := by
      have hdiag_eq : Matrix.diagonal (fun i ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) =
          μ α k • (1 : Matrix (Fin m) (Fin m) ℂ) + ((α ^ (-p) : ℝ) : ℂ) • Matrix.diagonal d := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU_inv.1, Matrix.mul_smul, Matrix.smul_mul, ← hGamma_eq]
      ext i j; by_cases hij : i = j <;> simp [M₀_mat, hij]
    have hM₀_inv : M₀_mat * (U * Dinv * Uinv) = 1 := by
      rw [hM₀_eq]
      calc U * Matrix.diagonal (fun i ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) * Uinv *
            (U * Dinv * Uinv)
          = U * (Matrix.diagonal (fun i ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) *
              ((Uinv * U) * Dinv)) * Uinv := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) * Dinv) * Uinv := by
            rw [hU_inv.2, Matrix.one_mul]
        _ = U * 1 * Uinv := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i ↦ (μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i) *
                (μ α k + ((α ^ (-p) : ℝ) : ℂ) * d i)⁻¹) = 1 := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
              · simp [hij]
            rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hU_inv.1]
    have hM₀_det : M₀_mat.det ≠ 0 := by
      have hdet1 := congrArg Matrix.det hM₀_inv
      rw [Matrix.det_mul, Matrix.det_one] at hdet1
      exact left_ne_zero_of_mul_eq_one hdet1
    have hM₀_inv_eq : M₀_mat⁻¹ = U * Dinv * Uinv := Matrix.inv_eq_right_inv hM₀_inv
    have hDinv_norm : ‖Dinv‖ ≤ C₁⁻¹ := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      obtain ⟨l, hl⟩ := hd_mem i
      rw [norm_inv, hl]
      exact inv_anti₀ hC₁ (hfar l).le
    have hM₀_inv_norm : ‖M₀_mat⁻¹‖ ≤ κ * C₁⁻¹ := by
      rw [hM₀_inv_eq]
      calc ‖U * Dinv * Uinv‖ ≤ ‖U * Dinv‖ * ‖Uinv‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖Dinv‖) * ‖Uinv‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (‖U‖ * C₁⁻¹) * ‖Uinv‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDinv_norm (norm_nonneg _))
              (norm_nonneg _)
        _ = κ * C₁⁻¹ := by ring
    let H : Matrix (Fin m) (Fin m) ℂ :=
      -S.R α - S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * S.C α
    have hH_norm : ‖H‖ ≤ C_H := by
      have hμ_inv_le : ‖(Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹‖ ≤ 2 / r₀ * α ^ p := by
        have h1 : 2 / ‖μ α k‖ ≤ 2 / (r₀ * α ^ (-p)) := by
          refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
          rw [norm_mul, norm_complex_rpow hα] at h_scaled_ge
          calc r₀ * α ^ (-p) ≤ (α ^ p * ‖μ α k‖) * α ^ (-p) :=
                mul_le_mul_of_nonneg_right h_scaled_ge (Real.rpow_nonneg hα.le _)
            _ = ‖μ α k‖ * (α ^ p * α ^ (-p)) := by ring
            _ = ‖μ α k‖ := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, mul_one]
        have h2 : 2 / (r₀ * α ^ (-p)) = 2 / r₀ * α ^ p := by
          rw [Real.rpow_neg hα.le p]; field_simp
        exact hQ_inv.trans (h1.trans_eq h2)
      have hterm2 : ‖S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * S.C α‖ ≤
          2 * C_B * C_C / r₀ := by
        calc ‖S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * S.C α‖
            ≤ ‖S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹‖ * ‖S.C α‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ (‖S.B α‖ * ‖(Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹‖) * ‖S.C α‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ ((C_B * α ^ (-p)) * (2 / r₀ * α ^ p)) * C_C :=
              mul_le_mul (mul_le_mul hB_le hμ_inv_le (norm_nonneg _) (by positivity))
                hC_le (norm_nonneg _) (by positivity)
          _ = 2 * C_B * C_C / r₀ * (α ^ (-p) * α ^ p) := by ring
          _ = 2 * C_B * C_C / r₀ := by
              rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero, mul_one]
      calc ‖H‖ = ‖-S.R α - S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * S.C α‖ := rfl
        _ ≤ ‖-S.R α‖ + ‖S.B α * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * S.C α‖ :=
            norm_sub_le _ _
        _ ≤ C_R + 2 * C_B * C_C / r₀ := by rw [norm_neg]; exact add_le_add hR_le hterm2
        _ = C_H := rfl
    have hMH_le : ‖M₀_mat⁻¹‖ * ‖H‖ ≤ 1 / 2 := by
      have h1 : ‖M₀_mat⁻¹‖ * ‖H‖ ≤ (κ * C₁⁻¹) * C_H :=
        mul_le_mul hM₀_inv_norm hH_norm (norm_nonneg _) (by positivity)
      have h2 : (κ * C₁⁻¹) * C_H ≤ 1 / 2 := by
        dsimp only [C₁]
        rw [mul_right_comm κ _ C_H, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
      exact h1.trans h2
    obtain ⟨hdet_sum, _⟩ := det_add_ne_zero_and_norm_inv_le M₀_mat H hM₀_det hMH_le
    let _ : Invertible (Matrix.scalar (Fin n) (μ α k) - S.Q α) :=
      invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hQ_det)
    have hblk : Matrix.scalar (Fin m ⊕ Fin n) (μ α k) - S.matrix α =
        Matrix.fromBlocks (M₀_mat - S.R α) (-S.B α) (-S.C α)
          (Matrix.scalar (Fin n) (μ α k) - S.Q α) := by
      rw [S.matrix_def]
      ext (i | i) (j | j)
      · by_cases hij : i = j <;> simp [M₀_mat, hij, sub_eq_add_neg, add_assoc, add_comm]
      · simp
      · simp
      · by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
    have hschur : M₀_mat - S.R α -
        (-S.B α) * (Matrix.scalar (Fin n) (μ α k) - S.Q α)⁻¹ * (-S.C α) = M₀_mat + H := by
      simp only [H, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    have hroot := (Polynomial.mem_roots (S.matrix α).charpoly_monic.ne_zero).mp hk_mem
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hblk, Matrix.det_fromBlocks₂₂,
      invOf_eq_nonsing_inv, hschur] at hroot
    exact mul_ne_zero hQ_det hdet_sum hroot
  obtain ⟨l, hl⟩ := h_exists_l
  have hdiff_lt : ‖γ k - γ l‖ < 2 * δ₁ := by
    have h1 : ‖((α ^ p : ℝ) : ℂ) * μ α k + γ k‖ < δ₁ := by
      simpa [sub_eq_add_neg] using hk_ball.trans_le (min_le_right _ _)
    have h2 : ‖((α ^ p : ℝ) : ℂ) * μ α k + γ l‖ < δ₁ := by
      have hmul : ((α ^ p : ℝ) : ℂ) * (μ α k + ((α ^ (-p) : ℝ) : ℂ) * γ l) =
          ((α ^ p : ℝ) : ℂ) * μ α k + γ l := by
        rw [mul_add, ← mul_assoc, complex_rpow_mul_neg_rpow hα, one_mul]
      rw [← hmul, norm_mul, norm_complex_rpow hα]
      exact (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hα.le _)).trans_lt hrC₁
    have h3 : γ k - γ l = (((α ^ p : ℝ) : ℂ) * μ α k + γ k) -
        (((α ^ p : ℝ) : ℂ) * μ α k + γ l) := by ring
    rw [h3]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (by ring))
  rw [hsep k l hdiff_lt]
  exact hl

/-- The invariant subspace complementary to the disk `‖z‖ < r * α ^ (-p)` for `S.matrix α`,
defined as the range of `1 - P_{r * α ^ (-p)}`. -/
def unboundedSubspace (α r : ℝ) : Submodule ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n)) :=
  LinearMap.range
    (1 - ContinuousLinearMap.circleRieszProjection
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α))
      0 (r * α ^ (-p))).toLinearMap

/-- Definitional expansion of `Matrix.SingularBlockFamily.unboundedSubspace`. -/
@[simp]
theorem unboundedSubspace_def (α r : ℝ) :
    S.unboundedSubspace α r =
      LinearMap.range
        (1 - ContinuousLinearMap.circleRieszProjection
          (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α))
          0 (r * α ^ (-p))).toLinearMap :=
  rfl

end SpectralTheorems

end Matrix.SingularBlockFamily
