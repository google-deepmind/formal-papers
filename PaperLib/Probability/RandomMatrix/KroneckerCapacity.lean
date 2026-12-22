module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.RandomMatrix.KroneckerExpectationBias
import PaperLib.Probability.RandomMatrix.KroneckerLimitLaw
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Large-Dimensional Capacity Equivalents and Central Limit Theorem for Kronecker Random Matrices

Deterministic log-determinant capacity equivalents, second-order Gaussian fluctuation limits,
asymptotic outage probability approximations, unconditional integrability and variance-stability
bounds, and hypothesis-sharpness counterexamples for large-dimensional complex Gaussian random
matrices with Kronecker spatial correlation.

For shaping matrices `A k : Matrix (Fin (Nr k)) (Fin (N k)) ℂ` and
`B k : Matrix (Fin (M k)) (Fin (Nt k)) ℂ`, let `W ~ stdComplexGaussianMatrix (N k) (M k)` and
`H_k(W) = (1 / √(K k)) • (A k * W * B k)`, with effective covariance matrices
`RR_k = A k * (A k)ᴴ` and `RT_k = (B k)ᴴ * B k`. Under the regular asymptotic schedule
`ProbabilityTheory.IsKroneckerAsymptoticSchedule` and `0 < ρ`, this module proves—unconditionally
under standard Lean axioms—the `O(1 / K_k)` Gaussian ergodic mutual information deterministic
equivalent (Couillet, Debbah, and Silverstein, *IEEE Trans. Inf. Theory* 57(6) (2011), 3493–3514,
Theorem 1 & Proposition 2; Hachem et al., *IEEE Trans. Inf. Theory* 54(9) (2008), 3987–4004,
Theorem 1), the Gaussian central limit theorem for log-determinant mutual information (Hachem
et al., *IEEE Trans. Inf. Theory* 54(9) (2008), 3987–4004, Theorem 2), normalized ergodic capacity
convergence, asymptotic outage probability approximations, exact `1 × 1` and zero-SNR evaluations,
integrability of `kroneckerLogDetMI`, uniform strict positivity of `kroneckerVariance` along any
regular schedule, and sharpness counterexamples refuting the central limit theorem when positive
normalized trace or dimension growth is dropped.

## Main declarations

* `ProbabilityTheory.kroneckerLogDetMI`, `ProbabilityTheory.kroneckerLogDetMI_def`,
  `ProbabilityTheory.kroneckerLogDetMI_apply`, `ProbabilityTheory.kroneckerLogDetMI_zero_snr`,
  `ProbabilityTheory.kroneckerLogDetMI_zero_left`,
  `ProbabilityTheory.kroneckerLogDetMI_zero_right`,
  `ProbabilityTheory.kroneckerLogDetMI_one_one`, `ProbabilityTheory.kroneckerLogDetMI_nonneg`,
  `ProbabilityTheory.kroneckerLogDetMI_le_trace`,
  `ProbabilityTheory.continuous_kroneckerLogDetMI`,
  `ProbabilityTheory.integrable_kroneckerLogDetMI`.
* `ProbabilityTheory.IsKroneckerAsymptoticSchedule`,
  `ProbabilityTheory.isKroneckerAsymptoticSchedule_iff`,
  `ProbabilityTheory.IsKroneckerAsymptoticSchedule.posSemidef_and_ne_zero`,
  `ProbabilityTheory.IsKroneckerAsymptoticSchedule.one_le_inner_dims`,
  `ProbabilityTheory.IsKroneckerAsymptoticSchedule.tendsto_nt_and_scale`,
  `ProbabilityTheory.IsKroneckerAsymptoticSchedule.exists_pos_le_kroneckerVariance`,
  `ProbabilityTheory.isotropic_isKroneckerAsymptoticSchedule`.
* `ProbabilityTheory.couillet_debbah_silverstein_kronecker_emi`,
  `ProbabilityTheory.hachem_kronecker_mutual_info_clt`: deterministic EMI equivalent and Gaussian
  central limit theorem proved unconditionally under standard Lean axioms.
* `ProbabilityTheory.couillet_debbah_silverstein_kronecker_emi_normalized`,
  `ProbabilityTheory.hachem_kronecker_standardized_cdf_tendsto`,
  `ProbabilityTheory.hachem_kronecker_outage_prob_approx`: normalized EMI convergence and
  asymptotic outage probability approximations.
* `ProbabilityTheory.not_hachem_clt_of_zero_matrix`,
  `ProbabilityTheory.not_hachem_clt_of_constant_one_dim`: hypothesis-sharpness counterexamples
  under standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Topology

namespace ProbabilityTheory
open MeasureTheory Matrix Filter Set PaperLib.ProbabilityTheory

/-! ### 1. Log-Determinant Mutual Information Carrier and Integrability -/

section MutualInfoCarrier

/-- Log-determinant mutual information functional `log Re det (I + ρ H Hᴴ)` for the scaled
bilinear channel `H = √α • (A * W * B)`. -/
noncomputable def kroneckerLogDetMI {Nr Nt N M : ℕ} (ρ α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  let H := (Real.sqrt α : ℂ) • (A * W * B)
  Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re

/-- Unapplied definitional expansion of `kroneckerLogDetMI`. -/
theorem kroneckerLogDetMI_def {Nr Nt N M : ℕ} (ρ α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    kroneckerLogDetMI ρ α A B = fun W ↦
      let H := (Real.sqrt α : ℂ) • (A * W * B)
      Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re := by rfl

/-- Pointwise evaluation of `kroneckerLogDetMI`. -/
theorem kroneckerLogDetMI_apply {Nr Nt N M : ℕ} (ρ α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) :
    kroneckerLogDetMI ρ α A B W =
      Real.log (1 + (ρ : ℂ) • (((Real.sqrt α : ℂ) • (A * W * B)) *
        ((Real.sqrt α : ℂ) • (A * W * B))ᴴ)).det.re := by rfl

/-- At zero SNR `ρ = 0`, the log-determinant mutual information vanishes identically. -/
@[simp] theorem kroneckerLogDetMI_zero_snr {Nr Nt N M : ℕ} (α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) : kroneckerLogDetMI 0 α A B W = 0 := by
  simp [kroneckerLogDetMI_apply]

/-- When the left shaping matrix vanishes, `kroneckerLogDetMI` vanishes identically. -/
@[simp] theorem kroneckerLogDetMI_zero_left {Nr Nt N M : ℕ} (ρ α : ℝ)
    (B : Matrix (Fin M) (Fin Nt) ℂ) (W : Matrix (Fin N) (Fin M) ℂ) :
    kroneckerLogDetMI ρ α (0 : Matrix (Fin Nr) (Fin N) ℂ) B W = 0 := by
  simp [kroneckerLogDetMI_apply]

/-- When the right shaping matrix vanishes, `kroneckerLogDetMI` vanishes identically. -/
@[simp] theorem kroneckerLogDetMI_zero_right {Nr Nt N M : ℕ} (ρ α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (W : Matrix (Fin N) (Fin M) ℂ) :
    kroneckerLogDetMI ρ α A (0 : Matrix (Fin M) (Fin Nt) ℂ) W = 0 := by
  simp [kroneckerLogDetMI_apply]

/-- Exact scalar base-case identity in dimension `1 × 1`:
`kroneckerLogDetMI ρ α 1 1 W = log (1 + ρ * α * ‖W 0 0‖ ^ 2)` for `0 ≤ α`. -/
theorem kroneckerLogDetMI_one_one (ρ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (W : Matrix (Fin 1) (Fin 1) ℂ) :
    kroneckerLogDetMI ρ α (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) W =
      Real.log (1 + ρ * α * ‖W 0 0‖ ^ 2) := by
  rw [kroneckerLogDetMI_apply, Matrix.one_mul, Matrix.mul_one, Matrix.det_fin_one]
  have hmul : (((Real.sqrt α : ℂ) • W) * ((Real.sqrt α : ℂ) • W)ᴴ) 0 0 =
      ((α * ‖W 0 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt α : ℂ) * (Real.sqrt α : ℂ)) = (α : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα]
    have hnorm : W 0 0 * (starRingEnd ℂ) (W 0 0) = ((‖W 0 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      (Real.sqrt α : ℂ) * W 0 0 * ((Real.sqrt α : ℂ) * (starRingEnd ℂ) (W 0 0))
          = ((Real.sqrt α : ℂ) * (Real.sqrt α : ℂ)) * (W 0 0 * (starRingEnd ℂ) (W 0 0)) := by ring
      _ = (α : ℂ) * ((‖W 0 0‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]
      _ = ((α * ‖W 0 0‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hmul]
  have hre : (1 + (ρ : ℂ) * ((α * ‖W 0 0‖ ^ 2 : ℝ) : ℂ)).re = 1 + ρ * α * ‖W 0 0‖ ^ 2 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]; ring
  rw [hre]

/-- Nonnegativity of `kroneckerLogDetMI` for nonnegative SNR `0 ≤ ρ`. -/
theorem kroneckerLogDetMI_nonneg {Nr Nt N M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) : 0 ≤ kroneckerLogDetMI ρ α A B W := by
  rw [kroneckerLogDetMI_apply]
  set H : Matrix (Fin Nr) (Fin Nt) ℂ := (Real.sqrt α : ℂ) • (A * W * B)
  have hpsd : (H * Hᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose H
  rw [log_det_one_add_smul_re hpsd hρ]
  exact Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by nlinarith [hpsd.eigenvalues_nonneg i])

/-- Trace upper bound `kroneckerLogDetMI ρ α A B W ≤ ρ * Re Tr(H Hᴴ)` for `0 ≤ ρ`, following from
`log (1 + x) ≤ x` applied to each nonnegative Gram eigenvalue. -/
theorem kroneckerLogDetMI_le_trace {Nr Nt N M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) :
    kroneckerLogDetMI ρ α A B W ≤
      ρ * (((Real.sqrt α : ℂ) • (A * W * B)) * ((Real.sqrt α : ℂ) • (A * W * B))ᴴ).trace.re := by
  rw [kroneckerLogDetMI_apply]
  set H : Matrix (Fin Nr) (Fin Nt) ℂ := (Real.sqrt α : ℂ) • (A * W * B)
  have hpsd : (H * Hᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose H
  rw [log_det_one_add_smul_re hpsd hρ]
  have htr : (H * Hᴴ).trace.re = ∑ i : Fin Nr, hpsd.isHermitian.eigenvalues i := by
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]; simp
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [Real.log_le_sub_one_of_pos (by nlinarith [hpsd.eigenvalues_nonneg i] :
    0 < 1 + ρ * hpsd.isHermitian.eigenvalues i)]

/-- Continuity of `W ↦ kroneckerLogDetMI ρ α A B W` on `Matrix (Fin N) (Fin M) ℂ` for `0 ≤ ρ`. -/
theorem continuous_kroneckerLogDetMI {Nr Nt N M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    Continuous (kroneckerLogDetMI ρ α A B) := by
  rw [kroneckerLogDetMI_def]
  have hH : Continuous fun W : Matrix (Fin N) (Fin M) ℂ ↦ (Real.sqrt α : ℂ) • (A * W * B) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      (Real.sqrt α : ℂ)
  have hM : Continuous fun W : Matrix (Fin N) (Fin M) ℂ ↦
      (1 + (ρ : ℂ) • (((Real.sqrt α : ℂ) • (A * W * B)) *
        ((Real.sqrt α : ℂ) • (A * W * B))ᴴ)).det.re :=
    Complex.continuous_re.comp ((continuous_const.add
      ((hH.matrix_mul hH.matrix_conjTranspose).const_smul (ρ : ℂ))).matrix_det)
  refine hM.log fun W ↦ ?_
  exact (det_one_add_smul_re_pos
    (Matrix.posSemidef_self_mul_conjTranspose ((Real.sqrt α : ℂ) • (A * W * B))) hρ).ne'

/-- Integrability of `kroneckerLogDetMI ρ α A B` under `stdComplexGaussianMatrix N M` for `0 ≤ ρ`.
-/
theorem integrable_kroneckerLogDetMI {Nr Nt N M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    Integrable (kroneckerLogDetMI ρ α A B) (stdComplexGaussianMatrix N M) := by
  let μ := stdComplexGaussianMatrix N M
  let H : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin Nr) (Fin Nt) ℂ :=
    fun W ↦ (Real.sqrt α : ℂ) • (A * W * B)
  have hmemLp_H : ∀ i : Fin Nr, ∀ j : Fin Nt, MemLp (fun W ↦ H W i j) 2 μ := by
    intro i j
    have heq : (fun W : Matrix (Fin N) (Fin M) ℂ ↦ H W i j) = fun W ↦
        ∑ r : Fin N, ∑ c : Fin M, ((Real.sqrt α : ℂ) * A i r * B c j) * W r c := by
      funext W
      simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [heq]
    refine memLp_finsetSum Finset.univ fun r _ ↦ memLp_finsetSum Finset.univ fun c _ ↦ ?_
    have hW : MemLp (fun W : Matrix (Fin N) (Fin M) ℂ ↦ W r c) 2 μ := by
      simpa [μ, stdComplexGaussianMatrix_def] using
        memLp_apply_complexGaussianMatrix N M 0 1 r c 2 (by simp)
    exact hW.const_mul _
  have hint_tr : Integrable (fun W ↦ ρ * (H W * (H W)ᴴ).trace.re) μ := by
    have htr_eq : (fun W ↦ (H W * (H W)ᴴ).trace.re) = fun W ↦
        ∑ i : Fin Nr, ∑ j : Fin Nt, (H W i j * star (H W i j)).re := by
      funext W; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [show (fun W ↦ ρ * (H W * (H W)ᴴ).trace.re) = fun W ↦
        ρ * ∑ i : Fin Nr, ∑ j : Fin Nt, (H W i j * star (H W i j)).re from
      funext fun W ↦ congrArg (ρ * ·) (congrFun htr_eq W)]
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        Complex.reCLM.integrable_comp ((hmemLp_H i j).integrable_mul (hmemLp_H i j).star)) ρ
  refine hint_tr.mono' (continuous_kroneckerLogDetMI hρ α A B).aestronglyMeasurable
    (Filter.Eventually.of_forall fun W ↦ ?_)
  rw [Real.norm_of_nonneg (kroneckerLogDetMI_nonneg hρ α A B W)]
  exact kroneckerLogDetMI_le_trace hρ α A B W

end MutualInfoCarrier

/-! ### 2. Large-Dimensional Kronecker Asymptotic Schedule and Uniform Variance Stability -/

section AsymptoticSchedule
open scoped Matrix.Norms.L2Operator

/-- Regular large-dimensional Kronecker asymptotic regime for sequences of shaping matrices
`A k : Matrix (Fin (Nr k)) (Fin (N k)) ℂ` and `B k : Matrix (Fin (M k)) (Fin (Nt k)) ℂ` with
normalization scale `1 / K k`:
1. Receive dimensions diverge (`Tendsto Nr atTop atTop`);
2. Aspect ratios `Nr k / K k` and `Nt k / K k` are uniformly bounded above and away from zero with
   `1 ≤ Nr k`, `1 ≤ Nt k`, `1 ≤ K k`;
3. Effective covariance matrices `A k * (A k)ᴴ` and `(B k)ᴴ * B k` have uniformly bounded `L²`
   operator norms;
4. Normalized effective traces `Re Tr(A k * (A k)ᴴ) / Nr k` and `Re Tr((B k)ᴴ * B k) / Nt k` are
   uniformly bounded below by strictly positive constants. -/
def IsKroneckerAsymptoticSchedule {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ) : Prop :=
  Tendsto Nr atTop atTop ∧
  (∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧
    ∀ k, 1 ≤ Nr k ∧ 1 ≤ Nt k ∧ 1 ≤ K k ∧
      a₁ ≤ (Nr k : ℝ) / (K k : ℝ) ∧ (Nr k : ℝ) / (K k : ℝ) ≤ b₁ ∧
      a₂ ≤ (Nt k : ℝ) / (K k : ℝ) ∧ (Nt k : ℝ) / (K k : ℝ) ≤ b₂) ∧
  (∃ C_R C_T : ℝ, 0 < C_R ∧ 0 < C_T ∧
    ∀ k, ‖A k * (A k)ᴴ‖ ≤ C_R ∧ ‖(B k)ᴴ * B k‖ ≤ C_T) ∧
  (∃ c_R c_T : ℝ, 0 < c_R ∧ 0 < c_T ∧
    ∀ k, c_R ≤ (A k * (A k)ᴴ).trace.re / (Nr k : ℝ) ∧
      c_T ≤ ((B k)ᴴ * B k).trace.re / (Nt k : ℝ))

/-- Characterization of `IsKroneckerAsymptoticSchedule`. -/
@[simp] theorem isKroneckerAsymptoticSchedule_iff {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ) :
    IsKroneckerAsymptoticSchedule (K := K) A B ↔
      Tendsto Nr atTop atTop ∧
      (∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧
        ∀ k, 1 ≤ Nr k ∧ 1 ≤ Nt k ∧ 1 ≤ K k ∧
          a₁ ≤ (Nr k : ℝ) / (K k : ℝ) ∧ (Nr k : ℝ) / (K k : ℝ) ≤ b₁ ∧
          a₂ ≤ (Nt k : ℝ) / (K k : ℝ) ∧ (Nt k : ℝ) / (K k : ℝ) ≤ b₂) ∧
      (∃ C_R C_T : ℝ, 0 < C_R ∧ 0 < C_T ∧
        ∀ k, ‖A k * (A k)ᴴ‖ ≤ C_R ∧ ‖(B k)ᴴ * B k‖ ≤ C_T) ∧
      (∃ c_R c_T : ℝ, 0 < c_R ∧ 0 < c_T ∧
        ∀ k, c_R ≤ (A k * (A k)ᴴ).trace.re / (Nr k : ℝ) ∧
          c_T ≤ ((B k)ᴴ * B k).trace.re / (Nt k : ℝ)) := by rfl

/-- Along any regular Kronecker schedule, every effective receive and transmit covariance matrix
is positive semidefinite and nonzero, and `0 < 1 / (K k : ℝ)`. -/
theorem IsKroneckerAsymptoticSchedule.posSemidef_and_ne_zero {Nr Nt N M K : ℕ → ℕ}
    {A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ}
    {B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ}
    (h : IsKroneckerAsymptoticSchedule (K := K) A B) (k : ℕ) :
    (A k * (A k)ᴴ).PosSemidef ∧ A k * (A k)ᴴ ≠ 0 ∧
      ((B k)ᴴ * B k).PosSemidef ∧ (B k)ᴴ * B k ≠ 0 ∧ 0 < 1 / (K k : ℝ) := by
  rw [isKroneckerAsymptoticSchedule_iff] at h
  rcases h with ⟨_, ⟨_, _, _, _, _, _, _, _, hdim⟩, _, ⟨c_R, c_T, hcR, hcT, htr⟩⟩
  rcases hdim k with ⟨_, _, hK, _, _, _, _⟩; rcases htr k with ⟨htrR, htrT⟩
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose (A k), ?_,
    Matrix.posSemidef_conjTranspose_mul_self (B k), ?_, one_div_pos.mpr (Nat.cast_pos.mpr hK)⟩
  · intro hzero; rw [hzero, Matrix.trace_zero, Complex.zero_re, zero_div] at htrR; linarith
  · intro hzero; rw [hzero, Matrix.trace_zero, Complex.zero_re, zero_div] at htrT; linarith

/-- Positive normalized traces automatically force the inner Gaussian dimensions `N k` and `M k`
to be at least `1` at every index `k`. -/
theorem IsKroneckerAsymptoticSchedule.one_le_inner_dims {Nr Nt N M K : ℕ → ℕ}
    {A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ}
    {B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ}
    (h : IsKroneckerAsymptoticSchedule (K := K) A B) (k : ℕ) : 1 ≤ N k ∧ 1 ≤ M k := by
  have ⟨_, hR_ne, _, hT_ne, _⟩ := h.posSemidef_and_ne_zero k
  refine ⟨?_, ?_⟩
  · by_contra hN; have hN0 : N k = 0 := by omega
    apply hR_ne; ext i j; simp [Matrix.mul_apply, hN0]
  · by_contra hM; have hM0 : M k = 0 := by omega
    apply hT_ne; ext i j; simp [Matrix.mul_apply, hM0]

/-- Along any regular Kronecker schedule, both `Nt k` and the normalization scale `K k` diverge to
`+∞`. -/
theorem IsKroneckerAsymptoticSchedule.tendsto_nt_and_scale {Nr Nt N M K : ℕ → ℕ}
    {A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ}
    {B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ}
    (h : IsKroneckerAsymptoticSchedule (K := K) A B) :
    Tendsto Nt atTop atTop ∧ Tendsto K atTop atTop := by
  rw [isKroneckerAsymptoticSchedule_iff] at h
  rcases h with ⟨hNr_top, ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, _, hdim⟩, _, _⟩
  have hK_top : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hNr_top ⊢; intro b
    obtain ⟨n₀, hn₀⟩ := hNr_top (Nat.ceil (b₁ * (b : ℝ)))
    refine ⟨n₀, fun k hk ↦ ?_⟩
    rcases hdim k with ⟨_, _, hK1, _, hNrK_le, _, _⟩
    have hNr_le : (Nr k : ℝ) ≤ b₁ * (K k : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hK1)).mp hNrK_le
    have hceil_le : b₁ * (b : ℝ) ≤ (Nr k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn₀ k hk))
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hceil_le.trans hNr_le) (lt_of_lt_of_le ha₁ hab₁))
  have hNt_top : Tendsto Nt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hK_top ⊢; intro b
    obtain ⟨n₀, hn₀⟩ := hK_top (Nat.ceil ((b : ℝ) / a₂))
    refine ⟨n₀, fun k hk ↦ ?_⟩
    rcases hdim k with ⟨_, _, hK1, _, _, hNtK_ge, _⟩
    have hNt_ge : a₂ * (K k : ℝ) ≤ (Nt k : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hK1)).mp hNtK_ge
    have hceil_le : (b : ℝ) / a₂ ≤ (K k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn₀ k hk))
    have hb_le : (b : ℝ) ≤ a₂ * (K k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil_le ha₂.le; rwa [mul_div_cancel₀ _ ha₂.ne'] at this
    exact Nat.cast_le.mp (hb_le.trans hNt_ge)
  exact ⟨hNt_top, hK_top⟩

private lemma eigenvalues_le_l2_opNorm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (i : Fin n) : hS.isHermitian.eigenvalues i ≤ ‖S‖ := by
  rw [hS.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  have h := norm_le_pi_norm hS.isHermitian.eigenvalues i
  rwa [Real.norm_of_nonneg (hS.eigenvalues_nonneg i)] at h

private lemma gamma_lower_bound {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) {K_val C_S c_S c_shift : ℝ} (hn : 1 ≤ n)
    (hK_pos : 0 < K_val) (hnorm : ‖S‖ ≤ C_S) (hcS : 0 < c_S)
    (htr : c_S ≤ S.trace.re / (n : ℝ)) (hc_nn : 0 ≤ c_shift) :
    ((n : ℝ) / K_val) * c_S ^ 2 / (1 + c_shift * C_S) ^ 2 ≤
      (1 / K_val) * ((S * kroneckerResolventR S c_shift) ^ 2).trace.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC_nn : 0 ≤ C_S := (norm_nonneg S).trans hnorm
  rw [trace_mul_kroneckerResolventR_sq_re hS hc_nn]
  have hsum_ge : (∑ i : Fin n, hS.isHermitian.eigenvalues i ^ 2) / (1 + c_shift * C_S) ^ 2 ≤
      ∑ i : Fin n, (hS.isHermitian.eigenvalues i /
        (1 + c_shift * hS.isHermitian.eigenvalues i)) ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [div_pow]
    have hlam_nn := hS.eigenvalues_nonneg i
    have hlam_le : hS.isHermitian.eigenvalues i ≤ C_S :=
      (eigenvalues_le_l2_opNorm hS i).trans hnorm
    have hden_pos : 0 < 1 + c_shift * hS.isHermitian.eigenvalues i := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le (by nlinarith) 2)
  have htr_sum : S.trace.re = ∑ i : Fin n, hS.isHermitian.eigenvalues i := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues]; simp
  have hcs : (S.trace.re) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, hS.isHermitian.eigenvalues i ^ 2 := by
    rw [htr_sum]; simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := hS.isHermitian.eigenvalues)
  have htr_ge : (n : ℝ) * c_S ≤ S.trace.re := by linarith [(le_div_iff₀ hn_pos).mp htr]
  have hsum_sq_ge : (n : ℝ) * c_S ^ 2 ≤ ∑ i : Fin n, hS.isHermitian.eigenvalues i ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hn_pos.le hcS.le) htr_ge 2
    exact le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * ((n : ℝ) * c_S ^ 2) ≤
      (n : ℝ) * ∑ i : Fin n, hS.isHermitian.eigenvalues i ^ 2) hn_pos
  have hmul := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hsum_sq_ge (sq_nonneg _)).trans hsum_ge)
    (one_div_pos.mpr hK_pos).le
  calc
    ((n : ℝ) / K_val) * c_S ^ 2 / (1 + c_shift * C_S) ^ 2
        = (1 / K_val) * ((n : ℝ) * c_S ^ 2 / (1 + c_shift * C_S) ^ 2) := by ring
    _ ≤ (1 / K_val) * ∑ i : Fin n, (hS.isHermitian.eigenvalues i /
          (1 + c_shift * hS.isHermitian.eigenvalues i)) ^ 2 := hmul

private lemma trace_resolvent_le_card_mul_norm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) {K_val C_S b_S c_shift : ℝ} (hK_pos : 0 < K_val)
    (hnorm : ‖S‖ ≤ C_S) (hC_nn : 0 ≤ C_S) (hb : (n : ℝ) / K_val ≤ b_S) (hc_nn : 0 ≤ c_shift) :
    (1 / K_val) * (S * kroneckerResolventR S c_shift).trace.re ≤ b_S * C_S := by
  rw [trace_mul_kroneckerResolventR_re hS hc_nn]
  have hsum_le : ∑ i : Fin n,
      hS.isHermitian.eigenvalues i / (1 + c_shift * hS.isHermitian.eigenvalues i) ≤
      (n : ℝ) * C_S := by
    calc
      ∑ i : Fin n, hS.isHermitian.eigenvalues i / (1 + c_shift * hS.isHermitian.eigenvalues i)
          ≤ ∑ _ : Fin n, C_S := Finset.sum_le_sum fun i _ ↦ by
            have hlam_nn := hS.eigenvalues_nonneg i
            exact (div_le_self hlam_nn (by nlinarith)).trans
              ((eigenvalues_le_l2_opNorm hS i).trans hnorm)
      _ = (n : ℝ) * C_S := by simp [Finset.sum_const]
  calc
    (1 / K_val) * ∑ i : Fin n,
        hS.isHermitian.eigenvalues i / (1 + c_shift * hS.isHermitian.eigenvalues i)
        ≤ (1 / K_val) * ((n : ℝ) * C_S) :=
      mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hK_pos).le
    _ = ((n : ℝ) / K_val) * C_S := by ring
    _ ≤ b_S * C_S := mul_le_mul_of_nonneg_right hb hC_nn

private lemma gamma_lower_bound_of_le_shift {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) {K_val C_S c_S a_S c_shift c_max : ℝ} (hn : 1 ≤ n)
    (hK_pos : 0 < K_val) (hnorm : ‖S‖ ≤ C_S) (hC_pos : 0 < C_S) (hcS : 0 < c_S)
    (htr : c_S ≤ S.trace.re / (n : ℝ)) (ha_pos : 0 < a_S) (ha_le : a_S ≤ (n : ℝ) / K_val)
    (hc_nn : 0 ≤ c_shift) (hc_le : c_shift ≤ c_max) :
    a_S * c_S ^ 2 / (1 + c_max * C_S) ^ 2 ≤
      (1 / K_val) * ((S * kroneckerResolventR S c_shift) ^ 2).trace.re := by
  have hbase := gamma_lower_bound hS hn hK_pos hnorm hcS htr hc_nn
  have hden1_pos : 0 < 1 + c_shift * C_S := by positivity
  have hden_le : 1 + c_shift * C_S ≤ 1 + c_max * C_S := by
    linarith [mul_le_mul_of_nonneg_right hc_le hC_pos.le]
  have hnum : a_S * c_S ^ 2 ≤ ((n : ℝ) / K_val) * c_S ^ 2 :=
    mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
  have hden_sq := pow_le_pow_left₀ hden1_pos.le hden_le 2
  exact ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden1_pos) hden_sq).trans
    (div_le_div_of_nonneg_right hnum (sq_nonneg _))).trans hbase

/-- **Uniform variance lower bound along any regular Kronecker schedule** (proved under standard
Lean axioms). There exists `v₀ > 0` such that `kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k)
(1 / K k) ρ ≥ v₀` for all `k : ℕ`, ensuring that the CLT standardizing denominator `√V_k` never
degenerates. -/
theorem IsKroneckerAsymptoticSchedule.exists_pos_le_kroneckerVariance {Nr Nt N M K : ℕ → ℕ}
    {A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ}
    {B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ}
    (h : IsKroneckerAsymptoticSchedule (K := K) A B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ k : ℕ,
      v₀ ≤ kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ := by
  have hsched := h; rw [isKroneckerAsymptoticSchedule_iff] at hsched
  rcases hsched with ⟨_, ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hdim⟩,
    ⟨C_R, C_T, hCR_pos, hCT_pos, hnorm⟩, ⟨c_R, c_T, hcR_pos, hcT_pos, htr⟩⟩
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
  let gR0 : ℝ := a₁ * c_R ^ 2 / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let gT0 : ℝ := a₂ * c_T ^ 2 / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  have hgR0_pos : 0 < gR0 := by positivity
  have hgT0_pos : 0 < gT0 := by positivity
  refine ⟨ρ ^ 2 * gR0 * gT0, by positivity, fun k ↦ ?_⟩
  set RR := A k * (A k)ᴴ; set RT := (B k)ᴴ * B k; set α : ℝ := 1 / (K k : ℝ)
  have ⟨hRR, hRR_ne, hRT, hRT_ne, hα⟩ := h.posSemidef_and_ne_zero k
  rcases hdim k with ⟨hNr1, hNt1, hK1, ha₁_le, hle_b₁, ha₂_le, hle_b₂⟩
  rcases hnorm k with ⟨hnormR, hnormT⟩; rcases htr k with ⟨htrR, htrT⟩
  have hK_pos : (0 : ℝ) < (K k : ℝ) := Nat.cast_pos.mpr hK1
  have hf_pos := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hf_le : (kroneckerFixedPoint RR RT α ρ).1 ≤ b₁ * C_R := by
    rw [kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα hρ]
    exact trace_resolvent_le_card_mul_norm hRR hK_pos hnormR hCR_pos.le hle_b₁
      (mul_pos hρ hft_pos).le
  have hft_le : (kroneckerFixedPoint RR RT α ρ).2 ≤ b₂ * C_T := by
    rw [kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα hρ]
    exact trace_resolvent_le_card_mul_norm hRT hK_pos hnormT hCT_pos.le hle_b₂
      (mul_pos hρ hf_pos).le
  have hγR_ge : gR0 ≤ kroneckerGammaR RR RT α ρ := by
    rw [kroneckerGammaR_def]
    exact gamma_lower_bound_of_le_shift hRR hNr1 hK_pos hnormR hCR_pos hcR_pos htrR ha₁ ha₁_le
      (mul_pos hρ hft_pos).le (mul_le_mul_of_nonneg_left hft_le hρ.le)
  have hγT_ge : gT0 ≤ kroneckerGammaT RR RT α ρ := by
    rw [kroneckerGammaT_def]
    exact gamma_lower_bound_of_le_shift hRT hNt1 hK_pos hnormT hCT_pos hcT_pos htrT ha₂ ha₂_le
      (mul_pos hρ hf_pos).le (mul_le_mul_of_nonneg_left hf_le hρ.le)
  have hprod_ge : ρ ^ 2 * gR0 * gT0 ≤
      ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ := by
    have h1 := mul_le_mul hγR_ge hγT_ge hgT0_pos.le
      (kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hρ).le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
  have hlt1 := sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα hρ
  rw [kroneckerVariance_def]
  have hlog_le := Real.log_le_sub_one_of_pos (x := 1 - ρ ^ 2 * kroneckerGammaR RR RT α ρ *
    kroneckerGammaT RR RT α ρ) (by linarith)
  linarith

/-- Non-vacuity witness (under standard Lean axioms): the equal-dimension isotropic identity
schedule `Nr k = Nt k = N k = M k = K k = k + 1` with `A k = 1` and `B k = 1` satisfies
`IsKroneckerAsymptoticSchedule`. -/
theorem isotropic_isKroneckerAsymptoticSchedule :
    IsKroneckerAsymptoticSchedule (K := fun k ↦ k + 1)
      (fun k ↦ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
      (fun k ↦ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) := by
  rw [isKroneckerAsymptoticSchedule_iff]
  refine ⟨tendsto_add_atTop_nat 1,
    ⟨1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl, fun k ↦ ?_⟩,
    ⟨1, 1, zero_lt_one, zero_lt_one, fun _ ↦ by simp⟩,
    ⟨1, 1, zero_lt_one, zero_lt_one, fun k ↦ ?_⟩⟩
  · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [div_self hk]
  · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [Matrix.trace_one, div_self hk]

end AsymptoticSchedule

/-! ### 3. Deterministic EMI Equivalent and Gaussian Central Limit Theorem -/

section LimitTheorems

/-- **Couillet–Debbah–Silverstein / Hachem et al. deterministic ergodic mutual information
equivalent for Kronecker complex Gaussian channels** (R. Couillet, M. Debbah, and
J. W. Silverstein, *IEEE Trans. Inf. Theory* 57(6) (2011), 3493–3514, Theorem 1 & Proposition 2;
W. Hachem, O. Khorunzhiy, P. Loubaton, J. Najim, and L. Pastur, *IEEE Trans. Inf. Theory* 54(9)
(2008), 3987–4004, Theorem 1).

Along any regular large-dimensional Kronecker schedule `IsKroneckerAsymptoticSchedule` and for
any SNR `ρ > 0`, the unnormalized bias between the expected log-determinant mutual information of
`(1 / √(K k)) • (A k * W * B k)` under `W ~ stdComplexGaussianMatrix (N k) (M k)` and the
canonical deterministic equivalent `kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k)
(1 / (K k : ℝ)) ρ` converges to `0` as `k → ∞` (an `O(1 / K k)` Gaussian bias decay). -/
theorem couillet_debbah_silverstein_kronecker_emi
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hSched : IsKroneckerAsymptoticSchedule (K := K) A B)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k ↦
      (∫ W, kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W
        ∂stdComplexGaussianMatrix (N k) (M k)) -
      kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) atTop (𝓝 0) := by
  rw [isKroneckerAsymptoticSchedule_iff] at hSched
  rcases hSched with ⟨hNr_top, hdim, hnorm, htr⟩
  simpa only [kroneckerLogDetMI_def] using
    tendsto_kroneckerLogDetMI_sub_detEquiv_zero A B hNr_top hdim hnorm htr hρ

/-- **Hachem–Khorunzhiy–Loubaton–Najim–Pastur central limit theorem for Kronecker complex Gaussian
mutual information** (W. Hachem, O. Khorunzhiy, P. Loubaton, J. Najim, and L. Pastur, *IEEE Trans.
Inf. Theory* 54(9) (2008), 3987–4004, Theorem 2).

Along any regular large-dimensional Kronecker schedule `IsKroneckerAsymptoticSchedule` and for
any SNR `ρ > 0`, the standardized log-determinant mutual information
`(kroneckerLogDetMI ρ (1 / K k) (A k) (B k) W - C̄_k) / √V_k` under
`W ~ stdComplexGaussianMatrix (N k) (M k)` converges in distribution to the standard real Gaussian
measure `gaussianReal 0 1`. Because the entries of `W` are proper complex Gaussian (zero fourth
cumulant and zero pseudovariance), all non-Gaussian cumulant shifts vanish identically. -/
theorem hachem_kronecker_mutual_info_clt
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hSched : IsKroneckerAsymptoticSchedule (K := K) A B)
    {ρ : ℝ} (hρ : 0 < ρ) :
    TendstoInDistribution
      (fun k W ↦
        (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ))
      atTop id
      (fun k ↦ stdComplexGaussianMatrix (N k) (M k))
      (gaussianReal 0 1) := by
  rw [isKroneckerAsymptoticSchedule_iff] at hSched
  rcases hSched with ⟨hNr_top, hdim, hnorm, htr⟩
  simpa only [kroneckerLogDetMI_def] using
    tendstoInDistribution_kroneckerLogDetMI_standardized A B hNr_top hdim hnorm htr hρ

end LimitTheorems

/-! ### 4. Corollaries: Normalized EMI Convergence and Asymptotic Outage Probabilities -/

section Corollaries

/-- Normalized per-receive-antenna ergodic mutual information convergence:
`(1 / Nr k) * 𝔼[C_k] - (1 / Nr k) * C̄_k → 0` as `k → ∞`. -/
theorem couillet_debbah_silverstein_kronecker_emi_normalized
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hSched : IsKroneckerAsymptoticSchedule (K := K) A B)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k ↦
      (1 / (Nr k : ℝ)) *
        (∫ W, kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W
          ∂stdComplexGaussianMatrix (N k) (M k)) -
      (1 / (Nr k : ℝ)) *
        kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) atTop (𝓝 0) := by
  have hbias := couillet_debbah_silverstein_kronecker_emi A B hSched hρ
  have hinv : Tendsto (fun k ↦ 1 / (Nr k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hSched.1)
  have hmul := hinv.mul hbias; rw [mul_zero] at hmul
  exact hmul.congr fun k ↦ by ring

private lemma measureReal_map_Iio_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (z : ℝ) :
    (μ.map X).real (Iio z) = μ.real {ω | X ω < z} := by
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Iio]
  rfl

/-- Asymptotic convergence of the strict-tail distribution function of the standardized Kronecker
log-determinant mutual information to `cdf (gaussianReal 0 1) z` at every `z : ℝ`. -/
theorem hachem_kronecker_standardized_cdf_tendsto
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hSched : IsKroneckerAsymptoticSchedule (K := K) A B)
    {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    Tendsto (fun k ↦
      (stdComplexGaussianMatrix (N k) (M k)).real {W |
        (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) < z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  have hclt := hachem_kronecker_mutual_info_clt A B hSched hρ
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hfr_sub : frontier (Iio z) ⊆ {z} := by
    rw [frontier, isOpen_Iio.interior_eq, closure_Iio]
    exact fun x hx ↦ le_antisymm hx.1 (le_of_not_gt hx.2)
  have hbdry : ((gaussianReal 0 1).map id) (frontier (Iio z)) = 0 := by
    rw [Measure.map_id]; exact measure_mono_null hfr_sub (measure_singleton z)
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hclt.tendsto (E := Iio z) hbdry
  have hreal : Tendsto (fun k ↦
      (((stdComplexGaussianMatrix (N k) (M k)).map (fun W ↦
        (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ)))
        (Iio z)).toReal)
      atTop (𝓝 ((((gaussianReal 0 1).map id) (Iio z)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 1).map id) (Iio z))).comp hport
  rw [Measure.map_id] at hreal
  have hlim_eq : ((gaussianReal 0 1) (Iio z)).toReal = cdf (gaussianReal 0 1) z := by
    rw [cdf_eq_real, measureReal_def]; congr 1
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton z),
      measure_singleton z, add_zero]
  rw [hlim_eq] at hreal
  refine hreal.congr fun k ↦ ?_
  simpa only [measureReal_def] using measureReal_map_Iio_eq (hclt.forall_aemeasurable k) z

/-- Asymptotic Gaussian outage probability approximation for rate sequences `R : ℕ → ℝ` whose
standardized z-score `(R k - C̄_k) / √V_k` converges to a finite limit `z : ℝ`. -/
theorem hachem_kronecker_outage_prob_approx
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hSched : IsKroneckerAsymptoticSchedule (K := K) A B)
    {ρ : ℝ} (hρ : 0 < ρ) {R : ℕ → ℝ} {z : ℝ}
    (hR : Tendsto (fun k ↦
      (R k - kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
        Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ))
      atTop (𝓝 z)) :
    Tendsto (fun k ↦
      (stdComplexGaussianMatrix (N k) (M k)).real {W |
        kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W < R k} -
      cdf (gaussianReal 0 1)
        ((R k - kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ)))
      atTop (𝓝 0) := by
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hcdf_R := hcont.continuousAt.tendsto.comp hR
  have hprob : Tendsto (fun k ↦
      (stdComplexGaussianMatrix (N k) (M k)).real {W |
        kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W < R k})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨u, huz, hau⟩ := ((hcont.continuousAt.eventually (lt_mem_nhds ha))).exists_lt
      have hstd := hachem_kronecker_standardized_cdf_tendsto A B hSched hρ u
      filter_upwards [(tendsto_order.1 hR).1 u huz, (tendsto_order.1 hstd).1 a hau]
        with k hR_gt hstd_gt
      have ⟨hRR, hRR_ne, hRT, hRT_ne, hα⟩ := hSched.posSemidef_and_ne_zero k
      have hV_pos := Real.sqrt_pos.mpr (kroneckerVariance_pos hRR hRR_ne hRT hRT_ne hα hρ)
      refine hstd_gt.trans_le (measureReal_mono fun W hW ↦ ?_)
      simp only [mem_ofPred_eq] at hW ⊢
      linarith [(div_lt_div_iff_of_pos_right hV_pos).mp (lt_trans hW hR_gt)]
    · obtain ⟨v, hzv, hvb⟩ := ((hcont.continuousAt.eventually (gt_mem_nhds hb))).exists_gt
      have hstd := hachem_kronecker_standardized_cdf_tendsto A B hSched hρ v
      filter_upwards [(tendsto_order.1 hR).2 v hzv, (tendsto_order.1 hstd).2 b hvb]
        with k hR_lt hstd_lt
      have ⟨hRR, hRR_ne, hRT, hRT_ne, hα⟩ := hSched.posSemidef_and_ne_zero k
      have hV_pos := Real.sqrt_pos.mpr (kroneckerVariance_pos hRR hRR_ne hRT hRT_ne hα hρ)
      refine lt_of_le_of_lt (measureReal_mono fun W hW ↦ ?_) hstd_lt
      simp only [mem_ofPred_eq] at hW ⊢
      have hsub : kroneckerLogDetMI ρ (1 / (K k : ℝ)) (A k) (B k) W -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ <
          R k - kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ := by linarith
      exact lt_trans ((div_lt_div_iff_of_pos_right hV_pos).mpr hsub) hR_lt
  have hsub := hprob.sub hcdf_R; rwa [sub_self] at hsub

end Corollaries

/-! ### 5. Hypothesis-Sharpness Counterexamples (Under Standard Lean Axioms) -/

section Sharpness
open scoped Matrix.Norms.L2Operator

/-- **Sharpness of positive normalized trace** (proved under standard Lean axioms): when `A k = 0`
identically (violating the positive trace lower bound in `IsKroneckerAsymptoticSchedule`),
`kroneckerLogDetMI` vanishes identically and no affine normalization
`(kroneckerLogDetMI ... - c k) / s k` can converge in distribution to `gaussianReal 0 1`. -/
theorem not_hachem_clt_of_zero_matrix
    {Nr Nt N M K : ℕ → ℕ}
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ) (ρ : ℝ) (c s : ℕ → ℝ) :
    ¬ TendstoInDistribution
        (fun k W ↦
          (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (0 : Matrix (Fin (Nr k)) (Fin (N k)) ℂ) (B k) W -
            c k) / s k)
        atTop id
        (fun k ↦ stdComplexGaussianMatrix (N k) (M k))
        (gaussianReal 0 1) := by
  intro hclt
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hcont0 : ContinuousAt (cdf ((gaussianReal 0 1).map id)) 0 := by
    rw [Measure.map_id]; exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
  have hcdf0 := hclt.tendsto_cdf_of_continuousAt hcont0
  simp only [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf0
  have h01 : ∀ k : ℕ,
      cdf ((stdComplexGaussianMatrix (N k) (M k)).map (fun W ↦
        (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (0 : Matrix (Fin (Nr k)) (Fin (N k)) ℂ) (B k) W -
          c k) / s k)) 0 ∈ ({(0 : ℝ), 1} : Set ℝ) := by
    intro k
    have hconst : (fun W : Matrix (Fin (N k)) (Fin (M k)) ℂ ↦
        (kroneckerLogDetMI ρ (1 / (K k : ℝ)) (0 : Matrix (Fin (Nr k)) (Fin (N k)) ℂ) (B k) W -
          c k) / s k) = fun _ ↦ (-c k) / s k := by funext W; simp
    rw [hconst, Measure.map_const, measure_univ, one_smul, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hmem : (-c k) / s k ∈ Iic (0 : ℝ)
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hhalf : (1 / 2 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) :=
    (isClosed_singleton.union isClosed_singleton).mem_of_tendsto hcdf0 (Eventually.of_forall h01)
  norm_num at hhalf

/-- **Sharpness of dimension divergence `Tendsto Nr atTop atTop`** (proved under standard Lean
axioms): for constant `1 × 1` identity matrices (`Nr k = Nt k = N k = M k = K k = 1`,
`A k = B k = 1`), every bounded-aspect-ratio, bounded-norm, and positive-trace condition of
`IsKroneckerAsymptoticSchedule` holds, yet the standardized log-determinant mutual information
fails to converge in distribution to `gaussianReal 0 1` for every `ρ > 0`, since
`kroneckerLogDetMI ≥ 0` is bounded below while `gaussianReal 0 1` has full real support. -/
theorem not_hachem_clt_of_constant_one_dim {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ _ : ℕ, ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ‖ ≤ 1 ∧
      1 ≤ ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ).trace.re / (1 : ℝ)) ∧
    ¬ TendstoInDistribution
        (fun (_ : ℕ) (W : Matrix (Fin 1) (Fin 1) ℂ) ↦
          (kroneckerLogDetMI ρ 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) W -
            kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ) /
            Real.sqrt (kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ)
              (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ))
        atTop id
        (fun _ ↦ stdComplexGaussianMatrix 1 1)
        (gaussianReal 0 1) := by
  refine ⟨fun _ ↦ by simp [Matrix.trace_one], ?_⟩
  intro hclt
  let X : Matrix (Fin 1) (Fin 1) ℂ → ℝ := fun W ↦
    (kroneckerLogDetMI ρ 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) W -
      kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ) /
      Real.sqrt (kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ)
  have hX_meas : AEMeasurable X (stdComplexGaussianMatrix 1 1) := hclt.forall_aemeasurable 0
  have hlaw : (stdComplexGaussianMatrix 1 1).map X = gaussianReal 0 1 := by
    simpa [Measure.map_id] using
      tendstoInDistribution_unique (fun _ : ℕ ↦ X) (tendstoInDistribution_const hX_meas) hclt
  set Cbar := kroneckerDetEquiv (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ
  set V := kroneckerVariance (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ρ
  have h1_ne : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; simp at this
  have hsqrtV_pos : 0 < Real.sqrt V :=
    Real.sqrt_pos.mpr (kroneckerVariance_pos PosSemidef.one h1_ne PosSemidef.one h1_ne
      zero_lt_one hρ)
  set s : ℝ := -Cbar / Real.sqrt V - 1
  have hpre_empty : X ⁻¹' Iic s = ∅ := by
    ext W; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    have hmi_nn := kroneckerLogDetMI_nonneg hρ.le 1 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) W
    have hge : -Cbar / Real.sqrt V ≤ X W := div_le_div_of_nonneg_right (by linarith) hsqrtV_pos.le
    linarith
  have hzero : ((stdComplexGaussianMatrix 1 1).map X).real (Iic s) = 0 := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic,
      hpre_empty, measure_empty, ENNReal.toReal_zero]
  have hpos : 0 < (gaussianReal 0 1).real (Iic s) := by
    rw [← cdf_eq_real]; exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero s
  rw [hlaw] at hzero; linarith

end Sharpness
end ProbabilityTheory
