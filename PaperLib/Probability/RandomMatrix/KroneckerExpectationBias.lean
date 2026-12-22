module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerGaussianIBP
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian Expectation Bias and Deterministic Equivalent for Kronecker Channels

Quantitative `O(α²)` fixed-point and linear-resolvent deterministic equivalents, spectral
invariance of deterministic capacity and fluctuation variance, exact rectangular diagonalization
invariance under `stdComplexGaussianMatrix`, and the `O(α)` ergodic mutual information (EMI)
deterministic equivalent for Kronecker-structured complex Gaussian channels. All results are proved
under standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Quantitative `O(α²)` fixed-point errors and `O(α)` EMI integrand bound -/

section FixedPointBias

private lemma l2_opNorm_mul5_le {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) (X₄ : Matrix (Fin m₄) (Fin m₅) ℂ)
    (X₅ : Matrix (Fin m₅) (Fin m₆) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄ * X₅‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ * ‖X₅‖ := by
  calc ‖X₁ * X₂ * X₃ * X₄ * X₅‖ ≤ ‖X₁ * X₂ * X₃ * X₄‖ * ‖X₅‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖X₁ * X₂ * X₃‖ * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((‖X₁ * X₂‖ * ‖X₃‖) * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (((‖X₁‖ * ‖X₂‖) * ‖X₃‖) * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _

/-- **`O(α²)` residual bound between `𝔼[α tr(A Q)]` and `α tr(A R₁)`** at `R₁ = R(t * betaTBar.re)`,
valid for any matrix `A : Matrix (Fin Nr) (Fin Nr) ℂ`. -/
theorem norm_integral_trace_mul_kroneckerLeftRes_sub_resolvent_le
    {Nr Nt : ℕ} {α t C_R C_T : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let betaTBar := ∫ y,
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ
    let R₁ := kroneckerResolventR D_R (t * betaTBar.re)
    ‖(∫ z, (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        (α : ℂ) * (A * R₁).trace‖ ≤
      (1 / 4) * t ^ 2 * (((Nr : ℝ) + (Nt : ℝ)) * α) * C_R ^ 2 * C_T ^ 2 * ‖A‖ * α ^ 2 := by
  intro μ D_R D_T betaTBar R₁
  set betaT := fun z ↦
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set M := D_R * R₁ * A
  set g := fun z ↦ (α : ℂ) * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  have hIBP := integral_trace_mul_kroneckerLeftRes_eq_sub_cov (lamR := lamR) (lamT := lamT)
    hα ht hR hT A
  dsimp only at hIBP
  have hdiff : (∫ z,
    (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (α : ℂ) * (A * R₁).trace = -(t : ℂ) * ∫ z, (betaT z - betaTBar) * g z ∂μ := by
    rw [integral_const_mul, hIBP, mul_sub, sub_sub_cancel_left]
    rw [show -((α : ℂ) * ((t : ℂ) * ∫ z, (betaT z - betaTBar) *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ)) =
        -(t : ℂ) * ((α : ℂ) * ∫ z, (betaT z - betaTBar) *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            D_R * R₁).trace ∂μ) by ring,
      ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have htr : (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace =
        (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace := by
      dsimp only [M]
      rw [Matrix.mul_assoc A, Matrix.mul_assoc A, Matrix.trace_mul_comm A,
        Matrix.mul_assoc (kroneckerLeftRes _ t), Matrix.mul_assoc (kroneckerLeftRes _ t),
        Matrix.trace_mul_comm (kroneckerLeftRes _ t)]
    rw [htr]; dsimp only [g]; ring
  rw [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
  have hM_norm : ‖M‖ ≤ C_R * ‖A‖ := by
    obtain ⟨_, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα ht hT hCT
    calc ‖D_R * R₁ * A‖ ≤ (‖D_R‖ * ‖R₁‖) * ‖A‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (C_R * 1) * ‖A‖ := by
          gcongr
          · exact norm_diagonal_ofReal_le hR hCR hCR_nn
          · exact norm_kroneckerResolventR_le_one (posSemidef_diagonal_ofReal hR)
              (mul_nonneg ht hbetaT_nn)
      _ = C_R * ‖A‖ := by ring
  have hDT_norm : ‖D_T‖ ≤ C_T := norm_diagonal_ofReal_le hT hCT hCT_nn
  have hV1 : ∫ z, ‖betaT z - betaTBar‖ ^ 2 ∂μ ≤
      (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T ^ 3 :=
    (variance_trace_mul_kroneckerRightRes_le hα ht hR hT hCR hCT hCR_nn hCT_nn D_T).trans <| by
      calc _ ≤ (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * C_T ^ 2 := by gcongr
        _ = _ := by ring
  have hV2 : ∫ z, ‖g z - ∫ y, g y ∂μ‖ ^ 2 ∂μ ≤
      (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2 :=
    (variance_trace_mul_kroneckerLeftRes_le hα ht hR hT hCR hCT hCR_nn hCT_nn M).trans <| by
      calc _ ≤ (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * (C_R * ‖A‖) ^ 2 := by
            gcongr
        _ = _ := by ring
  have hcs := norm_integral_mul_centered_le
    (memLp_const_mul_trace_rightRes hα ht lamR lamT D_T)
    (memLp_const_mul_trace_leftRes hα ht lamR lamT M) (by positivity) hV1 hV2
  rw [← Real.sqrt_mul (by positivity),
    show ((1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T ^ 3) *
        ((1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2) =
      ((1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * C_R ^ 2 * C_T ^ 2 * ‖A‖ * α ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)] at hcs
  exact (mul_le_mul_of_nonneg_left hcs ht).trans_eq (by ring)

private lemma resolvent_diff_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : D.PosSemidef) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    kroneckerResolventR D c₁ - kroneckerResolventR D c₂ =
      -((c₁ - c₂ : ℝ) : ℂ) • (kroneckerResolventR D c₁ * D * kroneckerResolventR D c₂) := by
  set R₁ := kroneckerResolventR D c₁; set R₂ := kroneckerResolventR D c₂
  have h1 : R₁ * (1 + (c₁ : ℂ) • D) = 1 := by
    dsimp only [R₁]; rw [kroneckerResolventR_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul_of_posSemidef hD hc₁)
  have h2 : (1 + (c₂ : ℂ) • D) * R₂ = 1 := by
    dsimp only [R₂]; rw [kroneckerResolventR_def]
    exact Matrix.mul_nonsing_inv _ (isUnit_det_one_add_smul_of_posSemidef hD hc₂)
  calc R₁ - R₂ = R₁ * ((1 + (c₂ : ℂ) • D) * R₂) - (R₁ * (1 + (c₁ : ℂ) • D)) * R₂ := by
        rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
    _ = -((c₁ - c₂ : ℝ) : ℂ) • (R₁ * D * R₂) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Complex.ofReal_sub, sub_smul, neg_sub, Matrix.mul_assoc]; abel

/-- Explicit schedule-dependent constant governing the `O(α)` ergodic mutual information
bias bound for Kronecker complex Gaussian channels. -/
noncomputable def kroneckerEMIBiasConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
  let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
  b₂ * C_T * C_f + b₁ * C_R * C_ft + (1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2

/-- Definitional expansion of `kroneckerEMIBiasConst`. -/
theorem kroneckerEMIBiasConst_def (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) :
    kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ =
      let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
      let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
      let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
      let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
      let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
      let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
      b₂ * C_T * C_f + b₁ * C_R * C_ft +
        (1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 := by
  unfold kroneckerEMIBiasConst; rfl

private lemma diagonal_ne_zero_of_mean_pos {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hmean : c ≤ (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re / (n : ℝ)) :
    Matrix.diagonal (fun i ↦ (lam i : ℂ)) ≠ 0 := by
  intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at hmean; linarith

section UniformRegularity
variable {Nr Nt : ℕ} {α t a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
  {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
  (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T) (hα : 0 < α)
  (ht : t ∈ Set.Ioc 0 ρ)
  (hcardR_lo : a₁ ≤ (Nr : ℝ) * α) (hcardR_hi : (Nr : ℝ) * α ≤ b₁)
  (hcardT_lo : a₂ ≤ (Nt : ℝ) * α) (hcardT_hi : (Nt : ℝ) * α ≤ b₂)
  (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
  (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
  (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
  (hmeanR : c_R ≤ (Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace.re / (Nr : ℝ))
  (hmeanT : c_T ≤ (Matrix.diagonal (fun j ↦ (lamT j : ℂ))).trace.re / (Nt : ℝ))
  (hα_small : (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 ≤
    min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
      (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2))
include ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT
  hCR_pos hCT_pos hmeanR hmeanT hα_small

/-- **Quantitative `O(α²)` fixed-point error bounds** for `(betaBar.re, betaTBar.re)` vs
`kroneckerFixedPoint D_R D_T α t` uniformly on `t ∈ (0, ρ]`. -/
theorem kroneckerFixedPoint_expectation_error_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let betaBar := ∫ z,
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ
    let betaTBar := ∫ z,
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
    let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    θ' < 1 ∧
      |betaBar.re - (kroneckerFixedPoint D_R D_T α t).1| ≤
        ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res * α ^ 2 ∧
      |betaTBar.re - (kroneckerFixedPoint D_R D_T α t).2| ≤
        ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res * α ^ 2 := by
  intro μ D_R D_T betaBar betaTBar ηR ηT θ' K_res
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hR
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hT
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ : 0 < b₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hρ : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
  obtain ⟨_, hbeta1_nn, hbeta1_le⟩ := integral_beta_props (lamT := lamT) hα.le ht.1.le hR hCR
  obtain ⟨_, hbeta2_nn, hbeta2_le⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  have hsum_card : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂ := by linarith
  have ht_le : t ≤ ρ := ht.2
  have hres₁ : |betaBar.re - α * (D_R * kroneckerResolventR D_R (t * betaTBar.re)).trace.re| ≤
      K_res * α ^ 2 := by
    have h1 := norm_integral_trace_mul_kroneckerLeftRes_sub_resolvent_le
      (lamR := lamR) (lamT := lamT) hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le D_R
    rw [show betaBar.re - α * (D_R * kroneckerResolventR D_R (t * betaTBar.re)).trace.re =
      (betaBar - (α : ℂ) * (D_R * kroneckerResolventR D_R (t * betaTBar.re)).trace).re by
      simp [Complex.sub_re, Complex.mul_re]]
    have hDR_le : ‖D_R‖ ≤ max C_R C_T :=
      (norm_diagonal_ofReal_le hR hCR hCR_pos.le).trans (le_max_left _ _)
    have ht_nn : 0 ≤ t := ht.1.le
    dsimp only [K_res]
    calc _ ≤ ‖betaBar - (α : ℂ) * (D_R * kroneckerResolventR D_R (t * betaTBar.re)).trace‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (1 / 4) * t ^ 2 * (((Nr : ℝ) + (Nt : ℝ)) * α) * C_R ^ 2 * C_T ^ 2 * ‖D_R‖ * α ^ 2 := h1
      _ ≤ (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 := by gcongr
  have hres₂ : |betaTBar.re - α * (D_T * kroneckerResolventR D_T (t * betaBar.re)).trace.re| ≤
      K_res * α ^ 2 := by
    let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
    have hbeta1_eq : betaBar = ∫ w, (α : ℂ) *
        (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
      rw [← integral_swapConj (fun w ↦ (α : ℂ) *
        (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [kroneckerRightRes_swapConj])
    have hbeta2_eq : betaTBar = ∫ w, (α : ℂ) *
        (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
      rw [← integral_swapConj (fun w ↦ (α : ℂ) *
        (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [kroneckerLeftRes_swapConj])
    have h2 := norm_integral_trace_mul_kroneckerLeftRes_sub_resolvent_le
      (lamR := lamT) (lamT := lamR) hα.le ht.1.le hT hR hCT hCR hCT_pos.le hCR_pos.le D_T
    dsimp only at h2
    rw [← hbeta1_eq, ← hbeta2_eq] at h2
    rw [show betaTBar.re - α * (D_T * kroneckerResolventR D_T (t * betaBar.re)).trace.re =
      (betaTBar - (α : ℂ) * (D_T * kroneckerResolventR D_T (t * betaBar.re)).trace).re by
      simp [Complex.sub_re, Complex.mul_re]]
    have hDT_le : ‖D_T‖ ≤ max C_R C_T :=
      (norm_diagonal_ofReal_le hT hCT hCT_pos.le).trans (le_max_right _ _)
    have ht_nn : 0 ≤ t := ht.1.le
    dsimp only [K_res]
    calc _ ≤ ‖betaTBar - (α : ℂ) * (D_T * kroneckerResolventR D_T (t * betaBar.re)).trace‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (1 / 4) * t ^ 2 * (((Nt : ℝ) + (Nr : ℝ)) * α) * C_T ^ 2 * C_R ^ 2 * ‖D_T‖ * α ^ 2 := h2
      _ = (1 / 4) * t ^ 2 * (((Nr : ℝ) + (Nt : ℝ)) * α) * C_R ^ 2 * C_T ^ 2 * ‖D_T‖ * α ^ 2 := by
          ring
      _ ≤ (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 := by gcongr
  have hpert := kroneckerFixedPoint_perturb_bound hDR hDT ha₁ ha₂ hcR hcT hα ht
    (by simpa [Fintype.card_fin] using hcardR_lo) (by simpa [Fintype.card_fin] using hcardR_hi)
    (by simpa [Fintype.card_fin] using hcardT_lo) (by simpa [Fintype.card_fin] using hcardT_hi)
    (eigenvalues_diagonal_ofReal_le hDR hCR) (eigenvalues_diagonal_ofReal_le hDT hCT)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    hbeta1_nn hbeta2_nn (hbeta1_le.trans (mul_le_mul_of_nonneg_right hcardR_hi hCR_pos.le))
    (hbeta2_le.trans (mul_le_mul_of_nonneg_right hcardT_hi hCT_pos.le))
    hres₁ hres₂ (by positivity) hα_small
  exact ⟨hpert.1, hpert.2.1.trans_eq (by ring), hpert.2.2.trans_eq (by ring)⟩

/-- **Deterministic equivalent for `𝔼[α tr(A Q)]`** with explicit `O(α²)` error bound for any
matrix `A : Matrix (Fin Nr) (Fin Nr) ℂ`. -/
theorem norm_integral_trace_mul_kroneckerLeftRes_sub_fixedPoint_le
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let ft := (kroneckerFixedPoint D_R D_T α t).2
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
    let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
    ‖(∫ z, (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        (α : ℂ) * (A * kroneckerResolventR D_R (t * ft)).trace‖ ≤
      ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft) * ‖A‖ * α ^ 2 := by
  intro μ D_R D_T ft ηR ηT θ' K_res C_ft
  set betaTBar := ∫ y,
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ
  set R₁ := kroneckerResolventR D_R (t * betaTBar.re)
  set R_ft := kroneckerResolventR D_R (t * ft)
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hR
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hT
  have hDR_ne : D_R ≠ 0 := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne : D_T ≠ 0 := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hft_pos : 0 < ft := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  obtain ⟨_, hbeta2_nn, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hsum_card : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂ := by linarith
  have ht_nn : 0 ≤ t := ht.1.le; have ht_le : t ≤ ρ := ht.2
  have h1' : ‖(∫ z,
    (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        (α : ℂ) * (A * R₁).trace‖ ≤
      (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * ‖A‖ * α ^ 2 :=
    (norm_integral_trace_mul_kroneckerLeftRes_sub_resolvent_le
      (lamR := lamR) (lamT := lamT) hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le A).trans
      (by gcongr)
  have h2 : ‖(α : ℂ) * (A * R₁).trace - (α : ℂ) * (A * R_ft).trace‖ ≤
      ρ * b₁ * C_R * C_ft * ‖A‖ * α ^ 2 := by
    rw [show (α : ℂ) * (A * R₁).trace - (α : ℂ) * (A * R_ft).trace =
        -(α : ℂ) * ((t * (betaTBar.re - ft) : ℝ) : ℂ) * (A * R₁ * D_R * R_ft).trace by
      rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub,
        resolvent_diff_eq hDR (mul_nonneg ht.1.le hbeta2_nn) (mul_pos ht.1 hft_pos).le,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        show t * betaTBar.re - t * ft = t * (betaTBar.re - ft) by ring]
      simp only [Matrix.mul_assoc]; ring,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα.le, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    have htr : ‖(A * R₁ * D_R * R_ft).trace‖ ≤ (Nr : ℝ) * (‖A‖ * C_R) := by
      have hn : ‖A * R₁ * D_R * R_ft‖ ≤ ‖A‖ * C_R := by
        have h := l2_opNorm_mul5_le (1 : Matrix (Fin Nr) (Fin Nr) ℂ) A R₁ D_R R_ft
        rw [Matrix.one_mul] at h
        exact h.trans <| (show _ ≤ 1 * ‖A‖ * 1 * C_R * 1 by
          gcongr
          · exact Matrix.l2_opNorm_one_le
          · exact norm_kroneckerResolventR_le_one hDR (mul_nonneg ht.1.le hbeta2_nn)
          · exact norm_diagonal_ofReal_le hR hCR hCR_pos.le
          · exact norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le).trans_eq (by ring)
      exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
        simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)
    have hρ : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
    have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
    have hb₂ : 0 < b₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
    have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
    calc α * (t * |betaTBar.re - ft|) * ‖(A * R₁ * D_R * R_ft).trace‖
        ≤ α * (ρ * (C_ft * α ^ 2)) * ((Nr : ℝ) * (‖A‖ * C_R)) := by gcongr; exact hfp.2.2
      _ = ρ * ((Nr : ℝ) * α) * C_R * C_ft * ‖A‖ * α ^ 2 := by ring
      _ ≤ ρ * b₁ * C_R * C_ft * ‖A‖ * α ^ 2 := by gcongr
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1' h2)).trans_eq (by ring)

/-- **Quantitative `O(α)` EMI integrand error bound**:
`|𝔼[Re tr(H Hᴴ Q(t))] - (1 / α) f(t) ft(t)| ≤ C_emi * α` uniformly on `t ∈ (0, ρ]`. -/
theorem abs_integral_trace_channel_quad_sub_fixedPoint_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let f := (kroneckerFixedPoint D_R D_T α t).1
    let ft := (kroneckerFixedPoint D_R D_T α t).2
    |∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ -
        (1 / α) * f * ft| ≤
      kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * α := by
  intro μ D_R D_T f ft
  rw [kroneckerEMIBiasConst_def]
  let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
  let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
  set beta := fun z ↦
    (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaT := fun z ↦
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaBar := ∫ z, beta z ∂μ; set betaTBar := ∫ z, betaT z ∂μ
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hR
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hT
  have hDR_ne : D_R ≠ 0 := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne : D_T ≠ 0 := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ : 0 < b₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hρ : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
  obtain ⟨hbeta_real, _, _⟩ := integral_beta_props (lamT := lamT) hα.le ht.1.le hR hCR
  obtain ⟨hbetaT_real, hbetaT_nn, hbetaT_le⟩ := integral_betaT_props (lamR :=
    lamR) hα.le ht.1.le hT hCT
  have hbetaT_hi : betaTBar.re ≤ b₂ * C_T :=
    hbetaT_le.trans (mul_le_mul_of_nonneg_right hcardT_hi hCT_pos.le)
  have hf_pos : 0 < f := kroneckerFixedPoint_fst_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hf_hi : f ≤ b₁ * C_R := kroneckerFixedPoint_fst_le hDR hDR_ne hDT hDT_ne hα ht.1
    (by simpa [Fintype.card_fin] using hcardR_hi) (eigenvalues_diagonal_ofReal_le hDR hCR)
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hint_HHQ : Integrable (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) μ := by
    rw [show (fun z ↦ (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) =
        fun z ↦ ((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace from
      funext fun z ↦ by
        rw [Matrix.one_mul, Matrix.mul_assoc _ (kroneckerDiagChannel _ _ _ z),
          Matrix.trace_mul_comm (kroneckerLeftRes _ t)]]
    exact integrable_trace_mul_leftRes_channel_quad ht.1.le 1
  have hbeta_mem := memLp_const_mul_trace_leftRes hα.le ht.1.le lamR lamT D_R
  have hbetaT_mem := memLp_const_mul_trace_rightRes hα.le ht.1.le lamR lamT D_T
  have hre_int : ∫ z, (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ =
      (1 / α) * (betaBar.re * betaTBar.re) +
        (1 / α) * (∫ z, (beta z - betaBar) * betaT z ∂μ).re := by
    have hcomm : ∫ z, (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ =
        (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ).re :=
      Complex.reCLM.integral_comp_comm hint_HHQ
    rw [hcomm, integral_trace_channel_mul_conjTranspose_mul_kroneckerLeftRes hα ht.1.le hR hT]
    have hsplit : ∫ z, beta z * betaT z ∂μ = betaBar * betaTBar +
        ∫ z, (beta z - betaBar) * betaT z ∂μ := by
      have hint1 : Integrable (fun z ↦ betaBar * betaT z) μ :=
        (hbetaT_mem.integrable one_le_two).const_mul _
      have hint2 : Integrable (fun z ↦ (beta z - betaBar) * betaT z) μ :=
        (hbeta_mem.sub (memLp_const _)).integrable_mul hbetaT_mem
      rw [show (fun z ↦ beta z * betaT z) =
        fun z ↦ betaBar * betaT z + (beta z - betaBar) * betaT z from
        funext fun _ ↦ by ring, integral_add hint1 hint2, integral_const_mul]
    rw [hsplit]
    have hbeta_real' : betaBar = (betaBar.re : ℂ) := hbeta_real
    have hbetaT_real' : betaTBar = (betaTBar.re : ℂ) := hbetaT_real
    have hre_prod : (betaBar * betaTBar).re = betaBar.re * betaTBar.re := by
      conv_lhs => rw [hbeta_real', hbetaT_real']
      simp [Complex.mul_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, hre_prod, mul_add]
  have hcov : |(∫ z, (beta z - betaBar) * betaT z ∂μ).re| ≤
      (1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * α ^ 2 := by
    have hDR_norm : ‖D_R‖ ≤ C_R := norm_diagonal_ofReal_le hR hCR hCR_pos.le
    have hDT_norm : ‖D_T‖ ≤ C_T := norm_diagonal_ofReal_le hT hCT hCT_pos.le
    have hsum_card : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂ := by linarith
    have ht_le : t ≤ ρ := ht.2
    have hV1 : ∫ z, ‖beta z - betaBar‖ ^ 2 ∂μ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T :=
      (variance_trace_mul_kroneckerLeftRes_le
        hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le D_R).trans <|
        by calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_R ^ 2 := by gcongr
          _ = _ := by ring
    have hV2 : ∫ z, ‖betaT z - betaTBar‖ ^ 2 ∂μ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 3 :=
      (variance_trace_mul_kroneckerRightRes_le
        hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le D_T).trans <|
        by calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_T ^ 2 := by gcongr
          _ = _ := by ring
    refine ((Complex.abs_re_le_norm _).trans
      (norm_integral_mul_centered_le hbeta_mem hbetaT_mem (by positivity) hV1 hV2)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),
      show ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T) *
          ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 3) =
        ((1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hprod_diff : |betaBar.re * betaTBar.re - f * ft| ≤
      (b₂ * C_T * C_f + b₁ * C_R * C_ft) * α ^ 2 := by
    have hbetaT_nn' : 0 ≤ betaTBar.re := hbetaT_nn
    have hCf_nn : 0 ≤ C_f := by have := sub_pos.mpr hfp.1; positivity
    have hfp1 : |betaBar.re - f| ≤ C_f * α ^ 2 := hfp.2.1
    have hfp2 : |betaTBar.re - ft| ≤ C_ft * α ^ 2 := hfp.2.2
    rw [show betaBar.re * betaTBar.re - f * ft =
      (betaBar.re - f) * betaTBar.re + f * (betaTBar.re - ft) by ring]
    calc _ ≤ |betaBar.re - f| * betaTBar.re + f * |betaTBar.re - ft| := by
          simpa only [abs_mul, abs_of_nonneg hbetaT_nn', abs_of_pos hf_pos] using abs_add_le
            ((betaBar.re - f) * betaTBar.re) (f * (betaTBar.re - ft))
      _ ≤ (C_f * α ^ 2) * (b₂ * C_T) + (b₁ * C_R) * (C_ft * α ^ 2) := by gcongr
      _ = (b₂ * C_T * C_f + b₁ * C_R * C_ft) * α ^ 2 := by ring
  rw [hre_int, show (1 / α) * (betaBar.re * betaTBar.re) +
      (1 / α) * (∫ z, (beta z - betaBar) * betaT z ∂μ).re - (1 / α) * f * ft =
      (1 / α) * (betaBar.re * betaTBar.re - f * ft) +
        (1 / α) * (∫ z, (beta z - betaBar) * betaT z ∂μ).re by ring]
  calc _ ≤ (1 / α) * |betaBar.re * betaTBar.re - f * ft| +
        (1 / α) * |(∫ z, (beta z - betaBar) * betaT z ∂μ).re| := by
        simpa only [abs_mul, abs_of_pos (one_div_pos.mpr hα)] using abs_add_le
          ((1 / α) * (betaBar.re * betaTBar.re - f * ft))
          ((1 / α) * (∫ z, (beta z - betaBar) * betaT z ∂μ).re)
    _ ≤ (1 / α) * ((b₂ * C_T * C_f + b₁ * C_R * C_ft) * α ^ 2) +
        (1 / α) * ((1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * α ^ 2) := by gcongr
    _ = (b₂ * C_T * C_f + b₁ * C_R * C_ft + (1 / 4) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2) * α := by
        have hα_ne : α ≠ 0 := hα.ne'; field_simp [hα_ne]

end UniformRegularity
end FixedPointBias

/-! ### Section 5: Theorem 1 — Deterministic EMI equivalent and asymptotic convergence -/

section DeterministicEMI

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hdet : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M.det)⁻¹) :=
    measurable_inv.comp (Continuous.matrix_det continuous_id).measurable
  have hadj : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
      by_cases h : a = j
      · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne h]; exact (continuous_apply b).comp (continuous_apply a)
  exact hdet.smul hadj.measurable

private lemma measurable_trace_channel_quad_leftRes {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    Measurable (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦
      (kroneckerDiagChannel α lamR lamT p.1 * (kroneckerDiagChannel α lamR lamT p.1)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT p.1) p.2).trace.re) := by
  have hH : Continuous (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦
      kroneckerDiagChannel α lamR lamT p.1) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [kroneckerDiagChannel_apply]
      exact continuous_const.mul ((continuous_apply (i, j)).comp continuous_fst)
  have hHadj : Continuous (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦
      (kroneckerDiagChannel α lamR lamT p.1)ᴴ) :=
    continuous_pi fun j ↦ continuous_pi fun i ↦
      continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp hH))
  have hHH := hH.matrix_mul hHadj
  have hQ : Measurable (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT p.1) p.2) := by
    simp_rw [kroneckerLeftRes_def]
    exact measurable_matrix_inv.comp
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).smul hHH)).measurable
  have hprod : Measurable (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦
      kroneckerDiagChannel α lamR lamT p.1 * (kroneckerDiagChannel α lamR lamT p.1)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT p.1) p.2) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (((continuous_apply k).comp ((continuous_apply i).comp hHH)).measurable).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hQ))
  exact Complex.continuous_re.measurable.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hprod))

/-- **Fubini representation for expected diagonal Kronecker mutual information**:
`𝔼[I(ρ)] = ∫ t in 0..ρ, 𝔼[Re tr(H Hᴴ Q(t))]` for `ρ ≥ 0`. -/
theorem integral_kroneckerDiagLogDetMI_eq_integral_trace
    {Nr Nt : ℕ} {ρ α : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (hρ : 0 ≤ ρ) :
    ∫ z, kroneckerDiagLogDetMI ρ α lamR lamT z
        ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 =
    ∫ t in (0 : ℝ)..ρ,
      ∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re
        ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 := by
  let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 ρ)
  let F : (Fin Nr × Fin Nt → ℂ) → ℝ → ℝ := fun z t ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re
  have hftc : ∀ z, kroneckerDiagLogDetMI ρ α lamR lamT z = ∫ t, F z t ∂ν := fun z ↦ by
    rw [kroneckerDiagLogDetMI_def, log_det_one_add_smul_re_eq_integral _ hρ,
      intervalIntegral.integral_of_le hρ]
  let g : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re
  have hg_int : Integrable g μ := by
    rw [show g = fun z ↦ ∑ i : Fin Nr, ∑ j : Fin Nt,
        (Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2 from funext fun z ↦ by
      simp only [g, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, kroneckerDiagChannel_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hz : z (i, j) * (starRingEnd ℂ) (z (i, j)) = ((‖z (i, j)‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hmul : ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j) *
          (((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (starRingEnd ℂ) (z (i, j))) =
          (((Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) ^ 2 * hz
      rw [hmul, Complex.ofReal_re]]
    refine integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin Nr × Fin Nt → ℂ) (1 : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ) (i, j)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hg_prod : Integrable (fun p : (Fin Nr × Fin Nt → ℂ) × ℝ ↦ g p.1) (μ.prod ν) := by
    simpa only [mul_one] using hg_int.mul_prod (integrable_const (1 : ℝ) (μ := ν))
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine hg_prod.mono' (measurable_trace_channel_quad_leftRes α lamR lamT).aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Set.Ioc 0 ρ :=
      Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd) |>.2
        (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with ⟨z, t⟩ ht
    have hPSD := Matrix.posSemidef_self_mul_conjTranspose (kroneckerDiagChannel α lamR lamT z)
    have hval : F z t = ∑ i : Fin Nr,
        hPSD.isHermitian.eigenvalues i / (1 + t * hPSD.isHermitian.eigenvalues i) := by
      simp only [F, kroneckerLeftRes_eq_kroneckerResolventR]
      exact trace_mul_kroneckerResolventR_re hPSD ht.1.le
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (by
      rw [hval]; exact Finset.sum_nonneg fun i _ ↦ div_nonneg (hPSD.eigenvalues_nonneg i)
        (by nlinarith [hPSD.eigenvalues_nonneg i, ht.1])), hval]
    calc ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i / (1 + t * hPSD.isHermitian.eigenvalues i)
        ≤ ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦
          div_le_self (hPSD.eigenvalues_nonneg i) (by nlinarith [hPSD.eigenvalues_nonneg i, ht.1])
      _ = g z := (trace_re_eq_sum_eigenvalues hPSD).symm
  simp_rw [hftc]; rw [integral_integral_swap hF_int, intervalIntegral.integral_of_le hρ]

/-- **Theorem 1 (Diagonal Gaussian EMI deterministic equivalent, `O(α)` bias)**:
`|𝔼[kroneckerDiagLogDetMI ρ α lamR lamT] - kroneckerDetEquiv D_R D_T α ρ| ≤ C_emi * ρ * α`. -/
theorem abs_integral_kroneckerDiagLogDetMI_sub_detEquiv_le
    {Nr Nt : ℕ} {α a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T) (hα : 0 < α) (hρ : 0 < ρ)
    (hcardR_lo : a₁ ≤ (Nr : ℝ) * α) (hcardR_hi : (Nr : ℝ) * α ≤ b₁)
    (hcardT_lo : a₂ ≤ (Nt : ℝ) * α) (hcardT_hi : (Nt : ℝ) * α ≤ b₂)
    (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
    (hmeanR : c_R ≤ (Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace.re / (Nr : ℝ))
    (hmeanT : c_T ≤ (Matrix.diagonal (fun j ↦ (lamT j : ℂ))).trace.re / (Nt : ℝ))
    (hα_small : (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 ≤
      min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
        (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    |∫ z, kroneckerDiagLogDetMI ρ α lamR lamT z ∂μ - kroneckerDetEquiv D_R D_T α ρ| ≤
      kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * ρ * α := by
  intro μ D_R D_T
  set C_emi := kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hR
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hT
  have hDR_ne : D_R ≠ 0 := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne : D_T ≠ 0 := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  rw [integral_kroneckerDiagLogDetMI_eq_integral_trace hρ.le,
    kroneckerDetEquiv_eq_integral hDR hDR_ne hDT hDT_ne hα hρ.le,
    intervalIntegral.integral_of_le hρ.le, intervalIntegral.integral_of_le hρ.le]
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 ρ)
  let h₁ : ℝ → ℝ := fun t ↦ ∫ z, (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ
  let h₂ : ℝ → ℝ := fun t ↦
    (1 / α) * (kroneckerFixedPoint D_R D_T α t).1 * (kroneckerFixedPoint D_R D_T α t).2
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hh₂_int : Integrable h₂ ν := by
    have hcont : ContinuousOn h₂ (Set.Ioo 0 ρ) := fun t ht ↦
      ((continuousAt_const.mul
        (continuousAt_kroneckerFixedPoint_fst hDR hDR_ne hDT hDT_ne hα ht.1)).mul
        (continuousAt_kroneckerFixedPoint_snd hDR hDR_ne hDT hDT_ne hα ht.1)).continuousWithinAt
    have hmeas : AEStronglyMeasurable h₂ ν := by
      rw [show ν = volume.restrict (Set.Ioo 0 ρ) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (integrable_const ((1 / α) * (b₁ * C_R) * (b₂ * C_T))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hf_pos := kroneckerFixedPoint_fst_pos hDR hDR_ne hDT hDT_ne hα ht.1
    have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
    have hf_le := kroneckerFixedPoint_fst_le hDR hDR_ne hDT hDT_ne hα ht.1
      (by simpa [Fintype.card_fin] using hcardR_hi) (eigenvalues_diagonal_ofReal_le hDR hCR)
    have hft_le := kroneckerFixedPoint_snd_le hDR hDR_ne hDT hDT_ne hα ht.1
      (by simpa [Fintype.card_fin] using hcardT_hi) (eigenvalues_diagonal_ofReal_le hDT hCT)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le (by positivity)) hft_le hft_pos.le
      (by positivity)
  have hh₁_int : Integrable h₁ ν := by
    have hF_meas : AEStronglyMeasurable h₁ ν :=
      ((measurable_trace_channel_quad_leftRes α lamR lamT).comp measurable_swap).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable
    refine (hh₂_int.norm.add (integrable_const (C_emi * α))).mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hbd := abs_integral_trace_channel_quad_sub_fixedPoint_le ha₁ ha₂ hcR hcT hα ht
      hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
    change |h₁ t - h₂ t| ≤ C_emi * α at hbd
    change ‖h₁ t‖ ≤ ‖h₂ t‖ + C_emi * α
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (h₁ t) (h₂ t)]
  change |∫ t, h₁ t ∂ν - ∫ t, h₂ t ∂ν| ≤ C_emi * ρ * α
  rw [← integral_sub hh₁_int hh₂_int]
  calc |∫ t, (h₁ t - h₂ t) ∂ν|
      ≤ ∫ t, |h₁ t - h₂ t| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ h₁ t - h₂ t)
    _ ≤ ∫ _ : ℝ, C_emi * α ∂ν := by
        refine integral_mono_ae (hh₁_int.sub hh₂_int).abs (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact abs_integral_trace_channel_quad_sub_fixedPoint_le ha₁ ha₂ hcR hcT hα ht
          hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos
          hmeanR hmeanT hα_small
    _ = C_emi * ρ * α := by
        rw [integral_const, smul_eq_mul]
        simp only [ν, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal hρ.le]; ring

/-- **Spectral invariance of `kroneckerDetEquiv`**: replacing `(RR, RT)` by diagonal matrices of
their Hermitian eigenvalues leaves `kroneckerDetEquiv RR RT α ρ` unchanged. -/
theorem kroneckerDetEquiv_eq_diagonal_eigenvalues {Nr Nt : ℕ}
    {RR : Matrix (Fin Nr) (Fin Nr) ℂ} {RT : Matrix (Fin Nt) (Fin Nt) ℂ}
    {α ρ : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0)
    (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0) (hα : 0 < α) (hρ : 0 ≤ ρ) :
    kroneckerDetEquiv RR RT α ρ =
      kroneckerDetEquiv
        (Matrix.diagonal fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ))
        (Matrix.diagonal fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ)) α ρ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  set D_R := Matrix.diagonal fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ)
  set D_T := Matrix.diagonal fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ)
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hRR.eigenvalues_nonneg
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hRT.eigenvalues_nonneg
  have hDR_ne : D_R ≠ 0 := by
    intro h0; apply hRR_ne; rw [← hRR.isHermitian.eigenvalues_eq_zero_iff]
    ext i; simpa [D_R] using congrFun (congrFun h0 i) i
  have hDT_ne : D_T ≠ 0 := by
    intro h0; apply hRT_ne; rw [← hRT.isHermitian.eigenvalues_eq_zero_iff]
    ext j; simpa [D_T] using congrFun (congrFun h0 j) j
  have hfp_eq : kroneckerFixedPoint D_R D_T α ρ = kroneckerFixedPoint RR RT α ρ := by
    refine (kroneckerFixedPoint_unique hDR hDR_ne hDT hDT_ne hα hρ_pos ?_).symm
    have hs := (isKroneckerFixedPoint_iff RR RT α ρ _).mp
      (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ_pos)
    rw [isKroneckerFixedPoint_iff]
    refine ⟨hs.1, hs.2.1, ?_, ?_⟩
    · rw [trace_mul_kroneckerResolventR_re_diagonal_ofReal hRR.eigenvalues_nonneg
        (mul_pos hρ_pos hs.2.1).le,
        ← trace_mul_kroneckerResolventR_re hRR (mul_pos hρ_pos hs.2.1).le]; exact hs.2.2.1
    · rw [trace_mul_kroneckerResolventR_re_diagonal_ofReal hRT.eigenvalues_nonneg
        (mul_pos hρ_pos hs.1).le,
        ← trace_mul_kroneckerResolventR_re hRT (mul_pos hρ_pos hs.1).le]; exact hs.2.2.2
  have hlog_diag : ∀ {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}, (∀ i, 0 ≤ lam i) → 0 ≤ c →
      Real.log (1 + (c : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ))).det.re =
        ∑ i : Fin n, Real.log (1 + c * lam i) := by
    intro n lam c hlam hc
    have h1 : 1 + (c : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal fun i ↦ ((1 + c * lam i : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.det_diagonal, show (∏ i : Fin n, ((1 + c * lam i : ℝ) : ℂ)) =
        ((∏ i : Fin n, (1 + c * lam i) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
      Real.log_prod fun i _ ↦ (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne']
  rw [kroneckerDetEquiv_eq_sum hRR hRR_ne hRT hRT_ne hα hρ_pos, kroneckerDetEquiv_def, hfp_eq,
    hlog_diag hRT.eigenvalues_nonneg
      (mul_pos hρ_pos (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ_pos)).le,
    hlog_diag hRR.eigenvalues_nonneg
      (mul_pos hρ_pos (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ_pos)).le]

/-- **Spectral invariance of `kroneckerVariance`**: replacing `(RR, RT)` by diagonal matrices of
their Hermitian eigenvalues leaves `kroneckerVariance RR RT α ρ` unchanged. -/
theorem kroneckerVariance_eq_diagonal_eigenvalues {Nr Nt : ℕ}
    {RR : Matrix (Fin Nr) (Fin Nr) ℂ} {RT : Matrix (Fin Nt) (Fin Nt) ℂ}
    {α ρ : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0)
    (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0) (hα : 0 < α) (hρ : 0 ≤ ρ) :
    kroneckerVariance RR RT α ρ =
      kroneckerVariance
        (Matrix.diagonal fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ))
        (Matrix.diagonal fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ)) α ρ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  set D_R := Matrix.diagonal fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ)
  set D_T := Matrix.diagonal fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ)
  have hDR : D_R.PosSemidef := posSemidef_diagonal_ofReal hRR.eigenvalues_nonneg
  have hDT : D_T.PosSemidef := posSemidef_diagonal_ofReal hRT.eigenvalues_nonneg
  have hDR_ne : D_R ≠ 0 := by
    intro h0; apply hRR_ne; rw [← hRR.isHermitian.eigenvalues_eq_zero_iff]
    ext i; simpa [D_R] using congrFun (congrFun h0 i) i
  have hDT_ne : D_T ≠ 0 := by
    intro h0; apply hRT_ne; rw [← hRT.isHermitian.eigenvalues_eq_zero_iff]
    ext j; simpa [D_T] using congrFun (congrFun h0 j) j
  have hfp_eq : kroneckerFixedPoint D_R D_T α ρ = kroneckerFixedPoint RR RT α ρ := by
    refine (kroneckerFixedPoint_unique hDR hDR_ne hDT hDT_ne hα hρ_pos ?_).symm
    have hs := (isKroneckerFixedPoint_iff RR RT α ρ _).mp
      (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ_pos)
    rw [isKroneckerFixedPoint_iff]
    refine ⟨hs.1, hs.2.1, ?_, ?_⟩
    · rw [trace_mul_kroneckerResolventR_re_diagonal_ofReal hRR.eigenvalues_nonneg
        (mul_pos hρ_pos hs.2.1).le,
        ← trace_mul_kroneckerResolventR_re hRR (mul_pos hρ_pos hs.2.1).le]; exact hs.2.2.1
    · rw [trace_mul_kroneckerResolventR_re_diagonal_ofReal hRT.eigenvalues_nonneg
        (mul_pos hρ_pos hs.1).le,
        ← trace_mul_kroneckerResolventR_re hRT (mul_pos hρ_pos hs.1).le]; exact hs.2.2.2
  have hsq_diag : ∀ {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}, (∀ i, 0 ≤ lam i) → 0 ≤ c →
      ((Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
          kroneckerResolventR (Matrix.diagonal fun i ↦ (lam i : ℂ)) c) ^ 2).trace.re =
        ∑ i : Fin n, (lam i / (1 + c * lam i)) ^ 2 := by
    intro n lam c hlam hc
    have hD := posSemidef_diagonal_ofReal hlam
    have hinv : kroneckerResolventR (Matrix.diagonal fun i ↦ (lam i : ℂ)) c =
        Matrix.diagonal fun i ↦ (((1 + c * lam i)⁻¹ : ℝ) : ℂ) := by
      rw [kroneckerResolventR_def]
      refine Matrix.inv_eq_right_inv ?_
      have h1 : 1 + (c : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ)) =
          Matrix.diagonal fun i ↦ ((1 + c * lam i : ℝ) : ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h1, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hne : (1 : ℂ) + (c : ℂ) * (lam i : ℂ) ≠ 0 := by
          exact_mod_cast (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne'
        simp [hne]
      · simp [hij]
    rw [hinv, Matrix.diagonal_mul_diagonal, sq, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : ((lam i : ℂ) * (((1 + c * lam i)⁻¹ : ℝ) : ℂ) *
        ((lam i : ℂ) * (((1 + c * lam i)⁻¹ : ℝ) : ℂ))) =
        (((lam i / (1 + c * lam i)) ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]; ring
    rw [this, Complex.ofReal_re]
  have hγR : kroneckerGammaR D_R D_T α ρ = kroneckerGammaR RR RT α ρ := by
    rw [kroneckerGammaR_def, hfp_eq,
      hsq_diag hRR.eigenvalues_nonneg
        (mul_pos hρ_pos (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ_pos)).le,
      ← kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα hρ_pos]
  have hγT : kroneckerGammaT D_R D_T α ρ = kroneckerGammaT RR RT α ρ := by
    rw [kroneckerGammaT_def, hfp_eq,
      hsq_diag hRT.eigenvalues_nonneg
        (mul_pos hρ_pos (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ_pos)).le,
      ← kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα hρ_pos]
  rw [kroneckerVariance_def, kroneckerVariance_def, hγR, hγT]

/-- **Exact diagonalization law invariance for `stdComplexGaussianMatrix`**:
pushing `stdComplexGaussianMatrix N M` forward by the Kronecker log-determinant mutual information
functional yields the same distribution as pushing `properComplexGaussianMeasure 0 1` forward by
`kroneckerDiagLogDetMI` with the Hermitian eigenvalues of `A * Aᴴ` and `Bᴴ * B`. -/
theorem map_kroneckerLogDetMI_stdComplexGaussian_eq_map_diagLogDetMI {Nr Nt N M : ℕ} {ρ α : ℝ}
    (hα : 0 ≤ α)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    (stdComplexGaussianMatrix N M).map (fun W ↦
      let H := (Real.sqrt α : ℂ) • (A * W * B)
      Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) =
    (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1).map
      (kroneckerDiagLogDetMI ρ α
        (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
        (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues) := by
  let vecW : Matrix (Fin N) (Fin M) ℂ → (Fin N × Fin M → ℂ) := fun W p ↦ W p.1 p.2
  have hvecW_meas : Measurable vecW :=
    Measurable.of_eval fun p ↦
      ((continuous_apply p.2).comp (continuous_apply p.1 :
        Continuous fun W : Matrix (Fin N) (Fin M) ℂ ↦ W p.1)).measurable
  have hvecW_law : (stdComplexGaussianMatrix N M).map vecW =
      properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ) 1 := by
    have h1 := map_vec_conjTranspose_stdComplexGaussianMatrix N M
    have h2 : (properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ) 1).map star =
        properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ) 1 := by
      rw [map_star_properComplexGaussianMeasure, star_zero, Matrix.transpose_one]
    have hvc_meas : Measurable (fun X : Matrix (Fin N) (Fin M) ℂ ↦ (Xᴴ).vec) :=
      Measurable.of_eval fun p ↦ continuous_star.measurable.comp
        (((continuous_apply p.2).comp (continuous_apply p.1 :
          Continuous fun X : Matrix (Fin N) (Fin M) ℂ ↦ X p.1)).measurable)
    rw [show vecW = star ∘ (fun X : Matrix (Fin N) (Fin M) ℂ ↦ (Xᴴ).vec) from
      funext fun W ↦ funext fun ⟨n, m⟩ ↦ by simp [vecW],
      ← Measure.map_map continuous_star.measurable hvc_meas, h1, h2]
  let Φ : (Fin N × Fin M → ℂ) → ℝ := fun w ↦
    let H := (Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B)
    Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re
  have hΦ_meas : Measurable Φ := by
    have hW : Continuous (fun w : Fin N × Fin M → ℂ ↦
        (Matrix.of fun n m ↦ w (n, m) : Matrix (Fin N) (Fin M) ℂ)) :=
      continuous_pi fun n ↦ continuous_pi fun m ↦ continuous_apply (n, m)
    have hH : Continuous (fun w : Fin N × Fin M → ℂ ↦
        (Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B)) :=
      ((continuous_const.matrix_mul hW).matrix_mul continuous_const).const_smul (Real.sqrt α : ℂ)
    have hHadj : Continuous (fun w : Fin N × Fin M → ℂ ↦
        ((Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B))ᴴ) :=
      continuous_pi fun j ↦ continuous_pi fun i ↦
        continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp hH))
    exact Real.measurable_log.comp (Complex.continuous_re.comp (Continuous.matrix_det
      (continuous_const.add ((hH.matrix_mul hHadj).const_smul (ρ : ℂ))))).measurable
  change (stdComplexGaussianMatrix N M).map (Φ ∘ vecW) = _
  rw [← Measure.map_map hΦ_meas hvecW_meas, hvecW_law]
  exact map_kroneckerLogDetMI_properGaussian_eq_map_diagLogDetMI hα A B

/-- Expectation equality between the general rectangular Kronecker log-determinant mutual
information under `stdComplexGaussianMatrix N M` and its diagonal form. -/
theorem integral_kroneckerLogDetMI_stdComplexGaussian_eq_diag {Nr Nt N M : ℕ} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    ∫ W, (let H := (Real.sqrt α : ℂ) • (A * W * B)
        Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) ∂stdComplexGaussianMatrix N M =
    ∫ z, kroneckerDiagLogDetMI ρ α
        (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
        (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues z
        ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 := by
  have hmap := map_kroneckerLogDetMI_stdComplexGaussian_eq_map_diagLogDetMI (ρ := ρ) hα A B
  have hf_meas : Measurable (fun W : Matrix (Fin N) (Fin M) ℂ ↦
      let H := (Real.sqrt α : ℂ) • (A * W * B)
      Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) := by
    have hH : Continuous (fun W : Matrix (Fin N) (Fin M) ℂ ↦ (Real.sqrt α : ℂ) • (A * W * B)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
        (Real.sqrt α : ℂ)
    have hHadj : Continuous (fun W : Matrix (Fin N) (Fin M) ℂ ↦
        ((Real.sqrt α : ℂ) • (A * W * B))ᴴ) :=
      continuous_pi fun j ↦ continuous_pi fun i ↦
        continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp hH))
    exact Real.measurable_log.comp (Complex.continuous_re.comp (Continuous.matrix_det
      (continuous_const.add ((hH.matrix_mul hHadj).const_smul (ρ : ℂ))))).measurable
  have hg_meas : Measurable (kroneckerDiagLogDetMI ρ α
      (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
      (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues) :=
    (contDiff_kroneckerDiagLogDetMI _ _ _ hρ).continuous.measurable
  have h1 := integral_map (μ := stdComplexGaussianMatrix N M) hf_meas.aemeasurable
    (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ) _)
  have h2 := integral_map (μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1)
    hg_meas.aemeasurable (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ) _)
  dsimp only [id] at h1 h2; rw [← h1, hmap, h2]

/-- **Theorem 1 (General rectangular Gaussian EMI deterministic equivalent, `O(α)` bias)**:
for any rectangular `A : Matrix (Fin Nr) (Fin N) ℂ`, `B : Matrix (Fin M) (Fin Nt) ℂ` satisfying
the uniform aspect-ratio, operator-norm, and trace-lower-bound conditions, the unnormalized EMI
bias is bounded explicitly by `C_emi * ρ * α`. -/
theorem abs_integral_kroneckerLogDetMI_sub_detEquiv_le
    {Nr Nt N M : ℕ} {α a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T) (hα : 0 < α) (hρ : 0 < ρ)
    (hcardR_lo : a₁ ≤ (Nr : ℝ) * α) (hcardR_hi : (Nr : ℝ) * α ≤ b₁)
    (hcardT_lo : a₂ ≤ (Nt : ℝ) * α) (hcardT_hi : (Nt : ℝ) * α ≤ b₂)
    (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
    (hnormR : ‖A * Aᴴ‖ ≤ C_R) (hnormT : ‖Bᴴ * B‖ ≤ C_T)
    (hmeanR : c_R ≤ (A * Aᴴ).trace.re / (Nr : ℝ))
    (hmeanT : c_T ≤ (Bᴴ * B).trace.re / (Nt : ℝ))
    (hα_small : (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 ≤
      min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
        (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)) :
    |(∫ W, (let H := (Real.sqrt α : ℂ) • (A * W * B)
          Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) ∂stdComplexGaussianMatrix N M) -
        kroneckerDetEquiv (A * Aᴴ) (Bᴴ * B) α ρ| ≤
      kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * ρ * α := by
  have hRR := Matrix.posSemidef_self_mul_conjTranspose A
  have hRT := Matrix.posSemidef_conjTranspose_mul_self B
  have hRR_ne : A * Aᴴ ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at hmeanR; linarith
  have hRT_ne : Bᴴ * B ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at hmeanT; linarith
  have hCR : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R := fun i ↦ by
    have h1 := norm_le_pi_norm hRR.isHermitian.eigenvalues i
    rw [Real.norm_of_nonneg (hRR.eigenvalues_nonneg i),
      ← hRR.isHermitian.l2_opNorm_eq_norm_eigenvalues] at h1
    exact h1.trans hnormR
  have hCT : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T := fun j ↦ by
    have h1 := norm_le_pi_norm hRT.isHermitian.eigenvalues j
    rw [Real.norm_of_nonneg (hRT.eigenvalues_nonneg j),
      ← hRT.isHermitian.l2_opNorm_eq_norm_eigenvalues] at h1
    exact h1.trans hnormT
  have htrR_eq : (Matrix.diagonal (fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ))).trace.re =
      (A * Aᴴ).trace.re := by
    rw [trace_re_eq_sum_eigenvalues hRR, Matrix.trace_diagonal, Complex.re_sum]; simp
  have htrT_eq : (Matrix.diagonal (fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ))).trace.re =
      (Bᴴ * B).trace.re := by
    rw [trace_re_eq_sum_eigenvalues hRT, Matrix.trace_diagonal, Complex.re_sum]; simp
  rw [integral_kroneckerLogDetMI_stdComplexGaussian_eq_diag hρ.le hα.le A B,
    kroneckerDetEquiv_eq_diagonal_eigenvalues hRR hRR_ne hRT hRT_ne hα hρ.le]
  exact abs_integral_kroneckerDiagLogDetMI_sub_detEquiv_le ha₁ ha₂ hcR hcT hα hρ
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hRR.eigenvalues_nonneg hRT.eigenvalues_nonneg
    hCR hCT hCR_pos hCT_pos (by rwa [htrR_eq]) (by rwa [htrT_eq]) hα_small

/-- **Asymptotic deterministic equivalent for Kronecker Gaussian ergodic mutual information**:
along any regular large-dimensional schedule (diverging `Nr`, aspect ratios bounded above and away
from zero, uniformly bounded covariance operator norms, and uniformly positive normalized traces),
the unnormalized EMI bias converges to `0` at rate `O(1 / K k)`. -/
theorem tendsto_kroneckerLogDetMI_sub_detEquiv_zero
    {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr_top : Tendsto Nr atTop atTop)
    (hdim : ∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧
      ∀ k, 1 ≤ Nr k ∧ 1 ≤ Nt k ∧ 1 ≤ K k ∧
        a₁ ≤ (Nr k : ℝ) / (K k : ℝ) ∧ (Nr k : ℝ) / (K k : ℝ) ≤ b₁ ∧
        a₂ ≤ (Nt k : ℝ) / (K k : ℝ) ∧ (Nt k : ℝ) / (K k : ℝ) ≤ b₂)
    (hnorm : ∃ C_R C_T : ℝ, 0 < C_R ∧ 0 < C_T ∧
      ∀ k, ‖A k * (A k)ᴴ‖ ≤ C_R ∧ ‖(B k)ᴴ * B k‖ ≤ C_T)
    (htr : ∃ c_R c_T : ℝ, 0 < c_R ∧ 0 < c_T ∧
      ∀ k, c_R ≤ (A k * (A k)ᴴ).trace.re / (Nr k : ℝ) ∧
        c_T ≤ ((B k)ᴴ * B k).trace.re / (Nt k : ℝ))
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k ↦
      (∫ W, (let H := (Real.sqrt (1 / (K k : ℝ)) : ℂ) • (A k * W * B k)
          Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re)
        ∂stdComplexGaussianMatrix (N k) (M k)) -
      kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) atTop (𝓝 0) := by
  rcases hdim with ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hdim⟩
  rcases hnorm with ⟨C_R, C_T, hCR_pos, hCT_pos, hnorm⟩
  rcases htr with ⟨c_R, c_T, hcR_pos, hcT_pos, htr⟩
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
  have hK_top : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hNr_top ⊢; intro b
    obtain ⟨n₀, hn₀⟩ := hNr_top (Nat.ceil (b₁ * (b : ℝ)))
    refine ⟨n₀, fun k hk ↦ ?_⟩
    rcases hdim k with ⟨_, _, hK1, _, hNrK_le, _, _⟩
    have hNr_le : (Nr k : ℝ) ≤ b₁ * (K k : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hK1)).mp hNrK_le
    have hceil_le : b₁ * (b : ℝ) ≤ (Nr k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn₀ k hk))
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hceil_le.trans hNr_le) hb₁_pos)
  have hα_zero : Tendsto (fun k ↦ (1 : ℝ) / (K k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hK_top)
  let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_emi := kroneckerEMIBiasConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  have hthresh_pos : 0 < min (ηR / 2) (ηT / 2) := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ k in atTop, K_res * (1 / (K k : ℝ)) ^ 2 ≤ min (ηR / 2) (ηT / 2) := by
    have hlim : Tendsto (fun k ↦ K_res * (1 / (K k : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hα_zero.pow 2)
    filter_upwards [hlim.eventually (Iio_mem_nhds hthresh_pos)] with k hk; exact hk.le
  refine squeeze_zero_norm' (a := fun k ↦ C_emi * ρ * (1 / (K k : ℝ))) ?_
    (by simpa using tendsto_const_nhds.mul hα_zero)
  filter_upwards [hev] with k hk
  rcases hdim k with ⟨_, _, hK1, ha₁_le, hle_b₁, ha₂_le, hle_b₂⟩
  rcases hnorm k with ⟨hnormR, hnormT⟩; rcases htr k with ⟨htrR, htrT⟩
  rw [Real.norm_eq_abs]
  exact abs_integral_kroneckerLogDetMI_sub_detEquiv_le (A k) (B k) ha₁ ha₂ hcR_pos hcT_pos
    (one_div_pos.mpr (Nat.cast_pos.mpr hK1)) hρ
    (by rwa [mul_one_div]) (by rwa [mul_one_div]) (by rwa [mul_one_div]) (by rwa [mul_one_div])
    hCR_pos hCT_pos hnormR hnormT htrR htrT hk

end DeterministicEMI

end PaperLib.ProbabilityTheory
