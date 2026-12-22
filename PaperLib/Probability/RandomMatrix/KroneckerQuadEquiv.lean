module

public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerExpectationBias
public import PaperLib.Probability.RandomMatrix.KroneckerGaussianIBP
public import PaperLib.Probability.RandomMatrix.KroneckerQuadIBP
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic and Channel-Quadratic Deterministic Equivalents for Kronecker Resolvents

Quantitative `O(α²)` deterministic equivalents for bilinear (`α tr(D_R Q A Q)`) and
channel-quadratic (`t α tr(A Q H D_T Hᴴ Q)`) resolvent traces of diagonal Kronecker-structured
complex Gaussian channels, uniformly on `t ∈ (0, ρ]`, derived from the exact complex Gaussian IBP
identities in `KroneckerQuadIBP`. All results are proved under standard Lean axioms.

## Main results (in `PaperLib.ProbabilityTheory`)

*
:
  *
    `kroneckerQuadEquivConst`, `kroneckerQuadEquivConst_def`,
    `kroneckerQuadEquivConst_nonneg`,
    `norm_integral_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_sub_le`,
    `norm_integral_trace_kroneckerLeftRes_channel_quad_sub_le`.
  *
    `norm_integral_trace_kroneckerLeftRes_channel_quad_DR_sub_le`,
    `norm_integral_trace_kroneckerLeftRes_channel_quad_DR2_sub_le`,
    `norm_integral_trace_kroneckerRightRes_channel_quad_DT2_sub_le`.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

section QuadraticDetEquiv

private lemma integral_mul_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ z, f z * g z ∂μ =
      (∫ y, f y ∂μ) * (∫ y, g y ∂μ) + ∫ z, (f z - ∫ y, f y ∂μ) * g z ∂μ := by
  have h1 : Integrable (fun z ↦ (∫ y, f y ∂μ) * g z) μ :=
    (hg.integrable one_le_two).const_mul _
  have h2 : Integrable (fun z ↦ (f z - ∫ y, f y ∂μ) * g z) μ :=
    (hf.sub (memLp_const _)).integrable_mul hg
  rw [show (fun z ↦ f z * g z) = fun z ↦ (∫ y, f y ∂μ) * g z + (f z - ∫ y, f y ∂μ) * g z from
    funext fun z ↦ by ring, integral_add h1 h2, integral_const_mul]

private lemma norm_integral_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ} {C : ℝ} (hf : Integrable f μ) (hC : ∀ z, ‖f z‖ ≤ C) :
    ‖∫ z, f z ∂μ‖ ≤ C := by
  have h := integral_mono hf.norm (integrable_const C) hC
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at h
  exact (norm_integral_le_integral_norm f).trans h

private lemma l2_opNorm_mul3_le {m₁ m₂ m₃ m₄ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) :
    ‖X₁ * X₂ * X₃‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

private lemma l2_opNorm_mul4_le {m₁ m₂ m₃ m₄ m₅ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) (X₄ : Matrix (Fin m₄) (Fin m₅) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul3_le X₁ X₂ X₃) (norm_nonneg _))

private lemma l2_opNorm_mul5_le {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) (X₄ : Matrix (Fin m₄) (Fin m₅) ℂ)
    (X₅ : Matrix (Fin m₅) (Fin m₆) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄ * X₅‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ * ‖X₅‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul4_le X₁ X₂ X₃ X₄) (norm_nonneg _))

private lemma norm_trace_leftRes_mul_leftRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ‖(A * kroneckerLeftRes H t * B * kroneckerLeftRes H t).trace‖ ≤
      (Nr : ℝ) * (‖A‖ * ‖B‖) := by
  have hn : ‖A * kroneckerLeftRes H t * B * kroneckerLeftRes H t‖ ≤ ‖A‖ * ‖B‖ :=
    (l2_opNorm_mul4_le _ _ _ _).trans <| by
      calc _ ≤ ‖A‖ * 1 * ‖B‖ * 1 := by gcongr <;> exact norm_kroneckerLeftRes_le_one H ht
        _ = ‖A‖ * ‖B‖ := by ring
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)

private lemma norm_smul_trace_channel_quad_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ‖(t : ℂ) * (A * kroneckerLeftRes H t * H * B * Hᴴ * kroneckerLeftRes H t).trace‖ ≤
      (Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖) := by
  set Q := kroneckerLeftRes H t
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  rw [show (t : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
      (A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))).trace by
    rw [show A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q)) =
        (t : ℂ) • (A * Q * H * B * Hᴴ * Q) by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc],
      Matrix.trace_smul, smul_eq_mul]]
  have hn : ‖A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))‖ ≤
      (1 / 4) * ‖A‖ * ‖B‖ :=
    (l2_opNorm_mul4_le _ _ _ _).trans <| by
      calc _ ≤ ‖A‖ * (1 / 2) * ‖B‖ * (1 / 2) := by
            gcongr
            · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
            · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
        _ = (1 / 4) * ‖A‖ * ‖B‖ := by ring
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)

private lemma memLp_const_mul_trace_leftRes_mul_leftRes {Nr Nt : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    MemLp (fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (α : ℂ) * (A * Q * B * Q).trace) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul
      (contDiff_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B).continuous
      |>.aestronglyMeasurable)
    (α * ((Nr : ℝ) * (‖A‖ * ‖B‖))) (Eventually.of_forall fun z ↦ by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_trace_leftRes_mul_leftRes_le _ ht A B) hα)

private lemma memLp_const_mul_trace_channel_quad {Nr Nt : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    MemLp (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul
      (contDiff_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B).continuous
      |>.aestronglyMeasurable)
    (α * ((Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖))) (Eventually.of_forall fun z ↦ by
      dsimp only; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
      rw [show (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
          (α : ℂ) * ((t : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_smul_trace_channel_quad_le H ht A B) hα)

/-- Explicit schedule-dependent constant governing the `O(α²)` bilinear and channel-quadratic
resolvent deterministic equivalents uniformly on `t ∈ (0, ρ]`. -/
noncomputable def kroneckerQuadEquivConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ := (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T))
  let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
  let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
  let C_lin_R := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft
  let C_lin_T := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₂ * C_T * C_f
  let C_γT := C_lin_T * C_T ^ 2 + ρ * b₂ * C_T ^ 3 * C_f
  let E_v := ρ * b₁ * C_R * C_γT + ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3
  let C_L := C_lin_R * C_R + ρ * b₁ * C_R ^ 2 * C_ft
  let E_u := C_L * (1 + (1 / 4) * ρ * b₁ * C_R * C_T) + ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2
  let C_uDR := (ρ * b₁ * C_R ^ 2 * (E_v * C_R) + E_u * C_R) / (1 - θ)
  let C_vDR := ρ * b₂ * C_T ^ 2 * C_uDR + E_v * C_R
  let C_u := ρ * b₁ * C_R * C_vDR + E_u
  let C_v := ρ * b₂ * C_T ^ 2 * C_u + E_v
  max C_u C_v

/-- Definitional expansion of `kroneckerQuadEquivConst`. -/
theorem kroneckerQuadEquivConst_def (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) :
    kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ =
      let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
      let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
      let θ := (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T))
      let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
      let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
      let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
      let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
      let C_lin_R := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft
      let C_lin_T := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₂ * C_T * C_f
      let C_γT := C_lin_T * C_T ^ 2 + ρ * b₂ * C_T ^ 3 * C_f
      let E_v := ρ * b₁ * C_R * C_γT + ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3
      let C_L := C_lin_R * C_R + ρ * b₁ * C_R ^ 2 * C_ft
      let E_u := C_L * (1 + (1 / 4) * ρ * b₁ * C_R * C_T) +
        ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2
      let C_uDR := (ρ * b₁ * C_R ^ 2 * (E_v * C_R) + E_u * C_R) / (1 - θ)
      let C_vDR := ρ * b₂ * C_T ^ 2 * C_uDR + E_v * C_R
      let C_u := ρ * b₁ * C_R * C_vDR + E_u
      let C_v := ρ * b₂ * C_T ^ 2 * C_u + E_v
      max C_u C_v := by
  unfold kroneckerQuadEquivConst; rfl

/-- Nonnegativity of `kroneckerQuadEquivConst` under regular schedule parameters. -/
theorem kroneckerQuadEquivConst_nonneg {a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂)
    (hcR : 0 < c_R) (hcCR : c_R ≤ C_R) (hcT : 0 < c_T) (hcCT : c_T ≤ C_T) (hρ : 0 < ρ) :
    0 ≤ kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ := by
  rw [kroneckerQuadEquivConst_def]; dsimp only
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂ : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
  have hCR : 0 < C_R := lt_of_lt_of_le hcR hcCR
  have hCT : 0 < C_T := lt_of_lt_of_le hcT hcCT
  set mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  set mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  have hmR_pos : 0 < mR := by positivity
  have hmT_pos : 0 < mT := by positivity
  have hmR_lt : mR < b₁ * C_R := by
    have hU : 0 < ρ * (b₂ * C_T) * C_R := by positivity
    have h1 : 1 < (1 + ρ * (b₂ * C_T) * C_R) ^ 2 := by nlinarith
    have h2 : a₁ * c_R ≤ b₁ * C_R := mul_le_mul hab₁ hcCR hcR.le hb₁.le
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hb₁ hCR])
  have hmT_lt : mT < b₂ * C_T := by
    have hU : 0 < ρ * (b₁ * C_R) * C_T := by positivity
    have h1 : 1 < (1 + ρ * (b₁ * C_R) * C_T) ^ 2 := by nlinarith
    have h2 : a₂ * c_T ≤ b₂ * C_T := mul_le_mul hab₂ hcCT hcT.le hb₂.le
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hb₂ hCT])
  have hθ_lt : (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T)) < 1 := by
    have hR1 : mR / (b₁ * C_R) < 1 := (div_lt_one (mul_pos hb₁ hCR)).mpr hmR_lt
    have hT1 : mT / (b₂ * C_T) < 1 := (div_lt_one (mul_pos hb₂ hCT)).mpr hmT_lt
    have hR0 : 0 < mR / (b₁ * C_R) := by positivity
    have hT0 : 0 < mT / (b₂ * C_T) := by positivity
    nlinarith
  have hθ'_lt : (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T)) < 1 := by
    have hR1 : mR / (2 * b₁ * C_R) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hT1 : mT / (2 * b₂ * C_T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hR0 : 0 < mR / (2 * b₁ * C_R) := by positivity
    have hT0 : 0 < mT / (2 * b₂ * C_T) := by positivity
    nlinarith
  have h1θ : 0 < 1 - (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T)) := sub_pos.mpr hθ_lt
  have h1θ' : 0 < 1 - (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T)) := sub_pos.mpr hθ'_lt
  have hmax_pos : 0 < max C_R C_T := lt_of_lt_of_le hCR (le_max_left _ _)
  exact le_max_of_le_left (by positivity)

private lemma kroneckerResolventR_diagonal_ofReal {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hc : 0 ≤ c) :
    kroneckerResolventR (Matrix.diagonal fun i ↦ (lam i : ℂ)) c =
      Matrix.diagonal fun i ↦ (((1 + c * lam i)⁻¹ : ℝ) : ℂ) := by
  rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
  have h1 : 1 + (c : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((1 + c * lam i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    have hne : (1 : ℂ) + (c : ℂ) * (lam i : ℂ) ≠ 0 := by
      exact_mod_cast (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne'
    simp [hne]
  · simp [hij]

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

private lemma trace_diagonal_mul_resolvent_pow_real {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hc : 0 ≤ c) (k : ℕ) :
    let D := Matrix.diagonal fun i ↦ (lam i : ℂ)
    (((D * kroneckerResolventR D c) ^ k).trace.re : ℂ) =
      ((D * kroneckerResolventR D c) ^ k).trace := by
  intro D
  rw [kroneckerResolventR_diagonal_ofReal hlam hc, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply]
  have hsum : (∑ i : Fin n, ((lam i : ℂ) * (((1 + c * lam i)⁻¹ : ℝ) : ℂ)) ^ k) =
      ((∑ i : Fin n, (lam i * (1 + c * lam i)⁻¹) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  rw [hsum, Complex.ofReal_re]

private lemma diagonal_ne_zero_of_mean_pos {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hmean : c ≤ (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re / (n : ℝ)) :
    Matrix.diagonal (fun i ↦ (lam i : ℂ)) ≠ 0 := by
  intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at hmean; linarith

private lemma mean_le_upper_diag {n : ℕ} {lam : Fin n → ℝ} {a c C α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hcard_lo : a ≤ (n : ℝ) * α)
    (hlam : ∀ i, 0 ≤ lam i) (hC : ∀ i, lam i ≤ C)
    (hmean : c ≤ (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re / (n : ℝ)) : c ≤ C := by
  have hD := posSemidef_diagonal_ofReal hlam
  have htr : (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re ≤ (n : ℝ) * C := by
    rw [trace_re_eq_sum_eigenvalues hD]
    exact (Finset.sum_le_sum fun i _ ↦ eigenvalues_diagonal_ofReal_le hD hC i).trans (by simp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  exact hmean.trans ((div_le_iff₀ hn_pos).mpr (by linarith))

private lemma kroneckerFixedPoint_swap' {m n : ℕ}
    {RR : Matrix (Fin m) (Fin m) ℂ} {RT : Matrix (Fin n) (Fin n) ℂ} {α t : ℝ}
    (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (hα : 0 < α) (ht : 0 < t) :
    kroneckerFixedPoint RT RR α t = (kroneckerFixedPoint RR RT α t).swap := by
  have hs := (isKroneckerFixedPoint_iff RR RT α t _).mp
    (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα ht)
  exact (kroneckerFixedPoint_unique hRT hRT_ne hRR hRR_ne hα ht
    ((isKroneckerFixedPoint_iff RT RR α t _).mpr ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩)).symm

private lemma hα_small_swap {α a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    (h : (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T * α ^ 2 ≤
      min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
        (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)) :
    (1 / 4) * ρ ^ 2 * (b₂ + b₁) * C_T ^ 2 * C_R ^ 2 * max C_T C_R * α ^ 2 ≤
      min (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)
        (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2) := by
  rw [min_comm, max_comm C_T C_R, show (1 / 4) * ρ ^ 2 * (b₂ + b₁) * C_T ^ 2 * C_R ^ 2 *
    max C_R C_T * α ^ 2 = (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 *
    max C_R C_T * α ^ 2 by ring]
  exact h

private lemma kroneckerGammaR_le_diag {Nr Nt : ℕ} {α t b₁ C_R c_R c_T : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hcR : 0 < c_R) (hcT : 0 < c_T) (hα : 0 < α) (ht : 0 < t)
    (hcardR_hi : (Nr : ℝ) * α ≤ b₁) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R)
    (hmeanR : c_R ≤ (Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace.re / (Nr : ℝ))
    (hmeanT : c_T ≤ (Matrix.diagonal (fun j ↦ (lamT j : ℂ))).trace.re / (Nt : ℝ)) :
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    kroneckerGammaR D_R D_T α t ≤ b₁ * C_R ^ 2 := by
  intro D_R D_T
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht
  rw [kroneckerGammaR_eq_sum hDR hDR_ne hDT hDT_ne hα ht]
  have hsum : ∑ i : Fin Nr, (hDR.isHermitian.eigenvalues i /
      (1 + t * (kroneckerFixedPoint D_R D_T α t).2 * hDR.isHermitian.eigenvalues i)) ^ 2 ≤
      (Nr : ℝ) * C_R ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      have hev := hDR.eigenvalues_nonneg i
      have hle : hDR.isHermitian.eigenvalues i /
          (1 + t * (kroneckerFixedPoint D_R D_T α t).2 * hDR.isHermitian.eigenvalues i) ≤ C_R :=
        (div_le_self hev (by nlinarith [mul_pos ht hft_pos])).trans
          (eigenvalues_diagonal_ofReal_le hDR hCR i)
      exact pow_le_pow_left₀ (div_nonneg hev (by nlinarith [mul_pos ht hft_pos])) hle 2).trans
      (by simp)
  calc α * ∑ i : Fin Nr, _ ≤ α * ((Nr : ℝ) * C_R ^ 2) := mul_le_mul_of_nonneg_left hsum hα.le
    _ = ((Nr : ℝ) * α) * C_R ^ 2 := by ring
    _ ≤ b₁ * C_R ^ 2 := mul_le_mul_of_nonneg_right hcardR_hi (sq_nonneg _)

private lemma uniformRegularity_setup {Nr Nt : ℕ} {α t a₁ b₁ a₂ b₂ c_R c_T ρ : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T) (ht : t ∈ Set.Ioc 0 ρ)
    (hcardR_lo : a₁ ≤ (Nr : ℝ) * α) (hcardR_hi : (Nr : ℝ) * α ≤ b₁)
    (hcardT_lo : a₂ ≤ (Nt : ℝ) * α) (hcardT_hi : (Nt : ℝ) * α ≤ b₂)
    (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hmeanR : c_R ≤ (Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace.re / (Nr : ℝ))
    (hmeanT : c_T ≤ (Matrix.diagonal (fun j ↦ (lamT j : ℂ))).trace.re / (Nt : ℝ)) :
    (Matrix.diagonal fun i ↦ (lamR i : ℂ)).PosSemidef ∧
    (Matrix.diagonal fun j ↦ (lamT j : ℂ)).PosSemidef ∧
    Matrix.diagonal (fun i ↦ (lamR i : ℂ)) ≠ 0 ∧
    Matrix.diagonal (fun j ↦ (lamT j : ℂ)) ≠ 0 ∧
    0 < b₁ ∧ 0 < b₂ ∧ 0 < ρ :=
  ⟨posSemidef_diagonal_ofReal hR, posSemidef_diagonal_ofReal hT,
    diagonal_ne_zero_of_mean_pos hcR hmeanR, diagonal_ne_zero_of_mean_pos hcT hmeanT,
    lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi),
    lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi), lt_of_lt_of_le ht.1 ht.2⟩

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

private lemma norm_channel_quad_sub_mul_bilinear_le (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let γT := kroneckerGammaT D_R D_T α t
    let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
    let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
    let C_lin_T := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₂ * C_T * C_f
    let C_γT := C_lin_T * C_T ^ 2 + ρ * b₂ * C_T ^ 3 * C_f
    let E_v := ρ * b₁ * C_R * C_γT + ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (A * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * γT : ℝ) : ℂ) *
        (∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
          (α : ℂ) * (D_R * Q * A * Q).trace ∂μ)‖ ≤ E_v * ‖A‖ * α ^ 2 := by
  intro μ D_R D_T γT mR mT θ' K_res C_f C_lin_T C_γT E_v
  obtain ⟨hDR, hDT, hDR_ne, hDT_ne, hb₁, hb₂, hρ⟩ := uniformRegularity_setup ha₁ ha₂ hcR hcT ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hmeanR hmeanT
  have ht_nn : 0 ≤ t := ht.1.le; have ht_le : t ≤ ρ := ht.2
  have hsum_card : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂ := by linarith
  set f := (kroneckerFixedPoint D_R D_T α t).1
  have hf_pos := kroneckerFixedPoint_fst_pos hDR hDR_ne hDT hDT_ne hα ht.1
  set beta := fun z ↦
    (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaBar := ∫ y, beta y ∂μ
  obtain ⟨_, hbeta_nn, _⟩ := integral_beta_props (lamT := lamT) hα.le ht_nn hR hCR
  set R₂ := kroneckerResolventR D_T (t * betaBar.re)
  set R₂s := kroneckerResolventR D_T (t * f)
  let b : Fin Nt → ℂ := fun j ↦ ((lamT j * (1 + t * betaBar.re * lamT j)⁻¹ : ℝ) : ℂ)
  set B := Matrix.diagonal b
  have hB_eq : B = D_T * R₂ := by
    dsimp only [B, D_T, R₂]
    rw [kroneckerResolventR_diagonal_ofReal hT (mul_nonneg ht_nn hbeta_nn),
      Matrix.diagonal_mul_diagonal]; congr 1; ext j; dsimp only [b]; push_cast; rfl
  have hB_inv : B * (1 + ((t * betaBar.re : ℝ) : ℂ) • D_T) = D_T := by
    rw [hB_eq, Matrix.mul_assoc]; dsimp only [R₂]; rw [kroneckerResolventR_def,
      Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul_of_posSemidef hDT
        (mul_nonneg ht_nn hbeta_nn)), Matrix.mul_one]
  have hDR_norm : ‖D_R‖ ≤ C_R := norm_diagonal_ofReal_le hR hCR hCR_pos.le
  have hDT_norm : ‖D_T‖ ≤ C_T := norm_diagonal_ofReal_le hT hCT hCT_pos.le
  have hBDT_norm : ‖B * D_T‖ ≤ C_T ^ 2 := by
    rw [hB_eq]; calc ‖D_T * R₂ * D_T‖ ≤ ‖D_T‖ * ‖R₂‖ * ‖D_T‖ := l2_opNorm_mul3_le _ _ _
      _ ≤ C_T * 1 * C_T := by
          gcongr; exact norm_kroneckerResolventR_le_one hDT (mul_nonneg ht_nn hbeta_nn)
      _ = C_T ^ 2 := by ring
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hCf_nn : 0 ≤ C_f := by have := sub_pos.mpr hfp.1; positivity
  set X₁ := fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (D_R * Q * A * Q).trace
  set Y₁ := fun z ↦ (α : ℂ) * (B * D_T *
    kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set u := ∫ z, X₁ z ∂μ; set γT_hat := ∫ z, Y₁ z ∂μ
  have hX₁_mem : MemLp X₁ 2 μ :=
    memLp_const_mul_trace_leftRes_mul_leftRes hα.le ht_nn lamR lamT D_R A
  have hY₁_mem : MemLp Y₁ 2 μ := memLp_const_mul_trace_rightRes hα.le ht_nn lamR lamT (B * D_T)
  have hibp := integral_trace_kroneckerLeftRes_channel_quad_eq hα.le ht_nn hR hT A b
  dsimp only at hibp; rw [hB_inv] at hibp
  have hdiff : (∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (A * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * γT : ℝ) : ℂ) * u =
      (t : ℂ) * u * (γT_hat - (γT : ℂ)) + (t : ℂ) * (∫ z, (X₁ z - u) * Y₁ z ∂μ) -
      (t : ℂ) * ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (beta z - betaBar) *
          ((t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace) ∂μ := by
    rw [hibp, show (∫ z, let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
        ((α : ℂ) * (D_R * Q * A * Q).trace) * ((α : ℂ) * (B * D_T * Qt).trace) ∂μ) =
        ∫ z, X₁ z * Y₁ z ∂μ from rfl, integral_mul_split hX₁_mem hY₁_mem]
    push_cast; ring
  rw [hdiff]
  have hu_norm : ‖u‖ ≤ b₁ * C_R * ‖A‖ :=
    norm_integral_le_of_bound (hX₁_mem.integrable one_le_two) fun z ↦ by
      dsimp only [X₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
      calc α * ‖(D_R * kroneckerLeftRes _ t * A * kroneckerLeftRes _ t).trace‖
          ≤ α * ((Nr : ℝ) * (‖D_R‖ * ‖A‖)) :=
            mul_le_mul_of_nonneg_left (norm_trace_leftRes_mul_leftRes_le _ ht_nn D_R A) hα.le
        _ = ((Nr : ℝ) * α) * ‖D_R‖ * ‖A‖ := by ring
        _ ≤ b₁ * C_R * ‖A‖ := by gcongr
  have hγT_err : ‖γT_hat - (γT : ℂ)‖ ≤ C_γT * α ^ 2 := by
    have h1 : ‖γT_hat - (α : ℂ) * (B * D_T * R₂s).trace‖ ≤ C_lin_T * C_T ^ 2 * α ^ 2 := by
      let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
      have hY₁_swap : γT_hat = ∫ w, (α : ℂ) *
          (B * D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
        rw [show γT_hat = ∫ z, Y₁ z ∂μ from rfl, show μ =
          properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 from rfl, ← integral_swapConj
          (fun w ↦ (α : ℂ) *
            (B * D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only [Y₁]; rw [kroneckerLeftRes_swapConj])
      have hsw := norm_integral_trace_mul_kroneckerLeftRes_sub_fixedPoint_le
        ha₂ ha₁ hcT hcR hα ht hcardT_lo hcardT_hi hcardR_lo hcardR_hi
        hT hR hCT hCR hCT_pos hCR_pos hmeanT hmeanR (hα_small_swap hα_small) (B * D_T)
      dsimp only at hsw
      rw [kroneckerFixedPoint_swap' hDR hDR_ne hDT hDT_ne hα ht.1] at hsw
      rw [hY₁_swap]
      refine hsw.trans ?_
      have hCeq : ((1 / 4) * ρ ^ 2 * (b₂ + b₁) * C_T ^ 2 * C_R ^ 2 +
          ρ * b₂ * C_T * (((1 + ρ * b₁ * C_R ^ 2) /
            (1 - (1 - a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / (2 * b₂ * C_T)) *
              (1 - a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / (2 * b₁ * C_R)))) *
            ((1 / 4) * ρ ^ 2 * (b₂ + b₁) * C_T ^ 2 * C_R ^ 2 * max C_T C_R))) = C_lin_T := by
        dsimp only [C_lin_T, C_f, K_res, θ', mR, mT]; rw [max_comm C_T C_R]; ring
      rw [hCeq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBDT_norm (by positivity)) (sq_nonneg α)
    have h2 : ‖(α : ℂ) * (B * D_T * R₂s).trace - (γT : ℂ)‖ ≤ ρ * b₂ * C_T ^ 3 * C_f * α ^ 2 := by
      have hγT_eq : (γT : ℂ) = (α : ℂ) * (D_T * R₂s * D_T * R₂s).trace := by
        dsimp only [γT, R₂s, f]; rw [kroneckerGammaT_def, Complex.ofReal_mul]
        dsimp only [D_T]
        rw [trace_diagonal_mul_resolvent_pow_real hT (mul_pos ht.1 hf_pos).le 2, sq]
        simp only [Matrix.mul_assoc]; rfl
      rw [hγT_eq, hB_eq, show (α : ℂ) * (D_T * R₂ * D_T * R₂s).trace -
          (α : ℂ) * (D_T * R₂s * D_T * R₂s).trace =
          -(α : ℂ) * ((t * (betaBar.re - f) : ℝ) : ℂ) *
            (D_T * R₂ * D_T * R₂s * D_T * R₂s).trace by
        rw [← mul_sub, ← Matrix.trace_sub,
          show D_T * R₂ * D_T * R₂s - D_T * R₂s * D_T * R₂s =
            D_T * (R₂ - R₂s) * (D_T * R₂s) by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
          resolvent_diff_eq hDT (mul_nonneg ht_nn hbeta_nn) (mul_pos ht.1 hf_pos).le,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          show t * betaBar.re - t * f = t * (betaBar.re - f) by ring]
        simp only [Matrix.mul_assoc]; ring,
        norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hα.le, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      have htr : ‖(D_T * R₂ * D_T * R₂s * D_T * R₂s).trace‖ ≤ (Nt : ℝ) * C_T ^ 3 := by
        have hR2 := norm_kroneckerResolventR_le_one hDT (mul_nonneg ht_nn hbeta_nn)
        have hR2s := norm_kroneckerResolventR_le_one hDT (mul_pos ht.1 hf_pos).le
        have hn : ‖D_T * R₂ * D_T * R₂s * D_T * R₂s‖ ≤ C_T ^ 3 :=
          (Matrix.l2_opNorm_mul _ _).trans <|
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul5_le _ _ _ _ _) (norm_nonneg _)).trans <| by
              calc _ ≤ (C_T * 1 * C_T * 1 * C_T) * 1 := by gcongr
                _ = C_T ^ 3 := by ring
        exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
          simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nt)
      calc α * (t * |betaBar.re - f|) * ‖(D_T * R₂ * D_T * R₂s * D_T * R₂s).trace‖
          ≤ α * (ρ * (C_f * α ^ 2)) * ((Nt : ℝ) * C_T ^ 3) := by gcongr; exact hfp.2.1
        _ = ρ * ((Nt : ℝ) * α) * C_T ^ 3 * C_f * α ^ 2 := by ring
        _ ≤ ρ * b₂ * C_T ^ 3 * C_f * α ^ 2 := by gcongr
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hcov1 : ‖∫ z, (X₁ z - u) * Y₁ z ∂μ‖ ≤
      (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2 := by
    have hV1 : ∫ z, ‖X₁ z - u‖ ^ 2 ∂μ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2 :=
      (variance_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le D_R A).trans <| by
        calc _ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_R ^ 2 * ‖A‖ ^ 2 := by gcongr
          _ = _ := by ring
    have hV2 : ∫ z, ‖Y₁ z - γT_hat‖ ^ 2 ∂μ ≤
        (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 5 :=
      (variance_trace_mul_kroneckerRightRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le (B * D_T)).trans <| by
        calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * (C_T ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
    refine (norm_integral_mul_centered_le hX₁_mem hY₁_mem (by positivity)
      hV1 hV2).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),
      show (ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2) *
          ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 5) =
        ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hcov2 : ‖∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (beta z - betaBar) *
        ((t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace) ∂μ‖ ≤
      (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2 := by
    have hV1 : ∫ z, ‖beta z - betaBar‖ ^ 2 ∂μ ≤
        (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T :=
      (variance_trace_mul_kroneckerLeftRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le D_R).trans <| by
        calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_R ^ 2 := by gcongr
          _ = _ := by ring
    set g₂ := fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace
    have hV2 : ∫ z, ‖g₂ z - ∫ y, g₂ y ∂μ‖ ^ 2 ∂μ ≤
        ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 5 * ‖A‖ ^ 2 :=
      (variance_trace_kroneckerLeftRes_channel_quad_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le A (B * D_T)).trans <| by
        calc _ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * ‖A‖ ^ 2 * (C_T ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
    refine (norm_integral_mul_centered_le (memLp_const_mul_trace_leftRes hα.le ht_nn lamR lamT D_R)
      (memLp_const_mul_trace_channel_quad hα.le ht_nn lamR lamT A (B * D_T))
      (by positivity) hV1 hV2).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),
      show ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T) *
          (ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 5 * ‖A‖ ^ 2) =
        ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h1 : ‖(t : ℂ) * u * (γT_hat - (γT : ℂ))‖ ≤ ρ * b₁ * C_R * C_γT * ‖A‖ * α ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    have : 0 ≤ C_γT := by positivity
    calc t * ‖u‖ * ‖γT_hat - (γT : ℂ)‖ ≤ ρ * (b₁ * C_R * ‖A‖) * (C_γT * α ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ‖(t : ℂ) * ∫ z, (X₁ z - u) * Y₁ z ∂μ‖ ≤
      (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    calc t * _ ≤ ρ * ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : ‖(t : ℂ) * ∫ z, let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t
        (beta z - betaBar) *
          ((t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace) ∂μ‖ ≤
      (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    calc t * _ ≤ ρ * ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3 * ‖A‖ * α ^ 2) := by gcongr
      _ = _ := by ring
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    ).trans_eq (by dsimp only [E_v]; ring)

private lemma norm_bilinear_sub_linear_eq_le (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let ft := (kroneckerFixedPoint D_R D_T α t).2
    let R₁s := kroneckerResolventR D_R (t * ft)
    let L := (α : ℂ) * (D_R * R₁s * A * R₁s).trace
    let vDR := ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace ∂μ
    let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
    let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
    let C_lin_R := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft
    let C_L := C_lin_R * C_R + ρ * b₁ * C_R ^ 2 * C_ft
    let E_u := C_L * (1 + (1 / 4) * ρ * b₁ * C_R * C_T) + ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2
    ‖(∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (D_R * Q * A * Q).trace ∂μ) - (L + (t : ℂ) * L * vDR)‖ ≤ E_u * ‖A‖ * α ^ 2 := by
  intro μ D_R D_T ft R₁s L vDR mR mT θ' K_res C_ft C_lin_R C_L E_u
  obtain ⟨hDR, hDT, hDR_ne, hDT_ne, hb₁, hb₂, hρ⟩ := uniformRegularity_setup ha₁ ha₂ hcR hcT ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hmeanR hmeanT
  have ht_nn : 0 ≤ t := ht.1.le; have ht_le : t ≤ ρ := ht.2
  have hsum_card : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂ := by linarith
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  set betaT := fun z ↦
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaTBar := ∫ y, betaT y ∂μ
  obtain ⟨_, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht_nn hT hCT
  set R₁ := kroneckerResolventR D_R (t * betaTBar.re)
  have hDR_norm : ‖D_R‖ ≤ C_R := norm_diagonal_ofReal_le hR hCR hCR_pos.le
  have hDT_norm : ‖D_T‖ ≤ C_T := norm_diagonal_ofReal_le hT hCT hCT_pos.le
  have hR₁_norm := norm_kroneckerResolventR_le_one hDR (mul_nonneg ht_nn hbetaT_nn)
  have hR₁s_norm := norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le
  have hM_norm : ‖D_R * R₁ * A‖ ≤ C_R * ‖A‖ :=
    (l2_opNorm_mul3_le _ _ _).trans <| by calc _ ≤ C_R * 1 * ‖A‖ := by gcongr
      _ = C_R * ‖A‖ := by ring
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
  set X₂ := fun z ↦ (α : ℂ) * (D_R * R₁ * A *
    kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set Y₂ := fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace
  set L_hat := ∫ z, X₂ z ∂μ
  have hX₂_mem : MemLp X₂ 2 μ := memLp_const_mul_trace_leftRes hα.le ht_nn lamR lamT (D_R * R₁ * A)
  have hY₂_mem : MemLp Y₂ 2 μ := memLp_const_mul_trace_channel_quad hα.le ht_nn lamR lamT D_R D_T
  have hibp := integral_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_eq hα.le ht_nn hR hT D_R A
  dsimp only at hibp
  have hdiff : (∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (D_R * Q * A * Q).trace ∂μ) - (L + (t : ℂ) * L * vDR) =
      (L_hat - L) + (t : ℂ) * (L_hat - L) * vDR + (t : ℂ) * (∫ z, (X₂ z - L_hat) * Y₂ z ∂μ) -
      (t : ℂ) * ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (betaT z - betaTBar) * ((α : ℂ) * (D_R * Q * D_R * R₁ * A * Q).trace) ∂μ := by
    rw [hibp, show (∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (D_R * R₁ * A * Q).trace ∂μ) = L_hat from rfl,
      show (∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        ((α : ℂ) * (D_R * R₁ * A * Q).trace) *
          ((t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace) ∂μ) =
        ∫ z, X₂ z * Y₂ z ∂μ from rfl, integral_mul_split hX₂_mem hY₂_mem]; ring
  rw [hdiff]
  have hL_err : ‖L_hat - L‖ ≤ C_L * ‖A‖ * α ^ 2 := by
    have h1 : ‖L_hat - (α : ℂ) * (D_R * R₁ * A * R₁s).trace‖ ≤ C_lin_R * C_R * ‖A‖ * α ^ 2 := by
      have hlin := norm_integral_trace_mul_kroneckerLeftRes_sub_fixedPoint_le
        ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
        hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small (D_R * R₁ * A)
      dsimp only at hlin
      exact hlin.trans <| (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_norm (by positivity)) (sq_nonneg α)).trans_eq (by ring)
    have h2 : ‖(α : ℂ) * (D_R * R₁ * A * R₁s).trace - L‖ ≤
        ρ * b₁ * C_R ^ 2 * C_ft * ‖A‖ * α ^ 2 := by
      rw [show (α : ℂ) * (D_R * R₁ * A * R₁s).trace - L =
          -(α : ℂ) * ((t * (betaTBar.re - ft) : ℝ) : ℂ) *
            (D_R * R₁ * D_R * R₁s * A * R₁s).trace by
        dsimp only [L]
        rw [← mul_sub, ← Matrix.trace_sub,
          show D_R * R₁ * A * R₁s - D_R * R₁s * A * R₁s =
            D_R * (R₁ - R₁s) * (A * R₁s) by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
          resolvent_diff_eq hDR (mul_nonneg ht_nn hbetaT_nn) (mul_pos ht.1 hft_pos).le,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          show t * betaTBar.re - t * ft = t * (betaTBar.re - ft) by ring]
        simp only [Matrix.mul_assoc]; ring,
        norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hα.le, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      have htr : ‖(D_R * R₁ * D_R * R₁s * A * R₁s).trace‖ ≤ (Nr : ℝ) * (C_R ^ 2 * ‖A‖) := by
        have hn : ‖D_R * R₁ * D_R * R₁s * A * R₁s‖ ≤ C_R ^ 2 * ‖A‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <|
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul5_le _ _ _ _ _) (norm_nonneg _)).trans <| by
              calc _ ≤ (C_R * 1 * C_R * 1 * ‖A‖) * 1 := by gcongr
                _ = C_R ^ 2 * ‖A‖ := by ring
        exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
          simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)
      calc α * (t * |betaTBar.re - ft|) * ‖(D_R * R₁ * D_R * R₁s * A * R₁s).trace‖
          ≤ α * (ρ * (C_ft * α ^ 2)) * ((Nr : ℝ) * (C_R ^ 2 * ‖A‖)) := by gcongr; exact hfp.2.2
        _ = ρ * ((Nr : ℝ) * α) * C_R ^ 2 * C_ft * ‖A‖ * α ^ 2 := by ring
        _ ≤ ρ * b₁ * C_R ^ 2 * C_ft * ‖A‖ * α ^ 2 := by gcongr
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq
      (by dsimp only [C_L]; ring)
  have hvDR_norm : ‖vDR‖ ≤ (1 / 4) * b₁ * C_R * C_T :=
    norm_integral_le_of_bound (hY₂_mem.integrable one_le_two) fun z ↦ by
      dsimp only [Y₂]; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
      rw [show (t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace =
          (α : ℂ) * ((t : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
      calc α * ‖(t : ℂ) * _‖ ≤ α * ((Nr : ℝ) * ((1 / 4) * ‖D_R‖ * ‖D_T‖)) :=
            mul_le_mul_of_nonneg_left (norm_smul_trace_channel_quad_le H ht_nn D_R D_T) hα.le
        _ = (1 / 4) * ((Nr : ℝ) * α) * ‖D_R‖ * ‖D_T‖ := by ring
        _ ≤ (1 / 4) * b₁ * C_R * C_T := by gcongr
  have hcov1 : ‖∫ z, (X₂ z - L_hat) * Y₂ z ∂μ‖ ≤
      (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2 := by
    have hV1 : ∫ z, ‖X₂ z - L_hat‖ ^ 2 ∂μ ≤
        (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2 :=
      (variance_trace_mul_kroneckerLeftRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le (D_R * R₁ * A)).trans <| by
        calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * (C_R * ‖A‖) ^ 2 := by gcongr
          _ = _ := by ring
    have hV2 : ∫ z, ‖Y₂ z - vDR‖ ^ 2 ∂μ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T ^ 3 :=
      (variance_trace_kroneckerLeftRes_channel_quad_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le D_R D_T).trans <| by
        calc _ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_R ^ 2 * C_T ^ 2 := by gcongr
          _ = _ := by ring
    refine (norm_integral_mul_centered_le hX₂_mem hY₂_mem (by positivity)
      hV1 hV2).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),
      show ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T * ‖A‖ ^ 2) *
          (ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 3 * C_T ^ 3) =
        ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hcov2 : ‖∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (betaT z - betaTBar) * ((α : ℂ) * (D_R * Q * D_R * R₁ * A * Q).trace) ∂μ‖ ≤
      (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2 := by
    have hV1 : ∫ z, ‖betaT z - betaTBar‖ ^ 2 ∂μ ≤
        (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 3 :=
      (variance_trace_mul_kroneckerRightRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le D_T).trans <| by
        calc _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_T ^ 2 := by gcongr
          _ = _ := by ring
    set g₂ := fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (α : ℂ) * (D_R * Q * (D_R * R₁ * A) * Q).trace
    have hV2 : ∫ z, ‖g₂ z - ∫ y, g₂ y ∂μ‖ ^ 2 ∂μ ≤
        ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 5 * C_T * ‖A‖ ^ 2 :=
      (variance_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_le
        hα.le ht_nn hR hT hCR hCT hCR_pos.le hCT_pos.le D_R (D_R * R₁ * A)).trans <| by
        calc _ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * C_R ^ 2 * (C_R * ‖A‖) ^ 2 := by gcongr
          _ = _ := by ring
    rw [show (fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (betaT z - betaTBar) * ((α : ℂ) * (D_R * Q * D_R * R₁ * A * Q).trace)) =
        fun z ↦ (betaT z - betaTBar) * g₂ z from funext fun z ↦ by
      dsimp only [g₂]; simp only [Matrix.mul_assoc]]
    refine (norm_integral_mul_centered_le (memLp_const_mul_trace_rightRes hα.le ht_nn lamR lamT D_T)
      (memLp_const_mul_trace_leftRes_mul_leftRes hα.le ht_nn lamR lamT D_R (D_R * R₁ * A))
      (by positivity) hV1 hV2).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),
      show ((1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T ^ 3) *
          (ρ * (b₁ + b₂) * α ^ 2 * C_R ^ 5 * C_T * ‖A‖ ^ 2) =
        ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h1 : ‖(t : ℂ) * (L_hat - L) * vDR‖ ≤
      (1 / 4) * ρ * b₁ * C_R * C_T * C_L * ‖A‖ * α ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    have : 0 ≤ C_L := by positivity
    calc t * ‖L_hat - L‖ * ‖vDR‖ ≤ ρ * (C_L * ‖A‖ * α ^ 2) * ((1 / 4) * b₁ * C_R * C_T) := by gcongr
      _ = _ := by ring
  have h2 : ‖(t : ℂ) * ∫ z, (X₂ z - L_hat) * Y₂ z ∂μ‖ ≤
      (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    calc t * _ ≤ ρ * ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : ‖(t : ℂ) * ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (betaT z - betaTBar) * ((α : ℂ) * (D_R * Q * D_R * R₁ * A * Q).trace) ∂μ‖ ≤
      (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    calc t * _ ≤ ρ * ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * ‖A‖ * α ^ 2) := by gcongr
      _ = _ := by ring
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hL_err h1)) h2)) h3)).trans_eq
    (by dsimp only [E_u]; ring)

private lemma norm_quad_system_le (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let R₁ := kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2)
    let γR := kroneckerGammaR D_R D_T α t
    let γT := kroneckerGammaT D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    let C := kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
    ‖(∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (D_R * Q * A * Q).trace ∂μ) -
      ((α : ℂ) * (D_R * R₁ * A * R₁).trace) / (Δ : ℂ)‖ ≤ C * ‖A‖ * α ^ 2 ∧
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (A * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * γT : ℝ) : ℂ) * ((α : ℂ) * (D_R * R₁ * A * R₁).trace) / (Δ : ℂ)‖ ≤
      C * ‖A‖ * α ^ 2 := by
  intro D_R D_T μ R₁ γR γT Δ C
  let ft := (kroneckerFixedPoint D_R D_T α t).2
  obtain ⟨hDR, hDT, hDR_ne, hDT_ne, hb₁, hb₂, hρ⟩ := uniformRegularity_setup ha₁ ha₂ hcR hcT ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hmeanR hmeanT
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hγR_pos := kroneckerGammaR_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hγT_pos := kroneckerGammaT_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hγR_le : γR ≤ b₁ * C_R ^ 2 :=
    kroneckerGammaR_le_diag hcR hcT hα ht.1 hcardR_hi hR hT hCR hmeanR hmeanT
  have hγT_le : γT ≤ b₂ * C_T ^ 2 := by
    have hsw : γT = kroneckerGammaR D_T D_R α t := by
      dsimp only [γT]; rw [kroneckerGammaT_def, kroneckerGammaR_def,
        kroneckerFixedPoint_swap' hDR hDR_ne hDT hDT_ne hα ht.1]; rfl
    rw [hsw]; exact kroneckerGammaR_le_diag hcT hcR hα ht.1 hcardT_hi hT hR hCT hmeanT hmeanR
  obtain ⟨hcon, hθ_lt⟩ := sq_mul_kroneckerGamma_le_uniform hDR hDT ha₁ ha₂ hcR hcT hα ht
    (by simpa [Fintype.card_fin] using hcardR_lo) (by simpa [Fintype.card_fin] using hcardR_hi)
    (by simpa [Fintype.card_fin] using hcardT_lo) (by simpa [Fintype.card_fin] using hcardT_hi)
    (eigenvalues_diagonal_ofReal_le hDR hCR) (eigenvalues_diagonal_ofReal_le hDT hCT)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ := (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T))
  let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
  let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
  let C_lin_R := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft
  let C_lin_T := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₂ * C_T * C_f
  let C_γT := C_lin_T * C_T ^ 2 + ρ * b₂ * C_T ^ 3 * C_f
  let E_v := ρ * b₁ * C_R * C_γT + ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 3
  let C_L := C_lin_R * C_R + ρ * b₁ * C_R ^ 2 * C_ft
  let E_u := C_L * (1 + (1 / 4) * ρ * b₁ * C_R * C_T) + ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2
  let C_uDR := (ρ * b₁ * C_R ^ 2 * (E_v * C_R) + E_u * C_R) / (1 - θ)
  let C_vDR := ρ * b₂ * C_T ^ 2 * C_uDR + E_v * C_R
  let C_u := ρ * b₁ * C_R * C_vDR + E_u
  let C_v := ρ * b₂ * C_T ^ 2 * C_u + E_v
  have hC_eq : C = max C_u C_v := kroneckerQuadEquivConst_def a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h1θ'_pos : 0 < 1 - θ' := sub_pos.mpr hfp.1
  have hΔ_ge : 1 - θ ≤ Δ := by dsimp only [Δ, γR, γT, θ, mR, mT]; linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le h1θ_pos hΔ_ge
  have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hDR_norm : ‖D_R‖ ≤ C_R := norm_diagonal_ofReal_le hR hCR hCR_pos.le
  set uDR := ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (D_R * Q * D_R * Q).trace ∂μ
  set vDR := ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace ∂μ
  have hvDR_err : ‖vDR - ((t * γR * γT / Δ : ℝ) : ℂ)‖ ≤ C_vDR * α ^ 2 := by
    set ev := vDR - ((t * γT : ℝ) : ℂ) * uDR
    set eu := uDR - ((γR : ℂ) + (t : ℂ) * (γR : ℂ) * vDR)
    have hev : ‖ev‖ ≤ E_v * C_R * α ^ 2 :=
      (norm_channel_quad_sub_mul_bilinear_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
        hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small D_R).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDR_norm (by positivity))
          (sq_nonneg α)
    have hLDR : (α : ℂ) * (D_R * R₁ * D_R * R₁).trace = (γR : ℂ) := by
      dsimp only [γR, R₁, ft, D_R]; rw [kroneckerGammaR_def, Complex.ofReal_mul,
        trace_diagonal_mul_resolvent_pow_real hR (mul_pos ht.1 hft_pos).le 2, sq]
      simp only [Matrix.mul_assoc]; rfl
    have heu : ‖eu‖ ≤ E_u * C_R * α ^ 2 := by
      have h := norm_bilinear_sub_linear_eq_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
        hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small D_R
      dsimp only at h; rw [show (α : ℂ) * (D_R * kroneckerResolventR D_R
          (t * (kroneckerFixedPoint D_R D_T α t).2) * D_R *
          kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2)).trace =
        (γR : ℂ) from hLDR] at h
      exact h.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDR_norm (by positivity)) (sq_nonneg α)
    have huDR_id : (Δ : ℂ) * (uDR - ((γR / Δ : ℝ) : ℂ)) = (t : ℂ) * (γR : ℂ) * ev + eu := by
      have hΔc : (Δ : ℂ) = 1 - (t : ℂ) ^ 2 * (γR : ℂ) * (γT : ℂ) := by
        dsimp only [Δ]; push_cast; ring
      rw [Complex.ofReal_div, mul_sub, mul_div_cancel₀ _ hΔ_ne, hΔc]
      dsimp only [ev, eu]; push_cast; ring
    have huDR_err : ‖uDR - ((γR / Δ : ℝ) : ℂ)‖ ≤ C_uDR * α ^ 2 := by
      have hmul : (1 - θ) * ‖uDR - ((γR / Δ : ℝ) : ℂ)‖ ≤
          (ρ * b₁ * C_R ^ 2 * (E_v * C_R) + E_u * C_R) * α ^ 2 := by
        calc (1 - θ) * ‖uDR - ((γR / Δ : ℝ) : ℂ)‖
            ≤ Δ * ‖uDR - ((γR / Δ : ℝ) : ℂ)‖ := mul_le_mul_of_nonneg_right hΔ_ge (norm_nonneg _)
          _ = ‖(Δ : ℂ) * (uDR - ((γR / Δ : ℝ) : ℂ))‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
          _ = ‖(t : ℂ) * (γR : ℂ) * ev + eu‖ := by rw [huDR_id]
          _ ≤ ‖(t : ℂ) * (γR : ℂ) * ev‖ + ‖eu‖ := norm_add_le _ _
          _ = t * γR * ‖ev‖ + ‖eu‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hγR_pos.le]
          _ ≤ ρ * (b₁ * C_R ^ 2) * (E_v * C_R * α ^ 2) + E_u * C_R * α ^ 2 := by gcongr; exact ht.2
          _ = _ := by ring
      dsimp only [C_uDR]; rw [div_mul_eq_mul_div, le_div_iff₀ h1θ_pos]; linarith
    rw [show vDR - ((t * γR * γT / Δ : ℝ) : ℂ) =
        ((t * γT : ℝ) : ℂ) * (uDR - ((γR / Δ : ℝ) : ℂ)) + ev by
      dsimp only [ev]; push_cast; field_simp [hΔ_ne]; ring]
    have : 0 ≤ C_uDR := by positivity
    calc ‖((t * γT : ℝ) : ℂ) * (uDR - ((γR / Δ : ℝ) : ℂ)) + ev‖
        ≤ ‖((t * γT : ℝ) : ℂ) * (uDR - ((γR / Δ : ℝ) : ℂ))‖ + ‖ev‖ := norm_add_le _ _
      _ = t * γT * ‖uDR - ((γR / Δ : ℝ) : ℂ)‖ + ‖ev‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht.1 hγT_pos).le]
      _ ≤ ρ * (b₂ * C_T ^ 2) * (C_uDR * α ^ 2) + E_v * C_R * α ^ 2 := by gcongr; exact ht.2
      _ = C_vDR * α ^ 2 := by dsimp only [C_vDR]; ring
  set L := (α : ℂ) * (D_R * R₁ * A * R₁).trace
  set u := ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (D_R * Q * A * Q).trace ∂μ
  set v := ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (A * Q * H * D_T * Hᴴ * Q).trace ∂μ
  have hL_norm : ‖L‖ ≤ b₁ * C_R * ‖A‖ := by
    dsimp only [L]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    have hR₁_norm := norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le
    have hn : ‖D_R * R₁ * A * R₁‖ ≤ C_R * ‖A‖ := (l2_opNorm_mul4_le _ _ _ _).trans <| by
      calc _ ≤ C_R * 1 * ‖A‖ * 1 := by gcongr
        _ = C_R * ‖A‖ := by ring
    have htr : ‖(D_R * R₁ * A * R₁).trace‖ ≤ (Nr : ℝ) * (C_R * ‖A‖) :=
      (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
        simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)
    calc α * ‖(D_R * R₁ * A * R₁).trace‖ ≤ α * ((Nr : ℝ) * (C_R * ‖A‖)) :=
          mul_le_mul_of_nonneg_left htr hα.le
      _ = ((Nr : ℝ) * α) * C_R * ‖A‖ := by ring
      _ ≤ b₁ * C_R * ‖A‖ := by gcongr
  have hu_le : ‖u - L / (Δ : ℂ)‖ ≤ C_u * ‖A‖ * α ^ 2 := by
    have heu := norm_bilinear_sub_linear_eq_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
      hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small A
    have hident : u - L / (Δ : ℂ) =
        (u - (L + (t : ℂ) * L * vDR)) + (t : ℂ) * L * (vDR - ((t * γR * γT / Δ : ℝ) : ℂ)) := by
      have hLΔ : L / (Δ : ℂ) = L + (t : ℂ) * L * ((t * γR * γT / Δ : ℝ) : ℂ) := by
        have hΔc : (Δ : ℂ) = 1 - (t : ℂ) ^ 2 * (γR : ℂ) * (γT : ℂ) := by
          dsimp only [Δ]; push_cast; ring
        push_cast; field_simp [hΔ_ne]; rw [hΔc]; ring
      rw [hLΔ]; ring
    have : 0 ≤ C_vDR := by positivity
    rw [hident]
    calc _ ≤ ‖u - (L + (t : ℂ) * L * vDR)‖ +
            ‖(t : ℂ) * L * (vDR - ((t * γR * γT / Δ : ℝ) : ℂ))‖ := norm_add_le _ _
      _ = ‖u - (L + (t : ℂ) * L * vDR)‖ +
            t * ‖L‖ * ‖vDR - ((t * γR * γT / Δ : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      _ ≤ E_u * ‖A‖ * α ^ 2 + ρ * (b₁ * C_R * ‖A‖) * (C_vDR * α ^ 2) := by gcongr; exact ht.2
      _ = C_u * ‖A‖ * α ^ 2 := by dsimp only [C_u]; ring
  have hv_le : ‖v - ((t * γT : ℝ) : ℂ) * L / (Δ : ℂ)‖ ≤ C_v * ‖A‖ * α ^ 2 := by
    have hev := norm_channel_quad_sub_mul_bilinear_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
      hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small A
    have : 0 ≤ C_u := by positivity
    rw [show v - ((t * γT : ℝ) : ℂ) * L / (Δ : ℂ) =
        (v - ((t * γT : ℝ) : ℂ) * u) + ((t * γT : ℝ) : ℂ) * (u - L / (Δ : ℂ)) by ring]
    calc _ ≤ ‖v - ((t * γT : ℝ) : ℂ) * u‖ + ‖((t * γT : ℝ) : ℂ) * (u - L / (Δ : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖v - ((t * γT : ℝ) : ℂ) * u‖ + t * γT * ‖u - L / (Δ : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht.1 hγT_pos).le]
      _ ≤ E_v * ‖A‖ * α ^ 2 + ρ * (b₂ * C_T ^ 2) * (C_u * ‖A‖ * α ^ 2) := by gcongr; exact ht.2
      _ = C_v * ‖A‖ * α ^ 2 := by dsimp only [C_v]; ring
  rw [hC_eq]
  exact ⟨hu_le.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg A)) (sq_nonneg α),
    hv_le.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg A)) (sq_nonneg α)⟩

/-- **Quantitative `O(α²)` deterministic equivalent for bilinear resolvent traces**:
`‖𝔼[α tr(D_R Q A Q)] - α tr(D_R R₁* A R₁*) / Δ‖ ≤ kroneckerQuadEquivConst * ‖A‖ * α²`,
uniformly for `t ∈ (0, ρ]` and any `A : Matrix (Fin Nr) (Fin Nr) ℂ`. -/
theorem norm_integral_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_sub_le
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let ft := (kroneckerFixedPoint D_R D_T α t).2
    let R₁ := kroneckerResolventR D_R (t * ft)
    let γR := kroneckerGammaR D_R D_T α t
    let γT := kroneckerGammaT D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    ‖(∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (D_R * Q * A * Q).trace ∂μ) -
      ((α : ℂ) * (D_R * R₁ * A * R₁).trace) / (Δ : ℂ)‖ ≤
      kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * ‖A‖ * α ^ 2 :=
  (norm_quad_system_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
    hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small A).1

/-- **Quantitative `O(α²)` deterministic equivalent for channel-quadratic resolvent traces**:
`‖𝔼[t α tr(A Q H D_T Hᴴ Q)] - t γT α tr(D_R R₁* A R₁*) / Δ‖ ≤ kroneckerQuadEquivConst * ‖A‖ * α²`,
uniformly for `t ∈ (0, ρ]` and any `A : Matrix (Fin Nr) (Fin Nr) ℂ`. -/
theorem norm_integral_trace_kroneckerLeftRes_channel_quad_sub_le
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let ft := (kroneckerFixedPoint D_R D_T α t).2
    let R₁ := kroneckerResolventR D_R (t * ft)
    let γR := kroneckerGammaR D_R D_T α t
    let γT := kroneckerGammaT D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (A * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * γT : ℝ) : ℂ) * ((α : ℂ) * (D_R * R₁ * A * R₁).trace) / (Δ : ℂ)‖ ≤
      kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * ‖A‖ * α ^ 2 :=
  (norm_quad_system_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
    hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small A).2

/-- **Specialization (`A = D_R`)**:
`‖𝔼[t α tr(D_R Q H D_T Hᴴ Q)] - t γR γT / Δ‖ ≤ kroneckerQuadEquivConst * C_R * α²`. -/
theorem norm_integral_trace_kroneckerLeftRes_channel_quad_DR_sub_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let γR := kroneckerGammaR D_R D_T α t
    let γT := kroneckerGammaT D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (D_R * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * γR * γT / Δ : ℝ) : ℂ)‖ ≤
      kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * C_R * α ^ 2 := by
  intro μ D_R D_T γR γT Δ
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hgen := norm_integral_trace_kroneckerLeftRes_channel_quad_sub_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small D_R
  dsimp only at hgen
  have hγR_eq : (α : ℂ) * (D_R * kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2) *
      D_R * kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2)).trace =
        (γR : ℂ) := by
    dsimp only [γR, D_R]; rw [kroneckerGammaR_def, Complex.ofReal_mul,
      trace_diagonal_mul_resolvent_pow_real hR (mul_pos ht.1 hft_pos).le 2, sq]
    simp only [Matrix.mul_assoc]; rfl
  rw [hγR_eq, show ((t * γT : ℝ) : ℂ) * (γR : ℂ) / (Δ : ℂ) = ((t * γR * γT / Δ : ℝ) : ℂ) by
    push_cast; ring] at hgen
  have hC_nn := kroneckerQuadEquivConst_nonneg ha₁ (hcardR_lo.trans hcardR_hi) ha₂
    (hcardT_lo.trans hcardT_hi) hcR (mean_le_upper_diag ha₁ hα hcardR_lo hR hCR hmeanR)
    hcT (mean_le_upper_diag ha₂ hα hcardT_lo hT hCT hmeanT) (lt_of_lt_of_le ht.1 ht.2)
  exact hgen.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_diagonal_ofReal_le hR hCR hCR_pos.le) hC_nn) (sq_nonneg α)

/-- **Specialization (`A = D_R ^ 2 * R₁*`)**:
`‖𝔼[t α tr(D_R² R₁* Q H D_T Hᴴ Q)] - t ηR γT / Δ‖ ≤ kroneckerQuadEquivConst * C_R² * α²`. -/
theorem norm_integral_trace_kroneckerLeftRes_channel_quad_DR2_sub_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let ft := (kroneckerFixedPoint D_R D_T α t).2; let R₁ := kroneckerResolventR D_R (t * ft)
    let γR := kroneckerGammaR D_R D_T α t; let γT := kroneckerGammaT D_R D_T α t
    let ηR := kroneckerEtaR D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (D_R ^ 2 * R₁ * Q * H * D_T * Hᴴ * Q).trace ∂μ) -
      ((t * ηR * γT / Δ : ℝ) : ℂ)‖ ≤
      kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * C_R ^ 2 * α ^ 2 := by
  intro μ D_R D_T ft R₁ γR γT ηR Δ
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hgen := norm_integral_trace_kroneckerLeftRes_channel_quad_sub_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
    (D_R ^ 2 * R₁)
  dsimp only at hgen
  have hcomm : D_R * R₁ * (D_R ^ 2 * R₁) * R₁ = (D_R * R₁) ^ 3 := by
    dsimp only [R₁, D_R]; rw [kroneckerResolventR_diagonal_ofReal hR (mul_pos ht.1 hft_pos).le]
    simp only [Matrix.diagonal_mul_diagonal, pow_succ, pow_zero, Matrix.one_mul]
    congr 1; ext i; ring
  have hηR_eq : (α : ℂ) * (D_R * R₁ * (D_R ^ 2 * R₁) * R₁).trace = (ηR : ℂ) := by
    rw [hcomm]; dsimp only [ηR, R₁, ft, D_R]; rw [kroneckerEtaR_def, Complex.ofReal_mul,
      trace_diagonal_mul_resolvent_pow_real hR (mul_pos ht.1 hft_pos).le 3]
  rw [hηR_eq, show ((t * γT : ℝ) : ℂ) * (ηR : ℂ) / (Δ : ℂ) = ((t * ηR * γT / Δ : ℝ) : ℂ) by
    push_cast; ring] at hgen
  have hAnorm : ‖D_R ^ 2 * R₁‖ ≤ C_R ^ 2 := by
    have hDR_norm := norm_diagonal_ofReal_le hR hCR hCR_pos.le
    have hR₁_norm := norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le
    rw [sq]; calc ‖D_R * D_R * R₁‖ ≤ ‖D_R‖ * ‖D_R‖ * ‖R₁‖ := l2_opNorm_mul3_le _ _ _
      _ ≤ C_R * C_R * 1 := by gcongr
      _ = C_R ^ 2 := by ring
  have hC_nn := kroneckerQuadEquivConst_nonneg ha₁ (hcardR_lo.trans hcardR_hi) ha₂
    (hcardT_lo.trans hcardT_hi) hcR (mean_le_upper_diag ha₁ hα hcardR_lo hR hCR hmeanR)
    hcT (mean_le_upper_diag ha₂ hα hcardT_lo hT hCT hmeanT) (lt_of_lt_of_le ht.1 ht.2)
  exact hgen.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hAnorm hC_nn) (sq_nonneg α)

/-- **Right-hand specialization (`D_T ^ 2 * R₂*`)** via transpose-conjugation symmetry:
`‖𝔼[t α tr(D_T² R₂* Q̃ Hᴴ D_R H Q̃)] - t ηT γR / Δ‖ ≤ kroneckerQuadEquivConst(swapped) * C_T² * α²`.
-/
theorem norm_integral_trace_kroneckerRightRes_channel_quad_DT2_sub_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let f := (kroneckerFixedPoint D_R D_T α t).1
    let R₂ := kroneckerResolventR D_T (t * f)
    let γR := kroneckerGammaR D_R D_T α t
    let γT := kroneckerGammaT D_R D_T α t
    let ηT := kroneckerEtaT D_R D_T α t
    let Δ : ℝ := 1 - t ^ 2 * γR * γT
    ‖(∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
        (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂ * Qt * Hᴴ * D_R * H * Qt).trace ∂μ) -
      ((t * ηT * γR / Δ : ℝ) : ℂ)‖ ≤
      kroneckerQuadEquivConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ * C_T ^ 2 * α ^ 2 := by
  intro μ D_R D_T f R₂ γR γT ηT Δ
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hsw := norm_integral_trace_kroneckerLeftRes_channel_quad_DR2_sub_le
    ha₂ ha₁ hcT hcR hα ht hcardT_lo hcardT_hi hcardR_lo hcardR_hi
    hT hR hCT hCR hCT_pos hCR_pos hmeanT hmeanR (hα_small_swap hα_small)
  dsimp only at hsw
  have hfp_sw := kroneckerFixedPoint_swap' hDR hDR_ne hDT hDT_ne hα ht.1
  have hγR_sw : kroneckerGammaR D_T D_R α t = γT := by
    dsimp only [γT]; rw [kroneckerGammaR_def, kroneckerGammaT_def, hfp_sw]; rfl
  have hγT_sw : kroneckerGammaT D_T D_R α t = γR := by
    dsimp only [γR]; rw [kroneckerGammaT_def, kroneckerGammaR_def, hfp_sw]; rfl
  have hηR_sw : kroneckerEtaR D_T D_R α t = ηT := by
    dsimp only [ηT]; rw [kroneckerEtaR_def, kroneckerEtaT_def, hfp_sw]; rfl
  rw [hfp_sw, hγR_sw, hγT_sw, hηR_sw] at hsw
  have hΔ_sw : 1 - t ^ 2 * γT * γR = Δ := by dsimp only [Δ]; ring
  rw [hΔ_sw] at hsw
  have hint_eq : (∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
        (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂ * Qt * Hᴴ * D_R * H * Qt).trace ∂μ) =
      ∫ w, let H := kroneckerDiagChannel α lamT lamR w; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂ * Q * H * D_R * Hᴴ * Q).trace
        ∂properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1 := by
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans
      (integral_swapConj (fun w ↦ let H := kroneckerDiagChannel α lamT lamR w
        let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂ * Q * H * D_R * Hᴴ * Q).trace))
    dsimp only
    rw [kroneckerLeftRes_swapConj, kroneckerDiagChannel_swapConj,
      Matrix.conjTranspose_conjTranspose]
  rw [hint_eq]; exact hsw

end UniformRegularity
end QuadraticDetEquiv

end PaperLib.ProbabilityTheory
