module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.RandomMatrix.KroneckerCalculus
import PaperLib.Probability.RandomMatrix.KroneckerCharODE
import PaperLib.Probability.RandomMatrix.KroneckerExpectationBias
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Central Limit Theorem for Kronecker Complex Gaussian Log-Determinant Mutual Information

Pointwise characteristic-function convergence and convergence in distribution to the standard
normal law `gaussianReal 0 1` for the standardized log-determinant mutual information of
large-dimensional Kronecker-structured complex Gaussian channels, proved unconditionally from
standard Lean axioms by combining the quantitative characteristic-function Gaussian ODE
(`KroneckerCharODE`), the `O(1 / K)` expectation-bias deterministic equivalent
(`KroneckerExpectationBias`), uniform positive variance lower bounds, and Lévy's continuity
theorem.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Uniform variance lower bound and measurability helpers -/

section Helpers

private lemma eigenvalues_le_l2_opNorm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (i : Fin n) :
    hS.isHermitian.eigenvalues i ≤ ‖S‖ := by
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

private lemma exists_pos_le_kroneckerVariance {Nr Nt N M K : ℕ → ℕ}
    (A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    {a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂)
    (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T) (hcR_pos : 0 < c_R) (hcT_pos : 0 < c_T)
    (hdim : ∀ k, 1 ≤ Nr k ∧ 1 ≤ Nt k ∧ 1 ≤ K k ∧
      a₁ ≤ (Nr k : ℝ) / (K k : ℝ) ∧ (Nr k : ℝ) / (K k : ℝ) ≤ b₁ ∧
      a₂ ≤ (Nt k : ℝ) / (K k : ℝ) ∧ (Nt k : ℝ) / (K k : ℝ) ≤ b₂)
    (hnorm : ∀ k, ‖A k * (A k)ᴴ‖ ≤ C_R ∧ ‖(B k)ᴴ * B k‖ ≤ C_T)
    (htr : ∀ k, c_R ≤ (A k * (A k)ᴴ).trace.re / (Nr k : ℝ) ∧
      c_T ≤ ((B k)ᴴ * B k).trace.re / (Nt k : ℝ))
    (hρ : 0 < ρ) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ k : ℕ,
      v₀ ≤ kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ := by
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
  let gR0 : ℝ := a₁ * c_R ^ 2 / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let gT0 : ℝ := a₂ * c_T ^ 2 / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  have hgR0_pos : 0 < gR0 := by positivity
  have hgT0_pos : 0 < gT0 := by positivity
  refine ⟨ρ ^ 2 * gR0 * gT0, by positivity, fun k ↦ ?_⟩
  rcases hdim k with ⟨hNr1, hNt1, hK1, ha₁_le, hle_b₁, ha₂_le, hle_b₂⟩
  rcases hnorm k with ⟨hnormR, hnormT⟩; rcases htr k with ⟨htrR, htrT⟩
  set RR := A k * (A k)ᴴ; set RT := (B k)ᴴ * B k; set α : ℝ := 1 / (K k : ℝ)
  have hRR : RR.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (A k)
  have hRT : RT.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (B k)
  have hRR_ne : RR ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at htrR; linarith
  have hRT_ne : RT ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at htrT; linarith
  have hK_pos : (0 : ℝ) < (K k : ℝ) := Nat.cast_pos.mpr hK1
  have hα : 0 < α := one_div_pos.mpr hK_pos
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

private lemma measurable_kroneckerLogDetMI_raw {Nr Nt N M : ℕ} (ρ α : ℝ)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    Measurable (fun W : Matrix (Fin N) (Fin M) ℂ ↦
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

private lemma mean_trace_le_opNorm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (hn : 1 ≤ n) :
    S.trace.re / (n : ℝ) ≤ ‖S‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, trace_re_eq_sum_eigenvalues hS]
  calc
    ∑ i : Fin n, hS.isHermitian.eigenvalues i ≤ ∑ _ : Fin n, ‖S‖ :=
      Finset.sum_le_sum fun i _ ↦ eigenvalues_le_l2_opNorm hS i
    _ = ‖S‖ * (n : ℝ) := by simp [mul_comm]

private lemma charFun_standardized_eq_phase_mul_diag {Nr Nt N M : ℕ} {ρ α C V : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) (ξ : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let lamR := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
    let lamT := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues
    let m := ∫ y, kroneckerDiagLogDetMI ρ α lamR lamT y ∂μ
    let u := ξ / Real.sqrt V
    charFun ((stdComplexGaussianMatrix N M).map (fun W ↦
      (let H := (Real.sqrt α : ℂ) • (A * W * B);
        Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re - C) / Real.sqrt V)) ξ =
      Complex.exp (Complex.I * (u : ℂ) * ((m - C : ℝ) : ℂ)) *
        ∫ z, Complex.exp (Complex.I * (u : ℂ) *
          ((kroneckerDiagLogDetMI ρ α lamR lamT z - m : ℝ) : ℂ)) ∂μ := by
  intro μ lamR lamT m u
  let aff : ℝ → ℝ := fun x ↦ (x - C) / Real.sqrt V
  have haff_meas : Measurable aff :=
    ((continuous_id.sub continuous_const).div_const (Real.sqrt V)).measurable
  have hraw_meas := measurable_kroneckerLogDetMI_raw ρ α A B
  have hdiag_meas : Measurable (kroneckerDiagLogDetMI ρ α lamR lamT) :=
    (contDiff_kroneckerDiagLogDetMI _ _ _ hρ).continuous.measurable
  have hmap : (stdComplexGaussianMatrix N M).map (fun W ↦
      (let H := (Real.sqrt α : ℂ) • (A * W * B);
        Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re - C) / Real.sqrt V) =
      μ.map (aff ∘ kroneckerDiagLogDetMI ρ α lamR lamT) := by
    change (stdComplexGaussianMatrix N M).map (aff ∘ _) = _
    rw [← Measure.map_map haff_meas hraw_meas,
      map_kroneckerLogDetMI_stdComplexGaussian_eq_map_diagLogDetMI hα A B,
      Measure.map_map haff_meas hdiag_meas]
  rw [hmap, charFun_apply_real]
  have hcont_exp : Continuous (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [integral_map (haff_meas.comp hdiag_meas).aemeasurable hcont_exp.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, aff]
  rw [← Complex.exp_add]
  congr 1
  have hreal : ξ * ((kroneckerDiagLogDetMI ρ α lamR lamT z - C) / Real.sqrt V) =
      u * (m - C) + u * (kroneckerDiagLogDetMI ρ α lamR lamT z - m) := by
    dsimp only [u]; ring
  calc
    (ξ : ℂ) * (((kroneckerDiagLogDetMI ρ α lamR lamT z - C) / Real.sqrt V : ℝ) : ℂ) * Complex.I
        = ((ξ * ((kroneckerDiagLogDetMI ρ α lamR lamT z - C) / Real.sqrt V) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
    _ = ((u * (m - C) + u * (kroneckerDiagLogDetMI ρ α lamR lamT z - m) : ℝ) : ℂ) * Complex.I := by
        rw [hreal]
    _ = Complex.I * (u : ℂ) * ((m - C : ℝ) : ℂ) +
        Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI ρ α lamR lamT z - m : ℝ) : ℂ) := by
        push_cast; ring

end Helpers

/-! ### Section 2: Characteristic-function limit and central limit theorem -/

section LimitLaw

/-- **Pointwise characteristic-function convergence for standardized Kronecker mutual information**:
along any regular large-dimensional schedule (diverging `Nr`, aspect ratios bounded above and away
from zero, uniformly bounded covariance operator norms, and uniformly positive normalized traces),
the characteristic function of `(I_k - C_k) / √V_k` under `stdComplexGaussianMatrix (N k) (M k)`
converges pointwise to the standard normal characteristic function `charFun (gaussianReal 0 1)`. -/
theorem tendsto_charFun_kroneckerLogDetMI_standardized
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
    {ρ : ℝ} (hρ : 0 < ρ) (ξ : ℝ) :
    Tendsto (fun k ↦
      charFun ((stdComplexGaussianMatrix (N k) (M k)).map (fun W ↦
        (let H := (Real.sqrt (1 / (K k : ℝ)) : ℂ) • (A k * W * B k);
          Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ))) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 1) ξ)) := by
  have hbias := tendsto_kroneckerLogDetMI_sub_detEquiv_zero A B hNr_top hdim hnorm htr hρ
  rcases hdim with ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hdim⟩
  rcases hnorm with ⟨C_R, C_T, hCR_pos, hCT_pos, hnorm⟩
  rcases htr with ⟨c_R, c_T, hcR_pos, hcT_pos, htr⟩
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
  obtain ⟨v₀, hv₀_pos, hv₀_le⟩ := exists_pos_le_kroneckerVariance A B ha₁ hab₁ ha₂ hab₂
    hCR_pos hCT_pos hcR_pos hcT_pos hdim hnorm htr hρ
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
  let V : ℕ → ℝ := fun k ↦
    kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ
  let C_det : ℕ → ℝ := fun k ↦
    kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ
  let m : ℕ → ℝ := fun k ↦
    ∫ y, kroneckerDiagLogDetMI ρ (1 / (K k : ℝ))
      (Matrix.posSemidef_self_mul_conjTranspose (A k)).isHermitian.eigenvalues
      (Matrix.posSemidef_conjTranspose_mul_self (B k)).isHermitian.eigenvalues y
      ∂properComplexGaussianMeasure (0 : Fin (Nr k) × Fin (Nt k) → ℂ) 1
  let u : ℕ → ℝ := fun k ↦ ξ / Real.sqrt (V k)
  let U : ℝ := |ξ| / Real.sqrt v₀
  have hU_nn : 0 ≤ U := by positivity
  have hu_le : ∀ k, |u k| ≤ U := fun k ↦ by
    dsimp only [u, U]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hv₀_pos (hv₀_le k)))]
    exact div_le_div_of_nonneg_left (abs_nonneg ξ) (Real.sqrt_pos.mpr hv₀_pos)
      (Real.sqrt_le_sqrt (hv₀_le k))
  have hcR_le : c_R ≤ C_R := by
    have h0 := hdim 0; have hn0 := hnorm 0; have ht0 := htr 0
    exact ht0.1.trans ((mean_trace_le_opNorm
      (Matrix.posSemidef_self_mul_conjTranspose (A 0)) h0.1).trans hn0.1)
  have hcT_le : c_T ≤ C_T := by
    have h0 := hdim 0; have hn0 := hnorm 0; have ht0 := htr 0
    exact ht0.2.trans ((mean_trace_le_opNorm
      (Matrix.posSemidef_conjTranspose_mul_self (B 0)) h0.2.1).trans hn0.2)
  let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ := (1 - ηR / (b₁ * C_R)) * (1 - ηT / (b₂ * C_T))
  have hηR_lt : ηR / (b₁ * C_R) < 1 := by
    rw [div_lt_one (by positivity)]
    have hden_gt : (1 : ℝ) < (1 + ρ * (b₂ * C_T) * C_R) ^ 2 := by
      nlinarith [mul_pos hρ (mul_pos (mul_pos hb₂_pos hCT_pos) hCR_pos)]
    calc
      ηR < a₁ * c_R / 1 := div_lt_div_of_pos_left (by positivity) zero_lt_one hden_gt
      _ = a₁ * c_R := div_one _
      _ ≤ b₁ * C_R := mul_le_mul hab₁ hcR_le hcR_pos.le hb₁_pos.le
  have hηT_lt : ηT / (b₂ * C_T) < 1 := by
    rw [div_lt_one (by positivity)]
    have hden_gt : (1 : ℝ) < (1 + ρ * (b₁ * C_R) * C_T) ^ 2 := by
      nlinarith [mul_pos hρ (mul_pos (mul_pos hb₁_pos hCR_pos) hCT_pos)]
    calc
      ηT < a₂ * c_T / 1 := div_lt_div_of_pos_left (by positivity) zero_lt_one hden_gt
      _ = a₂ * c_T := div_one _
      _ ≤ b₂ * C_T := mul_le_mul hab₂ hcT_le hcT_pos.le hb₂_pos.le
  have hθ_pos : 0 < θ := mul_pos (sub_pos.mpr hηR_lt) (sub_pos.mpr hηT_lt)
  have hθ_lt_one : θ < 1 := by
    have h1 : 1 - ηR / (b₁ * C_R) < 1 := sub_lt_self 1 (by positivity)
    have h2 : 1 - ηT / (b₂ * C_T) < 1 := sub_lt_self 1 (by positivity)
    nlinarith [sub_pos.mpr hηR_lt, sub_pos.mpr hηT_lt]
  have hlog_nn : 0 ≤ -Real.log (1 - θ) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hm_bias : Tendsto (fun k ↦ m k - C_det k) atTop (𝓝 0) := by
    refine hbias.congr fun k ↦ ?_
    dsimp only [m, C_det]
    rw [integral_kroneckerLogDetMI_stdComplexGaussian_eq_diag hρ.le
      (one_div_nonneg.mpr (Nat.cast_nonneg (K k))) (A k) (B k)]
  have hphase_arg : Tendsto (fun k ↦ u k * (m k - C_det k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ U * ‖m k - C_det k‖) (fun k ↦ ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hu_le k) (norm_nonneg _)
    · simpa using tendsto_const_nhds.mul hm_bias.norm
  have hphase : Tendsto (fun k ↦ Complex.exp (Complex.I * (u k : ℂ) * ((m k - C_det k : ℝ) : ℂ)))
      atTop (𝓝 1) := by
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hlim : Tendsto (fun k ↦ Complex.exp (Complex.I * ((u k * (m k - C_det k) : ℝ) : ℂ)))
        atTop (𝓝 1) := by
      have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
      rw [← h0]
      exact (hcont.tendsto 0).comp hphase_arg
    refine hlim.congr fun k ↦ ?_
    congr 1; push_cast; ring
  let Ψ : ℕ → ℂ := fun k ↦
    ∫ z, Complex.exp (Complex.I * (u k : ℂ) *
      ((kroneckerDiagLogDetMI ρ (1 / (K k : ℝ))
        (Matrix.posSemidef_self_mul_conjTranspose (A k)).isHermitian.eigenvalues
        (Matrix.posSemidef_conjTranspose_mul_self (B k)).isHermitian.eigenvalues z - m k : ℝ) : ℂ))
      ∂properComplexGaussianMeasure (0 : Fin (Nr k) × Fin (Nt k) → ℂ) 1
  have hΨ_lim : Tendsto Ψ atTop (𝓝 (Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    have hthresh_pos : 0 < min (ηR / 2) (ηT / 2) := lt_min (by positivity) (by positivity)
    have hev : ∀ᶠ k in atTop, K_res * (1 / (K k : ℝ)) ^ 2 ≤ min (ηR / 2) (ηT / 2) := by
      have hlim : Tendsto (fun k ↦ K_res * (1 / (K k : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hα_zero.pow 2)
      filter_upwards [hlim.eventually (Iio_mem_nhds hthresh_pos)] with k hk; exact hk.le
    let C_ode := kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
    have hCode_nn : 0 ≤ C_ode :=
      kroneckerCharODEConst_nonneg ha₁ hab₁ ha₂ hab₂ hcR_pos hcR_le hcT_pos hcT_le hρ
    let M_const : ℝ := Real.exp ((U ^ 2 / 2) * (-Real.log (1 - θ))) * C_ode * (U + U ^ 2) * ρ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun k ↦ M_const * ((1 / (K k : ℝ)) + (1 / (K k : ℝ)) ^ 2)) atTop (𝓝 0) by
        simpa using tendsto_const_nhds.mul (hα_zero.add (hα_zero.pow 2)))
    filter_upwards [hev] with k hk
    rcases hdim k with ⟨_, _, hK1, ha₁_le, hle_b₁, ha₂_le, hle_b₂⟩
    rcases hnorm k with ⟨hnormR, hnormT⟩; rcases htr k with ⟨htrR, htrT⟩
    have hRR := Matrix.posSemidef_self_mul_conjTranspose (A k)
    have hRT := Matrix.posSemidef_conjTranspose_mul_self (B k)
    have hRR_ne : A k * (A k)ᴴ ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at htrR; linarith
    have hRT_ne : (B k)ᴴ * B k ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at htrT; linarith
    have hα_pos : 0 < 1 / (K k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hK1)
    have hCR_eig : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R := fun i ↦
      (eigenvalues_le_l2_opNorm hRR i).trans hnormR
    have hCT_eig : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T := fun j ↦
      (eigenvalues_le_l2_opNorm hRT j).trans hnormT
    have htrR_eq : (Matrix.diagonal (fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ))).trace.re =
        (A k * (A k)ᴴ).trace.re := by
      rw [trace_re_eq_sum_eigenvalues hRR, Matrix.trace_diagonal, Complex.re_sum]; simp
    have htrT_eq : (Matrix.diagonal (fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ))).trace.re =
        ((B k)ᴴ * B k).trace.re := by
      rw [trace_re_eq_sum_eigenvalues hRT, Matrix.trace_diagonal, Complex.re_sum]; simp
    have hode := norm_charFun_kroneckerDiagLogDetMI_sub_exp_le
      (lamR := hRR.isHermitian.eigenvalues) (lamT := hRT.isHermitian.eigenvalues)
      ha₁ ha₂ hcR_pos hcT_pos hα_pos hρ
      (by rwa [mul_one_div]) (by rwa [mul_one_div]) (by rwa [mul_one_div]) (by rwa [mul_one_div])
      hRR.eigenvalues_nonneg hRT.eigenvalues_nonneg hCR_eig hCT_eig hCR_pos hCT_pos
      (by rwa [htrR_eq]) (by rwa [htrT_eq]) hk (u k)
    dsimp only at hode
    have hV_diag : kroneckerVariance
        (Matrix.diagonal fun i ↦ (hRR.isHermitian.eigenvalues i : ℂ))
        (Matrix.diagonal fun j ↦ (hRT.isHermitian.eigenvalues j : ℂ)) (1 / (K k : ℝ)) ρ = V k :=
      (kroneckerVariance_eq_diagonal_eigenvalues hRR hRR_ne hRT hRT_ne hα_pos hρ.le).symm
    have hV_pos : 0 < V k := lt_of_lt_of_le hv₀_pos (hv₀_le k)
    have hu_sq_V : u k ^ 2 / 2 * V k = ξ ^ 2 / 2 := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hV_pos.le]
      field_simp [hV_pos.ne']
    rw [hV_diag, hu_sq_V] at hode
    have huk_sq_le : u k ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs (u k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_le k) 2
    have hexp_le : Real.exp ((u k ^ 2 / 2) * (-Real.log (1 - θ))) ≤
        Real.exp ((U ^ 2 / 2) * (-Real.log (1 - θ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right huk_sq_le zero_le_two) hlog_nn)
    have hpoly_le : |u k| + u k ^ 2 ≤ U + U ^ 2 := add_le_add (hu_le k) huk_sq_le
    refine hode.trans ?_
    have hα_term_nn : 0 ≤ (1 / (K k : ℝ) + (1 / (K k : ℝ)) ^ 2) * ρ := by positivity
    calc
      Real.exp ((u k ^ 2 / 2) * (-Real.log (1 - θ))) * C_ode *
          (|u k| + u k ^ 2) * (1 / (K k : ℝ) + (1 / (K k : ℝ)) ^ 2) * ρ
          = (Real.exp ((u k ^ 2 / 2) * (-Real.log (1 - θ))) * C_ode * (|u k| + u k ^ 2)) *
              ((1 / (K k : ℝ) + (1 / (K k : ℝ)) ^ 2) * ρ) := by ring
      _ ≤ (Real.exp ((U ^ 2 / 2) * (-Real.log (1 - θ))) * C_ode * (U + U ^ 2)) *
            ((1 / (K k : ℝ) + (1 / (K k : ℝ)) ^ 2) * ρ) := by
          gcongr
      _ = M_const * (1 / (K k : ℝ) + (1 / (K k : ℝ)) ^ 2) := by
          dsimp only [M_const]; ring
  have hprod : Tendsto (fun k ↦
      Complex.exp (Complex.I * (u k : ℂ) * ((m k - C_det k : ℝ) : ℂ)) * Ψ k)
      atTop (𝓝 (charFun (gaussianReal 0 1) ξ)) := by
    have hgauss : charFun (gaussianReal 0 1) ξ = Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast; ring
    rw [hgauss, ← one_mul (Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)))]
    exact hphase.mul hΨ_lim
  refine hprod.congr fun k ↦ ?_
  exact (charFun_standardized_eq_phase_mul_diag hρ.le
    (one_div_nonneg.mpr (Nat.cast_nonneg (K k))) (A k) (B k) ξ).symm

/-- **Central limit theorem for Kronecker complex Gaussian log-determinant mutual information**:
along any regular large-dimensional schedule (diverging `Nr`, aspect ratios bounded above and away
from zero, uniformly bounded covariance operator norms, and uniformly positive normalized traces),
the standardized mutual information `(I_k - C_k) / √V_k` converges in distribution to the standard
normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_kroneckerLogDetMI_standardized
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
    TendstoInDistribution
      (fun k W ↦
        (let H := (Real.sqrt (1 / (K k : ℝ)) : ℂ) • (A k * W * B k);
          Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re -
          kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
          Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ))
      atTop id
      (fun k ↦ stdComplexGaussianMatrix (N k) (M k))
      (gaussianReal 0 1) := by
  have hX_meas : ∀ k, AEMeasurable (fun W : Matrix (Fin (N k)) (Fin (M k)) ℂ ↦
      (let H := (Real.sqrt (1 / (K k : ℝ)) : ℂ) • (A k * W * B k);
        Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re -
        kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ) /
        Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (K k : ℝ)) ρ))
      (stdComplexGaussianMatrix (N k) (M k)) := fun k ↦
    (((measurable_kroneckerLogDetMI_raw ρ (1 / (K k : ℝ)) (A k)
      (B k)).sub measurable_const).div_const
      _).aemeasurable
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_charFun hX_meas measurable_id.aemeasurable]
  intro ξ
  rw [Measure.map_id]
  exact tendsto_charFun_kroneckerLogDetMI_standardized A B hNr_top hdim hnorm htr hρ ξ

end LimitLaw

end PaperLib.ProbabilityTheory
