module

public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerCharFun
public import PaperLib.Probability.RandomMatrix.KroneckerExpectationBias
public import PaperLib.Probability.RandomMatrix.KroneckerGaussianIBP
public import PaperLib.Probability.RandomMatrix.KroneckerQuadEquiv
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Characteristic-Function Gaussian ODE for Kronecker Channels

Pointwise characteristic-function differential-equation estimate and integrated Gaussian
approximation for the centered log-determinant mutual information of diagonal Kronecker-structured
complex Gaussian channels, proved uniformly under the canonical spectral and aspect-ratio
regularity hypotheses. All results are proved under standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Unit-modulus covariance bounds and matrix helpers -/

section Helpers
private lemma norm_exp_I_mul_real (u x : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (u * x)
private lemma integral_nonneg_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha_nn : ∀ z, 0 ≤ a z) (hb_nn : ∀ z, 0 ≤ b z) :
    ∫ z, a z * b z ∂μ ≤ Real.sqrt (∫ z, a z ^ 2 ∂μ) * Real.sqrt (∫ z, b z ^ 2 ∂μ) := by
  set A := ∫ z, a z ^ 2 ∂μ; set B := ∫ z, b z ^ 2 ∂μ; set C := ∫ z, a z * b z ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun z ↦ sq_nonneg (a z)
  have hC_nn : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg (ha_nn z) (hb_nn z)
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B := fun s ↦ by
    have hnn : 0 ≤ ∫ z, (s * a z - b z) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun z ↦ s ^ 2 * a z ^ 2) μ := ha.integrable_sq.const_mul _
    have h2 : Integrable (fun z ↦ 2 * s * (a z * b z)) μ := (ha.integrable_mul hb).const_mul _
    have h12 : Integrable (fun z ↦ s ^ 2 * a z ^ 2 - 2 * s * (a z * b z)) μ := h1.sub h2
    rw [show (fun z ↦ (s * a z - b z) ^ 2) = fun z ↦ s ^ 2 * a z ^ 2 - 2 * s * (a z * b z) +
        b z ^ 2 from funext fun _ ↦ by ring, integral_add h12 hb.integrable_sq,
      integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnn; exact hnn
  have hsq : C ^ 2 ≤ A * B := by
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · by_contra hgt; push Not at hgt
      have hC_pos : 0 < C := hC_nn.lt_of_ne' fun h0 ↦ by rw [h0, ← hA0] at hgt; norm_num at hgt
      have hq := hquad ((B + 1) / (2 * C)); rw [← hA0] at hq
      have hne := hC_pos.ne'; have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
      linarith
    · have hq := hquad (C / A); have hne := hA_pos.ne'
      have hval : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by field_simp [hne]; ring
      rw [hval] at hq; exact ((div_le_iff₀ hA_pos).mp (by linarith)).trans_eq (mul_comm B A)
  rw [← Real.sqrt_mul hA_nn]; exact Real.le_sqrt_of_sq_le hsq
private lemma norm_integral_unit_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e : Ω → ℂ} (he_norm : ∀ z, ‖e z‖ = 1) : ‖∫ z, e z ∂μ‖ ≤ 1 :=
  (norm_integral_le_integral_norm e).trans <|
    (le_of_eq (integral_congr_ae (Eventually.of_forall he_norm))).trans_eq
      (by simp [Measure.real_def])
private lemma norm_cov_unit_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e f : Ω → ℂ} {Vf : ℝ}
    (he_meas : AEStronglyMeasurable e μ) (he_norm : ∀ z, ‖e z‖ = 1)
    (hf : MemLp f 2 μ) (hvf : ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤ Vf) :
    ‖(∫ z, e z * f z ∂μ) - (∫ z, e z ∂μ) * (∫ y, f y ∂μ)‖ ≤ Real.sqrt Vf := by
  set fBar := ∫ y, f y ∂μ
  have he_mem : MemLp e 2 μ :=
    MemLp.of_bound he_meas 1 (Eventually.of_forall fun z ↦ (he_norm z).le)
  have h1 : Integrable (fun z ↦ e z * f z) μ := he_mem.integrable_mul hf
  have h2 : Integrable (fun z ↦ e z * fBar) μ := (he_mem.integrable one_le_two).mul_const fBar
  rw [show (∫ z, e z * f z ∂μ) - (∫ z, e z ∂μ) * fBar = ∫ z, e z * (f z - fBar) ∂μ by
    rw [show (fun z ↦ e z * (f z - fBar)) = fun z ↦ e z * f z - e z * fBar from
      funext fun z ↦ by ring, integral_sub h1 h2, integral_mul_const]]
  calc _ ≤ ∫ z, ‖e z * (f z - fBar)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, (1 : ℝ) * ‖f z - fBar‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [norm_mul, he_norm z])
    _ ≤ Real.sqrt (∫ _z, (1 : ℝ) ^ 2 ∂μ) * Real.sqrt (∫ z, ‖f z - fBar‖ ^ 2 ∂μ) :=
        integral_nonneg_mul_le_sqrt (memLp_const 1) (hf.sub (memLp_const _)).norm
          (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
    _ = Real.sqrt (∫ z, ‖f z - fBar‖ ^ 2 ∂μ) := by simp [Measure.real_def]
    _ ≤ Real.sqrt Vf := Real.sqrt_le_sqrt hvf
private lemma norm_cov_unit_mul_centered_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e f g : Ω → ℂ} {Vf Vg : ℝ}
    (he_norm : ∀ z, ‖e z‖ = 1) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hvf : ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤ Vf) (hvg : ∫ z, ‖g z - ∫ y, g y ∂μ‖ ^ 2 ∂μ ≤ Vg) :
    let fBar := ∫ y, f y ∂μ; let gBar := ∫ y, g y ∂μ
    ‖(∫ z, e z * ((f z - fBar) * (g z - gBar)) ∂μ) -
      (∫ z, e z ∂μ) * (∫ z, (f z - fBar) * (g z - gBar) ∂μ)‖ ≤
      2 * Real.sqrt Vf * Real.sqrt Vg := by
  intro fBar gBar
  have hcs : ∫ z, ‖f z - fBar‖ * ‖g z - gBar‖ ∂μ ≤ Real.sqrt Vf * Real.sqrt Vg :=
    (integral_nonneg_mul_le_sqrt (hf.sub (memLp_const _)).norm (hg.sub (memLp_const _)).norm
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).trans
      (mul_le_mul (Real.sqrt_le_sqrt hvf) (Real.sqrt_le_sqrt hvg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h1 : ‖∫ z, e z * ((f z - fBar) * (g z - gBar)) ∂μ‖ ≤ Real.sqrt Vf * Real.sqrt Vg :=
    (norm_integral_le_integral_norm _).trans <| (le_of_eq (integral_congr_ae
      (Eventually.of_forall fun z ↦ by rw [norm_mul, he_norm z, one_mul, norm_mul]))).trans hcs
  have h2 : ‖∫ z, (f z - fBar) * (g z - gBar) ∂μ‖ ≤ Real.sqrt Vf * Real.sqrt Vg :=
    (norm_integral_le_integral_norm _).trans <|
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun z ↦ norm_mul _ _))).trans hcs
  have hΨ := norm_integral_unit_le_one (μ := μ) he_norm
  exact ((norm_sub_le _ _).trans_eq (by rw [norm_mul])).trans <|
    (add_le_add h1 (mul_le_mul hΨ h2 (norm_nonneg _) zero_le_one)).trans_eq (by ring)
private lemma cov_unit_mul_centered_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e f g : Ω → ℂ} (he_meas : AEStronglyMeasurable e μ)
    (he_norm : ∀ z, ‖e z‖ = 1) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let fBar := ∫ y, f y ∂μ; let gBar := ∫ y, g y ∂μ; let Ψ := ∫ z, e z ∂μ
    (∫ z, e z * ((f z - fBar) * g z) ∂μ) - Ψ * (∫ z, (f z - fBar) * g z ∂μ) =
      gBar * ((∫ z, e z * f z ∂μ) - Ψ * fBar) +
      ((∫ z, e z * ((f z - fBar) * (g z - gBar)) ∂μ) -
        Ψ * (∫ z, (f z - fBar) * (g z - gBar) ∂μ)) := by
  intro fBar gBar Ψ
  have he_mem : MemLp e 2 μ :=
    MemLp.of_bound he_meas 1 (Eventually.of_forall fun z ↦ (he_norm z).le)
  have hf₀ : MemLp (fun z ↦ f z - fBar) 2 μ := hf.sub (memLp_const _)
  have hg₀ : MemLp (fun z ↦ g z - gBar) 2 μ := hg.sub (memLp_const _)
  have hf₀_zero : ∫ z, (f z - fBar) ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), integral_const]; simp [fBar]
  have hfg₀_int : Integrable (fun z ↦ (f z - fBar) * (g z - gBar)) μ := hf₀.integrable_mul hg₀
  have he_f₀_int : Integrable (fun z ↦ e z * (f z - fBar)) μ := he_mem.integrable_mul hf₀
  have he_f_int : Integrable (fun z ↦ e z * f z) μ := he_mem.integrable_mul hf
  have he_fg₀_int : Integrable (fun z ↦ e z * ((f z - fBar) * (g z - gBar))) μ :=
    hfg₀_int.norm.mono' (he_meas.mul hfg₀_int.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by rw [norm_mul, he_norm z, one_mul])
  have h1 : ∫ z, e z * ((f z - fBar) * g z) ∂μ =
      gBar * ((∫ z, e z * f z ∂μ) - Ψ * fBar) + ∫ z, e z * ((f z - fBar) * (g z - gBar)) ∂μ := by
    rw [show (fun z ↦ e z * ((f z - fBar) * g z)) =
        fun z ↦ gBar * (e z * (f z - fBar)) + e z * ((f z - fBar) * (g z - gBar)) from
        funext fun z ↦ by ring, integral_add (he_f₀_int.const_mul gBar) he_fg₀_int,
      integral_const_mul, show (fun z ↦ e z * (f z - fBar)) = fun z ↦ e z * f z - e z * fBar from
        funext fun z ↦ by ring,
      integral_sub he_f_int ((he_mem.integrable one_le_two).mul_const fBar), integral_mul_const]
  have h2 : ∫ z, (f z - fBar) * g z ∂μ = ∫ z, (f z - fBar) * (g z - gBar) ∂μ := by
    rw [show (fun z ↦ (f z - fBar) * g z) =
        fun z ↦ gBar * (f z - fBar) + (f z - fBar) * (g z - gBar) from funext fun z ↦ by ring,
      integral_add ((hf₀.integrable one_le_two).const_mul gBar) hfg₀_int, integral_const_mul,
      hf₀_zero, mul_zero, zero_add]
  rw [h1, h2]; ring
private lemma cov_unit_mul_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e f g : Ω → ℂ} (he_meas : AEStronglyMeasurable e μ)
    (he_norm : ∀ z, ‖e z‖ = 1) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let fBar := ∫ y, f y ∂μ; let gBar := ∫ y, g y ∂μ; let Ψ := ∫ z, e z ∂μ
    (∫ z, e z * (f z * g z) ∂μ) - Ψ * (∫ z, f z * g z ∂μ) =
      gBar * ((∫ z, e z * f z ∂μ) - Ψ * fBar) + fBar * ((∫ z, e z * g z ∂μ) - Ψ * gBar) +
      ((∫ z, e z * ((f z - fBar) * (g z - gBar)) ∂μ) -
        Ψ * (∫ z, (f z - fBar) * (g z - gBar) ∂μ)) := by
  intro fBar gBar Ψ
  have he_mem : MemLp e 2 μ :=
    MemLp.of_bound he_meas 1 (Eventually.of_forall fun z ↦ (he_norm z).le)
  have h1 : Integrable (fun z ↦ (f z - fBar) * g z) μ := (hf.sub (memLp_const _)).integrable_mul hg
  have h2 : Integrable (fun z ↦ fBar * g z) μ := (hg.integrable one_le_two).const_mul fBar
  have h3 : Integrable (fun z ↦ e z * ((f z - fBar) * g z)) μ :=
    h1.norm.mono' (he_meas.mul h1.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by rw [norm_mul, he_norm z, one_mul])
  have h4 : Integrable (fun z ↦ fBar * (e z * g z)) μ :=
    (show Integrable (fun z ↦ e z * g z) μ from he_mem.integrable_mul hg).const_mul fBar
  have hE : ∫ z, e z * (f z * g z) ∂μ =
      (∫ z, e z * ((f z - fBar) * g z) ∂μ) + fBar * ∫ z, e z * g z ∂μ := by
    rw [show (fun z ↦ e z * (f z * g z)) =
        fun z ↦ e z * ((f z - fBar) * g z) + fBar * (e z * g z) from funext fun z ↦ by ring,
      integral_add h3 h4, integral_const_mul]
  have hM : ∫ z, f z * g z ∂μ = (∫ z, (f z - fBar) * g z ∂μ) + fBar * gBar := by
    rw [show (fun z ↦ f z * g z) = fun z ↦ (f z - fBar) * g z + fBar * g z from
        funext fun z ↦ by ring, integral_add h1 h2, integral_const_mul]
  have hsp := cov_unit_mul_centered_split he_meas he_norm hf hg
  dsimp only at hsp; rw [hE, hM]; linear_combination hsp
private lemma norm_integral_unit_mul_sub_const_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e Z : Ω → ℂ} {d : ℂ} {VZ E : ℝ}
    (he_meas : AEStronglyMeasurable e μ) (he_norm : ∀ z, ‖e z‖ = 1) (hZ : MemLp Z 2 μ)
    (hvar : ∫ z, ‖Z z - ∫ y, Z y ∂μ‖ ^ 2 ∂μ ≤ VZ) (hdet : ‖(∫ y, Z y ∂μ) - d‖ ≤ E) :
    ‖(∫ z, e z * Z z ∂μ) - d * (∫ z, e z ∂μ)‖ ≤ Real.sqrt VZ + E := by
  set Ψ := ∫ z, e z ∂μ
  have hcov := norm_cov_unit_le he_meas he_norm hZ hvar
  have hΨ := norm_integral_unit_le_one (μ := μ) he_norm
  rw [show (∫ z, e z * Z z ∂μ) - d * Ψ =
      ((∫ z, e z * Z z ∂μ) - Ψ * (∫ y, Z y ∂μ)) + Ψ * ((∫ y, Z y ∂μ) - d) by ring]
  exact ((norm_add_le _ _).trans_eq (by rw [norm_mul])).trans <|
    (add_le_add hcov (mul_le_mul hΨ hdet (norm_nonneg _) zero_le_one)).trans_eq (by ring)
private lemma kroneckerResolventR_diagonal_ofReal {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hc : 0 ≤ c) :
    kroneckerResolventR (Matrix.diagonal fun i ↦ (lam i : ℂ)) c =
      Matrix.diagonal fun i ↦ (((1 + c * lam i)⁻¹ : ℝ) : ℂ) := by
  rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
  rw [show 1 + (c : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((1 + c * lam i : ℝ) : ℂ)) by
    ext i j; by_cases hij : i = j <;> simp [hij], Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; have hne : (1 : ℂ) + (c : ℂ) * (lam i : ℂ) ≠ 0 := by
      exact_mod_cast (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne'
    simp [hne]
  · simp [hij]
private lemma resolvent_diff_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : D.PosSemidef) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    kroneckerResolventR D c₁ - kroneckerResolventR D c₂ =
      -((c₁ - c₂ : ℝ) : ℂ) • (kroneckerResolventR D c₁ * D * kroneckerResolventR D c₂) := by
  set R₁ := kroneckerResolventR D c₁; set R₂ := kroneckerResolventR D c₂
  have h1 : R₁ * (1 + (c₁ : ℂ) • D) = 1 := by
    rw [show R₁ = (1 + (c₁ : ℂ) • D)⁻¹ from kroneckerResolventR_def D c₁]
    exact Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul_of_posSemidef hD hc₁)
  have h2 : (1 + (c₂ : ℂ) • D) * R₂ = 1 := by
    rw [show R₂ = (1 + (c₂ : ℂ) • D)⁻¹ from kroneckerResolventR_def D c₂]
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
  intro D; rw [kroneckerResolventR_diagonal_ofReal hlam hc, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_pow, Matrix.trace_diagonal]; simp only [Pi.pow_apply]
  rw [show (∑ i : Fin n, ((lam i : ℂ) * (((1 + c * lam i)⁻¹ : ℝ) : ℂ)) ^ k) =
      ((∑ i : Fin n, (lam i * (1 + c * lam i)⁻¹) ^ k : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl,
    Complex.ofReal_re]
private lemma diagonal_ne_zero_of_mean_pos {n : ℕ} {lam : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hmean : c ≤ (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re / (n : ℝ)) :
    Matrix.diagonal (fun i ↦ (lam i : ℂ)) ≠ 0 := fun h0 ↦ by
  rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div] at hmean; linarith
private lemma mean_le_upper_diag {n : ℕ} {lam : Fin n → ℝ} {a c C α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hcard_lo : a ≤ (n : ℝ) * α) (hlam : ∀ i, 0 ≤ lam i)
    (hC : ∀ i, lam i ≤ C)
    (hmean : c ≤ (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re / (n : ℝ)) : c ≤ C := by
  have hD := posSemidef_diagonal_ofReal hlam
  have htr : (Matrix.diagonal (fun i ↦ (lam i : ℂ))).trace.re ≤ (n : ℝ) * C := by
    rw [trace_re_eq_sum_eigenvalues hD]
    exact (Finset.sum_le_sum fun i _ ↦ eigenvalues_diagonal_ofReal_le hD hC i).trans (by simp)
  exact hmean.trans ((div_le_iff₀ (by nlinarith : (0 : ℝ) < (n : ℝ))).mpr (by linarith))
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
    max C_R C_T * α ^ 2 by ring]; exact h
private lemma norm_smul_trace_channel_quad_le {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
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
  have hQH := norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
  have hHQ := norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
  have hn : ‖A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))‖ ≤
      (1 / 4) * ‖A‖ * ‖B‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
        (norm_nonneg _)).trans <| by
          calc _ ≤ ‖A‖ * (1 / 2) * ‖B‖ * (1 / 2) := by gcongr
            _ = (1 / 4) * ‖A‖ * ‖B‖ := by ring
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)
private lemma memLp_const_mul_trace_channel_quad {Nr Nt : ℕ} {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    MemLp (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound (continuous_const.mul (contDiff_trace_kroneckerLeftRes_channel_quad α lamR lamT ht
    A B).continuous |>.aestronglyMeasurable) (α * ((Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖)))
    (Eventually.of_forall fun z ↦ by
      dsimp only; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
      rw [show (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
          (α : ℂ) * ((t : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_smul_trace_channel_quad_le H ht A B) hα)
private lemma norm_integral_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ} {C : ℝ} (hf : Integrable f μ) (hC : ∀ z, ‖f z‖ ≤ C) :
    ‖∫ z, f z ∂μ‖ ≤ C :=
  (norm_integral_le_integral_norm f).trans <| (integral_mono hf.norm (integrable_const C) hC).trans
    (by simp [Measure.real_def])
private lemma norm_diag_sq_mul_res_le {n : ℕ} {lam : Fin n → ℝ} {C c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hC : ∀ i, lam i ≤ C) (hC_nn : 0 ≤ C) (hc : 0 ≤ c) :
    ‖(Matrix.diagonal fun i ↦ (lam i : ℂ)) ^ 2 *
      kroneckerResolventR (Matrix.diagonal fun i ↦ (lam i : ℂ)) c‖ ≤ C ^ 2 := by
  set D := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD := norm_diagonal_ofReal_le hlam hC hC_nn
  have hR := norm_kroneckerResolventR_le_one (posSemidef_diagonal_ofReal hlam) hc
  exact (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul (by
    rw [sq]; exact (Matrix.l2_opNorm_mul D D).trans (by nlinarith [norm_nonneg D])) hR
    (norm_nonneg _) (sq_nonneg C)).trans_eq (mul_one _)

end Helpers

/-! ### Section 2: Explicit characteristic-function ODE constant -/

section ODEConstant
private noncomputable abbrev kcoTheta (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  (1 - a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / (b₁ * C_R)) *
    (1 - a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / (b₂ * C_T))
private noncomputable abbrev kcoTheta' (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  (1 - a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / (2 * b₁ * C_R)) *
    (1 - a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / (2 * b₂ * C_T))
private noncomputable abbrev kcoCft (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  ((1 + ρ * b₂ * C_T ^ 2) / (1 - kcoTheta' a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ)) *
    ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T)
private noncomputable def odeSysRConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let C_ft := kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  let C_γR := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft) * C_R ^ 2 +
    ρ * b₁ * C_R ^ 3 * C_ft
  (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 +
    (1 / 2) * ρ * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * C_T * C_γR +
    (1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft
private noncomputable def odeBetaConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + (1 / 2) * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) *
    (C_R * kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ +
      C_T * (((1 + ρ * b₁ * C_R ^ 2) / (1 - kcoTheta' a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ)) * K_res))
private noncomputable def odeWConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let θ := kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  let K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
  let Q_R := kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  let Q_T := kroneckerQuadEquivConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ
  (K_V * C_R * C_T + Q_R * C_R) + (ρ * b₂ * C_T / (1 - θ)) * (K_V * C_R ^ 2 * C_T + Q_R * C_R ^ 2) +
    (ρ * b₁ * C_R / (1 - θ)) * (K_V * C_T ^ 2 * C_R + Q_T * C_T ^ 2)

/-- Explicit schedule-dependent constant governing the quantitative characteristic-function
Gaussian ODE error bound uniformly on `t ∈ (0, ρ]`. -/
noncomputable def kroneckerCharODEConst (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) : ℝ :=
  let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  let θ := (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T))
  let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
  let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
  let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
  let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
  let C_γR := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft) * C_R ^ 2 +
    ρ * b₁ * C_R ^ 3 * C_ft
  let C_γT := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₂ * C_T * C_f) * C_T ^ 2 +
    ρ * b₂ * C_T ^ 3 * C_f
  let K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
  let C_sysR := (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 +
    (1 / 2) * ρ * K_V * C_T * C_γR + (1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft
  let C_sysT := (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_T ^ 3 * C_R ^ 2 +
    (1 / 2) * ρ * K_V * C_R * C_γT + (1 / 4) * ρ ^ 2 * b₂ * C_T ^ 3 * C_R * C_f
  let C_beta := (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 +
    (1 / 2) * K_V * (C_R * C_ft + C_T * C_f)
  let Q_R := kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  let Q_T := kroneckerQuadEquivConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ
  (b₂ * C_T * C_sysR + b₁ * C_R * C_sysT) / (1 - θ) + C_beta + (K_V * C_R * C_T + Q_R * C_R) +
    (ρ * b₂ * C_T / (1 - θ)) * (K_V * C_R ^ 2 * C_T + Q_R * C_R ^ 2) +
    (ρ * b₁ * C_R / (1 - θ)) * (K_V * C_T ^ 2 * C_R + Q_T * C_T ^ 2)

/-- Definitional expansion of `kroneckerCharODEConst`. -/
theorem kroneckerCharODEConst_def (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) :
    kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ =
      let mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
      let mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
      let θ := (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T))
      let θ' := (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T))
      let K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
      let C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * K_res
      let C_ft := ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * K_res
      let C_γR := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 +
        ρ * b₁ * C_R * C_ft) * C_R ^ 2 + ρ * b₁ * C_R ^ 3 * C_ft
      let C_γT := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 +
        ρ * b₂ * C_T * C_f) * C_T ^ 2 + ρ * b₂ * C_T ^ 3 * C_f
      let K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
      let C_sysR := (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 +
        (1 / 2) * ρ * K_V * C_T * C_γR + (1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft
      let C_sysT := (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_T ^ 3 * C_R ^ 2 +
        (1 / 2) * ρ * K_V * C_R * C_γT + (1 / 4) * ρ ^ 2 * b₂ * C_T ^ 3 * C_R * C_f
      let C_beta := (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 +
        (1 / 2) * K_V * (C_R * C_ft + C_T * C_f)
      let Q_R := kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
      let Q_T := kroneckerQuadEquivConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ
      (b₂ * C_T * C_sysR + b₁ * C_R * C_sysT) / (1 - θ) + C_beta + (K_V * C_R * C_T + Q_R * C_R) +
        (ρ * b₂ * C_T / (1 - θ)) * (K_V * C_R ^ 2 * C_T + Q_R * C_R ^ 2) +
        (ρ * b₁ * C_R / (1 - θ)) * (K_V * C_T ^ 2 * C_R + Q_T * C_T ^ 2) := by
  unfold kroneckerCharODEConst; rfl
private lemma kroneckerCharODEConst_eq_parts (a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ) :
    kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ =
      ((b₂ * C_T * odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ +
          b₁ * C_R * odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ) /
        (1 - kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ) +
        odeBetaConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ) +
      odeWConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ := by
  simp only [kroneckerCharODEConst, odeSysRConst, odeBetaConst, odeWConst,
    kcoCft, kcoTheta, kcoTheta']
  have hθ' : (1 - a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / (2 * b₂ * C_T)) *
      (1 - a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / (2 * b₁ * C_R)) =
      (1 - a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / (2 * b₁ * C_R)) *
      (1 - a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / (2 * b₂ * C_T)) := mul_comm _ _
  have hK : (1 / 4) * ρ ^ 2 * (b₂ + b₁) * C_T ^ 2 * C_R ^ 2 * max C_T C_R =
      (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T := by
    rw [max_comm C_T C_R]; ring
  have hKV : Real.sqrt (ρ * (b₂ + b₁) * C_T * C_R) = Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) := by
    congr 1; ring
  rw [hθ', hK, hKV]; ring

/-- Nonnegativity of `kroneckerCharODEConst` under regular schedule parameters. -/
theorem kroneckerCharODEConst_nonneg {a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂)
    (hcR : 0 < c_R) (hcCR : c_R ≤ C_R) (hcT : 0 < c_T) (hcCT : c_T ≤ C_T) (hρ : 0 < ρ) :
    0 ≤ kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ := by
  rw [kroneckerCharODEConst_def]; dsimp only
  have hb₁ := lt_of_lt_of_le ha₁ hab₁; have hb₂ := lt_of_lt_of_le ha₂ hab₂
  have hCR := lt_of_lt_of_le hcR hcCR; have hCT := lt_of_lt_of_le hcT hcCT
  set mR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
  set mT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
  have hmR_pos : 0 < mR := by positivity
  have hmT_pos : 0 < mT := by positivity
  have hmR_lt : mR < b₁ * C_R := (div_lt_iff₀ (by positivity)).mpr <| by
    have : 0 < ρ * (b₂ * C_T) * C_R := by positivity
    have : 1 < (1 + ρ * (b₂ * C_T) * C_R) ^ 2 := by nlinarith
    nlinarith [mul_le_mul hab₁ hcCR hcR.le hb₁.le, mul_pos hb₁ hCR]
  have hmT_lt : mT < b₂ * C_T := (div_lt_iff₀ (by positivity)).mpr <| by
    have : 0 < ρ * (b₁ * C_R) * C_T := by positivity
    have : 1 < (1 + ρ * (b₁ * C_R) * C_T) ^ 2 := by nlinarith
    nlinarith [mul_le_mul hab₂ hcCT hcT.le hb₂.le, mul_pos hb₂ hCT]
  have h1θ : 0 < 1 - (1 - mR / (b₁ * C_R)) * (1 - mT / (b₂ * C_T)) := by
    have : mR / (b₁ * C_R) < 1 := (div_lt_one (mul_pos hb₁ hCR)).mpr hmR_lt
    have : mT / (b₂ * C_T) < 1 := (div_lt_one (mul_pos hb₂ hCT)).mpr hmT_lt
    have : 0 < mR / (b₁ * C_R) := by positivity
    have : 0 < mT / (b₂ * C_T) := by positivity
    nlinarith
  have h1θ' : 0 < 1 - (1 - mR / (2 * b₁ * C_R)) * (1 - mT / (2 * b₂ * C_T)) := by
    have : mR / (2 * b₁ * C_R) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have : mT / (2 * b₂ * C_T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have : 0 < mR / (2 * b₁ * C_R) := by positivity
    have : 0 < mT / (2 * b₂ * C_T) := by positivity
    nlinarith
  have hmax_pos : 0 < max C_R C_T := lt_of_lt_of_le hCR (le_max_left _ _)
  have hQR_nn := kroneckerQuadEquivConst_nonneg ha₁ hab₁ ha₂ hab₂ hcR hcCR hcT hcCT hρ
  have hQT_nn := kroneckerQuadEquivConst_nonneg ha₂ hab₂ ha₁ hab₁ hcT hcCT hcR hcCR hρ
  positivity

end ODEConstant

/-! ### Section 3: Approximate 2x2 system and pointwise characteristic-function ODE -/

section PointwiseODE
private noncomputable def charExp {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (u m : ℝ) (z : Fin Nr × Fin Nt → ℂ) : ℂ :=
  Complex.exp (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
private noncomputable def quadZ0 {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) : ℂ :=
  let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
  (t : ℂ) * (α : ℂ) * (Matrix.diagonal (fun i ↦ (lamR i : ℂ)) * Q * H *
    Matrix.diagonal (fun j ↦ (lamT j : ℂ)) * Hᴴ * Q).trace
private noncomputable def quadZ1 {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) : ℂ :=
  let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
  let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
  let R₁s := kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2)
  let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
  (t : ℂ) * (α : ℂ) * (D_R ^ 2 * R₁s * Q * H * D_T * Hᴴ * Q).trace
private noncomputable def quadZ2 {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) : ℂ :=
  let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
  let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
  let R₂s := kroneckerResolventR D_T (t * (kroneckerFixedPoint D_R D_T α t).1)
  let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
  (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂s * Qt * Hᴴ * D_R * H * Qt).trace
private lemma cov_trace_eq_div_alpha {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) (e g : Ω → ℂ) :
    ((1 / α : ℝ) : ℂ) * ((∫ z, e z * ((α : ℂ) * g z) ∂μ) -
        (∫ z, e z ∂μ) * (∫ y, (α : ℂ) * g y ∂μ)) =
      (∫ z, e z * g z ∂μ) - (∫ z, e z ∂μ) * (∫ y, g y ∂μ) := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1 : ∫ z, e z * ((α : ℂ) * g z) ∂μ = (α : ℂ) * ∫ z, e z * g z ∂μ :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ by ring)).trans (integral_const_mul _ _)
  rw [h1, integral_const_mul]; push_cast; field_simp [hα_ne]
private lemma var_leftRes_sq_bound {Nr Nt : ℕ} {α t C_R C_T ρ M : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (b₁ b₂ : ℝ) (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
    (hsum : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T) (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
    (hb : 0 ≤ b₁ + b₂) (A : Matrix (Fin Nr) (Fin Nr) ℂ) (hA : ‖A‖ ≤ M) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      ((1 / 2) * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * M * α) ^ 2 := by
  intro μ f; have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hM := (norm_nonneg A).trans hA
  exact (variance_trace_mul_kroneckerLeftRes_le
    hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le A).trans <|
    (show _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * M ^ 2 by gcongr).trans_eq <| by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
private lemma var_rightRes_sq_bound {Nr Nt : ℕ} {α t C_R C_T ρ M : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (b₁ b₂ : ℝ) (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
    (hsum : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T) (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
    (hb : 0 ≤ b₁ + b₂) (B : Matrix (Fin Nt) (Fin Nt) ℂ) (hB : ‖B‖ ≤ M) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ (α : ℂ) * (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      ((1 / 2) * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * M * α) ^ 2 := by
  intro μ f; have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hM := (norm_nonneg B).trans hB
  exact (variance_trace_mul_kroneckerRightRes_le
    hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le B).trans <|
    (show _ ≤ (1 / 4) * ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * M ^ 2 by gcongr).trans_eq <| by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
private lemma var_quad_sq_bound {Nr Nt : ℕ} {α t C_R C_T ρ MA MB : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (b₁ b₂ : ℝ) (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
    (hsum : ((Nr : ℝ) + (Nt : ℝ)) * α ≤ b₁ + b₂) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T) (hCR_pos : 0 < C_R) (hCT_pos : 0 < C_T)
    (hb : 0 ≤ b₁ + b₂) (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ)
    (hA : ‖A‖ ≤ MA) (hB : ‖B‖ ≤ MB) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      (Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * MA * MB * α) ^ 2 := by
  intro μ f; have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hMA := (norm_nonneg A).trans hA; have hMB := (norm_nonneg B).trans hB
  exact (variance_trace_kroneckerLeftRes_channel_quad_le
    hα.le ht.1.le hR hT hCR hCT hCR_pos.le hCT_pos.le A B).trans <|
    (show _ ≤ ρ * (b₁ + b₂) * α ^ 2 * C_R * C_T * MA ^ 2 * MB ^ 2 by gcongr).trans_eq <| by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

variable {Nr Nt : ℕ} {α t a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
  {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
  (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T)
  (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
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
include ha₁ ha₂ hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos in
private lemma norm_cov_leftRes_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ)); let e := charExp t α lamR lamT u m
    ‖(∫ z, e z * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (∫ z, e z ∂μ) *
        (∫ z, (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)‖ ≤
      (1 / 2) * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * C_R := by
  intro μ D_R e
  have hcov := norm_cov_unit_le (μ := μ)
    (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.1.le u m).continuous.aestronglyMeasurable
    (fun z ↦ norm_exp_I_mul_real u _) (memLp_const_mul_trace_leftRes hα.le ht.1.le lamR lamT D_R)
    (var_leftRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
      D_R (norm_diagonal_ofReal_le hR hCR hCR_pos.le))
  rw [Real.sqrt_sq (by positivity)] at hcov
  rw [← cov_trace_eq_div_alpha hα e
    (fun z ↦ (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hα.le)]
  have hα_ne := hα.ne'
  exact (mul_le_mul_of_nonneg_left hcov (by positivity)).trans_eq (by field_simp [hα_ne])
include ha₁ ha₂ hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos in
private lemma norm_cov_rightRes_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ)); let e := charExp t α lamR lamT u m
    ‖(∫ z, e z * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (∫ z, e z ∂μ) *
        (∫ z, (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)‖ ≤
      (1 / 2) * Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T) * C_T := by
  intro μ D_T e
  have hcov := norm_cov_unit_le (μ := μ)
    (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.1.le u m).continuous.aestronglyMeasurable
    (fun z ↦ norm_exp_I_mul_real u _) (memLp_const_mul_trace_rightRes hα.le ht.1.le lamR lamT D_T)
    (var_rightRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
      D_T (norm_diagonal_ofReal_le hT hCT hCT_pos.le))
  rw [Real.sqrt_sq (by positivity)] at hcov
  rw [← cov_trace_eq_div_alpha hα e
    (fun z ↦ (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hα.le)]
  have hα_ne := hα.ne'
  exact (mul_le_mul_of_nonneg_left hcov (by positivity)).trans_eq (by field_simp [hα_ne])
include ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
  hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small

omit hCR_pos hCT_pos hα_small in
private lemma kronecker_reg_bounds :
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let f := (kroneckerFixedPoint D_R D_T α t).1; let ft := (kroneckerFixedPoint D_R D_T α t).2
    let γR := kroneckerGammaR D_R D_T α t; let γT := kroneckerGammaT D_R D_T α t
    let θ := kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
    0 < f ∧ 0 < ft ∧ 0 < f - t * ft * γR ∧ f - t * ft * γR ≤ b₁ * C_R ∧
      0 < ft - t * f * γT ∧ ft - t * f * γT ≤ b₂ * C_T ∧
      0 < 1 - θ ∧ 1 - θ ≤ 1 - t ^ 2 * γR * γT ∧ 0 < 1 - t ^ 2 * γR * γT := by
  intro D_R D_T f ft γR γT θ
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  have hf_pos := kroneckerFixedPoint_fst_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hft_pos := kroneckerFixedPoint_snd_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hf_le : f ≤ b₁ * C_R := kroneckerFixedPoint_fst_le hDR hDR_ne hDT hDT_ne hα ht.1
    (by simpa [Fintype.card_fin] using hcardR_hi) (eigenvalues_diagonal_ofReal_le hDR hCR)
  have hft_le : ft ≤ b₂ * C_T := kroneckerFixedPoint_snd_le hDR hDR_ne hDT hDT_ne hα ht.1
    (by simpa [Fintype.card_fin] using hcardT_hi) (eigenvalues_diagonal_ofReal_le hDT hCT)
  have hγR_pos := kroneckerGammaR_pos hDR hDR_ne hDT hDT_ne hα ht.1
  have hγT_pos := kroneckerGammaT_pos hDR hDR_ne hDT hDT_ne hα ht.1
  obtain ⟨hγsq_le, hθ_lt⟩ := sq_mul_kroneckerGamma_le_uniform hDR hDT ha₁ ha₂ hcR hcT hα ht
    (by simpa [Fintype.card_fin] using hcardR_lo) (by simpa [Fintype.card_fin] using hcardR_hi)
    (by simpa [Fintype.card_fin] using hcardT_lo) (by simpa [Fintype.card_fin] using hcardT_hi)
    (eigenvalues_diagonal_ofReal_le hDR hCR) (eigenvalues_diagonal_ofReal_le hDT hCT)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  exact ⟨hf_pos, hft_pos,
    sub_pos.mpr (mul_snd_mul_kroneckerGammaR_lt_fst hDR hDR_ne hDT hDT_ne hα ht.1),
    by nlinarith [mul_pos (mul_pos ht.1 hft_pos) hγR_pos],
    sub_pos.mpr (mul_fst_mul_kroneckerGammaT_lt_snd hDR hDR_ne hDT hDT_ne hα ht.1),
    by nlinarith [mul_pos (mul_pos ht.1 hf_pos) hγT_pos], sub_pos.mpr hθ_lt, by linarith,
    by linarith⟩
private lemma norm_gRBar_sub_gammaR_le :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let R₁ := kroneckerResolventR D_R (t * (∫ y, (α : ℂ) *
      (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ).re)
    let C_ft := kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
    ‖(∫ y, (α : ℂ) * ((D_R ^ 2 * R₁) *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ) -
      (kroneckerGammaR D_R D_T α t : ℂ)‖ ≤
      (((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft) * C_R ^ 2 +
        ρ * b₁ * C_R ^ 3 * C_ft) * α ^ 2 := by
  intro μ D_R D_T R₁ C_ft
  set betaTBar := ∫ y, (α : ℂ) *
    (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ
  set ft := (kroneckerFixedPoint D_R D_T α t).2; set R₁s := kroneckerResolventR D_R (t * ft)
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hb₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hft_pos := kroneckerFixedPoint_snd_pos hDR (diagonal_ne_zero_of_mean_pos hcR hmeanR)
    hDT (diagonal_ne_zero_of_mean_pos hcT hmeanT) hα ht.1
  obtain ⟨_, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
  have hDR2R₁_norm := norm_diag_sq_mul_res_le hR hCR hCR_pos.le (mul_nonneg ht.1.le hbetaT_nn)
  have hlin := norm_integral_trace_mul_kroneckerLeftRes_sub_fixedPoint_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
    (D_R ^ 2 * R₁)
  dsimp only at hlin
  have hpart1 := hlin.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hDR2R₁_norm (by positivity)) (sq_nonneg α)
  have hγR_eq : (kroneckerGammaR D_R D_T α t : ℂ) = (α : ℂ) * ((D_R ^ 2 * R₁s) * R₁s).trace := by
    have hcomm : D_R ^ 2 * R₁s * R₁s = (D_R * R₁s) ^ 2 := by
      dsimp only [R₁s, D_R]; rw [kroneckerResolventR_diagonal_ofReal hR (mul_pos ht.1 hft_pos).le]
      simp only [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    rw [hcomm]; dsimp only [R₁s, ft, D_R]
    rw [kroneckerGammaR_def, Complex.ofReal_mul,
      trace_diagonal_mul_resolvent_pow_real hR (mul_pos ht.1 hft_pos).le 2]
  have hpart2 : ‖(α : ℂ) * ((D_R ^ 2 * R₁) * R₁s).trace - (kroneckerGammaR D_R D_T α t : ℂ)‖ ≤
      ρ * b₁ * C_R ^ 3 * C_ft * α ^ 2 := by
    rw [hγR_eq, show (α : ℂ) * ((D_R ^ 2 * R₁) * R₁s).trace -
        (α : ℂ) * ((D_R ^ 2 * R₁s) * R₁s).trace = -(α : ℂ) * ((t * (betaTBar.re - ft) : ℝ) : ℂ) *
          ((D_R ^ 2 * R₁) * D_R * R₁s * R₁s).trace by
      rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
        resolvent_diff_eq hDR (mul_nonneg ht.1.le hbetaT_nn) (mul_pos ht.1 hft_pos).le,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        show t * betaTBar.re - t * ft = t * (betaTBar.re - ft) by ring]
      simp only [Matrix.mul_assoc]; ring,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα.le, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    have hDR_norm := norm_diagonal_ofReal_le hR hCR hCR_pos.le
    have hR₁s_norm := norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le
    have hmat : ‖(D_R ^ 2 * R₁) * D_R * R₁s * R₁s‖ ≤ C_R ^ 3 :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
          (norm_nonneg _)).trans <| (show _ ≤ C_R ^ 2 * C_R * 1 * 1 by gcongr).trans_eq (by ring)
    have htr : ‖((D_R ^ 2 * R₁) * D_R * R₁s * R₁s).trace‖ ≤ (Nr : ℝ) * C_R ^ 3 :=
      (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
        simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hmat (Nat.cast_nonneg Nr)
    calc _ ≤ α * (ρ * (C_ft * α ^ 2)) * ((Nr : ℝ) * C_R ^ 3) := by gcongr; exact hfp.2.2
      _ = ρ * ((Nr : ℝ) * α) * C_R ^ 3 * C_ft * α ^ 2 := by ring
      _ ≤ ρ * b₁ * C_R ^ 3 * C_ft * α ^ 2 := by gcongr
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hpart1 hpart2)).trans_eq
    (by ring)
private lemma norm_Z1e_sub_Z1_le (z : Fin Nr × Fin Nt → ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let R₁ := kroneckerResolventR D_R (t * (∫ y, (α : ℂ) *
      (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ).re)
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    ‖(t : ℂ) * (α : ℂ) * (D_R ^ 2 * R₁ * Q * H * D_T * Hᴴ * Q).trace -
      quadZ1 t α lamR lamT z‖ ≤
      (1 / 4) * ρ * b₁ * C_R ^ 3 * C_T * kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * α ^ 2 := by
  intro μ D_R D_T R₁ H Q
  set C_ft := kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  set betaTBar := ∫ y, (α : ℂ) *
    (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT y) t).trace ∂μ
  set ft := (kroneckerFixedPoint D_R D_T α t).2; set R₁s := kroneckerResolventR D_R (t * ft)
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hb₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hft_pos := kroneckerFixedPoint_snd_pos hDR (diagonal_ne_zero_of_mean_pos hcR hmeanR)
    hDT (diagonal_ne_zero_of_mean_pos hcT hmeanT) hα ht.1
  obtain ⟨_, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
  have hDR_norm := norm_diagonal_ofReal_le hR hCR hCR_pos.le
  have hDT_norm := norm_diagonal_ofReal_le hT hCT hCT_pos.le
  have hR₁s_norm := norm_kroneckerResolventR_le_one hDR (mul_pos ht.1 hft_pos).le
  have hDR2R₁_norm := norm_diag_sq_mul_res_le hR hCR hCR_pos.le (mul_nonneg ht.1.le hbetaT_nn)
  have hAnorm : ‖D_R ^ 2 * (R₁ - R₁s)‖ ≤ ρ * C_ft * C_R ^ 3 * α ^ 2 := by
    rw [resolvent_diff_eq hDR (mul_nonneg ht.1.le hbetaT_nn) (mul_pos ht.1 hft_pos).le,
      Matrix.mul_smul, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show t * betaTBar.re - t * ft = t * (betaTBar.re - ft) by ring, abs_mul, abs_of_pos ht.1]
    have hmat : ‖D_R ^ 2 * (R₁ * D_R * R₁s)‖ ≤ C_R ^ 3 := by
      rw [show D_R ^ 2 * (R₁ * D_R * R₁s) = (D_R ^ 2 * R₁) * D_R * R₁s by
        simp only [Matrix.mul_assoc]]
      exact (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
        (show _ ≤ C_R ^ 2 * C_R * 1 by gcongr).trans_eq (by ring)
    exact (show _ ≤ ρ * (C_ft * α ^ 2) * C_R ^ 3 by gcongr; exact hfp.2.2).trans_eq (by ring)
  have hrew : (t : ℂ) * (α : ℂ) * (D_R ^ 2 * R₁ * Q * H * D_T * Hᴴ * Q).trace -
      quadZ1 t α lamR lamT z =
      (α : ℂ) * ((t : ℂ) * ((D_R ^ 2 * (R₁ - R₁s)) * Q * H * D_T * Hᴴ * Q).trace) := by
    dsimp only [quadZ1, H, Q, D_R, D_T, R₁s, ft]; rw [← mul_sub, ← Matrix.trace_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]; ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  calc _ ≤ α * ((Nr : ℝ) * ((1 / 4) * ‖D_R ^ 2 * (R₁ - R₁s)‖ * ‖D_T‖)) :=
        mul_le_mul_of_nonneg_left (norm_smul_trace_channel_quad_le H ht.1.le _ _) hα.le
    _ = (1 / 4) * ((Nr : ℝ) * α) * ‖D_R ^ 2 * (R₁ - R₁s)‖ * ‖D_T‖ := by ring
    _ ≤ (1 / 4) * b₁ * (ρ * C_ft * C_R ^ 3 * α ^ 2) * C_T := by gcongr
    _ = _ := by ring
private lemma norm_left_system_eq_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let e := charExp t α lamR lamT u m; let Ψ := ∫ z, e z ∂μ
    let X := (∫ z, e z * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      Ψ * (∫ z, (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
    let Y := (∫ z,
      e z * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      Ψ * (∫ z, (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
    ‖X + (t : ℂ) * (kroneckerGammaR D_R D_T α t : ℂ) * Y +
      Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ)‖ ≤
      odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (1 + |u|) * (α + α ^ 2) := by
  intro μ D_R D_T e Ψ X Y; unfold odeSysRConst; dsimp only
  set γR := kroneckerGammaR D_R D_T α t; set C_ft := kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  set C_γR := ((1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 + ρ * b₁ * C_R * C_ft) * C_R ^ 2 +
    ρ * b₁ * C_R ^ 3 * C_ft
  set K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
  have hρ := lt_of_lt_of_le ht.1 ht.2; have ht_le := ht.2
  have hb₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hKV_sq : K_V ^ 2 = ρ * (b₁ + b₂) * C_R * C_T := Real.sq_sqrt (by positivity)
  set betaT : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaTBar := ∫ y, betaT y ∂μ; set R₁ := kroneckerResolventR D_R (t * betaTBar.re)
  obtain ⟨_, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
  have hDR2R₁_eq : D_R * R₁ * D_R = D_R ^ 2 * R₁ := by
    dsimp only [R₁, D_R]; rw [kroneckerResolventR_diagonal_ofReal hR (mul_nonneg ht.1.le hbetaT_nn)]
    simp only [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  let gR : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * ((D_R ^ 2 * R₁) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set gRBar := ∫ y, gR y ∂μ
  let Z₁e : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (D_R ^ 2 * R₁ * Q * H * D_T * Hᴴ * Q).trace
  have he_meas : AEStronglyMeasurable e μ :=
    (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.1.le u m).continuous.aestronglyMeasurable
  have he_norm : ∀ z, ‖e z‖ = 1 := fun z ↦ norm_exp_I_mul_real u _
  have he_mem : MemLp e 2 μ :=
    MemLp.of_bound he_meas 1 (Eventually.of_forall fun z ↦ (he_norm z).le)
  have hbetaT_mem := memLp_const_mul_trace_rightRes hα.le ht.1.le lamR lamT D_T
  have hgR_mem := memLp_const_mul_trace_leftRes hα.le ht.1.le lamR lamT (D_R ^ 2 * R₁)
  have hZ₁_mem : MemLp (quadZ1 t α lamR lamT) 2 μ :=
    memLp_const_mul_trace_channel_quad hα.le ht.1.le
    lamR lamT (D_R ^ 2 * kroneckerResolventR D_R (t * (kroneckerFixedPoint D_R D_T α t).2)) D_T
  have hZ₁e_mem := memLp_const_mul_trace_channel_quad hα.le ht.1.le lamR lamT (D_R ^ 2 * R₁) D_T
  have hident : X + (t : ℂ) * (γR : ℂ) * Y +
        Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ) =
      -(t : ℂ) * (gRBar - (γR : ℂ)) * Y - (t : ℂ) * ((1 / α : ℝ) : ℂ) *
        ((∫ z, e z * ((betaT z - betaTBar) * (gR z - gRBar)) ∂μ) -
          Ψ * (∫ z, (betaT z - betaTBar) * (gR z - gRBar) ∂μ)) -
      Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * (Z₁e z - quadZ1 t α lamR lamT z) ∂μ) := by
    have htr_cyc : ∀ z, (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R *
        R₁).trace = ((1 / α : ℝ) : ℂ) * gR z := fun z ↦ by
      have hα_ne := Complex.ofReal_ne_zero.mpr hα.ne'; dsimp only [gR]
      rw [show (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace =
          ((D_R ^ 2 * R₁) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace by
        rw [← hDR2R₁_eq, Matrix.mul_assoc D_R, Matrix.mul_assoc D_R, Matrix.trace_mul_comm D_R,
          Matrix.mul_assoc (kroneckerLeftRes _ t), Matrix.mul_assoc (kroneckerLeftRes _ t),
          Matrix.trace_mul_comm (kroneckerLeftRes _ t), Matrix.mul_assoc D_R R₁ D_R]]
      push_cast; field_simp [hα_ne]
    have hibp := integral_exp_mul_trace_leftRes_eq hα.le ht.1.le hR hT u m D_R
    have hsp := cov_unit_mul_centered_split he_meas he_norm hbetaT_mem hgR_mem
    dsimp only at hibp hsp
    have h1 : (∫ z, e z * ((betaT z - betaTBar) *
          (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) ∂μ) =
        ((1 / α : ℝ) : ℂ) * ∫ z, e z * ((betaT z - betaTBar) * gR z) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [htr_cyc z]; ring)
    have h2 : (∫ z, (betaT z - betaTBar) *
          (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ) =
        ((1 / α : ℝ) : ℂ) * ∫ z, (betaT z - betaTBar) * gR z ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [htr_cyc z]; ring)
    have hY_eq : ((1 / α : ℝ) : ℂ) * ((∫ z, e z * betaT z ∂μ) - Ψ * betaTBar) = Y :=
      cov_trace_eq_div_alpha hα e _
    have hZ₁e_eq : ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * R₁ * D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ =
        ∫ z, e z * Z₁e z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only [Z₁e]; rw [hDR2R₁_eq])
    have hZsub : ∫ z, e z * (Z₁e z - quadZ1 t α lamR lamT z) ∂μ =
        (∫ z, e z * Z₁e z ∂μ) - ∫ z, e z * quadZ1 t α lamR lamT z ∂μ := by
      have ha : Integrable (fun z ↦ e z * Z₁e z) μ := he_mem.integrable_mul hZ₁e_mem
      have hb : Integrable (fun z ↦ e z * quadZ1 t α lamR lamT z) μ := he_mem.integrable_mul hZ₁_mem
      rw [show (fun z ↦ e z * (Z₁e z - quadZ1 t α lamR lamT z)) =
        fun z ↦ e z * Z₁e z - e z * quadZ1 t α lamR lamT z from funext fun z ↦ by ring,
        integral_sub ha hb]
    rw [hZsub]
    change X = -(t : ℂ) * ((∫ z, e z * ((betaT z - betaTBar) *
        (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) ∂μ) -
        Ψ * (∫ z, (betaT z - betaTBar) *
          (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ)) -
      Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * R₁ * D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ) at hibp
    rw [h1, h2, hZ₁e_eq] at hibp
    linear_combination hibp - (t : ℂ) * ((1 / α : ℝ) : ℂ) * hsp - (t : ℂ) * gRBar * hY_eq
  have herr_gR := norm_gRBar_sub_gammaR_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
    hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
  have hY_norm := norm_cov_rightRes_le ha₁ ha₂ hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
    hR hT hCR hCT hCR_pos hCT_pos u m
  have hCγR_nn : 0 ≤ C_γR := by positivity
  have hB1 : ‖-(t : ℂ) * (gRBar - (γR : ℂ)) * Y‖ ≤ (1 / 2) * ρ * K_V * C_T * C_γR * α ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact (show _ ≤ ρ * (C_γR * α ^ 2) * ((1 / 2) * K_V * C_T) by gcongr).trans_eq (by ring)
  have hB2 : ‖(t : ℂ) * ((1 / α : ℝ) : ℂ) *
      ((∫ z, e z * ((betaT z - betaTBar) * (gR z - gRBar)) ∂μ) -
        Ψ * (∫ z, (betaT z - betaTBar) * (gR z - gRBar) ∂μ))‖ ≤
      (1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2 * α := by
    have hcov := norm_cov_unit_mul_centered_le he_norm hbetaT_mem hgR_mem
      (var_rightRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        D_T (norm_diagonal_ofReal_le hT hCT hCT_pos.le))
      (var_leftRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        (D_R ^ 2 * R₁) (norm_diag_sq_mul_res_le hR hCR hCR_pos.le (mul_nonneg ht.1.le hbetaT_nn)))
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hcov
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (one_div_nonneg.mpr hα.le)]
    have hα_ne := hα.ne'
    calc _ ≤ ρ * (1 / α) * (2 * ((1 / 2) * K_V * C_T * α) * ((1 / 2) * K_V * C_R ^ 2 * α)) := by
          gcongr
      _ = (1 / 2) * ρ * K_V ^ 2 * C_R ^ 2 * C_T * α := by field_simp [hα_ne]
      _ = _ := by rw [hKV_sq]; ring
  have hB3 : ‖Complex.I * (u : ℂ) * (t : ℂ) *
      (∫ z, e z * (Z₁e z - quadZ1 t α lamR lamT z) ∂μ)‖ ≤
      (1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft * |u| * α ^ 2 := by
    have hint_diff : Integrable (fun z ↦ e z * (Z₁e z - quadZ1 t α lamR lamT z)) μ :=
      he_mem.integrable_mul (hZ₁e_mem.sub hZ₁_mem)
    have hIbound := norm_integral_le_of_bound hint_diff fun z ↦ by
      rw [norm_mul, he_norm z, one_mul]
      exact norm_Z1e_sub_Z1_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
        hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small z
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht_le (abs_nonneg u)) hIbound (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [hident]
  have h1u : (1 : ℝ) ≤ 1 + |u| := le_add_of_nonneg_right (abs_nonneg u)
  have hu1 : |u| ≤ 1 + |u| := le_add_of_nonneg_left zero_le_one
  have hα1 : α ≤ α + α ^ 2 := le_add_of_nonneg_right (sq_nonneg α)
  have hα2 : α ^ 2 ≤ α + α ^ 2 := le_add_of_nonneg_left hα.le
  calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ((1 / 2) * ρ * K_V * C_T * C_γR) * 1 * α ^ 2 +
          ((1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2) * 1 * α +
          ((1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft) * |u| * α ^ 2 := by linarith [hB1, hB2, hB3]
    _ ≤ ((1 / 2) * ρ * K_V * C_T * C_γR) * (1 + |u|) * (α + α ^ 2) +
          ((1 / 2) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 3 * C_T ^ 2) * (1 + |u|) * (α + α ^ 2) +
          ((1 / 4) * ρ ^ 2 * b₁ * C_R ^ 3 * C_T * C_ft) * (1 + |u|) * (α + α ^ 2) := by gcongr
    _ = _ := by ring
private lemma norm_right_system_eq_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let e := charExp t α lamR lamT u m; let Ψ := ∫ z, e z ∂μ
    let X := (∫ z, e z * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      Ψ * (∫ z, (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
    let Y := (∫ z,
      e z * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      Ψ * (∫ z, (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
    ‖(t : ℂ) * (kroneckerGammaT D_R D_T α t : ℂ) * X + Y +
      Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)‖ ≤
      odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ * (1 + |u|) * (α + α ^ 2) := by
  intro μ D_R D_T e Ψ X Y
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hsw := norm_left_system_eq_le ha₂ ha₁ hcT hcR hα ht hcardT_lo hcardT_hi hcardR_lo hcardR_hi
    hT hR hCT hCR hCT_pos hCR_pos hmeanT hmeanR (hα_small_swap hα_small) u m
  dsimp only at hsw
  have hfp_sw := kroneckerFixedPoint_swap' hDR (diagonal_ne_zero_of_mean_pos hcR hmeanR)
    hDT (diagonal_ne_zero_of_mean_pos hcT hmeanT) hα ht.1
  rw [show kroneckerGammaR D_T D_R α t = kroneckerGammaT D_R D_T α t by
    rw [kroneckerGammaR_def, kroneckerGammaT_def, hfp_sw]; rfl] at hsw
  let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
  let e' := charExp t α lamT lamR u m
  have he_sw : ∀ z, e' (fun p ↦ star (z (p.2, p.1))) = e z := fun z ↦ by
    simp only [e', e, charExp, kroneckerDiagLogDetMI_swapConj]
  have hΨ_eq : Ψ = ∫ w, e' w ∂μ' :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ (he_sw z).symm)).trans (integral_swapConj e')
  have hX_eq : X = (∫ w, e' w *
        (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ') -
      (∫ w, e' w ∂μ') *
        (∫ w, (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ') := by
    dsimp only [X]; rw [hΨ_eq]; congr 1
    · exact (integral_congr_ae (Eventually.of_forall fun z ↦ by
        rw [← he_sw z, kroneckerRightRes_swapConj])).trans (integral_swapConj _)
    · congr 1; exact (integral_congr_ae (Eventually.of_forall fun z ↦ by
        rw [kroneckerRightRes_swapConj])).trans (integral_swapConj _)
  have hY_eq : Y = (∫ w, e' w *
        (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ') -
      (∫ w, e' w ∂μ') *
        (∫ w, (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ') := by
    dsimp only [Y]; rw [hΨ_eq]; congr 1
    · exact (integral_congr_ae (Eventually.of_forall fun z ↦ by
        rw [← he_sw z, kroneckerLeftRes_swapConj])).trans (integral_swapConj _)
    · congr 1; exact (integral_congr_ae (Eventually.of_forall fun z ↦ by
        rw [kroneckerLeftRes_swapConj])).trans (integral_swapConj _)
  have hZ₂_eq : ∫ z, e z * quadZ2 t α lamR lamT z ∂μ = ∫ w, e' w * quadZ1 t α lamT lamR w ∂μ' :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [quadZ1, quadZ2]
      rw [← he_sw z, hfp_sw, Prod.snd_swap, kroneckerLeftRes_swapConj,
        kroneckerDiagChannel_swapConj, Matrix.conjTranspose_conjTranspose])).trans
      (integral_swapConj (fun w ↦ e' w * quadZ1 t α lamT lamR w))
  rw [hX_eq, hY_eq, hZ₂_eq, add_comm ((t : ℂ) * (kroneckerGammaT D_R D_T α t : ℂ) * _)]; exact hsw
private lemma norm_cov_channel_quad_sub_W_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let e := charExp t α lamR lamT u m; let Ψ := ∫ z, e z ∂μ
    let f := (kroneckerFixedPoint D_R D_T α t).1; let ft := (kroneckerFixedPoint D_R D_T α t).2
    let γR := kroneckerGammaR D_R D_T α t; let γT := kroneckerGammaT D_R D_T α t
    let Δ := 1 - t ^ 2 * γR * γT
    let W := (∫ z, e z * quadZ0 t α lamR lamT z ∂μ) -
      ((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ) -
      ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)
    ‖(∫ z, e z * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Ψ * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      Complex.I * (u : ℂ) * W‖ ≤
      ((b₂ * C_T * odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ +
          b₁ * C_R * odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ) /
        (1 - kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ) +
        odeBetaConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ) * (1 + |u|) * (α + α ^ 2) := by
  intro μ D_R D_T e Ψ f ft γR γT Δ W
  set θ := kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  obtain ⟨_, _, hf_sub_pos, hf_sub_le, hft_sub_pos, hft_sub_le, h1θ_pos, hΔ_ge, hΔ_pos⟩ :=
    kronecker_reg_bounds ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hmeanR hmeanT
  have hρ := lt_of_lt_of_le ht.1 ht.2
  have hb₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  set K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
  set beta : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaT : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set betaBar := ∫ y, beta y ∂μ; set betaTBar := ∫ y, betaT y ∂μ
  obtain ⟨hbeta_real, _, _⟩ := integral_beta_props (lamT := lamT) hα.le ht.1.le hR hCR
  obtain ⟨hbetaT_real, _, _⟩ := integral_betaT_props (lamR := lamR) hα.le ht.1.le hT hCT
  change betaBar = (betaBar.re : ℂ) at hbeta_real
  change betaTBar = (betaTBar.re : ℂ) at hbetaT_real
  set X := (∫ z, e z * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
    Ψ * (∫ z, (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
  set Y := (∫ z, e z * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
    Ψ * (∫ z, (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)
  set S₁ := X + (t : ℂ) * (γR : ℂ) * Y +
    Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ)
  set S₂ := (t : ℂ) * (γT : ℂ) * X + Y +
    Complex.I * (u : ℂ) * (t : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)
  have hS₁ : ‖S₁‖ ≤ odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (1 + |u|) * (α + α ^ 2) :=
    norm_left_system_eq_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small u m
  have hS₂ : ‖S₂‖ ≤ odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ * (1 + |u|) * (α + α ^ 2) :=
    norm_right_system_eq_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small u m
  have he_meas : AEStronglyMeasurable e μ :=
    (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.1.le u m).continuous.aestronglyMeasurable
  have he_norm : ∀ z, ‖e z‖ = 1 := fun z ↦ norm_exp_I_mul_real u _
  have hbeta_mem := memLp_const_mul_trace_leftRes hα.le ht.1.le lamR lamT D_R
  have hbetaT_mem := memLp_const_mul_trace_rightRes hα.le ht.1.le lamR lamT D_T
  have hident : (∫ z, e z * (kroneckerDiagChannel α lamR lamT z *
          (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Ψ * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Complex.I * (u : ℂ) * W =
      ((((ft - t * f * γT) / Δ : ℝ) : ℂ) * S₁ + (((f - t * ft * γR) / Δ : ℝ) : ℂ) * S₂) +
      ((betaTBar - (ft : ℂ)) * X + (betaBar - (f : ℂ)) * Y + ((1 / α : ℝ) : ℂ) *
        ((∫ z, e z * ((beta z - betaBar) * (betaT z - betaTBar)) ∂μ) -
          Ψ * (∫ z, (beta z - betaBar) * (betaT z - betaTBar) ∂μ))) := by
    have hibp := integral_exp_mul_trace_channel_quad_eq hα ht.1.le hR hT u m
    have hsp := cov_unit_mul_split he_meas he_norm hbeta_mem hbetaT_mem
    dsimp only at hibp hsp
    have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    have h2x2 : (ft : ℂ) * X + (f : ℂ) * Y + Complex.I * (u : ℂ) *
        (((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ) +
          ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)) =
        (((ft - t * f * γT) / Δ : ℝ) : ℂ) * S₁ + (((f - t * ft * γR) / Δ : ℝ) : ℂ) * S₂ := by
      dsimp only [S₁, S₂]; push_cast; field_simp [hΔ_ne]; dsimp only [Δ]; push_cast; ring
    have hX_eq : ((1 / α : ℝ) : ℂ) * ((∫ z, e z * beta z ∂μ) - Ψ * betaBar) = X :=
      cov_trace_eq_div_alpha hα e _
    have hY_eq : ((1 / α : ℝ) : ℂ) * ((∫ z, e z * betaT z ∂μ) - Ψ * betaTBar) = Y :=
      cov_trace_eq_div_alpha hα e _
    change (∫ z, e z * (kroneckerDiagChannel α lamR lamT z *
          (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Ψ * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) =
      ((1 / α : ℝ) : ℂ) * ((∫ z, e z * (beta z * betaT z) ∂μ) - Ψ * (∫ z, beta z * betaT z ∂μ)) +
        Complex.I * (u : ℂ) * (∫ z, e z * quadZ0 t α lamR lamT z ∂μ) at hibp
    rw [hibp]; dsimp only [W]
    linear_combination ((1 / α : ℝ) : ℂ) * hsp + h2x2 + betaTBar * hX_eq + betaBar * hY_eq
  have hBsys : ‖(((ft - t * f * γT) / Δ : ℝ) : ℂ) * S₁ +
      (((f - t * ft * γR) / Δ : ℝ) : ℂ) * S₂‖ ≤
      ((b₂ * C_T * odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ +
        b₁ * C_R * odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ) / (1 - θ)) *
        (1 + |u|) * (α + α ^ 2) := by
    have hc1 := div_le_div₀ (by positivity) hft_sub_le h1θ_pos hΔ_ge
    have hc2 := div_le_div₀ (by positivity) hf_sub_le h1θ_pos hΔ_ge
    have htri : ‖(((ft - t * f * γT) / Δ : ℝ) : ℂ) * S₁ +
        (((f - t * ft * γR) / Δ : ℝ) : ℂ) * S₂‖ ≤
        ((ft - t * f * γT) / Δ) * ‖S₁‖ + ((f - t * ft * γR) / Δ) * ‖S₂‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hft_sub_pos.le hΔ_pos.le),
        Real.norm_of_nonneg (div_nonneg hf_sub_pos.le hΔ_pos.le)]
    exact htri.trans <| (show _ ≤
        (b₂ * C_T / (1 - θ)) * (odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (1 + |u|) *
          (α + α ^ 2)) +
        (b₁ * C_R / (1 - θ)) * (odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ * (1 + |u|) *
          (α + α ^ 2)) by gcongr).trans_eq (by ring)
  have hBbeta : ‖(betaTBar - (ft : ℂ)) * X + (betaBar - (f : ℂ)) * Y +
      ((1 / α : ℝ) : ℂ) * ((∫ z, e z * ((beta z - betaBar) * (betaT z - betaTBar)) ∂μ) -
        Ψ * (∫ z, (beta z - betaBar) * (betaT z - betaTBar) ∂μ))‖ ≤
      odeBetaConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (1 + |u|) * (α + α ^ 2) := by
    unfold odeBetaConst; dsimp only
    set K_res := (1 / 4) * ρ ^ 2 * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * max C_R C_T
    set C_f := ((1 + ρ * b₁ * C_R ^ 2) / (1 - kcoTheta' a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ)) * K_res
    set C_ft := kcoCft a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
    have hfp := kroneckerFixedPoint_expectation_error_le ha₁ ha₂ hcR hcT hα ht
      hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
    have hCf_nn : 0 ≤ C_f := by have := sub_pos.mpr hfp.1; positivity
    have hCft_nn : 0 ≤ C_ft := by have := sub_pos.mpr hfp.1; positivity
    have hX_norm := norm_cov_leftRes_le ha₁ ha₂ hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hCR_pos hCT_pos u m
    have hY_norm := norm_cov_rightRes_le ha₁ ha₂ hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hCR_pos hCT_pos u m
    have hKV_sq : K_V ^ 2 = ρ * (b₁ + b₂) * C_R * C_T := Real.sq_sqrt (by positivity)
    have hcov := norm_cov_unit_mul_centered_le he_norm hbeta_mem hbetaT_mem
      (var_leftRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        D_R (norm_diagonal_ofReal_le hR hCR hCR_pos.le))
      (var_rightRes_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        D_T (norm_diagonal_ofReal_le hT hCT hCT_pos.le))
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hcov
    have hα_ne := hα.ne'
    have h1 : ‖(betaTBar - (ft : ℂ)) * X‖ ≤ (1 / 2) * K_V * C_R * C_ft * α ^ 2 := by
      rw [norm_mul, hbetaT_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (show _ ≤ (C_ft * α ^ 2) * ((1 / 2) * K_V * C_R) by gcongr; exact hfp.2.2).trans_eq
        (by ring)
    have h2 : ‖(betaBar - (f : ℂ)) * Y‖ ≤ (1 / 2) * K_V * C_T * C_f * α ^ 2 := by
      rw [norm_mul, hbeta_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (show _ ≤ (C_f * α ^ 2) * ((1 / 2) * K_V * C_T) by gcongr; exact hfp.2.1).trans_eq
        (by ring)
    have h3 : ‖((1 / α : ℝ) : ℂ) * ((∫ z, e z * ((beta z - betaBar) * (betaT z - betaTBar)) ∂μ) -
          Ψ * (∫ z, (beta z - betaBar) * (betaT z - betaTBar) ∂μ))‖ ≤
        (1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2 * α := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hα.le)]
      calc _ ≤ (1 / α) * (2 * ((1 / 2) * K_V * C_R * α) * ((1 / 2) * K_V * C_T * α)) :=
            mul_le_mul_of_nonneg_left hcov (by positivity)
        _ = (1 / 2) * K_V ^ 2 * C_R * C_T * α := by field_simp [hα_ne]
        _ = _ := by rw [hKV_sq]; ring
    have h1u : (1 : ℝ) ≤ 1 + |u| := le_add_of_nonneg_right (abs_nonneg u)
    have hα1 : α ≤ α + α ^ 2 := le_add_of_nonneg_right (sq_nonneg α)
    have hα2 : α ^ 2 ≤ α + α ^ 2 := le_add_of_nonneg_left hα.le
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((1 / 2) * K_V * (C_R * C_ft + C_T * C_f)) * 1 * α ^ 2 +
            ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2) * 1 * α := by linarith [h1, h2, h3]
      _ ≤ ((1 / 2) * K_V * (C_R * C_ft + C_T * C_f)) * (1 + |u|) * (α + α ^ 2) +
            ((1 / 2) * ρ * (b₁ + b₂) * C_R ^ 2 * C_T ^ 2) * (1 + |u|) * (α + α ^ 2) := by gcongr
      _ = _ := by ring
  rw [hident]; exact ((norm_add_le _ _).trans (add_le_add hBsys hBbeta)).trans_eq (by ring)
private lemma norm_W_sub_half_deriv_variance_le (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let e := charExp t α lamR lamT u m; let Ψ := ∫ z, e z ∂μ
    let f := (kroneckerFixedPoint D_R D_T α t).1; let ft := (kroneckerFixedPoint D_R D_T α t).2
    let γR := kroneckerGammaR D_R D_T α t; let γT := kroneckerGammaT D_R D_T α t
    let ηR := kroneckerEtaR D_R D_T α t; let ηT := kroneckerEtaT D_R D_T α t
    let Δ := 1 - t ^ 2 * γR * γT
    let W := (∫ z, e z * quadZ0 t α lamR lamT z ∂μ) -
      ((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ) -
      ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)
    let halfV' := t * γR * γT / Δ -
      t ^ 2 * (γT * ηR * (ft - t * f * γT) + γR * ηT * (f - t * ft * γR)) / Δ ^ 2
    ‖W - (halfV' : ℂ) * Ψ‖ ≤ odeWConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (α + α ^ 2) := by
  intro μ D_R D_T e Ψ f ft γR γT ηR ηT Δ W halfV'; unfold odeWConst; dsimp only
  obtain ⟨hf_pos, hft_pos, hf_sub_pos, hf_sub_le, hft_sub_pos, hft_sub_le, h1θ_pos, hΔ_ge,
    hΔ_pos⟩ := kronecker_reg_bounds ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
      hR hT hCR hCT hmeanR hmeanT
  set θ := kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  set K_V := Real.sqrt (ρ * (b₁ + b₂) * C_R * C_T)
  set Q_R := kroneckerQuadEquivConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  set Q_T := kroneckerQuadEquivConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ
  have hρ := lt_of_lt_of_le ht.1 ht.2
  have hb₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hDR_norm := norm_diagonal_ofReal_le hR hCR hCR_pos.le
  have hDT_norm := norm_diagonal_ofReal_le hT hCT hCT_pos.le
  have hQR_nn : 0 ≤ Q_R := kroneckerQuadEquivConst_nonneg ha₁ (hcardR_lo.trans hcardR_hi) ha₂
    (hcardT_lo.trans hcardT_hi) hcR (mean_le_upper_diag ha₁ hα hcardR_lo hR hCR hmeanR)
    hcT (mean_le_upper_diag ha₂ hα hcardT_lo hT hCT hmeanT) hρ
  have hQT_nn : 0 ≤ Q_T := kroneckerQuadEquivConst_nonneg ha₂ (hcardT_lo.trans hcardT_hi) ha₁
    (hcardR_lo.trans hcardR_hi) hcT (mean_le_upper_diag ha₂ hα hcardT_lo hT hCT hmeanT)
    hcR (mean_le_upper_diag ha₁ hα hcardR_lo hR hCR hmeanR) hρ
  have he_meas : AEStronglyMeasurable e μ :=
    (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.1.le u m).continuous.aestronglyMeasurable
  have he_norm : ∀ z, ‖e z‖ = 1 := fun z ↦ norm_exp_I_mul_real u _
  have hα1 : α ≤ α + α ^ 2 := le_add_of_nonneg_right (sq_nonneg α)
  have hα2 : α ^ 2 ≤ α + α ^ 2 := le_add_of_nonneg_left hα.le
  have hZ0 : ‖(∫ z, e z * quadZ0 t α lamR lamT z ∂μ) - ((t * γR * γT / Δ : ℝ) : ℂ) * Ψ‖ ≤
      (K_V * C_R * C_T + Q_R * C_R) * (α + α ^ 2) := by
    have hb := norm_integral_unit_mul_sub_const_le he_meas he_norm
      (memLp_const_mul_trace_channel_quad hα.le ht.1.le lamR lamT D_R D_T)
      (var_quad_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        D_R D_T hDR_norm hDT_norm)
      (norm_integral_trace_kroneckerLeftRes_channel_quad_DR_sub_le ha₁ ha₂ hcR hcT hα ht
        hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT
        hα_small)
    rw [Real.sqrt_sq (by positivity)] at hb
    exact hb.trans ((show K_V * C_R * C_T * α + Q_R * C_R * α ^ 2 ≤
      K_V * C_R * C_T * (α + α ^ 2) + Q_R * C_R * (α + α ^ 2) by gcongr).trans_eq (by ring))
  have hZ1 : ‖(∫ z, e z * quadZ1 t α lamR lamT z ∂μ) - ((t * ηR * γT / Δ : ℝ) : ℂ) * Ψ‖ ≤
      (K_V * C_R ^ 2 * C_T + Q_R * C_R ^ 2) * (α + α ^ 2) := by
    set R₁s := kroneckerResolventR D_R (t * ft)
    have hb := norm_integral_unit_mul_sub_const_le he_meas he_norm
      (memLp_const_mul_trace_channel_quad hα.le ht.1.le lamR lamT (D_R ^ 2 * R₁s) D_T)
      (var_quad_sq_bound b₁ b₂ hα ht (by linarith) hR hT hCR hCT hCR_pos hCT_pos (by linarith)
        (D_R ^ 2 * R₁s) D_T (norm_diag_sq_mul_res_le hR hCR hCR_pos.le (mul_pos ht.1 hft_pos).le)
        hDT_norm)
      (norm_integral_trace_kroneckerLeftRes_channel_quad_DR2_sub_le ha₁ ha₂ hcR hcT hα ht
        hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT
        hα_small)
    rw [Real.sqrt_sq (by positivity)] at hb
    exact hb.trans ((show K_V * C_R ^ 2 * C_T * α + Q_R * C_R ^ 2 * α ^ 2 ≤
      K_V * C_R ^ 2 * C_T * (α + α ^ 2) + Q_R * C_R ^ 2 * (α + α ^ 2) by gcongr).trans_eq (by ring))
  have hZ2 : ‖(∫ z, e z * quadZ2 t α lamR lamT z ∂μ) - ((t * ηT * γR / Δ : ℝ) : ℂ) * Ψ‖ ≤
      (K_V * C_T ^ 2 * C_R + Q_T * C_T ^ 2) * (α + α ^ 2) := by
    let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
    let e' := charExp t α lamT lamR u m; set R₂s := kroneckerResolventR D_T (t * f)
    let Z₂' : (Fin Nt × Fin Nr → ℂ) → ℂ := fun w ↦
      let H := kroneckerDiagChannel α lamT lamR w; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (D_T ^ 2 * R₂s * Q * H * D_R * Hᴴ * Q).trace
    have he_sw : ∀ z, e' (fun p ↦ star (z (p.2, p.1))) = e z := fun z ↦ by
      simp only [e', e, charExp, kroneckerDiagLogDetMI_swapConj]
    have hZ₂_sw : ∀ z, Z₂' (fun p ↦ star (z (p.2, p.1))) = quadZ2 t α lamR lamT z := fun z ↦ by
      dsimp only [Z₂', quadZ2]
      rw [kroneckerLeftRes_swapConj, kroneckerDiagChannel_swapConj,
        Matrix.conjTranspose_conjTranspose]
    have hvar' := var_quad_sq_bound b₂ b₁ hα ht (by linarith) hT hR hCT hCR hCT_pos hCR_pos
      (by linarith) (D_T ^ 2 * R₂s) D_R
      (norm_diag_sq_mul_res_le hT hCT hCT_pos.le (mul_pos ht.1 hf_pos).le) hDR_norm
    rw [show Real.sqrt (ρ * (b₂ + b₁) * C_T * C_R) =
      K_V by dsimp only [K_V]; congr 1; ring] at hvar'
    have hdet' : ‖(∫ y, Z₂' y ∂μ') - ((t * ηT * γR / Δ : ℝ) : ℂ)‖ ≤ Q_T * C_T ^ 2 * α ^ 2 := by
      rw [← integral_swapConj Z₂', integral_congr_ae (μ := μ) (Eventually.of_forall hZ₂_sw)]
      exact norm_integral_trace_kroneckerRightRes_channel_quad_DT2_sub_le ha₁ ha₂ hcR hcT hα ht
        hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small
    have hb := norm_integral_unit_mul_sub_const_le (μ := μ')
      (contDiff_exp_kroneckerDiagLogDetMI α lamT lamR ht.1.le u m).continuous.aestronglyMeasurable
      (fun w ↦ norm_exp_I_mul_real u _)
      (memLp_const_mul_trace_channel_quad hα.le ht.1.le lamT lamR (D_T ^ 2 * R₂s) D_R) hvar' hdet'
    rw [Real.sqrt_sq (by positivity)] at hb
    have h1 : ∫ z, e z * quadZ2 t α lamR lamT z ∂μ = ∫ w, e' w * Z₂' w ∂μ' :=
      (integral_congr_ae (Eventually.of_forall fun z ↦ by rw [← he_sw z, ← hZ₂_sw z])).trans
        (integral_swapConj (fun w ↦ e' w * Z₂' w))
    have h2 : Ψ = ∫ w, e' w ∂μ' :=
      (integral_congr_ae (Eventually.of_forall fun z ↦ (he_sw z).symm)).trans (integral_swapConj e')
    rw [h1, h2]
    exact hb.trans ((show K_V * C_T ^ 2 * C_R * α + Q_T * C_T ^ 2 * α ^ 2 ≤
      K_V * C_T ^ 2 * C_R * (α + α ^ 2) + Q_T * C_T ^ 2 * (α + α ^ 2) by gcongr).trans_eq (by ring))
  have hsplit : W - (halfV' : ℂ) * Ψ =
      ((∫ z, e z * quadZ0 t α lamR lamT z ∂μ) - ((t * γR * γT / Δ : ℝ) : ℂ) * Ψ) -
      ((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) *
        ((∫ z, e z * quadZ1 t α lamR lamT z ∂μ) - ((t * ηR * γT / Δ : ℝ) : ℂ) * Ψ) -
      ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) *
        ((∫ z, e z * quadZ2 t α lamR lamT z ∂μ) - ((t * ηT * γR / Δ : ℝ) : ℂ) * Ψ) := by
    dsimp only [W, halfV']; have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    push_cast; field_simp [hΔ_ne]; ring
  have hc1 : t * (ft - t * f * γT) / Δ ≤ ρ * b₂ * C_T / (1 - θ) :=
    div_le_div₀ (by positivity) ((mul_le_mul ht.2 hft_sub_le hft_sub_pos.le hρ.le).trans_eq
      (mul_assoc _ _ _).symm) h1θ_pos hΔ_ge
  have hc2 : t * (f - t * ft * γR) / Δ ≤ ρ * b₁ * C_R / (1 - θ) :=
    div_le_div₀ (by positivity) ((mul_le_mul ht.2 hf_sub_le hf_sub_pos.le hρ.le).trans_eq
      (mul_assoc _ _ _).symm) h1θ_pos hΔ_ge
  rw [hsplit]
  have htri : ‖((∫ z, e z * quadZ0 t α lamR lamT z ∂μ) - ((t * γR * γT / Δ : ℝ) : ℂ) * Ψ) -
        ((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) *
          ((∫ z, e z * quadZ1 t α lamR lamT z ∂μ) - ((t * ηR * γT / Δ : ℝ) : ℂ) * Ψ) -
        ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) *
          ((∫ z, e z * quadZ2 t α lamR lamT z ∂μ) - ((t * ηT * γR / Δ : ℝ) : ℂ) * Ψ)‖ ≤
      ‖(∫ z, e z * quadZ0 t α lamR lamT z ∂μ) - ((t * γR * γT / Δ : ℝ) : ℂ) * Ψ‖ +
        (t * (ft - t * f * γT) / Δ) *
          ‖(∫ z, e z * quadZ1 t α lamR lamT z ∂μ) - ((t * ηR * γT / Δ : ℝ) : ℂ) * Ψ‖ +
        (t * (f - t * ft * γR) / Δ) *
          ‖(∫ z, e z * quadZ2 t α lamR lamT z ∂μ) - ((t * ηT * γR / Δ : ℝ) : ℂ) * Ψ‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg ht.1.le hft_sub_pos.le) hΔ_pos.le),
      Real.norm_of_nonneg (div_nonneg (mul_nonneg ht.1.le hf_sub_pos.le) hΔ_pos.le)]
  exact htri.trans <| (show _ ≤ (K_V * C_R * C_T + Q_R * C_R) * (α + α ^ 2) +
      (ρ * b₂ * C_T / (1 - θ)) * ((K_V * C_R ^ 2 * C_T + Q_R * C_R ^ 2) * (α + α ^ 2)) +
      (ρ * b₁ * C_R / (1 - θ)) * ((K_V * C_T ^ 2 * C_R + Q_T * C_T ^ 2) * (α + α ^ 2)) by
    gcongr).trans_eq (by ring)

/-- **Quantitative pointwise characteristic-function Gaussian ODE bound**: uniformly on
`t ∈ (0, ρ]` and for every `u : ℝ`,
`‖Ψ'(t) + (u² / 2) V'(t) Ψ(t)‖ ≤ kroneckerCharODEConst * (|u| + u²) * (α + α²)`. -/
theorem norm_deriv_charFun_add_half_deriv_variance_le (u : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let m := fun s ↦ ∫ y, kroneckerDiagLogDetMI s α lamR lamT y ∂μ
    let Ψ := fun s ↦ ∫ z, Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI s α lamR lamT z - m s : ℝ) : ℂ)) ∂μ
    let V := fun s ↦ kroneckerVariance D_R D_T α s
    ‖deriv Ψ t + ((u ^ 2 / 2 * deriv V t : ℝ) : ℂ) * Ψ t‖ ≤
      kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (|u| + u ^ 2) * (α + α ^ 2) := by
  intro μ D_R D_T m Ψ V
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hΨ_deriv := (hasDerivAt_integral_exp_kroneckerDiagLogDetMI (α := α) ht.1 lamR lamT u).deriv
  have hV_deriv := (hasDerivAt_kroneckerVariance hDR (diagonal_ne_zero_of_mean_pos hcR hmeanR)
    hDT (diagonal_ne_zero_of_mean_pos hcT hmeanT) hα ht.1).deriv
  dsimp only at hΨ_deriv hV_deriv
  let e := charExp t α lamR lamT u (m t)
  have hre_int : ((∫ z, (kroneckerDiagChannel α lamR lamT z *
          (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ : ℝ) : ℂ) =
      ∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ := by
    have hint : Integrable (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) μ := by
      rw [show (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
            (kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) =
          fun z ↦ ((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace from
        funext fun z ↦ by
          rw [Matrix.one_mul, Matrix.mul_assoc _ (kroneckerDiagChannel _ _ _ z),
            Matrix.trace_mul_comm (kroneckerLeftRes _ t)]]
      exact integrable_trace_mul_leftRes_channel_quad ht.1.le 1
    exact (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun z ↦
        trace_channel_mul_conjTranspose_mul_kroneckerLeftRes_eq_ofReal _ ht.1.le))
  have hΨ_eq : deriv Ψ t = Complex.I * (u : ℂ) *
      ((∫ z, e z * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Ψ t * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ)) := by
    rw [hΨ_deriv, hre_int]; congr 2
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [e, charExp]
      rw [trace_channel_mul_conjTranspose_mul_kroneckerLeftRes_eq_ofReal _ ht.1.le])
  set f := (kroneckerFixedPoint D_R D_T α t).1; set ft := (kroneckerFixedPoint D_R D_T α t).2
  set γR := kroneckerGammaR D_R D_T α t; set γT := kroneckerGammaT D_R D_T α t
  set ηR := kroneckerEtaR D_R D_T α t; set ηT := kroneckerEtaT D_R D_T α t
  set Δ := 1 - t ^ 2 * γR * γT
  set W := (∫ z, e z * quadZ0 t α lamR lamT z ∂μ) -
    ((t * (ft - t * f * γT) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ1 t α lamR lamT z ∂μ) -
    ((t * (f - t * ft * γR) / Δ : ℝ) : ℂ) * (∫ z, e z * quadZ2 t α lamR lamT z ∂μ)
  set halfV' := t * γR * γT / Δ -
    t ^ 2 * (γT * ηR * (ft - t * f * γT) + γR * ηT * (f - t * ft * γR)) / Δ ^ 2
  have hstep2 := norm_cov_channel_quad_sub_W_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
    hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small u (m t)
  have hstep3 := norm_W_sub_half_deriv_variance_le ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi
    hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small u (m t)
  dsimp only at hstep2 hstep3
  have hdecomp : deriv Ψ t + ((u ^ 2 / 2 * deriv V t : ℝ) : ℂ) * Ψ t =
      Complex.I * (u : ℂ) *
        ((∫ z, e z * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
          Ψ t * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
          Complex.I * (u : ℂ) * W) -
      ((u ^ 2 : ℝ) : ℂ) * (W - (halfV' : ℂ) * Ψ t) := by
    rw [hΨ_eq, hV_deriv, show 2 * (t * γR * γT / Δ - t ^ 2 * (γT * ηR * (ft - t * f * γT) +
        γR * ηT * (f - t * ft * γR)) / Δ ^ 2) = 2 * halfV' from rfl,
      show ((u ^ 2 / 2 * (2 * halfV') : ℝ) : ℂ) = ((u ^ 2 : ℝ) : ℂ) * (halfV' : ℂ) by
        push_cast; ring]
    push_cast; linear_combination (u : ℂ) ^ 2 * W * Complex.I_mul_I
  rw [hdecomp, kroneckerCharODEConst_eq_parts]
  set C12 := (b₂ * C_T * odeSysRConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ +
      b₁ * C_R * odeSysRConst a₂ b₂ a₁ b₁ C_T C_R c_T c_R ρ) /
    (1 - kcoTheta a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ) + odeBetaConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ
  have hu_eq : |u| * (1 + |u|) = |u| + u ^ 2 := by rw [mul_add, mul_one, ← sq, sq_abs]
  have hnorm1 : ‖Complex.I * (u : ℂ) *
      ((∫ z, e z * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Ψ t * (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
        Complex.I * (u : ℂ) * W)‖ ≤ C12 * (|u| + u ^ 2) * (α + α ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hstep2 (abs_nonneg u)).trans_eq <| by
      rw [← hu_eq]; ring
  have hnorm2 : ‖((u ^ 2 : ℝ) : ℂ) * (W - (halfV' : ℂ) * Ψ t)‖ ≤
      odeWConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (|u| + u ^ 2) * (α + α ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]
    exact ((mul_le_mul_of_nonneg_left hstep3 (sq_nonneg u)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg u))
        ((norm_nonneg _).trans hstep3))).trans_eq (by ring)
  exact ((norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)).trans_eq (by ring)

end PointwiseODE

/-! ### Section 4: Integrated characteristic-function Gaussian approximation -/

section IntegratedCharFun

/-- **Quantitative characteristic-function Gaussian approximation for diagonal Kronecker channels**:
integrating the pointwise characteristic-function ODE from `0` to `ρ` via the mean-value theorem
bounds `‖𝔼[exp(i u (I(ρ) - 𝔼[I(ρ)]))] - exp(-u² V(ρ) / 2)‖` uniformly by
`exp(u² (-log(1 - θ)) / 2) * kroneckerCharODEConst * (|u| + u²) * (α + α²) * ρ`. -/
theorem norm_charFun_kroneckerDiagLogDetMI_sub_exp_le
    {Nr Nt : ℕ} {α a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T)
    (hα : 0 < α) (hρ : 0 < ρ)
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
    (u : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let m := ∫ y, kroneckerDiagLogDetMI ρ α lamR lamT y ∂μ
    let V := kroneckerVariance D_R D_T α ρ
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ := (1 - ηR / (b₁ * C_R)) * (1 - ηT / (b₂ * C_T))
    ‖(∫ z, Complex.exp (Complex.I * (u : ℂ) *
        ((kroneckerDiagLogDetMI ρ α lamR lamT z - m : ℝ) : ℂ)) ∂μ) -
      Complex.exp (-((u ^ 2 / 2 * V : ℝ) : ℂ))‖ ≤
      Real.exp ((u ^ 2 / 2) * (-Real.log (1 - θ))) *
        kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ *
        (|u| + u ^ 2) * (α + α ^ 2) * ρ := by
  intro μ D_R D_T m V ηR ηT θ
  have hDR := posSemidef_diagonal_ofReal hR; have hDT := posSemidef_diagonal_ofReal hT
  have hDR_ne := diagonal_ne_zero_of_mean_pos hcR hmeanR
  have hDT_ne := diagonal_ne_zero_of_mean_pos hcT hmeanT
  let mFun : ℝ → ℝ := fun s ↦ ∫ y, kroneckerDiagLogDetMI s α lamR lamT y ∂μ
  let Ψ : ℝ → ℂ := fun s ↦ ∫ z, Complex.exp
    (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI s α lamR lamT z - mFun s : ℝ) : ℂ)) ∂μ
  let VFun : ℝ → ℝ := fun s ↦ kroneckerVariance D_R D_T α s
  let g : ℝ → ℂ := fun s ↦ ((Real.exp ((u ^ 2 / 2) * VFun s) : ℝ) : ℂ) * Ψ s
  let M : ℝ := Real.exp ((u ^ 2 / 2) * (-Real.log (1 - θ))) *
    kroneckerCharODEConst a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ * (|u| + u ^ 2) * (α + α ^ 2)
  have hC_nn := kroneckerCharODEConst_nonneg ha₁ (hcardR_lo.trans hcardR_hi) ha₂
    (hcardT_lo.trans hcardT_hi) hcR (mean_le_upper_diag ha₁ hα hcardR_lo hR hCR hmeanR)
    hcT (mean_le_upper_diag ha₂ hα hcardT_lo hT hCT hmeanT) hρ
  have hM_nn : 0 ≤ M := by positivity
  have hg_cont : ContinuousOn g (Set.Icc 0 ρ) :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_kroneckerVariance hDR hDR_ne hDT hDT_ne hα)))).mul
      (continuousOn_integral_exp_kroneckerDiagLogDetMI lamR lamT u)
  have hg_zero : g 0 = 1 := by
    have hI0 : ∀ z, kroneckerDiagLogDetMI 0 α lamR lamT z = 0 := fun z ↦ by
      simp [kroneckerDiagLogDetMI_def]
    have hm0 : mFun 0 = 0 := by simp [mFun, hI0]
    simp [g, VFun, Ψ, kroneckerVariance_zero, hI0, hm0, Measure.real_def]
  have hg_deriv : ∀ s ∈ Set.Ioc 0 ρ,
      HasDerivAt g (((Real.exp ((u ^ 2 / 2) * VFun s) : ℝ) : ℂ) *
        (deriv Ψ s + ((u ^ 2 / 2 * deriv VFun s : ℝ) : ℂ) * Ψ s)) s := fun s hs ↦ by
    have hV_eq : HasDerivAt VFun (deriv VFun s) s :=
      (hasDerivAt_kroneckerVariance hDR hDR_ne hDT hDT_ne hα hs.1).differentiableAt.hasDerivAt
    have hΨ_eq : HasDerivAt Ψ (deriv Ψ s) s :=
      (hasDerivAt_integral_exp_kroneckerDiagLogDetMI (α := α) hs.1 lamR lamT u).differentiableAt
        |>.hasDerivAt
    convert (((hV_eq.const_mul (u ^ 2 / 2)).exp).ofReal_comp).mul hΨ_eq using 1; push_cast; ring
  have hg_bound : ∀ s ∈ Set.Ioc 0 ρ,
      ‖((Real.exp ((u ^ 2 / 2) * VFun s) : ℝ) : ℂ) *
        (deriv Ψ s + ((u ^ 2 / 2 * deriv VFun s : ℝ) : ℂ) * Ψ s)‖ ≤ M := fun s hs ↦ by
    have hV_le : VFun s ≤ -Real.log (1 - θ) :=
      kroneckerVariance_le_uniform hDR hDT ha₁ ha₂ hcR hcT hα hs
        (by simpa [Fintype.card_fin] using hcardR_lo) (by simpa [Fintype.card_fin] using hcardR_hi)
        (by simpa [Fintype.card_fin] using hcardT_lo) (by simpa [Fintype.card_fin] using hcardT_hi)
        (eigenvalues_diagonal_ofReal_le hDR hCR) (eigenvalues_diagonal_ofReal_le hDT hCT)
        (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    have hode := norm_deriv_charFun_add_half_deriv_variance_le ha₁ ha₂ hcR hcT hα hs
      hcardR_lo hcardR_hi hcardT_lo hcardT_hi hR hT hCR hCT hCR_pos hCT_pos hmeanR hmeanT hα_small u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV_le (by positivity)))
      hode (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by dsimp only [M]; ring)
  have hseg : ∀ ε ∈ Set.Ioo 0 ρ, ‖g ρ - g ε‖ ≤ M * ρ := fun ε hε ↦
    (norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (f' := fun s ↦ ((Real.exp ((u ^ 2 / 2) * VFun s) : ℝ) : ℂ) *
        (deriv Ψ s + ((u ^ 2 / 2 * deriv VFun s : ℝ) : ℂ) * Ψ s))
      (fun s hs ↦ (hg_deriv s ⟨lt_of_lt_of_le hε.1 hs.1, hs.2⟩).hasDerivWithinAt)
      (fun s hs ↦ hg_bound s ⟨lt_of_lt_of_le hε.1 hs.1, hs.2.le⟩)
      ρ ⟨hε.2.le, le_refl ρ⟩).trans (mul_le_mul_of_nonneg_left (by linarith [hε.1]) hM_nn)
  have hg_diff : ‖g ρ - 1‖ ≤ M * ρ := by
    have htend0 : Tendsto g (𝓝[Set.Icc 0 ρ] 0) (𝓝 1) :=
      hg_zero ▸ (hg_cont 0 ⟨le_refl 0, hρ.le⟩).tendsto
    have hIoo_mem : Set.Ioo 0 ρ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hρ
    exact le_of_tendsto ((tendsto_const_nhds.sub (htend0.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo_mem Set.Ioo_subset_Icc_self)))).norm)
      (Filter.eventually_of_mem hIoo_mem hseg)
  have hV_nn : 0 ≤ V := kroneckerVariance_nonneg hDR hDR_ne hDT hDT_ne hα hρ.le
  have hfac : Ψ ρ - Complex.exp (-((u ^ 2 / 2 * V : ℝ) : ℂ)) =
      ((Real.exp (-((u ^ 2 / 2) * V)) : ℝ) : ℂ) * (g ρ - 1) := by
    dsimp only [g, VFun, V]
    rw [mul_sub, mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  change ‖Ψ ρ - Complex.exp (-((u ^ 2 / 2 * V : ℝ) : ℂ))‖ ≤ M * ρ
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])) hg_diff
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end IntegratedCharFun

end PaperLib.ProbabilityTheory
