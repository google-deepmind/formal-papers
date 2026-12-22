/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventVariance

import Mathlib.Probability.Independence.Integration

/-!
# Deterministic Equivalent Approximation for Anisotropic Sample Covariance Resolvents

This file constructs the finite-sample deterministic equivalent
`D(z) = (b(z) • Aℂ - z • I)⁻¹`, where `b(z) = (1 + n⁻¹ 𝔼[tr(Aℂ R(z))])⁻¹`, for the resolvent
`R(z) = (A^{1/2} (n⁻¹ W Wᵀ) A^{1/2} - z • I)⁻¹` of a bounded standardized anisotropic sample
covariance matrix, and proves quantitative `O(n⁻¹/²)` trace-bias and bilinear-form concentration
estimates for trace functionals.

## Main definitions

* `ProbabilityTheory.detBeta`: deterministic leave-one-out scalar
  `b(z) = (1 + n⁻¹ 𝔼[tr(Aℂ R(z))])⁻¹`.
* `ProbabilityTheory.detResolvent`: deterministic equivalent resolvent
  `D(z) = (detBeta P A W z • ofRealMat A - z • 1)⁻¹`.
* `ProbabilityTheory.betaErrSq`: explicit `O(n⁻¹)` upper bound on `𝔼[‖β_j - detBeta‖²]`.

## Main results

* `ProbabilityTheory.detBeta_spec`: `1 + n⁻¹ 𝔼[tr(Aℂ R(z))] ≠ 0`, `‖b‖ ≤ ‖z‖ / z.im`,
  `b.im ≤ 0`, and `0 < (-b / z).im`.
* `ProbabilityTheory.integral_norm_anisotropicBeta_sub_detBeta_sq_le`:
  `𝔼[‖β_j - b‖²] ≤ betaErrSq p n M₄ ‖A‖ z`.
* `ProbabilityTheory.norm_integral_trace_mul_sub_detResolvent_le`:
  quantitative `O(n⁻¹/²)` bound on `‖n⁻¹ 𝔼[tr(C (R(z) - D(z)))]‖`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixOrder ComplexConjugate BigOperators Matrix.Norms.L2Operator
open scoped InnerProductSpace

namespace ProbabilityTheory

section QuadFormExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pointwise Cauchy–Schwarz bound for the dot product of a bounded real vector with a complex
vector. -/
lemma norm_dotProduct_real_sq_le {p : ℕ} {K : ℝ} (x : Fin p → ℝ) (hx : ∀ i, |x i| ≤ K)
    (u : Fin p → ℂ) :
    ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ u‖ ^ 2 ≤ (p : ℝ) * K ^ 2 * ∑ i : Fin p, ‖u i‖ ^ 2 := by
  have h1 : ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ u‖ ≤ ∑ i : Fin p, |x i| * ‖u i‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ i : Fin p, |x i| * ‖u i‖) ^ 2 ≤
      (∑ i : Fin p, |x i| ^ 2) * (∑ i : Fin p, ‖u i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |x i|) (fun i ↦ ‖u i‖)
  have h3 : ∑ i : Fin p, |x i| ^ 2 ≤ (p : ℝ) * K ^ 2 := by
    calc ∑ i : Fin p, |x i| ^ 2
        ≤ ∑ _i : Fin p, K ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (p : ℝ) * K ^ 2 := by simp
  exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
    (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- For an independent real zero-mean unit-variance bounded vector `X` and an independent bounded
random complex matrix `M`, the expectation of `Xᵀ M X` equals the expectation of `tr(M)`. -/
lemma integral_star_dotProduct_mulVec_eq_integral_trace {p : ℕ} {K C : ℝ}
    {X : Fin p → Ω → ℝ} {M : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hM_bdd : ∀ ω i k, ‖M ω i k‖ ≤ C) :
    ∫ ω, star (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (X i ω : ℂ)) ∂P =
      ∫ ω, (M ω).trace ∂P := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  have hC : 0 ≤ C := (norm_nonneg (M (Classical.arbitrary Ω) h0 h0)).trans (hM_bdd _ h0 h0)
  have hM_entry_int : ∀ i k : Fin p, Integrable (fun ω ↦ M ω i k) P := fun i k ↦
    Integrable.of_bound
      ((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM_meas).aestronglyMeasurable
      C (.of_forall fun ω ↦ hM_bdd ω i k)
  have hX_prod_int : ∀ i k : Fin p, Integrable (fun ω ↦ ((X i ω * X k ω : ℝ) : ℂ)) P :=
    fun i k ↦ by
      have hm : AEMeasurable (fun ω ↦ ((X i ω * X k ω : ℝ) : ℂ)) P :=
        Complex.continuous_ofReal.measurable.comp_aemeasurable ((hX_meas i).mul (hX_meas k))
      refine Integrable.of_bound hm.aestronglyMeasurable (K * K) (.of_forall fun ω ↦ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hX_bdd ω i) (hX_bdd ω k) (abs_nonneg _) hK
  have hterm_int : ∀ i k : Fin p,
      Integrable (fun ω ↦ M ω i k * ((X i ω * X k ω : ℝ) : ℂ)) P := fun i k ↦ by
    have hm : AEMeasurable (fun ω ↦ M ω i k * ((X i ω * X k ω : ℝ) : ℂ)) P :=
      ((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM_meas).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable ((hX_meas i).mul (hX_meas k)))
    refine Integrable.of_bound hm.aestronglyMeasurable (C * (K * K)) (.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_bdd ω i k)
      (mul_le_mul (hX_bdd ω i) (hX_bdd ω k) (abs_nonneg _) hK) (by positivity) hC
  have hexp : ∀ ω, star (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (X i ω : ℂ)) =
      ∑ i : Fin p, ∑ k : Fin p, M ω i k * ((X i ω * X k ω : ℝ) : ℂ) := fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int i k]
  simp_rw [integral_finsetSum _ fun _ _ ↦ hterm_int _ _]
  have hterm_eq : ∀ i k : Fin p,
      ∫ ω, M ω i k * ((X i ω * X k ω : ℝ) : ℂ) ∂P =
        if i = k then ∫ ω, M ω i i ∂P else 0 := fun i k ↦ by
    have hind : IndepFun (fun ω ↦ M ω i k) (fun ω ↦ ((X i ω * X k ω : ℝ) : ℂ)) P :=
      hMX.comp (Matrix.measurable_apply (i := i) (j := k))
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).mul (measurable_pi_apply k)))
    rw [hind.integral_fun_mul_eq_mul_integral
      ((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM_meas).aestronglyMeasurable
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((hX_meas i).mul (hX_meas k))).aestronglyMeasurable]
    have hX_real_int : Integrable (fun ω ↦ X i ω * X k ω) P :=
      Integrable.of_bound ((hX_meas i).mul (hX_meas k)).aestronglyMeasurable (K * K)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hX_bdd ω i) (hX_bdd ω k) (abs_nonneg _) hK)
    have hofReal : ∫ ω, ((X i ω * X k ω : ℝ) : ℂ) ∂P = ((∫ ω, X i ω * X k ω ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hX_real_int
    rw [hofReal]
    by_cases hik : i = k
    · subst hik
      have hsq : (fun ω ↦ X i ω * X i ω) = fun ω ↦ X i ω ^ 2 := funext fun ω ↦ (sq _).symm
      rw [hsq, hX_var i]
      simp
    · have hind_ik : IndepFun (X i) (X k) P := hX_indep.indepFun hik
      rw [hind_ik.integral_fun_mul_eq_mul_integral (hX_meas i).aestronglyMeasurable
        (hX_meas k).aestronglyMeasurable, hX_mean i, zero_mul]
      simp [hik]
  simp only [hterm_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← integral_finsetSum _ fun i _ ↦ hM_entry_int i i]
  rfl

/-- For an independent real zero-mean unit-variance bounded vector `X` and an independent pair of
bounded random complex vectors `(ξ, ζ)`, `𝔼[(X ⬝ᵥ ξ)(X ⬝ᵥ ζ)] = 𝔼[ξ ⬝ᵥ ζ]`. -/
lemma integral_dotProduct_mul_dotProduct_eq_integral_dotProduct {p : ℕ} {K C₁ C₂ : ℝ}
    {X : Fin p → Ω → ℝ} {ξ ζ : Ω → Fin p → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hξ_meas : AEMeasurable ξ P) (hζ_meas : AEMeasurable ζ P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, ζ ω)) (fun ω i ↦ X i ω) P)
    (hξ_bdd : ∀ ω i, ‖ξ ω i‖ ≤ C₁) (hζ_bdd : ∀ ω i, ‖ζ ω i‖ ≤ C₂) :
    ∫ ω, ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ζ ω) ∂P =
      ∫ ω, ξ ω ⬝ᵥ ζ ω ∂P := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct]
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (ξ (Classical.arbitrary Ω) h0)).trans (hξ_bdd _ h0)
  let mkMat : (Fin p → ℂ) × (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ :=
    fun q ↦ Matrix.vecMulVec q.1 q.2
  have hmk_meas : Measurable mkMat := Measurable.of_eval_matrix _ fun i k ↦
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply k).comp measurable_snd)
  let M : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ mkMat (ξ ω, ζ ω)
  have hM_meas : AEMeasurable M P := hmk_meas.comp_aemeasurable (hξ_meas.prodMk hζ_meas)
  have hMX : IndepFun M (fun ω i ↦ X i ω) P := hindep.comp hmk_meas measurable_id
  have hM_bdd : ∀ ω i k, ‖M ω i k‖ ≤ C₁ * C₂ := fun ω i k ↦ by
    change ‖ξ ω i * ζ ω k‖ ≤ C₁ * C₂
    rw [norm_mul]
    exact mul_le_mul (hξ_bdd ω i) (hζ_bdd ω k) (norm_nonneg _) hC₁
  have h1 := integral_star_dotProduct_mulVec_eq_integral_trace hX_indep hX_meas hX_bdd hX_mean
    hX_var hM_meas hMX hM_bdd
  have hlhs : ∀ ω, star (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (X i ω : ℂ)) =
      ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ζ ω) := fun ω ↦ by
    simp only [M, mkMat, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul]
    have hstar : star (fun i ↦ (X i ω : ℂ)) = fun i ↦ (X i ω : ℂ) := by
      ext i; simp [RCLike.star_def]
    rw [hstar, dotProduct_comm (ζ ω)]
    ring
  have hrhs : ∀ ω, (M ω).trace = ξ ω ⬝ᵥ ζ ω := fun ω ↦ rfl
  simpa only [hlhs, hrhs] using h1

/-- For an independent real zero-mean unit-variance bounded vector `X` and an independent random
vector `ξ` with `∑ ‖ξ i‖² ≤ C`, `∫ ‖X ⬝ᵥ ξ‖² ∂P ≤ C`. -/
lemma integral_norm_dotProduct_sq_le_of_indepFun {p : ℕ} {K C : ℝ}
    {X : Fin p → Ω → ℝ} {ξ : Ω → Fin p → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hξ_meas : AEMeasurable ξ P) (hindep : IndepFun ξ (fun ω i ↦ X i ω) P)
    (hξ_bdd : ∀ ω, ∑ i : Fin p, ‖ξ ω i‖ ^ 2 ≤ C) :
    ∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω‖ ^ 2 ∂P ≤ C := by
  have hξ_entry : ∀ ω i, ‖ξ ω i‖ ≤ √C := fun ω i ↦ by
    have hsq : ‖ξ ω i‖ ^ 2 ≤ C :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ξ ω k‖) (Finset.mem_univ i)).trans (hξ_bdd ω)
    exact Real.le_sqrt_of_sq_le hsq
  have hstar_meas : Measurable (fun v : Fin p → ℂ ↦ star v) :=
    measurable_pi_iff.2 fun i ↦ Complex.continuous_conj.measurable.comp (measurable_pi_apply i)
  have hpair_indep : IndepFun (fun ω ↦ (ξ ω, star (ξ ω))) (fun ω i ↦ X i ω) P :=
    hindep.comp (measurable_id.prodMk hstar_meas) measurable_id
  have hEq := integral_dotProduct_mul_dotProduct_eq_integral_dotProduct hX_indep hX_meas hX_bdd
    hX_mean hX_var hξ_meas (hstar_meas.comp_aemeasurable hξ_meas) hpair_indep hξ_entry
    (fun ω i ↦ by simpa using hξ_entry ω i)
  have hre : ∀ ω, (((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω))).re =
      ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω‖ ^ 2 := fun ω ↦ by
    have hconj : (fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω) = conj ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) := by
      simp [dotProduct, map_sum, map_mul, RCLike.star_def]
    rw [hconj, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre_rhs : ∀ ω, (ξ ω ⬝ᵥ star (ξ ω)).re = ∑ i : Fin p, ‖ξ ω i‖ ^ 2 := fun ω ↦ by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hlhs_int : Integrable
      (fun ω ↦ ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω))) P := by
    have hm1 : AEMeasurable (fun ω ↦ (fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas i)).mul
          ((measurable_pi_apply i).comp_aemeasurable hξ_meas)
    have hm2 : AEMeasurable (fun ω ↦ (fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω)) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas i)).mul
          ((measurable_pi_apply i).comp_aemeasurable (hstar_meas.comp_aemeasurable hξ_meas))
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      ((p : ℝ) * K ^ 2 * C) (.of_forall fun ω ↦ ?_)
    have hconj : (fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω) = conj ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) := by
      simp [dotProduct, map_sum, map_mul, RCLike.star_def]
    rw [hconj, norm_mul, Complex.norm_conj, ← sq]
    exact (norm_dotProduct_real_sq_le (fun i ↦ X i ω) (hX_bdd ω) (ξ ω)).trans
      (mul_le_mul_of_nonneg_left (hξ_bdd ω) (by positivity))
  have hrhs_int : Integrable (fun ω ↦ ξ ω ⬝ᵥ star (ξ ω)) P := by
    have hm : AEMeasurable (fun ω ↦ ξ ω ⬝ᵥ star (ξ ω)) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp_aemeasurable hξ_meas).mul
          ((measurable_pi_apply i).comp_aemeasurable (hstar_meas.comp_aemeasurable hξ_meas))
    refine Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun ω ↦ ?_)
    have hsum : ξ ω ⬝ᵥ star (ξ ω) = ((∑ i : Fin p, ‖ξ ω i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hξ_bdd ω
  have hEq_re : (∫ ω, ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) *
      ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω)) ∂P).re = (∫ ω, ξ ω ⬝ᵥ star (ξ ω) ∂P).re :=
    congrArg Complex.re hEq
  rw [show (∫ ω, ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) *
      ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω)) ∂P).re =
      ∫ ω, (((fun i ↦ (X i ω : ℂ)) ⬝ᵥ ξ ω) * ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ star (ξ ω))).re ∂P from
      (Complex.reCLM.integral_comp_comm hlhs_int).symm,
    show (∫ ω, ξ ω ⬝ᵥ star (ξ ω) ∂P).re = ∫ ω, (ξ ω ⬝ᵥ star (ξ ω)).re ∂P from
      (Complex.reCLM.integral_comp_comm hrhs_int).symm] at hEq_re
  simp_rw [hre, hre_rhs] at hEq_re
  rw [hEq_re]
  have hint_norm : Integrable (fun ω ↦ ∑ i : Fin p, ‖ξ ω i‖ ^ 2) P :=
    (Complex.reCLM.integrable_comp hrhs_int).congr (.of_forall fun ω ↦ hre_rhs ω)
  exact (integral_mono hint_norm (integrable_const C) hξ_bdd).trans_eq (by simp)

end QuadFormExpectation

/-! ### Finite-sample deterministic equivalent `detBeta` and `detResolvent` -/

section DeterministicEquivalent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finite-sample deterministic leave-one-out scalar
`detBeta P A W z = (1 + n⁻¹ 𝔼[tr(Aℂ R(z))])⁻¹`. -/
@[expose] def detBeta {p n : ℕ} (P : Measure Ω) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : ℂ :=
  (1 + ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P)⁻¹

lemma detBeta_def {p n : ℕ} (P : Measure Ω) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    detBeta P A W z =
      (1 + ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P)⁻¹ := rfl

/-- Finite-sample deterministic equivalent resolvent
`detResolvent P A W z = (detBeta P A W z • ofRealMat A - z • 1)⁻¹`. -/
@[expose] def detResolvent {p n : ℕ} (P : Measure Ω) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (detBeta P A W z • ofRealMat A - z • 1)⁻¹

lemma detResolvent_def {p n : ℕ} (P : Measure Ω) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    detResolvent P A W z = (detBeta P A W z • ofRealMat A - z • 1)⁻¹ := rfl

/-- Explicit `O(n⁻¹)` upper bound on `𝔼[‖anisotropicBeta - detBeta‖²]`. -/
@[expose] def betaErrSq (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) : ℝ :=
  3 * (‖z‖ / z.im) ^ 4 *
    (2 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / ((n : ℝ) * z.im ^ 2) +
     aNorm ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 2) +
     4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
       (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
       ((n : ℝ) ^ 2 * z.im ^ 4))

lemma betaErrSq_def (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) :
    betaErrSq p n M₄ aNorm z =
      3 * (‖z‖ / z.im) ^ 4 *
        (2 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / ((n : ℝ) * z.im ^ 2) +
         aNorm ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 2) +
         4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
           (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
           ((n : ℝ) ^ 2 * z.im ^ 4)) := rfl

@[simp] lemma detBeta_zero_left {p n : ℕ} (P : Measure Ω)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    detBeta P 0 W z = 1 := by
  simp [detBeta]

@[simp] lemma betaErrSq_zero_aNorm (p n : ℕ) (M₄ : ℝ) (z : ℂ) :
    betaErrSq p n M₄ 0 z = 0 := by
  simp [betaErrSq]

lemma betaErrSq_nonneg {p n : ℕ} {M₄ aNorm : ℝ} (hM4 : 0 ≤ M₄) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ betaErrSq p n M₄ aNorm z := by
  unfold betaErrSq; positivity

/-- Integrability of `ω ↦ (C * anisotropicResolvent A (W ω) z).trace` for `0 < z.im`. -/
lemma integrable_trace_mul_anisotropicResolvent {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : AEMeasurable W P) (C : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ (C * anisotropicResolvent A (W ω) z).trace) P := by
  have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
      (C * anisotropicResolvent A M z).trace) :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Finset.measurable_fun_sum Finset.univ fun k _ ↦
        measurable_const.mul ((Matrix.measurable_apply (i := k) (j := i)).comp
          (measurable_anisotropicResolvent (n := n) A z))
  refine Integrable.of_bound (hm.comp_aemeasurable hW).aestronglyMeasurable
    ((p : ℝ) * (‖C‖ * z.im⁻¹)) (.of_forall fun ω ↦ ?_)
  have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (C * anisotropicResolvent A (W ω) z)
  simp only [Fintype.card_fin] at htr
  exact htr.trans (mul_le_mul_of_nonneg_left
    ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A (W ω) hz) (norm_nonneg C)))
    (Nat.cast_nonneg p))

/-- Spectral and Nevanlinna bounds for `detBeta P A W z`: nonvanishing denominator,
`‖detBeta‖ ≤ ‖z‖ / z.im`, `(detBeta).im ≤ 0`, and `0 < (-detBeta / z).im`. -/
theorem detBeta_spec {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : AEMeasurable W P) {z : ℂ} (hz : 0 < z.im) :
    1 + ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P ≠ 0 ∧
      ‖detBeta P A W z‖ ≤ ‖z‖ / z.im ∧
      (detBeta P A W z).im ≤ 0 ∧
      0 < (-detBeta P A W z / z).im := by
  set I := ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P
  set t : ℂ := ((n : ℂ)⁻¹) * I
  have hint : Integrable (fun ω ↦ (ofRealMat A * anisotropicResolvent A (W ω) z).trace) P :=
    integrable_trace_mul_anisotropicResolvent A hW (ofRealMat A) hz
  have hpt : ∀ ω, 0 ≤ ((ofRealMat A * anisotropicResolvent A (W ω) z).trace).im ∧
      0 ≤ (z * (ofRealMat A * anisotropicResolvent A (W ω) z).trace).im := fun ω ↦
    im_trace_posSemidef_mul_inv_sub_smul_one_nonneg (posSemidef_ofRealMat hA)
      (posSemidef_ofRealMat (Matrix.posSemidef_anisotropicSampleCovariance A (W ω))) hz
  have hI_im : 0 ≤ I.im := by
    rw [show I.im = ∫ ω, ((ofRealMat A * anisotropicResolvent A (W ω) z).trace).im ∂P from
      (Complex.imCLM.integral_comp_comm hint).symm]
    exact integral_nonneg fun ω ↦ (hpt ω).1
  have hzI_im : 0 ≤ (z * I).im := by
    have hmul : z * I = ∫ ω, z * (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P :=
      (integral_const_mul z _).symm
    rw [hmul,
      show (∫ ω, z * (ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P).im =
        ∫ ω, (z * (ofRealMat A * anisotropicResolvent A (W ω) z).trace).im ∂P from
        (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
    exact integral_nonneg fun ω ↦ (hpt ω).2
  have ht_im : 0 ≤ t.im := by
    rw [show t = (((n : ℝ)⁻¹ : ℝ) : ℂ) * I by simp [t], Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hI_im
  have hzt_im : 0 ≤ (z * t).im := by
    rw [show z * t = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z * I) by
        simp only [t, Complex.ofReal_inv, Complex.ofReal_natCast]; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hzI_im
  exact inv_one_add_spec hz ht_im hzt_im

/-- `L²` operator norm bound `‖detResolvent P A W z‖ ≤ z.im⁻¹`. -/
lemma l2_opNorm_detResolvent_le {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : AEMeasurable W P) {z : ℂ} (hz : 0 < z.im) :
    ‖detResolvent P A W z‖ ≤ z.im⁻¹ :=
  (inv_smul_ofRealMat_sub_smul_one_spec hA hz (detBeta_spec hA hW hz).2.2.1).2.1

section QuadFormWrapper

open scoped Matrix.Norms.Frobenius

private lemma quadform_sub_trace_sq_le_of_sum {p : ℕ} {M₄ C : ℝ}
    {X : Fin p → Ω → ℂ} {M : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = 1) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M₄)
    (hM4 : 0 ≤ M₄) (hC : 0 ≤ C) (hsum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖M ω i k‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦
        ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2) P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2 ∂P ≤
        2 * M₄ * C := by
  have hfrob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C := .of_forall fun ω ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [Complex.normSq_eq_norm_sq]
    exact hsum ω
  exact ⟨integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob,
    integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob⟩

end QuadFormWrapper

private lemma col_complex_quadform_props {p n : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) (j : Fin n) :
    let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
    iIndepFun Xj P ∧
      (∀ i, MemLp (Xj i) 4 P) ∧
      (∀ i, ∫ ω, Xj i ω ∂P = 0) ∧
      (∀ i, ∫ ω, ‖Xj i ω‖ ^ 2 ∂P = 1) ∧
      (∀ i, ∫ ω, ‖Xj i ω‖ ^ 4 ∂P ≤ M₄) := by
  intro Xj
  refine ⟨iIndepFun_col_complex hW.1 j, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm : AEMeasurable (Xj i) P :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)
    refine MemLp.of_bound hm.aestronglyMeasurable K (.of_forall fun ω ↦ ?_)
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs] using hW.2 ω i j
  · have hint : Integrable (fun ω ↦ W ω i j) P :=
      Integrable.of_bound (hW.1.aemeasurable_entry i j).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hW.2 ω i j)
    simpa [Xj, hW.1.integral_entry i j] using Complex.ofRealCLM.integral_comp_comm hint
  · simpa [Xj, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hW.1.integral_sq_entry i j
  · have hpow : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs, hpow] using
      hW.1.integral_pow_four_entry_le i j

/-- **`L²` concentration of `anisotropicBeta` around `detBeta`**:
for PSD `A`, bounded standardized array `W`, column `j`, and `0 < z.im`,
`𝔼[‖β_j - detBeta‖²] ≤ betaErrSq p n M₄ ‖A‖ z`. -/
theorem integral_norm_anisotropicBeta_sub_detBeta_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖anisotropicBeta A (W ω) j z - detBeta P A W z‖ ^ 2 ∂P ≤
      betaErrSq p n M₄ ‖A‖ z := by
  by_cases hp : p = 0
  · subst hp
    have h0 : ∀ ω, anisotropicBeta A (W ω) j z - detBeta P A W z = 0 := fun ω ↦ by
      simp [anisotropicBeta_def, detBeta_def, anisotropicQuadForm_def, dotProduct, Matrix.trace]
    simp_rw [h0, norm_zero, sq, mul_zero, integral_zero]
    simp only [betaErrSq, Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_add]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ j)
  set b := detBeta P A W z
  set E := ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_ne : 1 + ((n : ℂ)⁻¹) * E ≠ 0 := hb_spec.1
  have hb_norm : ‖b‖ ≤ ‖z‖ / z.im := hb_spec.2.1
  let S := ofRealMat (CFC.sqrt A)
  have hS_sq : S * S = ofRealMat A := by
    rw [← ofRealMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hS_herm : Sᴴ = S := by
    rw [← ofRealMat_conjTranspose]
    exact congrArg ofRealMat (by
      simpa [Matrix.IsHermitian] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  let Nj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
    S * anisotropicLeaveOneOutResolvent A (W ω) j z * S
  let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
  have hNj_tr : ∀ ω, (Nj ω).trace =
      (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := fun ω ↦ by
    simp only [Nj]; rw [Matrix.trace_mul_cycle, hS_sq]
  have hNj_quad : ∀ ω, star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) =
      star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j) := fun ω ↦ by
    have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ Xj i ω :=
      anisotropicColVec_eq_mulVec A (W ω) j
    rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hmul_meas : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦
      q.1 * q.2) := by
    refine Measurable.of_eval_matrix _ fun i k ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have hNj_fn_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
      S * anisotropicResolvent A M z * S) := by
    have hR := measurable_anisotropicResolvent (n := n) A z
    exact hmul_meas.comp ((hmul_meas.comp (measurable_const.prodMk hR)).prodMk measurable_const)
  have hofRealVec_meas : Measurable (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ (v i : ℂ)) :=
    measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  have hNj_meas : AEMeasurable Nj P :=
    hNj_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hNj_indep : IndepFun Nj (fun ω i ↦ Xj i ω) P :=
    (indepFun_zeroCol_col hW.1 j).comp hNj_fn_meas hofRealVec_meas
  have hNj_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖Nj ω i k‖ ^ 2 ≤
      (p : ℝ) * ‖A‖ ^ 2 / z.im ^ 2 := fun ω ↦ by
    set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
    have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
    have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
    have hNj_op : ‖Nj ω‖ ≤ ‖A‖ / z.im := by
      have h1 : ‖Nj ω‖ ≤ ‖S‖ * ‖Rj‖ * ‖S‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      calc ‖Nj ω‖ ≤ ‖S‖ * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
        _ = ‖S‖ ^ 2 / z.im := by rw [div_eq_mul_inv, sq]; ring
        _ ≤ ‖A‖ / z.im := by gcongr
    refine (sum_norm_sq_le_card_mul_l2_opNorm_sq (Nj ω)).trans ?_
    simpa [Fintype.card_fin, div_pow, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNj_op 2) (Nat.cast_nonneg p)
  obtain ⟨hXj_indep, hXj_mem, hXj_mean, hXj_var, hXj_m4⟩ := col_complex_quadform_props hW j
  obtain ⟨hq_int, hq_bd⟩ := quadform_sub_trace_sq_le_of_sum hNj_meas hNj_indep hXj_indep hXj_mem
    hXj_mean hXj_var hXj_m4 hM4_nn (by positivity) hNj_sum
  have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le
    hn hA hW (ofRealMat A) hz
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  have hvar_int : Integrable (fun ω ↦
      ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
        ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2) P := by
    have hm : AEMeasurable (fun ω ↦
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace) P :=
      ((integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable
        (ofRealMat A) hz).aestronglyMeasurable.aemeasurable).const_mul _
    refine Integrable.of_bound (((hm.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
      ((2 * ((n : ℝ)⁻¹ * ((p : ℝ) * (‖ofRealMat A‖ * z.im⁻¹)))) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd : ∀ ω', ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace‖ ≤
        (n : ℝ)⁻¹ * ((p : ℝ) * (‖ofRealMat A‖ * z.im⁻¹)) := fun ω' ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
        (ofRealMat A * anisotropicResolvent A (W ω') z)
      simp only [Fintype.card_fin] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A (W ω') hz)
          (norm_nonneg _))) (Nat.cast_nonneg p))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le _ _).trans ?_
    have hint_bd : ‖∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ≤
        (n : ℝ)⁻¹ * ((p : ℝ) * (‖ofRealMat A‖ * z.im⁻¹)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hni : Integrable (fun ω' ↦
          ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace‖) P :=
        ((integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable
          (ofRealMat A) hz).const_mul _).norm
      exact (integral_mono hni (integrable_const _) hbd).trans_eq (by simp)
    linarith [hbd ω]
  have hβ_meas : AEMeasurable (fun ω ↦ anisotropicBeta A (W ω) j z) P := by
    have hquad_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        anisotropicQuadForm A M j z) := by
      have hv_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicColVec A M j) :=
        measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp <|
          Finset.measurable_fun_sum Finset.univ fun k _ ↦
            measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
      have hRj := measurable_anisotropicLeaveOneOutResolvent (n := n) A j z
      refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_)
      refine (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp hv_meas)).mul ?_
      exact Finset.measurable_fun_sum Finset.univ fun k _ ↦
        ((Matrix.measurable_apply (i := i) (j := k)).comp hRj).mul
          ((measurable_pi_apply k).comp hv_meas)
    exact (measurable_inv.comp (measurable_const.add hquad_meas)).comp_aemeasurable
      hW.1.aemeasurable
  have hlhs_int : Integrable (fun ω ↦ ‖anisotropicBeta A (W ω) j z - b‖ ^ 2) P := by
    refine Integrable.of_bound
      (((hβ_meas.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
      ((2 * (‖z‖ / z.im)) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm]
  have hpt : ∀ ω, ‖anisotropicBeta A (W ω) j z - b‖ ^ 2 ≤
      3 * (‖z‖ / z.im) ^ 4 *
        ((n : ℝ)⁻¹ ^ 2 *
          ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 +
         (‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
         ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
           ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2) :=
    fun ω ↦ by
    set βj := anisotropicBeta A (W ω) j z
    set d1 : ℂ := 1 + anisotropicQuadForm A (W ω) j z
    set d2 : ℂ := 1 + ((n : ℂ)⁻¹) * E
    have h1 : d1 ≠ 0 := one_add_anisotropicQuadForm_ne_zero A (W ω) j hz.ne'
    have hβ_eq : βj - b = -βj * b * (d1 - d2) := by
      have : βj = d1⁻¹ := rfl
      have : b = d2⁻¹ := rfl
      rw [‹βj = d1⁻¹›, ‹b = d2⁻¹›]
      field_simp [h1, hb_ne]
      ring
    set t1 : ℂ := ((n : ℂ)⁻¹) *
      (star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace)
    set t2 : ℂ := ((n : ℂ)⁻¹) *
      (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z -
        anisotropicResolvent A (W ω) z)).trace
    set t3 : ℂ := ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
      ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P
    have hd_split : d1 - d2 = t1 + t2 + t3 := by
      have hE_pull : ∫ ω', ((n : ℂ)⁻¹) *
          (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P = ((n : ℂ)⁻¹) * E :=
        integral_const_mul _ _
      simp only [d1, d2, t1, t2, t3, hE_pull, anisotropicQuadForm_def, ← hNj_quad ω, ← hNj_tr ω,
        Matrix.mul_sub, Matrix.trace_sub, Complex.ofReal_one, one_mul]
      ring
    have ht2_bd : ‖t2‖ ≤ ‖A‖ / ((n : ℝ) * z.im) := by
      have htr := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω) (ofRealMat A) j hz
      have hneg : (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z -
          anisotropicResolvent A (W ω) z)).trace =
          -(ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)).trace := by
        rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]
      rw [show ‖t2‖ = (n : ℝ)⁻¹ * ‖(ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z -
          anisotropicResolvent A (W ω) z)).trace‖ by simp [t2, norm_inv], hneg, norm_neg]
      calc (n : ℝ)⁻¹ * ‖(ofRealMat A * (anisotropicResolvent A (W ω) z -
              anisotropicLeaveOneOutResolvent A (W ω) j z)).trace‖
          ≤ (n : ℝ)⁻¹ * (‖ofRealMat A‖ / z.im) := by gcongr
        _ ≤ (n : ℝ)⁻¹ * (‖A‖ / z.im) := by gcongr
        _ = ‖A‖ / ((n : ℝ) * z.im) := by ring
    have htri : ‖d1 - d2‖ ^ 2 ≤ 3 * (‖t1‖ ^ 2 + ‖t2‖ ^ 2 + ‖t3‖ ^ 2) := by
      have hle : ‖d1 - d2‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := by
        rw [hd_split]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq3 : ∀ x y w : ℝ, (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := fun x y w ↦ by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (hsq3 _ _ _)
    have ht1_norm : ‖t1‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 *
        ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 := by
      simp [t1, norm_inv, mul_pow]
    rw [hβ_eq, norm_mul, norm_mul, norm_neg, mul_pow, mul_pow]
    have hβb : ‖βj‖ ^ 2 * ‖b‖ ^ 2 ≤ (‖z‖ / z.im) ^ 4 := by
      have hβ1 := (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
      calc ‖βj‖ ^ 2 * ‖b‖ ^ 2
          ≤ (‖z‖ / z.im) ^ 2 * (‖z‖ / z.im) ^ 2 := by gcongr
        _ = (‖z‖ / z.im) ^ 4 := by ring
    calc ‖βj‖ ^ 2 * ‖b‖ ^ 2 * ‖d1 - d2‖ ^ 2
        ≤ (‖z‖ / z.im) ^ 4 * (3 * (‖t1‖ ^ 2 + ‖t2‖ ^ 2 + ‖t3‖ ^ 2)) := by gcongr
      _ ≤ (‖z‖ / z.im) ^ 4 * (3 * (‖t1‖ ^ 2 + (‖A‖ / ((n : ℝ) * z.im)) ^ 2 + ‖t3‖ ^ 2)) := by
          gcongr
      _ = 3 * (‖z‖ / z.im) ^ 4 *
            ((n : ℝ)⁻¹ ^ 2 *
              ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 +
             (‖A‖ / ((n : ℝ) * z.im)) ^ 2 + ‖t3‖ ^ 2) := by rw [ht1_norm]; ring
  have h12_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
      ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 +
      (‖A‖ / ((n : ℝ) * z.im)) ^ 2) P := (hq_int.const_mul _).add (integrable_const _)
  have hrhs_int : Integrable (fun ω ↦ 3 * (‖z‖ / z.im) ^ 4 *
      ((n : ℝ)⁻¹ ^ 2 *
        ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 +
       (‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
       ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
         ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2)) P :=
    (h12_int.add hvar_int).const_mul _
  have hvar_bd :
      ∫ ω, ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
          ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 ∂P ≤
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4) := by
    refine hvar.trans ?_
    have hA_sq : ‖ofRealMat A‖ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA_op 2
    have h4 : ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 ≤ ‖A‖ ^ 4 := by
      calc ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖A‖ ^ 2 := by gcongr
        _ = ‖A‖ ^ 4 := by ring
    have h1 : 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 ≤
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 4 := by
      rw [mul_assoc (4 * M₄ * ((p : ℝ) / n))]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    gcongr
  calc ∫ ω, ‖anisotropicBeta A (W ω) j z - b‖ ^ 2 ∂P
      ≤ ∫ ω, 3 * (‖z‖ / z.im) ^ 4 *
          ((n : ℝ)⁻¹ ^ 2 *
            ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Nj ω).trace‖ ^ 2 +
           (‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
           ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
             ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2)
          ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 3 * (‖z‖ / z.im) ^ 4 *
          ((n : ℝ)⁻¹ ^ 2 *
            (∫ ω, ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Nj ω *ᵥ fun i ↦ Xj i ω) -
              (1 : ℝ) * (Nj ω).trace‖ ^ 2 ∂P) +
           (‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
           ∫ ω, ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
             ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2
             ∂P) := by
        rw [integral_const_mul, integral_add h12_int hvar_int,
          integral_add (hq_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 3 * (‖z‖ / z.im) ^ 4 *
          ((n : ℝ)⁻¹ ^ 2 * (2 * M₄ * ((p : ℝ) * ‖A‖ ^ 2 / z.im ^ 2)) +
           (‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
           4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 4 * (‖z‖ / z.im) ^ 2 *
             (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
             ((n : ℝ) ^ 2 * z.im ^ 4)) := by gcongr
    _ = betaErrSq p n M₄ ‖A‖ z := by
        unfold betaErrSq
        field_simp [hn_pos.ne', hz.ne']

/-- **Quantitative `O(n⁻¹/²)` trace-bias bound against `detResolvent`**:
for PSD `A`, bounded standardized array `W`, deterministic `C`, and `0 < z.im`,
`‖n⁻¹ 𝔼[tr(C (R(z) - D(z)))]‖` is bounded by `O(n⁻¹ η⁻³) + √(betaErrSq) * O(η⁻²)`. -/
theorem norm_integral_trace_mul_sub_detResolvent_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (C : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖((n : ℂ)⁻¹) *
        ∫ ω, (C * (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P‖ ≤
      (‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    simp only [Matrix.trace_eq_zero_of_isEmpty, integral_zero, mul_zero, norm_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ ⟨0, hn⟩)
  set b := detBeta P A W z
  set D := detResolvent P A W z
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_norm : ‖b‖ ≤ ‖z‖ / z.im := hb_spec.2.1
  have hb_im : b.im ≤ 0 := hb_spec.2.2.1
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  let S := ofRealMat (CFC.sqrt A)
  have hS_sq : S * S = ofRealMat A := by
    rw [← ofRealMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hS_herm : Sᴴ = S := by
    rw [← ofRealMat_conjTranspose]
    exact congrArg ofRealMat (by
      simpa [Matrix.IsHermitian] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hCD_op : ‖C * D * ofRealMat A‖ ≤ ‖A‖ * ‖C‖ / z.im := by
    have h1 : ‖C * D * ofRealMat A‖ ≤ ‖C‖ * ‖D‖ * ‖ofRealMat A‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc ‖C * D * ofRealMat A‖ ≤ ‖C‖ * z.im⁻¹ * ‖A‖ := h1.trans (by
          gcongr; exact l2_opNorm_ofRealMat_le A)
      _ = ‖A‖ * ‖C‖ / z.im := by rw [div_eq_mul_inv]; ring
  have hmul_meas : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦
      q.1 * q.2) := by
    refine Measurable.of_eval_matrix _ fun i k ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have htr_pt : ∀ ω, ((n : ℂ)⁻¹) * (C * (anisotropicResolvent A (W ω) z - D)).trace =
      ((n : ℂ)⁻¹) * ∑ j : Fin n,
        (((n : ℂ)⁻¹) * b * (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
         ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
           (star (anisotropicColVec A (W ω) j) ⬝ᵥ
             ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
               anisotropicColVec A (W ω) j))) := fun ω ↦ by
    have hsub := anisotropicResolvent_sub_det hA (W ω) hz hb_im
    rw [show (b • ofRealMat A - z • 1)⁻¹ = D from rfl] at hsub
    rw [hsub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
    have havg : b * (C * (D * ofRealMat A * anisotropicResolvent A (W ω) z)).trace =
        ∑ _j : Fin n, ((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Matrix.mul_assoc]
      field_simp [hn_ne]
    rw [havg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr_v : (C * (D * Matrix.vecMulVec (anisotropicColVec A (W ω) j)
        (star (anisotropicColVec A (W ω) j)) *
        anisotropicLeaveOneOutResolvent A (W ω) j z)).trace =
        star (anisotropicColVec A (W ω) j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
            anisotropicColVec A (W ω) j) := by
      set vj := anisotropicColVec A (W ω) j
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      calc (C * (D * Matrix.vecMulVec vj (star vj) * Rj)).trace
          = (C * D * (Matrix.vecMulVec vj (star vj) * Rj)).trace := by simp only [Matrix.mul_assoc]
        _ = (Rj * (C * D) * Matrix.vecMulVec vj (star vj)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        _ = (Matrix.vecMulVec ((Rj * C * D) *ᵥ vj) (star vj)).trace := by
            rw [Matrix.mul_vecMulVec]; simp only [Matrix.mul_assoc]
        _ = star vj ⬝ᵥ ((Rj * C * D) *ᵥ vj) := by
            rw [Matrix.trace_vecMulVec, dotProduct_comm]
    rw [htr_v]
    ring
  have hterm_bd : ∀ j : Fin n,
      Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * b * (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
        ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
          (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
              anisotropicColVec A (W ω) j))) P ∧
      ‖∫ ω, (((n : ℂ)⁻¹) * b * (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
        ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
          (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
              anisotropicColVec A (W ω) j))) ∂P‖ ≤
        (‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ ‖A‖ z) *
            √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2) := fun j ↦ by
    let Qj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      S * anisotropicLeaveOneOutResolvent A (W ω) j z * C * D * S
    let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
    have hQj_tr : ∀ ω, (Qj ω).trace =
        (C * D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := fun ω ↦ by
      simp only [Qj]
      calc (S * anisotropicLeaveOneOutResolvent A (W ω) j z * C * D * S).trace
          = (S * (S * anisotropicLeaveOneOutResolvent A (W ω) j z * C * D)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * (C * D)).trace := by
            simp only [← Matrix.mul_assoc, hS_sq]
        _ = (C * D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have hQj_quad : ∀ ω, star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) =
        star (anisotropicColVec A (W ω) j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
            anisotropicColVec A (W ω) j) := fun ω ↦ by
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ Xj i ω :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      simp only [Qj, Matrix.mul_assoc]
    have hQj_op : ∀ ω, ‖Qj ω‖ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      have h1 : ‖Qj ω‖ ≤ ‖S‖ * ‖Rj‖ * ‖C‖ * ‖D‖ * ‖S‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      calc ‖Qj ω‖ ≤ ‖S‖ * z.im⁻¹ * ‖C‖ * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
        _ = ‖S‖ ^ 2 * ‖C‖ / z.im ^ 2 := by rw [div_eq_mul_inv, sq, sq]; ring
        _ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := by gcongr
    have hQj_fn_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        S * anisotropicResolvent A M z * C * D * S) := by
      have hR := measurable_anisotropicResolvent (n := n) A z
      exact hmul_meas.comp ((hmul_meas.comp ((hmul_meas.comp
        (hmul_meas.comp (measurable_const.prodMk hR) |>.prodMk measurable_const)).prodMk
          measurable_const)).prodMk measurable_const)
    have hQj_meas : AEMeasurable Qj P :=
      hQj_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hofRealVec_meas : Measurable (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ (v i : ℂ)) :=
      measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
    have hQj_indep_real : IndepFun Qj (fun ω i ↦ W ω i j) P :=
      (indepFun_zeroCol_col hW.1 j).comp hQj_fn_meas measurable_id
    have hQj_indep : IndepFun Qj (fun ω i ↦ Xj i ω) P :=
      (indepFun_zeroCol_col hW.1 j).comp hQj_fn_meas hofRealVec_meas
    have hX_col_indep : iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
      hW.1.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
    have hQj_entry_bd : ∀ ω i k, ‖Qj ω i k‖ ≤ ‖A‖ * ‖C‖ / z.im ^ 2 := fun ω i k ↦ by
      have hcol : ‖Qj ω i k‖ ≤ ‖Qj ω‖ := by
        let ek : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Pi.single k (1 : ℂ))
        have hek : ‖ek‖ = 1 := by
          rw [← Real.sqrt_sq (norm_nonneg ek), EuclideanSpace.norm_sq_eq]
          have hsum1 : ∑ x : Fin p, ‖ek x‖ ^ 2 = 1 := by
            trans ∑ x : Fin p, if x = k then (1 : ℝ) else 0
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hxk : x = k <;> simp [ek, hxk]
            · simp
          rw [hsum1, Real.sqrt_one]
        have h1 : ‖Qj ω i k‖ ≤ ‖(Qj ω).toEuclideanLin ek‖ := by
          have hsq : ‖Qj ω i k‖ ^ 2 ≤ ‖(Qj ω).toEuclideanLin ek‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine (Finset.single_le_sum (fun a _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq' ?_
            simp [ek, Matrix.mulVec, dotProduct]
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        calc ‖Qj ω i k‖ ≤ ‖(Qj ω).toEuclideanLin ek‖ := h1
          _ ≤ ‖Qj ω‖ * ‖ek‖ := (Qj ω).l2_opNorm_mulVec ek
          _ = ‖Qj ω‖ := by rw [hek, mul_one]
      exact hcol.trans (hQj_op ω)
    have hEq_quad : ∫ ω, star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) ∂P =
        ∫ ω, (Qj ω).trace ∂P :=
      integral_star_dotProduct_mulVec_eq_integral_trace hX_col_indep
        (fun i ↦ hW.1.aemeasurable_entry i j) (fun ω i ↦ hW.2 ω i j)
        (fun i ↦ hW.1.integral_entry i j) (fun i ↦ hW.1.integral_sq_entry i j)
        hQj_meas hQj_indep_real hQj_entry_bd
    have hQj_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖Qj ω i k‖ ^ 2 ≤
        (p : ℝ) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4 := fun ω ↦ by
      refine (sum_norm_sq_le_card_mul_l2_opNorm_sq (Qj ω)).trans ?_
      have hsq : ‖Qj ω‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4 := by
        simpa [div_pow, mul_pow, ← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hQj_op ω) 2
      simpa [Fintype.card_fin, mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg p)
    obtain ⟨hXj_indep, hXj_mem, hXj_mean, hXj_var, hXj_m4⟩ := col_complex_quadform_props hW j
    obtain ⟨hq_int, hq_bd⟩ := quadform_sub_trace_sq_le_of_sum hQj_meas hQj_indep hXj_indep hXj_mem
      hXj_mean hXj_var hXj_m4 hM4_nn (by positivity) hQj_sum
    have hquad_meas : AEMeasurable
        (fun ω ↦ star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_conj.measurable.comp_aemeasurable
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            (hW.1.aemeasurable_entry i j))).mul
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hQj_meas).mul
              (Complex.continuous_ofReal.measurable.comp_aemeasurable
                (hW.1.aemeasurable_entry k j)))
    have hquad_bd_pt : ∀ ω, ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)‖ ≤
        (p : ℝ) * K ^ 2 * (‖A‖ * ‖C‖ / z.im ^ 2) := fun ω ↦ by
      have hv_sq : ∑ i : Fin p, ‖Xj i ω‖ ^ 2 ≤ (p : ℝ) * K ^ 2 := by
        calc ∑ i : Fin p, ‖Xj i ω‖ ^ 2
            ≤ ∑ _i : Fin p, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simpa [Xj, Complex.norm_real, Real.norm_eq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω i j) 2
          _ = (p : ℝ) * K ^ 2 := by simp
      let xE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (fun i ↦ Xj i ω)
      have hxE : ‖xE‖ ^ 2 = ∑ i : Fin p, ‖Xj i ω‖ ^ 2 := EuclideanSpace.norm_sq_eq xE
      have hinner : ⟪xE, (Qj ω).toEuclideanLin xE⟫_ℂ =
          star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) := by
        simp [xE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
      calc ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)‖
          = ‖⟪xE, (Qj ω).toEuclideanLin xE⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖xE‖ * ‖(Qj ω).toEuclideanLin xE‖ := norm_inner_le_norm _ _
        _ ≤ ‖xE‖ * (‖Qj ω‖ * ‖xE‖) := by gcongr; exact (Qj ω).l2_opNorm_mulVec xE
        _ = ‖xE‖ ^ 2 * ‖Qj ω‖ := by ring
        _ ≤ ((p : ℝ) * K ^ 2) * (‖A‖ * ‖C‖ / z.im ^ 2) := by
            rw [hxE]; exact mul_le_mul hv_sq (hQj_op ω) (norm_nonneg _) (by positivity)
    have hβ_meas : AEMeasurable (fun ω ↦ anisotropicBeta A (W ω) j z) P := by
      have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicQuadForm A M j z) := by
        have hv_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicColVec A M j) :=
          measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp <|
            Finset.measurable_fun_sum Finset.univ fun k _ ↦
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
        have hRj := measurable_anisotropicLeaveOneOutResolvent (n := n) A j z
        refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_)
        refine (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp hv_meas)).mul
          (Finset.measurable_fun_sum Finset.univ fun k _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp hRj).mul
              ((measurable_pi_apply k).comp hv_meas))
      exact (measurable_inv.comp (measurable_const.add hm)).comp_aemeasurable hW.1.aemeasurable
    have hint1 : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * b * (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace) P :=
      (integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable
        (C * D * ofRealMat A) hz).const_mul _
    have hint2 : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
          (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
              anisotropicColVec A (W ω) j))) P := by
      simp_rw [← hQj_quad]
      refine Integrable.of_bound
        ((aemeasurable_const.mul hβ_meas).mul hquad_meas).aestronglyMeasurable
        ((n : ℝ)⁻¹ * (‖z‖ / z.im) * ((p : ℝ) * K ^ 2 * (‖A‖ * ‖C‖ / z.im ^ 2)))
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hβ1 := (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
      have hq1 := hquad_bd_pt ω
      gcongr
    have hint_bquad : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * b * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))) P :=
      (Integrable.of_bound hquad_meas.aestronglyMeasurable _
        (.of_forall hquad_bd_pt)).const_mul _
    have hint_Rj : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace) P :=
      (integrable_trace_mul_anisotropicResolvent A
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
        (C * D * ofRealMat A) hz).const_mul _
    refine ⟨hint1.sub hint2, ?_⟩
    have hsplit_int :
        ∫ ω, (((n : ℂ)⁻¹) * b * (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
          ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
            (star (anisotropicColVec A (W ω) j) ⬝ᵥ
              ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
                anisotropicColVec A (W ω) j))) ∂P =
        (∫ ω, ((n : ℂ)⁻¹) * b *
            (C * D * ofRealMat A *
              (anisotropicResolvent A (W ω) z -
                anisotropicLeaveOneOutResolvent A (W ω) j z)).trace ∂P) -
        (∫ ω, (anisotropicBeta A (W ω) j z - b) *
            (((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))) ∂P) := by
      have hint_sub1 : Integrable (fun ω ↦ ((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)).trace) P :=
        (hint1.sub hint_Rj).congr (.of_forall fun ω ↦ by
          dsimp only [Pi.sub_apply]
          rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub])
      have hint_sub2 : Integrable (fun ω ↦ (anisotropicBeta A (W ω) j z - b) *
          (((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)))) P := by
        have hrew : (fun ω ↦ (anisotropicBeta A (W ω) j z - b) *
            (((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)))) =
            fun ω ↦ ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
              (star (anisotropicColVec A (W ω) j) ⬝ᵥ
                ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
                  anisotropicColVec A (W ω) j)) -
              ((n : ℂ)⁻¹) * b * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)) := by
          ext ω; rw [← hQj_quad ω]; ring
        rw [hrew]; exact hint2.sub hint_bquad
      rw [integral_sub hint1 hint2]
      have h1 : ∫ ω, ((n : ℂ)⁻¹) * b *
            (C * D * ofRealMat A *
              (anisotropicResolvent A (W ω) z -
                anisotropicLeaveOneOutResolvent A (W ω) j z)).trace ∂P =
          (∫ ω, ((n : ℂ)⁻¹) * b *
            (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace ∂P) -
          (∫ ω, ((n : ℂ)⁻¹) * b *
            (C * D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P) := by
        rw [← integral_sub hint1 hint_Rj]
        refine integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only
          rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub])
      have h2 : ∫ ω, (anisotropicBeta A (W ω) j z - b) *
            (((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))) ∂P =
          (∫ ω, ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
            (star (anisotropicColVec A (W ω) j) ⬝ᵥ
              ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
                anisotropicColVec A (W ω) j)) ∂P) -
          (∫ ω, ((n : ℂ)⁻¹) * b *
            (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)) ∂P) := by
        rw [← integral_sub hint2 hint_bquad]
        refine integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← hQj_quad ω]; ring)
      have h3 : ∫ ω, ((n : ℂ)⁻¹) * b *
            (C * D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P =
          ∫ ω, ((n : ℂ)⁻¹) * b *
            (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)) ∂P := by
        rw [integral_const_mul, integral_const_mul, hEq_quad]
        congr 1; exact integral_congr_ae (.of_forall fun ω ↦ (hQj_tr ω).symm)
      rw [h1, h2, h3]; ring
    rw [hsplit_int]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_integral_norm _).trans ?_
      have hint_n1 : Integrable (fun ω ↦ ‖((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)).trace‖) P :=
        (hint1.sub hint_Rj).norm.congr (.of_forall fun ω ↦ by
          dsimp only [Pi.sub_apply]
          rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub])
      refine (integral_mono hint_n1
        (integrable_const ((‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2)))
        fun ω ↦ ?_).trans_eq (by simp)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have htr := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω)
        (C * D * ofRealMat A) j hz
      calc (n : ℝ)⁻¹ * ‖b‖ * ‖(C * D * ofRealMat A *
              (anisotropicResolvent A (W ω) z -
                anisotropicLeaveOneOutResolvent A (W ω) j z)).trace‖
          ≤ (n : ℝ)⁻¹ * (‖z‖ / z.im) * (‖C * D * ofRealMat A‖ / z.im) := by gcongr
        _ ≤ (n : ℝ)⁻¹ * (‖z‖ / z.im) * ((‖A‖ * ‖C‖ / z.im) / z.im) := by gcongr
        _ = (‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, sq]; ring
    · refine (norm_integral_le_integral_norm _).trans ?_
      have hnorm_split : (fun ω ↦ ‖(anisotropicBeta A (W ω) j z - b) *
            (((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)))‖) =
          fun ω ↦ ‖anisotropicBeta A (W ω) j z - b‖ *
            ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ :=
        funext fun ω ↦ norm_mul _ _
      rw [hnorm_split]
      have hL2_β : MemLp (fun ω ↦ ‖anisotropicBeta A (W ω) j z - b‖) 2 P :=
        MemLp.of_bound ((hβ_meas.sub aemeasurable_const).norm).aestronglyMeasurable
          (2 * (‖z‖ / z.im)) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (by
              linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm]))
      have hL2_q : MemLp (fun ω ↦
          ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖) 2 P :=
        MemLp.of_bound ((aemeasurable_const.mul hquad_meas).norm).aestronglyMeasurable
          ((n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * (‖A‖ * ‖C‖ / z.im ^ 2))) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_inv, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hquad_bd_pt ω) (inv_nonneg.mpr (Nat.cast_nonneg n)))
      refine (integral_mul_le_sqrt_mul_sqrt hL2_β hL2_q (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).trans ?_
      have hβ_bd := integral_norm_anisotropicBeta_sub_detBeta_sq_le hn hA hW j hz
      have hq_sq_bd : ∫ ω, ‖((n : ℂ)⁻¹) *
          (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ^ 2 ∂P ≤
          4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := by
        have hpt_q : ∀ ω, ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ^ 2 ≤
            2 * (n : ℝ)⁻¹ ^ 2 *
              ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Qj ω).trace‖ ^ 2 +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := fun ω ↦ by
          have htr_le : ‖((n : ℂ)⁻¹) * (Qj ω).trace‖ ≤
              ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2 := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Qj ω)
            simp only [Fintype.card_fin] at h1
            calc (n : ℝ)⁻¹ * ‖(Qj ω).trace‖
                ≤ (n : ℝ)⁻¹ * ((p : ℝ) * ‖Qj ω‖) := by gcongr
              _ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ * ‖C‖ / z.im ^ 2)) := by gcongr; exact hQj_op ω
              _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2 := by ring
          have hde : ((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω)) =
              ((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                (1 : ℝ) * (Qj ω).trace) + ((n : ℂ)⁻¹) * (Qj ω).trace := by
            simp only [Complex.ofReal_one, one_mul]; ring
          have hle : ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ≤
              (n : ℝ)⁻¹ * ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                (1 : ℝ) * (Qj ω).trace‖ + ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2 := by
            rw [hde]
            refine (norm_add_le _ _).trans (add_le_add ?_ htr_le)
            rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hsq2 : ∀ a c : ℝ, (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := fun a c ↦ by
            nlinarith [sq_nonneg (a - c)]
          calc ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ^ 2
              ≤ ((n : ℝ)⁻¹ * ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                  (1 : ℝ) * (Qj ω).trace‖ +
                ((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ ≤ 2 * ((n : ℝ)⁻¹ * ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                  (1 : ℝ) * (Qj ω).trace‖) ^ 2 +
                2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := hsq2 _ _
            _ = 2 * (n : ℝ)⁻¹ ^ 2 *
                  ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                    (1 : ℝ) * (Qj ω).trace‖ ^ 2 +
                2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := by ring
        have hlhs_qi : Integrable (fun ω ↦
            ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq hL2_q.aestronglyMeasurable).1 hL2_q
        calc ∫ ω, ‖((n : ℂ)⁻¹) * (star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω))‖ ^ 2 ∂P
            ≤ ∫ ω, (2 * (n : ℝ)⁻¹ ^ 2 *
                ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) - (1 : ℝ) * (Qj ω).trace‖ ^ 2 +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2) ∂P :=
              integral_mono hlhs_qi ((hq_int.const_mul _).add (integrable_const _)) hpt_q
          _ = 2 * (n : ℝ)⁻¹ ^ 2 *
                (∫ ω, ‖star (fun i ↦ Xj i ω) ⬝ᵥ (Qj ω *ᵥ fun i ↦ Xj i ω) -
                  (1 : ℝ) * (Qj ω).trace‖ ^ 2 ∂P) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := by
              rw [integral_add (hq_int.const_mul _) (integrable_const _), integral_const_mul,
                integral_const, probReal_univ, one_smul]
          _ ≤ 2 * (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * ((p : ℝ) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4)) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := by gcongr
          _ = 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2 := by
              field_simp [hn_pos.ne', hz.ne']; ring
      gcongr
  rw [← integral_const_mul]
  simp_rw [htr_pt]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hterm_bd j).1, norm_mul, norm_inv,
    Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, (((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
        ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
          (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
              anisotropicColVec A (W ω) j))) ∂P‖
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖∫ ω, (((n : ℂ)⁻¹) * b *
          (C * D * ofRealMat A * anisotropicResolvent A (W ω) z).trace -
        ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z *
          (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C * D) *ᵥ
              anisotropicColVec A (W ω) j))) ∂P‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, ((‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ ‖A‖ z) *
            √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm_bd j).2)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ ‖A‖ z) *
            √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖C‖ / z.im ^ 2) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

end DeterministicEquivalent

end ProbabilityTheory
