module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaQuotients

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Second Quadratic Identity and Quarter-Period Values of Complex Jacobi Elliptic Functions

For a real elliptic modulus `k : ℝ` with `k ^ 2 < 1`, this module defines the unnormalized
quadratic parameter `JacobiElliptic.jacobiQuadParam k` and derivative scale
`JacobiElliptic.jacobiDerivScale k` of the theta-product construction and proves:

1. Positivity of `jacobiQuadParam k` (`0 < k ^ 2 < 1`) and `jacobiDerivScale k` (`k ^ 2 < 1`)
   (`JacobiElliptic.jacobiQuadParam_pos`, `JacobiElliptic.jacobiDerivScale_pos`) together with
   `HasDerivAt (complexJacobiSn k) (jacobiDerivScale k : ℂ) 0`
   (`JacobiElliptic.hasDerivAt_complexJacobiSn_zero`).
2. The unnormalized second quadratic identity
   `complexJacobiDn k z ^ 2 + (jacobiQuadParam k : ℂ) * complexJacobiSn k z ^ 2 = 1` on the strip
   `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`
   (`JacobiElliptic.complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq`).
3. Quarter-period evaluations `complexJacobiSn k (legendreK k) = 1`
   (`JacobiElliptic.complexJacobiSn_legendreK`) and `0 < (complexJacobiDn k (legendreK k)).re`
   (`JacobiElliptic.complexJacobiDn_legendreK_re_pos`), non-vanishing of `complexJacobiCn k` on the
   central rectangle `{|z.re| < legendreK k, |z.im| < legendreK (complementaryModulus k)}`
   (`JacobiElliptic.complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt`), and the
   half-imaginary-period pole limit `JacobiElliptic.complexJacobiSn_I_mul_tendsto_zero`.

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§22.1–22.2 (theta-product identities and quarter-period values).

## References

* Luc Haine, *On a generalization of Jacobi's elegantissima*, arXiv:2305.06717 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real

namespace JacobiElliptic

open Complex Filter Metric Set TauCeti TauCeti.Real Topology

/-! ### Private auxiliary theta-product helpers -/

private def thetaU (k : ℝ) (z : ℂ) : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))

private lemma thetaU_def (k : ℝ) (z : ℂ) :
    thetaU k z = (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) := rfl

private def thetaW (k : ℝ) (z : ℂ) : ℂ := Complex.exp (2 * Complex.I * thetaU k z)

private lemma thetaW_def (k : ℝ) (z : ℂ) :
    thetaW k z = Complex.exp (2 * Complex.I * thetaU k z) := rfl

private def thetaS (k : ℝ) : ℂ := (ellipticNome k : ℂ) ^ 2

private lemma thetaS_def (k : ℝ) : thetaS k = (ellipticNome k : ℂ) ^ 2 := rfl

private def rawTheta1 (k : ℝ) (z : ℂ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (thetaW k z)

private lemma rawTheta1_def (k : ℝ) (z : ℂ) : rawTheta1 k z =
    Complex.I * Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (thetaW k z) := rfl

private def rawTheta2 (k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (-thetaW k z)

private lemma rawTheta2_def (k : ℝ) (z : ℂ) : rawTheta2 k z =
    Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (-thetaW k z) := rfl

private def rawTheta3 (k : ℝ) (z : ℂ) : ℂ := qTheta (thetaS k) (-(ellipticNome k : ℂ) * thetaW k z)

private lemma rawTheta3_def (k : ℝ) (z : ℂ) :
    rawTheta3 k z = qTheta (thetaS k) (-(ellipticNome k : ℂ) * thetaW k z) := rfl

private def rawTheta4 (k : ℝ) (z : ℂ) : ℂ := qTheta (thetaS k) ((ellipticNome k : ℂ) * thetaW k z)

private lemma rawTheta4_def (k : ℝ) (z : ℂ) :
    rawTheta4 k z = qTheta (thetaS k) ((ellipticNome k : ℂ) * thetaW k z) := rfl

private def thetaSn (k : ℝ) (z : ℂ) : ℂ :=
  (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k z / rawTheta4 k z)

private lemma thetaSn_def (k : ℝ) (z : ℂ) :
    thetaSn k z = (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k z / rawTheta4 k z) := rfl

private def thetaCn (k : ℝ) (z : ℂ) : ℂ :=
  (rawTheta4 k 0 / rawTheta2 k 0) * (rawTheta2 k z / rawTheta4 k z)

private lemma thetaCn_def (k : ℝ) (z : ℂ) :
    thetaCn k z = (rawTheta4 k 0 / rawTheta2 k 0) * (rawTheta2 k z / rawTheta4 k z) := rfl

private def thetaDn (k : ℝ) (z : ℂ) : ℂ :=
  (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k z / rawTheta4 k z)

private lemma thetaDn_def (k : ℝ) (z : ℂ) :
    thetaDn k z = (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k z / rawTheta4 k z) := rfl

private lemma complexJacobiSn_eq_thetaSn {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiSn k z = thetaSn |k| z := by
  rw [complexJacobiSn_def hk hk0]; dsimp only
  simp only [thetaSn_def, rawTheta1_def, rawTheta2_def, rawTheta3_def, rawTheta4_def,
    thetaS_def, thetaW_def, thetaU_def, mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

private lemma complexJacobiCn_eq_thetaCn {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiCn k z = thetaCn |k| z := by
  rw [complexJacobiCn_def hk hk0]; dsimp only
  simp only [thetaCn_def, rawTheta2_def, rawTheta4_def, thetaS_def, thetaW_def, thetaU_def,
    mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

private lemma complexJacobiDn_eq_thetaDn {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiDn k z = thetaDn |k| z := by
  rw [complexJacobiDn_def hk hk0]; dsimp only
  simp only [thetaDn_def, rawTheta3_def, rawTheta4_def, thetaS_def, thetaW_def, thetaU_def,
    mul_zero, zero_div, Complex.exp_zero, mul_one]
  congr 2 <;> ring_nf

private lemma legendreK_pos_of_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < legendreK k :=
  legendreK_pos (by nlinarith)

private lemma legendreK_compl_pos_of_Ioo {k : ℝ} (hk0 : 0 < k) (_hk1 : k < 1) :
    0 < legendreK (complementaryModulus k) :=
  legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')

private lemma norm_thetaS_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ‖thetaS k‖ < 1 := by
  have hq0 := ellipticNome_pos k
  rw [thetaS_def, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  exact pow_lt_one₀ hq0.le (ellipticNome_lt_one hk0 hk1) two_ne_zero

private lemma thetaW_ne_zero (k : ℝ) (z : ℂ) : thetaW k z ≠ 0 := by
  rw [thetaW_def]; exact Complex.exp_ne_zero _

private lemma thetaW_zero (k : ℝ) : thetaW k 0 = 1 := by simp [thetaW_def, thetaU_def]

private lemma thetaW_neg (k : ℝ) (z : ℂ) : thetaW k (-z) = (thetaW k z)⁻¹ := by
  rw [thetaW_def, thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg]; congr 1; ring

private lemma thetaW_eq_qTheta_arg (k : ℝ) (z : ℂ) :
    thetaW k z = Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ)))) := by
  rw [thetaW_def, thetaU_def]; congr 1; ring

private lemma neg_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    -thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ)))) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hexp : 2 * Real.pi * Complex.I *
      ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ))) =
      2 * Complex.I * thetaU k z + Real.pi * Complex.I := by rw [thetaU_def]; field_simp [hK]
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, thetaW_def]; ring

private lemma ellipticNome_ofReal_eq_exp (k : ℝ) :
    (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
  rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl

private lemma nome_mul_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    (ellipticNome k : ℂ) * thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
          (2 * (legendreK k : ℂ)))) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  rw [ellipticNome_ofReal_eq_exp, thetaW_def, ← Complex.exp_add]; congr 1
  rw [thetaU_def]; field_simp [hK]
  calc -(legendreK (complementaryModulus k) : ℂ) + Complex.I * z
      = Complex.I * (z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) := by
          linear_combination -(legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma neg_nome_mul_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    -(ellipticNome k : ℂ) * thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK k : ℂ) + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
          (2 * (legendreK k : ℂ)))) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hsplit : (z + (legendreK k : ℂ) + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
      (2 * (legendreK k : ℂ)) =
      (z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) / (2 * (legendreK k : ℂ)) +
        1 / 2 := by field_simp [hK]; ring
  rw [hsplit, mul_add, Complex.exp_add,
    show 2 * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I, ← nome_mul_thetaW_eq_qTheta_arg hk0 hk1 z]; ring

private lemma differentiable_exp_neg_I_thetaU (k : ℝ) :
    Differentiable ℂ fun z : ℂ ↦ Complex.exp (-Complex.I * thetaU k z) := by
  have hu : (fun z : ℂ ↦ Complex.exp (-Complex.I * thetaU k z)) =
      fun z : ℂ ↦ Complex.exp (-Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))) :=
    funext fun z ↦ by rw [thetaU_def]
  rw [hu]; fun_prop

private lemma differentiable_rawTheta1 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (rawTheta1 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have h2 : Differentiable ℂ fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z) := by
    have heq : (fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z)) = fun z : ℂ ↦
        qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ))))) :=
      funext fun z ↦ by rw [thetaW_eq_qTheta_arg]
    rw [heq]; exact (differentiable_qTheta_exp hq).comp (differentiable_id.div_const _)
  rw [show rawTheta1 k = fun z : ℂ ↦
    Complex.I * Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (thetaW k z) from
    funext (rawTheta1_def k)]
  exact ((differentiable_exp_neg_I_thetaU k).const_mul Complex.I).mul h2

private lemma differentiable_rawTheta2 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (rawTheta2 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have h2 : Differentiable ℂ fun z : ℂ ↦ qTheta (thetaS k) (-thetaW k z) := by
    have heq : (fun z : ℂ ↦ qTheta (thetaS k) (-thetaW k z)) = fun z : ℂ ↦
        qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
          ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ))))) :=
      funext fun z ↦ by rw [neg_thetaW_eq_qTheta_arg hk0 hk1]
    rw [heq]
    exact (differentiable_qTheta_exp hq).comp ((differentiable_id.add_const _).div_const _)
  rw [show rawTheta2 k = fun z : ℂ ↦
    Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (-thetaW k z) from
    funext (rawTheta2_def k)]
  exact (differentiable_exp_neg_I_thetaU k).mul h2

private lemma differentiable_rawTheta3 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (rawTheta3 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  rw [show rawTheta3 k = fun z : ℂ ↦
    qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
      ((z + (legendreK k : ℂ) + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
        (2 * (legendreK k : ℂ))))) from funext fun z ↦ by
    rw [rawTheta3_def, neg_nome_mul_thetaW_eq_qTheta_arg hk0 hk1]]
  exact (differentiable_qTheta_exp hq).comp
    (((differentiable_id.add_const _).add_const _).div_const _)

private lemma differentiable_rawTheta4 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (rawTheta4 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  rw [show rawTheta4 k = fun z : ℂ ↦
    qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
      ((z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
        (2 * (legendreK k : ℂ))))) from funext fun z ↦ by
    rw [rawTheta4_def, nome_mul_thetaW_eq_qTheta_arg hk0 hk1]]
  exact (differentiable_qTheta_exp hq).comp ((differentiable_id.add_const _).div_const _)

private lemma rawTheta1_zero (k : ℝ) : rawTheta1 k 0 = 0 := by simp [rawTheta1_def, thetaW_zero]

private lemma ofReal_tprod_eq {f : ℕ → ℝ} (hm : Multipliable f) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) :=
  (hm.hasProd.map (algebraMap ℝ ℂ) Complex.continuous_ofReal).tprod_eq.symm

private lemma rawTheta2_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ rawTheta2 k 0 = (r : ℂ) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have hqR : ‖ellipticNome k ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact pow_lt_one₀ (ellipticNome_pos k).le (ellipticNome_lt_one hk0 hk1) two_ne_zero
  have hprod : ∏' n : ℕ, (1 + thetaS k ^ (n + 1)) ≠ 0 := by
    simpa using tprod_one_sub_pow_mul_ne_zero hq (w := -1) fun n h ↦ by
      have h1 := norm_pow_lt_one hq (Nat.succ_ne_zero n)
      rw [mul_neg_one, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at h
      have hn : ‖thetaS k ^ (n + 1)‖ = 1 := by rw [← norm_neg, ← h, norm_one]
      linarith
  have hreal : (∏' n : ℕ, (1 + thetaS k ^ (n + 1))) =
      ((∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1))) : ℝ) : ℂ) := by
    have hm : Multipliable fun n : ℕ ↦ 1 + ellipticNome k ^ (2 * (n + 1)) := by
      simpa only [pow_mul] using multipliable_one_add_pow hqR
    rw [ofReal_tprod_eq hm]
    refine tprod_congr fun n ↦ ?_
    simp only [thetaS_def]; push_cast; rw [← pow_mul]
  have hr_ne : (∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1)))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  refine ⟨2 * (∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1)))) ^ 2,
    mul_pos two_pos (sq_pos_of_ne_zero hr_ne), ?_⟩
  rw [rawTheta2_def, thetaU_def, thetaW_zero]
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [qTheta_neg_one hq, hreal]; push_cast; rfl

private lemma rawTheta3_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ rawTheta3 k 0 = (r : ℂ) := by
  have hqR : ‖-ellipticNome k‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact ellipticNome_lt_one hk0 hk1
  have hq_norm : ‖-(ellipticNome k : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real]; simpa [norm_neg] using hqR
  have hprod : ∏' n : ℕ, (1 - (-(ellipticNome k : ℂ)) ^ (2 * n + 1)) ≠ 0 :=
    tprod_one_sub_pow_odd_ne_zero hq_norm
  have hreal : (∏' n : ℕ, (1 - (-(ellipticNome k : ℂ)) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1)) : ℝ) : ℂ) := by
    rw [ofReal_tprod_eq (multipliable_one_sub_pow_odd hqR)]
    refine tprod_congr fun n ↦ by push_cast; rfl
  have hr_ne : (∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  have hsq : (-(ellipticNome k : ℂ)) ^ 2 = thetaS k := by simp [thetaS_def]
  refine ⟨(∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1))) ^ 2, sq_pos_of_ne_zero hr_ne, ?_⟩
  rw [rawTheta3_def, thetaW_zero, mul_one, ← hsq, qTheta_sq_self hq_norm, hreal]; push_cast; rfl

private lemma rawTheta4_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ rawTheta4 k 0 = (r : ℂ) := by
  have hqR : ‖ellipticNome k‖ < 1 := by
    rw [Real.norm_of_nonneg (ellipticNome_pos k).le]; exact ellipticNome_lt_one hk0 hk1
  have hq_norm : ‖(ellipticNome k : ℂ)‖ < 1 := by rw [Complex.norm_real]; exact hqR
  have hprod : ∏' n : ℕ, (1 - (ellipticNome k : ℂ) ^ (2 * n + 1)) ≠ 0 :=
    tprod_one_sub_pow_odd_ne_zero hq_norm
  have hreal : (∏' n : ℕ, (1 - (ellipticNome k : ℂ) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1)) : ℝ) : ℂ) := by
    rw [ofReal_tprod_eq (multipliable_one_sub_pow_odd hqR)]
    refine tprod_congr fun n ↦ by push_cast; rfl
  have hr_ne : (∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  refine ⟨(∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1))) ^ 2, sq_pos_of_ne_zero hr_ne, ?_⟩
  rw [rawTheta4_def, thetaW_zero, mul_one]
  change qTheta ((ellipticNome k : ℂ) ^ 2) (ellipticNome k : ℂ) = _
  rw [qTheta_sq_self hq_norm, hreal]; push_cast; rfl

private lemma rawTheta2_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta2 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := rawTheta2_zero_pos_real hk0 hk1; rw [h]
  exact Complex.ofReal_ne_zero.2 hr.ne'

private lemma rawTheta3_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta3 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := rawTheta3_zero_pos_real hk0 hk1; rw [h]
  exact Complex.ofReal_ne_zero.2 hr.ne'

private lemma rawTheta4_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta4 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := rawTheta4_zero_pos_real hk0 hk1; rw [h]
  exact Complex.ofReal_ne_zero.2 hr.ne'

private lemma qTheta_inv_arg {q w : ℂ} (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ mul_comm _ _
  rw [hprod, ← mul_assoc]; congr 1; field_simp [hw]; ring

private lemma qTheta_sq_mul_inv {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) (hnorm : ‖a ^ 2‖ < 1) :
    qTheta (a ^ 2) (a * w⁻¹) = qTheta (a ^ 2) (a * w) := by
  have haw : a * w ≠ 0 := mul_ne_zero ha hw
  have harg : a * w⁻¹ = a ^ 2 * (a * w)⁻¹ := by field_simp [ha, hw]
  rw [harg, qTheta_mul_left hnorm (pow_ne_zero 2 ha) (inv_ne_zero haw),
    qTheta_inv_arg haw, inv_inv]
  field_simp [ha, hw]

private lemma rawTheta1_neg (k : ℝ) (z : ℂ) : rawTheta1 k (-z) = -rawTheta1 k z := by
  rw [rawTheta1_def, rawTheta1_def, thetaW_neg, qTheta_inv_arg (thetaW_ne_zero k z)]
  have hexp : Complex.exp (-Complex.I * thetaU k (-z)) * -(thetaW k z)⁻¹ =
      -Complex.exp (-Complex.I * thetaU k z) := by
    rw [thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg, mul_neg, ← Complex.exp_add]
    congr 1; ring_nf
  calc Complex.I * Complex.exp (-Complex.I * thetaU k (-z)) *
        (-(thetaW k z)⁻¹ * qTheta (thetaS k) (thetaW k z))
      = Complex.I * (Complex.exp (-Complex.I * thetaU k (-z)) * -(thetaW k z)⁻¹) *
        qTheta (thetaS k) (thetaW k z) := by ring_nf
    _ = _ := by rw [hexp]; ring_nf

private lemma rawTheta3_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta3 k (-z) = rawTheta3 k z := by
  rw [rawTheta3_def, rawTheta3_def, thetaW_neg]
  have hsq : (-(ellipticNome k : ℂ)) ^ 2 = thetaS k := by simp [thetaS_def]
  rw [← hsq]
  exact qTheta_sq_mul_inv (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne'))
    (thetaW_ne_zero k z) (by rw [hsq]; exact norm_thetaS_lt_one hk0 hk1)

private lemma rawTheta4_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta4 k (-z) = rawTheta4 k z := by
  rw [rawTheta4_def, rawTheta4_def, thetaW_neg]
  exact qTheta_sq_mul_inv (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')
    (thetaW_ne_zero k z) (norm_thetaS_lt_one hk0 hk1)

private lemma thetaSn_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaSn k (-z) = -thetaSn k z := by
  rw [thetaSn_def, thetaSn_def, rawTheta1_neg, rawTheta4_neg hk0 hk1]; ring

private lemma thetaDn_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaDn k (-z) = thetaDn k z := by
  rw [thetaDn_def, thetaDn_def, rawTheta3_neg hk0 hk1, rawTheta4_neg hk0 hk1]

private lemma rawTheta4_ne_zero_of_abs_im_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) : rawTheta4 k z ≠ 0 := by
  refine qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) fun m hm ↦ ?_
  have hK : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have hK' : 0 < legendreK (complementaryModulus k) := legendreK_compl_pos_of_Ioo hk0 hk1
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  have hs : thetaS k ^ m =
      Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
    rw [thetaS_def, ← zpow_natCast, ← zpow_mul, hq, ← exp_intCast_mul]
    congr 1; push_cast; ring
  rw [hq, thetaW_def, thetaU_def, ← Complex.exp_add, hs] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hm
  have hre := congr_arg Complex.re hn
  have h2I : (2 * Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))).re =
      -(Real.pi * z.im / legendreK k) := by
    rw [show (2 : ℂ) * Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
        Complex.I * (((Real.pi / legendreK k : ℝ) : ℂ) * z) by push_cast; ring,
      Complex.I_mul_re, Complex.im_ofReal_mul]
    ring
  have h2piI : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re = 0 := by simp
  rw [Complex.add_re, Complex.add_re, h2I, h2piI, add_zero] at hre
  have hlhs : (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (legendreK k : ℂ)).re = -(Real.pi * legendreK (complementaryModulus k) / legendreK k) := by
    rw [show -(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ) =
      ((-(Real.pi * legendreK (complementaryModulus k) / legendreK k) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  have hrhs : (-2 * (m : ℂ) * (Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (legendreK k : ℂ)).re =
      -(2 * (m : ℝ) * Real.pi * legendreK (complementaryModulus k) / legendreK k) := by
    rw [show -2 * (m : ℂ) * (Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (legendreK k : ℂ) =
      ((-(2 * (m : ℝ) * Real.pi * legendreK (complementaryModulus k) / legendreK k) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  rw [hlhs, hrhs] at hre
  have him : z.im = (2 * ((m : ℝ) - 1) + 1) * legendreK (complementaryModulus k) := by
    field_simp [hK.ne', Real.pi_ne_zero] at hre; linear_combination -hre
  have habs_m : (1 : ℝ) ≤ |2 * ((m : ℝ) - 1) + 1| := by
    have h1 : (1 : ℤ) ≤ |2 * (m - 1) + 1| := by
      rcases le_or_gt 0 (m - 1) with hm0 | hm0
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast h1
  have hge : legendreK (complementaryModulus k) ≤ |z.im| := by
    rw [him, abs_mul, abs_of_pos hK']; nlinarith
  linarith

private lemma rawTheta2_ne_zero_of_abs_re_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.re| < legendreK k) : rawTheta2 k z ≠ 0 := by
  rw [rawTheta2_def]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) (fun m hm ↦ ?_)
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  have hs : thetaS k ^ m =
      Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
    rw [thetaS_def, ← zpow_natCast, ← zpow_mul, hq, ← exp_intCast_mul]
    congr 1; push_cast; ring
  rw [neg_thetaW_eq_qTheta_arg hk0 hk1, hs] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hmul := congr_arg (fun w : ℂ ↦ w * (legendreK k : ℂ) / ((Real.pi : ℂ) * Complex.I)) hn
  field_simp [hK, hpi, Complex.I_ne_zero] at hmul
  have hmul2 := congr_arg (fun w : ℂ ↦ -Complex.I * w) hmul
  have hz_eq : z = (2 * (n : ℂ) - 1) * (legendreK k : ℂ) +
      2 * (m : ℂ) * Complex.I * (legendreK (complementaryModulus k) : ℂ) := by
    linear_combination hmul2 + (z - (2 * (n : ℂ) - 1) * (legendreK k : ℂ)) * Complex.I_sq
  have hre := congr_arg Complex.re hz_eq
  simp only [add_re, mul_re, mul_im, sub_re, re_ofNat, im_ofNat, intCast_re, intCast_im,
    one_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
  have hK_pos : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have habs : 1 ≤ |2 * (n : ℝ) - 1| := by
    rcases le_or_gt n 0 with hn0 | hn1
    · have hn' : (n : ℝ) ≤ 0 := Int.cast_nonpos.2 hn0
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [abs_of_nonneg (by linarith)]; linarith
  have hge : legendreK k ≤ |z.re| := by
    rw [hre, abs_mul, abs_of_pos hK_pos]; nlinarith
  linarith

private lemma exp_neg_I_mul_thetaU_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    Complex.exp (-Complex.I * thetaU k (z + (legendreK k : ℂ))) =
      -Complex.I * Complex.exp (-Complex.I * thetaU k z) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hu : thetaU k (z + (legendreK k : ℂ)) = thetaU k z + (Real.pi : ℂ) / 2 := by
    rw [thetaU_def, thetaU_def]; field_simp [hK]
  rw [hu, mul_add, Complex.exp_add,
    show -Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero]
  linear_combination Complex.I_sq

private lemma thetaW_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaW k (z + (legendreK k : ℂ)) = -thetaW k z := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hu : thetaU k (z + (legendreK k : ℂ)) = thetaU k z + (Real.pi : ℂ) / 2 := by
    rw [thetaU_def, thetaU_def]; field_simp [hK]
  rw [thetaW_def, thetaW_def, hu, mul_add, Complex.exp_add,
    show 2 * Complex.I * ((Real.pi : ℂ) / 2) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]
  ring

private lemma rawTheta1_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta1 k (z + (legendreK k : ℂ)) = rawTheta2 k z := by
  rw [rawTheta1_def, rawTheta2_def, exp_neg_I_mul_thetaU_add_legendreK hk0 hk1,
    thetaW_add_legendreK hk0 hk1]
  have h1 : Complex.I * (-Complex.I * Complex.exp (-Complex.I * thetaU k z)) *
        qTheta (thetaS k) (-thetaW k z) =
      -(Complex.I ^ 2) * Complex.exp (-Complex.I * thetaU k z) *
        qTheta (thetaS k) (-thetaW k z) := by ring
  rw [h1, Complex.I_sq]; ring

private lemma rawTheta3_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta3 k (z + (legendreK k : ℂ)) = rawTheta4 k z := by
  rw [rawTheta3_def, rawTheta4_def, thetaW_add_legendreK hk0 hk1]; congr 1; ring

private lemma rawTheta4_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta4 k (z + (legendreK k : ℂ)) = rawTheta3 k z := by
  rw [rawTheta4_def, rawTheta3_def, thetaW_add_legendreK hk0 hk1]; congr 1; ring

private def halfNome (k : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
    (2 * (legendreK k : ℂ)))

private lemma halfNome_def (k : ℝ) :
    halfNome k = Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (2 * (legendreK k : ℂ))) := rfl

private lemma halfNome_ne_zero (k : ℝ) : halfNome k ≠ 0 := by
  rw [halfNome_def]; exact Complex.exp_ne_zero _

private def thetaKappa (k : ℝ) : ℂ :=
  halfNome k * (rawTheta2 k 0 / rawTheta3 k 0) ^ 2

private lemma thetaKappa_def (k : ℝ) :
    thetaKappa k = halfNome k * (rawTheta2 k 0 / rawTheta3 k 0) ^ 2 := rfl

private lemma thetaKappa_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    thetaKappa k ≠ 0 := by
  rw [thetaKappa_def]
  exact mul_ne_zero (halfNome_ne_zero k)
    (pow_ne_zero 2 (div_ne_zero (rawTheta2_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1)))

private lemma thetaKappa_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < (thetaKappa k).re ∧ (thetaKappa k).im = 0 := by
  obtain ⟨r2, hr2_pos, hr2⟩ := rawTheta2_zero_pos_real hk0 hk1
  obtain ⟨r3, hr3_pos, hr3⟩ := rawTheta3_zero_pos_real hk0 hk1
  have hhn_pos : 0 < Real.exp (-Real.pi * legendreK (complementaryModulus k) /
      (2 * legendreK k)) := Real.exp_pos _
  have hhn_eq : halfNome k =
      ((Real.exp (-Real.pi * legendreK (complementaryModulus k) /
        (2 * legendreK k)) : ℝ) : ℂ) := by
    rw [halfNome_def, Complex.ofReal_exp]; push_cast; rfl
  rw [thetaKappa_def, hhn_eq, hr2, hr3]
  norm_cast
  exact ⟨mul_pos hhn_pos (sq_pos_of_pos (div_pos hr2_pos hr3_pos)), rfl⟩

private lemma exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    Complex.exp (-Complex.I *
        thetaU k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ))) =
      (halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  rw [halfNome_def, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; rw [thetaU_def, thetaU_def]; field_simp [hK]
  calc -(Complex.I * (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)))
      = (legendreK (complementaryModulus k) : ℂ) + -(Complex.I * z) := by
          linear_combination -(legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma thetaW_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaW k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (ellipticNome k : ℂ) * thetaW k z := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  rw [thetaW_def, thetaW_def, hq, ← Complex.exp_add]
  congr 1; rw [thetaU_def, thetaU_def]; field_simp [hK]
  calc Complex.I * (z + Complex.I * (legendreK (complementaryModulus k) : ℂ))
      = -(legendreK (complementaryModulus k) : ℂ) + Complex.I * z := by
          linear_combination (legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma rawTheta1_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta1 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.I * (halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) * rawTheta4 k z := by
  rw [rawTheta1_def, rawTheta4_def, exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1,
    thetaW_add_I_mul_legendreK_compl hk0 hk1]; ring

private lemma rawTheta2_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta2 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) * rawTheta3 k z := by
  rw [rawTheta2_def, rawTheta3_def, exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1,
    thetaW_add_I_mul_legendreK_compl hk0 hk1]; congr 2; ring

private lemma rawTheta4_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta4 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * thetaU k z) * rawTheta1 k z := by
  have hs0 : thetaS k ≠ 0 := by
    rw [thetaS_def]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')
  rw [rawTheta4_def, rawTheta1_def, thetaW_add_I_mul_legendreK_compl hk0 hk1]
  have harg : (ellipticNome k : ℂ) * ((ellipticNome k : ℂ) * thetaW k z) =
      thetaS k * thetaW k z := by rw [thetaS_def]; ring
  rw [harg, qTheta_mul_left (norm_thetaS_lt_one hk0 hk1) hs0 (thetaW_ne_zero k z),
    thetaW_def, ← Complex.exp_neg]
  have hexp : Complex.exp (-(2 * Complex.I * thetaU k z)) =
      Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  have hc := Complex.I_sq
  linear_combination -(Complex.exp (-Complex.I * thetaU k z) *
    Complex.exp (-Complex.I * thetaU k z) *
    qTheta (thetaS k) (Complex.exp (2 * Complex.I * thetaU k z))) * hc

private lemma thetaSn_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz1 : rawTheta1 k z ≠ 0) :
    thetaSn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (thetaKappa k * thetaSn k z)⁻¹ := by
  have hexp : Complex.exp (-Complex.I * thetaU k z) ≠ 0 := Complex.exp_ne_zero _
  rw [thetaSn_def, thetaSn_def, thetaKappa_def,
    rawTheta1_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
  field_simp [hz1, hexp, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1, halfNome_ne_zero k]

private lemma thetaCn_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz1 : rawTheta1 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaCn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -Complex.I * thetaDn k z / (thetaKappa k * thetaSn k z) := by
  have hexp : Complex.exp (-Complex.I * thetaU k z) ≠ 0 := Complex.exp_ne_zero _
  rw [thetaCn_def, thetaDn_def, thetaSn_def, thetaKappa_def,
    rawTheta2_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
  field_simp [hz1, hz4, hexp, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1, halfNome_ne_zero k]
  ring_nf; rw [Complex.I_sq]; ring

private lemma thetaSn_sq_add_thetaCn_sq_shift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz1 : rawTheta1 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaSn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) ^ 2 +
      thetaCn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) ^ 2 =
      (1 - thetaDn k z ^ 2) / (thetaKappa k * thetaSn k z) ^ 2 := by
  rw [thetaSn_add_I_mul_legendreK_compl hk0 hk1 hz1,
    thetaCn_add_I_mul_legendreK_compl hk0 hk1 hz1 hz4]
  have hsn : thetaSn k z ≠ 0 := by
    rw [thetaSn_def]
    exact mul_ne_zero
      (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
      (div_ne_zero hz1 hz4)
  field_simp [thetaKappa_ne_zero hk0 hk1, hsn]
  linear_combination (thetaDn k z ^ 2) * Complex.I_sq

private lemma isOpen_strip (k : ℝ) :
    IsOpen {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma convex_strip (k : ℝ) :
    Convex ℝ {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, real_smul, add_im, mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero] at hx hy ⊢
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * legendreK (complementaryModulus k) + b * legendreK (complementaryModulus k) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp only [add_zero] at hab; subst hab; simpa using hx
        · exact add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
    _ = legendreK (complementaryModulus k) := by
      linear_combination legendreK (complementaryModulus k) * hab

private lemma differentiableOn_thetaSn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (thetaSn k) {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro w hw
  rw [show thetaSn k = fun u ↦ (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k u / rawTheta4 k u)
    from funext (thetaSn_def k)]
  exact (((differentiable_rawTheta1 hk0 hk1 w).div (differentiable_rawTheta4 hk0 hk1 w)
    (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hw)).const_mul _).differentiableWithinAt

private lemma differentiableOn_thetaDn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (thetaDn k) {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro w hw
  rw [show thetaDn k = fun u ↦ (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k u / rawTheta4 k u)
    from funext (thetaDn_def k)]
  exact (((differentiable_rawTheta3 hk0 hk1 w).div (differentiable_rawTheta4 hk0 hk1 w)
    (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hw)).const_mul _).differentiableWithinAt

private lemma thetaDn_sq_add_thetaKappa_sq_mul_thetaSn_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {z : ℂ} (hz : |z.im| < legendreK (complementaryModulus k)) :
    thetaDn k z ^ 2 + thetaKappa k ^ 2 * thetaSn k z ^ 2 = 1 := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have habs : |k| = k := abs_of_pos hk0
  have hK' : 0 < legendreK (complementaryModulus k) := legendreK_compl_pos_of_Ioo hk0 hk1
  let U : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < legendreK (complementaryModulus k)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hp0 : ((legendreK (complementaryModulus k) / 2 : ℝ) : ℂ) * Complex.I ∈ U := by
    simp only [U, mem_ofPred_eq, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
      add_zero]
    exact ⟨half_pos hK', half_lt_self hK'⟩
  have hU_eq : ∀ w ∈ U, thetaDn k w ^ 2 + thetaKappa k ^ 2 * thetaSn k w ^ 2 = 1 := by
    intro w ⟨hw0, hw1⟩
    let u : ℂ := -w
    have hu_im : |u.im| < legendreK (complementaryModulus k) := by
      simp only [u, neg_im, abs_neg, abs_of_pos hw0]; exact hw1
    have hu4 : rawTheta4 k u ≠ 0 := rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hu_im
    have hshift_im : |(u + Complex.I * (legendreK (complementaryModulus k) : ℂ)).im| <
        legendreK (complementaryModulus k) := by
      have him : (u + Complex.I * (legendreK (complementaryModulus k) : ℂ)).im =
          legendreK (complementaryModulus k) - w.im := by
        simp only [u, add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
      rw [him, abs_of_pos (sub_pos.2 hw1)]; linarith
    have hu1 : rawTheta1 k u ≠ 0 := by
      intro h1u
      have h4s : rawTheta4 k (u + Complex.I * (legendreK (complementaryModulus k) : ℂ)) = 0 := by
        rw [rawTheta4_add_I_mul_legendreK_compl hk0 hk1, h1u, mul_zero]
      exact rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hshift_im h4s
    have hpyth := complexJacobiSn_sq_add_complexJacobiCn_sq hk_sq
      (z := u + Complex.I * (legendreK (complementaryModulus k) : ℂ)) hshift_im
    rw [complexJacobiSn_eq_thetaSn hk_sq hk0.ne', complexJacobiCn_eq_thetaCn hk_sq hk0.ne', habs,
      thetaSn_sq_add_thetaCn_sq_shift hk0 hk1 hu1 hu4] at hpyth
    have hsn_u : thetaSn k u ≠ 0 := by
      rw [thetaSn_def]
      exact mul_ne_zero
        (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
        (div_ne_zero hu1 hu4)
    have hmul : (1 - thetaDn k u ^ 2) = (thetaKappa k * thetaSn k u) ^ 2 :=
      (div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero (thetaKappa_ne_zero hk0 hk1) hsn_u))).1 hpyth
    rw [thetaSn_neg hk0 hk1 w, thetaDn_neg hk0 hk1 w] at hmul
    linear_combination -hmul
  have hLHS_an : AnalyticOnNhd ℂ (fun w ↦ thetaDn k w ^ 2 + thetaKappa k ^ 2 * thetaSn k w ^ 2)
      {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
    intro w hw
    exact (((differentiableOn_thetaDn_strip hk0 hk1).analyticAt
      ((isOpen_strip k).mem_nhds hw)).pow 2).add
      (analyticAt_const.mul (((differentiableOn_thetaSn_strip hk0 hk1).analyticAt
        ((isOpen_strip k).mem_nhds hw)).pow 2))
  have hp0_strip : ((legendreK (complementaryModulus k) / 2 : ℝ) : ℂ) * Complex.I ∈
      {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
    have h := hp0; simp only [U, mem_ofPred_eq] at h ⊢; rw [abs_of_pos h.1]; exact h.2
  have hfreq : ∃ᶠ w in 𝓝[≠] (((legendreK (complementaryModulus k) / 2 : ℝ) : ℂ) * Complex.I),
      thetaDn k w ^ 2 + thetaKappa k ^ 2 * thetaSn k w ^ 2 = 1 :=
    Filter.Eventually.frequently
      (Filter.mem_of_superset (nhdsWithin_le_nhds (hU_open.mem_nhds hp0)) fun w hw ↦ hU_eq w hw)
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_strip k).isPreconnected hp0_strip hfreq hz

private lemma thetaSn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz3 : rawTheta3 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaSn k (z + (legendreK k : ℂ)) = thetaCn k z / thetaDn k z := by
  rw [thetaSn_def, thetaCn_def, thetaDn_def,
    rawTheta1_add_legendreK hk0 hk1, rawTheta4_add_legendreK hk0 hk1]
  field_simp [hz3, hz4, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]

private lemma thetaDn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz3 : rawTheta3 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaDn k (z + (legendreK k : ℂ)) =
      (rawTheta4 k 0 / rawTheta3 k 0) ^ 2 / thetaDn k z := by
  rw [thetaDn_def, thetaDn_def,
    rawTheta3_add_legendreK hk0 hk1, rawTheta4_add_legendreK hk0 hk1]
  field_simp [hz3, hz4, rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]

private lemma deriv_thetaSn_zero_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < (deriv (thetaSn k) 0).re ∧ (deriv (thetaSn k) 0).im = 0 := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have hK_pos : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK_pos.ne'
  have hd_q : HasDerivAt (fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z))
      (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 *
        (1 / (2 * (legendreK k : ℂ)))) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ z / (2 * (legendreK k : ℂ)))
        (1 / (2 * (legendreK k : ℂ))) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 * (legendreK k : ℂ))
    have hq0 : HasDerivAt
        (fun z : ℂ ↦ qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I * z)))
        (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2)
        (0 / (2 * (legendreK k : ℂ))) := by
      simpa only [zero_div] using hasDerivAt_qTheta_exp_zero hq
    have hc : HasDerivAt (fun z : ℂ ↦ qTheta (thetaS k)
        (Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ))))))
        (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 *
          (1 / (2 * (legendreK k : ℂ)))) 0 := by
      simpa [Function.comp_def] using hq0.comp (0 : ℂ) hlin
    have heq : (fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z)) =
        fun z : ℂ ↦ qTheta (thetaS k)
          (Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ))))) :=
      funext fun z ↦ by rw [thetaW_eq_qTheta_arg]
    rwa [heq]
  have hd_pre : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.I * Complex.exp (-Complex.I * thetaU k z)) 0 := by
    have hu : (fun z : ℂ ↦ Complex.I * Complex.exp (-Complex.I * thetaU k z)) =
        fun z : ℂ ↦
          Complex.I * Complex.exp (-Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))) :=
      funext fun z ↦ by rw [thetaU_def]
    rw [hu]; fun_prop
  have hd_r1 : HasDerivAt (rawTheta1 k)
      (Complex.I * (-(2 * Real.pi * Complex.I) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 *
        (1 / (2 * (legendreK k : ℂ))))) 0 := by
    have hm := hd_pre.hasDerivAt.mul hd_q
    change HasDerivAt (fun z : ℂ ↦
        (Complex.I * Complex.exp (-Complex.I * thetaU k z)) *
          qTheta (thetaS k) (thetaW k z)) _ 0 at hm
    rw [thetaW_zero, qTheta_one, mul_zero, zero_add] at hm
    have h0 : Complex.I * Complex.exp (-Complex.I * thetaU k 0) = Complex.I := by simp [thetaU_def]
    rw [h0] at hm
    have heq : rawTheta1 k = fun z : ℂ ↦
        (Complex.I * Complex.exp (-Complex.I * thetaU k z)) * qTheta (thetaS k) (thetaW k z) :=
      funext fun z ↦ rawTheta1_def k z
    rwa [heq]
  have hd_div := hd_r1.div (differentiable_rawTheta4 hk0 hk1 0).hasDerivAt
    (rawTheta4_zero_ne_zero hk0 hk1)
  rw [rawTheta1_zero, zero_mul, sub_zero] at hd_div
  have hd_sn := hd_div.const_mul (rawTheta3 k 0 / rawTheta2 k 0)
  change HasDerivAt (fun z : ℂ ↦
      (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k z / rawTheta4 k z)) _ 0 at hd_sn
  have heq_sn : thetaSn k = fun z : ℂ ↦
      (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k z / rawTheta4 k z) :=
    funext fun z ↦ thetaSn_def k z
  rw [← heq_sn] at hd_sn
  rw [hd_sn.deriv]
  obtain ⟨r2, hr2_pos, hr2⟩ := rawTheta2_zero_pos_real hk0 hk1
  obtain ⟨r3, hr3_pos, hr3⟩ := rawTheta3_zero_pos_real hk0 hk1
  obtain ⟨r4, hr4_pos, hr4⟩ := rawTheta4_zero_pos_real hk0 hk1
  have hqR : ‖ellipticNome k ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact pow_lt_one₀ (ellipticNome_pos k).le (ellipticNome_lt_one hk0 hk1) two_ne_zero
  have hprod_c : ∏' n : ℕ, (1 - thetaS k ^ (n + 1)) ≠ 0 :=
    tprod_one_sub_pow_ne_zero hq
  have hmR : Multipliable fun n : ℕ ↦ 1 - (ellipticNome k ^ 2) ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hqR (1 : ℝ)
  have hprod_eq : (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) =
      ((∏' n : ℕ, (1 - (ellipticNome k ^ 2) ^ (n + 1)) : ℝ) : ℂ) := by
    rw [thetaS_def, ofReal_tprod_eq hmR]
    refine tprod_congr fun n ↦ by push_cast; rfl
  have hprod_r_ne : (∏' n : ℕ, (1 - (ellipticNome k ^ 2) ^ (n + 1))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hprod_eq; exact hprod_c hprod_eq
  have hI_simp : Complex.I * (-(2 * Real.pi * Complex.I) *
      (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 * (1 / (2 * (legendreK k : ℂ)))) =
      (Real.pi : ℂ) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 / (legendreK k : ℂ) := by
    have h1 : Complex.I * (-(2 * Real.pi * Complex.I) *
          (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 * (1 / (2 * (legendreK k : ℂ)))) =
        -(Complex.I ^ 2) * (Real.pi : ℂ) * (∏' n : ℕ, (1 - thetaS k ^ (n + 1))) ^ 2 /
          (legendreK k : ℂ) := by
      field_simp [hK]
    rw [h1, Complex.I_sq]; ring
  rw [hI_simp, hprod_eq, hr2, hr3, hr4]
  norm_cast
  exact ⟨mul_pos (div_pos hr3_pos hr2_pos)
    (div_pos (mul_pos (div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hprod_r_ne)) hK_pos) hr4_pos)
      (sq_pos_of_pos hr4_pos)), rfl⟩

/-! ### Public definitions and theorems -/

/-- Unnormalized quadratic parameter `κ(k) ^ 2` appearing in the theta-product differential
system for `k ^ 2 < 1` (later shown to equal `k ^ 2`). -/
def jacobiQuadParam (k : ℝ) : ℝ :=
  if k ^ 2 < 1 then if k = 0 then 0 else (thetaKappa |k|).re ^ 2 else 0

/-- Derivative scale `c(k) = sn'(0, k)` of the theta-product construction for `k ^ 2 < 1`
(later shown to equal `1`). -/
def jacobiDerivScale (k : ℝ) : ℝ :=
  if k ^ 2 < 1 then if k = 0 then 1 else (deriv (thetaSn |k|) 0).re else 1

/-- Positivity of `jacobiQuadParam k` for `0 < k ^ 2 < 1`. -/
theorem jacobiQuadParam_pos {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    0 < jacobiQuadParam k := by
  have ha0 : 0 < |k| := abs_pos.2 hk0
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
  simp only [jacobiQuadParam, hk, hk0, ↓reduceIte]
  exact sq_pos_of_pos (thetaKappa_pos ha0 ha1).1

/-- Positivity of `jacobiDerivScale k` for `k ^ 2 < 1`. -/
theorem jacobiDerivScale_pos {k : ℝ} (hk : k ^ 2 < 1) :
    0 < jacobiDerivScale k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [jacobiDerivScale]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    simp only [jacobiDerivScale, hk, hk0, ↓reduceIte]
    exact (deriv_thetaSn_zero_pos ha0 ha1).1

/-- Derivative of `complexJacobiSn k` at `0` equals `(jacobiDerivScale k : ℂ)` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiSn_zero {k : ℝ} (hk : k ^ 2 < 1) :
    HasDerivAt (complexJacobiSn k) (jacobiDerivScale k : ℂ) 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [show complexJacobiSn 0 = Complex.sin from funext complexJacobiSn_zero_modulus]
    simpa [jacobiDerivScale] using Complex.hasDerivAt_sin (0 : ℂ)
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hK' : 0 < legendreK (complementaryModulus k) :=
      legendreK_pos (complementaryModulus_sq_lt_one hk0)
    have hd : HasDerivAt (complexJacobiSn k) (deriv (complexJacobiSn k) 0) 0 :=
      ((differentiableOn_complexJacobiSn_strip hk).differentiableAt
        ((isOpen_strip k).mem_nhds (by simpa using hK'))).hasDerivAt
    have heq_fn : complexJacobiSn k = thetaSn |k| :=
      funext (complexJacobiSn_eq_thetaSn hk hk0)
    have hderiv_eq : deriv (complexJacobiSn k) 0 = (jacobiDerivScale k : ℂ) := by
      rw [heq_fn]
      simp only [jacobiDerivScale, hk, hk0, ↓reduceIte]
      exact Complex.ext rfl (by simp [(deriv_thetaSn_zero_pos ha0 ha1).2])
    rwa [hderiv_eq] at hd

/-- Unnormalized quadratic identity `dn(z, k)^2 + jacobiQuadParam k * sn(z, k)^2 = 1` on the
strip `{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k z ^ 2 + (jacobiQuadParam k : ℂ) * complexJacobiSn k z ^ 2 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [jacobiQuadParam]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    simp only [jacobiQuadParam, hk, hk0, ↓reduceIte, Complex.ofReal_pow]
    have hkap : ((thetaKappa |k|).re : ℂ) = thetaKappa |k| :=
      Complex.ext rfl (thetaKappa_pos ha0 ha1).2.symm
    rw [hkap, complexJacobiDn_eq_thetaDn hk hk0, complexJacobiSn_eq_thetaSn hk hk0]
    exact thetaDn_sq_add_thetaKappa_sq_mul_thetaSn_sq ha0 ha1 hz'

/-- Quarter-period evaluation `complexJacobiSn k (legendreK k) = 1` for `k ^ 2 < 1`. -/
theorem complexJacobiSn_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    complexJacobiSn k (legendreK k : ℂ) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have h0 : (legendreK k : ℂ) = 0 + (legendreK |k| : ℂ) := by rw [legendreK_abs]; ring
    rw [complexJacobiSn_eq_thetaSn hk hk0, h0,
      thetaSn_add_legendreK ha0 ha1 (rawTheta3_zero_ne_zero ha0 ha1)
        (rawTheta4_zero_ne_zero ha0 ha1)]
    have hcn0 : thetaCn |k| 0 = 1 := by
      rw [thetaCn_def]
      field_simp [rawTheta2_zero_ne_zero ha0 ha1, rawTheta4_zero_ne_zero ha0 ha1]
    have hdn0 : thetaDn |k| 0 = 1 := by
      rw [thetaDn_def]
      field_simp [rawTheta3_zero_ne_zero ha0 ha1, rawTheta4_zero_ne_zero ha0 ha1]
    rw [hcn0, hdn0, div_one]

/-- Positivity and reality of `complexJacobiDn k (legendreK k)` for `k ^ 2 < 1`. -/
theorem complexJacobiDn_legendreK_re_pos {k : ℝ} (hk : k ^ 2 < 1) :
    0 < (complexJacobiDn k (legendreK k : ℂ)).re ∧
      (complexJacobiDn k (legendreK k : ℂ)).im = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have h0 : (legendreK k : ℂ) = 0 + (legendreK |k| : ℂ) := by rw [legendreK_abs]; ring
    rw [complexJacobiDn_eq_thetaDn hk hk0, h0,
      thetaDn_add_legendreK ha0 ha1 (rawTheta3_zero_ne_zero ha0 ha1)
        (rawTheta4_zero_ne_zero ha0 ha1)]
    have hdn0 : thetaDn |k| 0 = 1 := by
      rw [thetaDn_def]
      field_simp [rawTheta3_zero_ne_zero ha0 ha1, rawTheta4_zero_ne_zero ha0 ha1]
    rw [hdn0, div_one]
    obtain ⟨r3, hr3_pos, hr3⟩ := rawTheta3_zero_pos_real ha0 ha1
    obtain ⟨r4, hr4_pos, hr4⟩ := rawTheta4_zero_pos_real ha0 ha1
    rw [hr3, hr4]; norm_cast; exact ⟨sq_pos_of_pos (div_pos hr4_pos hr3_pos), rfl⟩

/-- Non-vanishing of `complexJacobiCn k z` on the central rectangle
`{|z.re| < legendreK k, |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiCn_ne_zero_of_abs_re_lt_of_abs_im_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {z : ℂ} (hre : |z.re| < legendreK k) (him : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiCn k z ≠ 0 := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  rw [complexJacobiCn_eq_thetaCn hk_sq hk0.ne', abs_of_pos hk0, thetaCn_def]
  exact mul_ne_zero
    (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
    (div_ne_zero (rawTheta2_ne_zero_of_abs_re_lt hk0 hk1 hre)
      (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 him))

/-- Half-imaginary-period limit `(1 / complexJacobiCn k (I * y)).re → 0` as
`y → (legendreK (complementaryModulus k))⁻` for `0 < k < 1`. -/
theorem complexJacobiSn_I_mul_tendsto_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Tendsto (fun y : ℝ ↦ (1 / complexJacobiCn k (Complex.I * (y : ℂ))).re)
      (𝓝[Iio (legendreK (complementaryModulus k))] (legendreK (complementaryModulus k)))
      (𝓝 0) := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hK : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have hK' : 0 < legendreK (complementaryModulus k) := legendreK_compl_pos_of_Ioo hk0 hk1
  let g : ℝ → ℝ := fun y ↦
    ((rawTheta2 k 0 / rawTheta4 k 0) *
      (rawTheta4 k (Complex.I * (y : ℂ)) / rawTheta2 k (Complex.I * (y : ℂ)))).re
  have hg_cont : Continuous g := by
    have harg : Continuous fun y : ℝ ↦ Complex.I * (y : ℂ) :=
      continuous_const.mul Complex.continuous_ofReal
    have h2_ne : ∀ y : ℝ, rawTheta2 k (Complex.I * (y : ℂ)) ≠ 0 := fun y ↦
      rawTheta2_ne_zero_of_abs_re_lt hk0 hk1 (by simpa using hK)
    exact Complex.continuous_re.comp (continuous_const.mul
      (((differentiable_rawTheta4 hk0 hk1).continuous.comp harg).div
        ((differentiable_rawTheta2 hk0 hk1).continuous.comp harg) h2_ne))
  have hg_val : g (legendreK (complementaryModulus k)) = 0 := by
    dsimp only [g]
    have h0 : Complex.I * ((legendreK (complementaryModulus k) : ℝ) : ℂ) =
        0 + Complex.I * (legendreK (complementaryModulus k) : ℂ) := (zero_add _).symm
    rw [h0, rawTheta4_add_I_mul_legendreK_compl hk0 hk1, rawTheta1_zero]; simp
  have hg_tend : Tendsto g
      (𝓝[Iio (legendreK (complementaryModulus k))] (legendreK (complementaryModulus k)))
      (𝓝 0) := by
    rw [← hg_val]; exact hg_cont.continuousAt.continuousWithinAt
  refine hg_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hK')] with y hy
  have h2_ne : rawTheta2 k (Complex.I * (y : ℂ)) ≠ 0 :=
    rawTheta2_ne_zero_of_abs_re_lt hk0 hk1 (by simpa using hK)
  have h4_ne : rawTheta4 k (Complex.I * (y : ℂ)) ≠ 0 :=
    rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 (by simpa using abs_lt.2 hy)
  dsimp only [g]
  congr 1
  rw [complexJacobiCn_eq_thetaCn hk_sq hk0.ne', abs_of_pos hk0, thetaCn_def]
  field_simp [h2_ne, h4_ne, rawTheta2_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]

end JacobiElliptic

end
