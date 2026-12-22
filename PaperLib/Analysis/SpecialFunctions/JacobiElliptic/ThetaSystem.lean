module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaIdentities

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex Elliptic Differential System of Theta-Product Jacobi Functions

For a real elliptic modulus `k : ℝ` with `k ^ 2 < 1`, this module proves the unnormalized
first-order complex differential system satisfied by `complexJacobiSn k`, `complexJacobiCn k`,
and `complexJacobiDn k` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`:

1. `JacobiElliptic.hasDerivAt_complexJacobiSn_scaled`:
   `(complexJacobiSn k)'(z) = (jacobiDerivScale k : ℂ) * complexJacobiCn k z * complexJacobiDn k z`.
2. `JacobiElliptic.hasDerivAt_complexJacobiCn_scaled`:
   `(complexJacobiCn k)'(z) = -(jacobiDerivScale k : ℂ) * complexJacobiSn k z *
     complexJacobiDn k z`.
3. `JacobiElliptic.hasDerivAt_complexJacobiDn_scaled`:
   `(complexJacobiDn k)'(z) = -(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
     complexJacobiSn k z * complexJacobiCn k z`.

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.3 (elliptic differential system via Liouville's theorem).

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

private lemma thetaS_ne_zero (k : ℝ) : thetaS k ≠ 0 := by
  rw [thetaS_def]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')

private lemma thetaW_ne_zero (k : ℝ) (z : ℂ) : thetaW k z ≠ 0 := by
  rw [thetaW_def]; exact Complex.exp_ne_zero _

private lemma thetaW_zero (k : ℝ) : thetaW k 0 = 1 := by simp [thetaW_def, thetaU_def]

private lemma thetaW_neg (k : ℝ) (z : ℂ) : thetaW k (-z) = (thetaW k z)⁻¹ := by
  rw [thetaW_def, thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg]; congr 1; ring

private lemma thetaW_eq_qTheta_arg (k : ℝ) (z : ℂ) :
    thetaW k z = Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ)))) := by
  rw [thetaW_def, thetaU_def]; congr 1; ring

private lemma ellipticNome_ofReal_eq_exp (k : ℝ) :
    (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
  rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl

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

private lemma rawTheta2_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta2 k 0 ≠ 0 := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have hprod : ∏' n : ℕ, (1 + thetaS k ^ (n + 1)) ≠ 0 := by
    simpa using tprod_one_sub_pow_mul_ne_zero hq (w := -1) fun n h ↦ by
      have h1 := norm_pow_lt_one hq (Nat.succ_ne_zero n)
      rw [mul_neg_one, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at h
      have hn : ‖thetaS k ^ (n + 1)‖ = 1 := by rw [← norm_neg, ← h, norm_one]
      linarith
  rw [rawTheta2_def, thetaU_def, thetaW_zero]
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [qTheta_neg_one hq]
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hprod)

private lemma rawTheta3_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta3 k 0 ≠ 0 := by
  have hq_norm : ‖-(ellipticNome k : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact ellipticNome_lt_one hk0 hk1
  have hsq : (-(ellipticNome k : ℂ)) ^ 2 = thetaS k := by simp [thetaS_def]
  rw [rawTheta3_def, thetaW_zero, mul_one, ← hsq, qTheta_sq_self hq_norm]
  exact pow_ne_zero 2 (tprod_one_sub_pow_odd_ne_zero hq_norm)

private lemma rawTheta4_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    rawTheta4 k 0 ≠ 0 := by
  have hq_norm : ‖(ellipticNome k : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact ellipticNome_lt_one hk0 hk1
  rw [rawTheta4_def, thetaW_zero, mul_one]
  change qTheta ((ellipticNome k : ℂ) ^ 2) (ellipticNome k : ℂ) ≠ 0
  rw [qTheta_sq_self hq_norm]
  exact pow_ne_zero 2 (tprod_one_sub_pow_odd_ne_zero hq_norm)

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

private lemma thetaCn_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaCn k (-z) = thetaCn k z := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h := complexJacobiCn_neg k z
  rwa [complexJacobiCn_eq_thetaCn hk_sq hk0.ne', complexJacobiCn_eq_thetaCn hk_sq hk0.ne',
    abs_of_pos hk0] at h

private lemma thetaDn_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaDn k (-z) = thetaDn k z := by
  rw [thetaDn_def, thetaDn_def, rawTheta3_neg hk0 hk1, rawTheta4_neg hk0 hk1]

private lemma rawTheta4_ne_zero_of_abs_im_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) : rawTheta4 k z ≠ 0 := by
  refine qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) fun m hm ↦ ?_
  have hK : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have hK' : 0 < legendreK (complementaryModulus k) := legendreK_compl_pos_of_Ioo hk0 hk1
  have hs : thetaS k ^ m =
      Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
    rw [thetaS_def, ← zpow_natCast, ← zpow_mul, ellipticNome_ofReal_eq_exp, ← exp_intCast_mul]
    congr 1; push_cast; ring
  rw [ellipticNome_ofReal_eq_exp, thetaW_def, thetaU_def, ← Complex.exp_add, hs] at hm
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

private lemma rawTheta2_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta2 k (z + (legendreK k : ℂ)) = -rawTheta1 k z := by
  rw [rawTheta2_def, rawTheta1_def, exp_neg_I_mul_thetaU_add_legendreK hk0 hk1,
    thetaW_add_legendreK hk0 hk1, neg_neg]
  ring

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
  rw [ellipticNome_ofReal_eq_exp, thetaW_def, thetaW_def, ← Complex.exp_add]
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

private lemma rawTheta3_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta3 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.exp (-Complex.I * thetaU k z) * rawTheta2 k z := by
  rw [rawTheta3_def, rawTheta2_def, thetaW_add_I_mul_legendreK_compl hk0 hk1]
  have harg : -(ellipticNome k : ℂ) * ((ellipticNome k : ℂ) * thetaW k z) =
      thetaS k * (-thetaW k z) := by rw [thetaS_def]; ring
  rw [harg, qTheta_mul_left (norm_thetaS_lt_one hk0 hk1) (thetaS_ne_zero k)
    (neg_ne_zero.2 (thetaW_ne_zero k z)), thetaW_def, inv_neg, ← Complex.exp_neg]
  have hexp : Complex.exp (-(2 * Complex.I * thetaU k z)) =
      Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma rawTheta4_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta4 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * thetaU k z) * rawTheta1 k z := by
  rw [rawTheta4_def, rawTheta1_def, thetaW_add_I_mul_legendreK_compl hk0 hk1]
  have harg : (ellipticNome k : ℂ) * ((ellipticNome k : ℂ) * thetaW k z) =
      thetaS k * thetaW k z := by rw [thetaS_def]; ring
  rw [harg, qTheta_mul_left (norm_thetaS_lt_one hk0 hk1) (thetaS_ne_zero k) (thetaW_ne_zero k z),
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

private lemma thetaDn_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz1 : rawTheta1 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaDn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -Complex.I * thetaCn k z / thetaSn k z := by
  have hexp : Complex.exp (-Complex.I * thetaU k z) ≠ 0 := Complex.exp_ne_zero _
  rw [thetaDn_def, thetaCn_def, thetaSn_def,
    rawTheta3_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
  field_simp [hz1, hz4, hexp, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]
  ring_nf; rw [Complex.I_sq]; ring

private lemma isOpen_strip (k : ℝ) :
    IsOpen {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma differentiableOn_thetaSn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (thetaSn k) {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro w hw
  rw [show thetaSn k = fun u ↦ (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k u / rawTheta4 k u)
    from funext (thetaSn_def k)]
  exact (((differentiable_rawTheta1 hk0 hk1 w).div (differentiable_rawTheta4 hk0 hk1 w)
    (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hw)).const_mul _).differentiableWithinAt

private lemma differentiableOn_thetaCn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (thetaCn k) {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro w hw
  rw [show thetaCn k = fun u ↦ (rawTheta4 k 0 / rawTheta2 k 0) * (rawTheta2 k u / rawTheta4 k u)
    from funext (thetaCn_def k)]
  exact (((differentiable_rawTheta2 hk0 hk1 w).div (differentiable_rawTheta4 hk0 hk1 w)
    (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hw)).const_mul _).differentiableWithinAt

private lemma differentiableOn_thetaDn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (thetaDn k) {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
  intro w hw
  rw [show thetaDn k = fun u ↦ (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k u / rawTheta4 k u)
    from funext (thetaDn_def k)]
  exact (((differentiable_rawTheta3 hk0 hk1 w).div (differentiable_rawTheta4 hk0 hk1 w)
    (rawTheta4_ne_zero_of_abs_im_lt hk0 hk1 hw)).const_mul _).differentiableWithinAt

private lemma thetaSn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz3 : rawTheta3 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaSn k (z + (legendreK k : ℂ)) = thetaCn k z / thetaDn k z := by
  rw [thetaSn_def, thetaCn_def, thetaDn_def,
    rawTheta1_add_legendreK hk0 hk1, rawTheta4_add_legendreK hk0 hk1]
  field_simp [hz3, hz4, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]

private lemma thetaCn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz3 : rawTheta3 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaCn k (z + (legendreK k : ℂ)) =
      -(rawTheta4 k 0 / rawTheta3 k 0) ^ 2 * (thetaSn k z / thetaDn k z) := by
  rw [thetaCn_def, thetaSn_def, thetaDn_def,
    rawTheta2_add_legendreK hk0 hk1, rawTheta4_add_legendreK hk0 hk1]
  field_simp [hz3, hz4, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]

private lemma thetaSn_even_about_K {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz3 : rawTheta3 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaSn k ((legendreK k : ℂ) - z) = thetaSn k ((legendreK k : ℂ) + z) := by
  have hz3' : rawTheta3 k (-z) ≠ 0 := by rwa [rawTheta3_neg hk0 hk1]
  have hz4' : rawTheta4 k (-z) ≠ 0 := by rwa [rawTheta4_neg hk0 hk1]
  have h1 : (legendreK k : ℂ) - z = -z + (legendreK k : ℂ) := by ring
  have h2 : (legendreK k : ℂ) + z = z + (legendreK k : ℂ) := by ring
  rw [h1, h2, thetaSn_add_legendreK hk0 hk1 hz3' hz4', thetaSn_add_legendreK hk0 hk1 hz3 hz4,
    thetaCn_neg hk0 hk1, thetaDn_neg hk0 hk1]

private lemma rawTheta1_eq_zero_imp_lattice {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : rawTheta1 k z = 0) :
    ∃ n m : ℤ, z = 2 * (n : ℂ) * (legendreK k : ℂ) +
      2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ)) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  rw [rawTheta1_def] at hz
  have hq0 : qTheta (thetaS k) (thetaW k z) = 0 := by
    rcases mul_eq_zero.1 hz with h1 | h2
    · exact False.elim ((mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) h1)
    · exact h2
  by_contra hnot
  refine qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) (fun m hm ↦ ?_) hq0
  have hs : thetaS k ^ m =
      Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
    rw [thetaS_def, ← zpow_natCast, ← zpow_mul, ellipticNome_ofReal_eq_exp, ← exp_intCast_mul]
    congr 1; push_cast; ring
  rw [thetaW_def, thetaU_def, hs] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hm
  refine hnot ⟨n, m, ?_⟩
  have hmul := congr_arg (fun w : ℂ ↦ w * (legendreK k : ℂ) / ((Real.pi : ℂ) * Complex.I)) hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hK, hpi, Complex.I_ne_zero] at hmul
  have hmul2 := congr_arg (fun w : ℂ ↦ -Complex.I * w) hmul
  linear_combination hmul2 + (z - 2 * (n : ℂ) * (legendreK k : ℂ)) * Complex.I_sq

private lemma deriv_thetaSn_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    deriv (thetaSn k) 0 ≠ 0 := by
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hd := hasDerivAt_complexJacobiSn_zero hk_sq
  have heq : complexJacobiSn k = thetaSn k := by
    funext z
    rw [complexJacobiSn_eq_thetaSn hk_sq hk0.ne', abs_of_pos hk0]
  rw [heq] at hd
  rw [hd.deriv]
  exact Complex.ofReal_ne_zero.2 (jacobiDerivScale_pos hk_sq).ne'

private lemma period_iterate_mul {f : ℂ → ℂ} {P c : ℂ} (hc : c ≠ 0)
    (hstep : ∀ w : ℂ, f (w + P) = c * f w) (n : ℤ) (w : ℂ) :
    f (w + (n : ℂ) * P) = c ^ n * f w := by
  revert w
  refine Int.induction_on n (fun w ↦ by simp) (fun n ih w ↦ ?_) (fun n ih w ↦ ?_)
  · have h1 : w + ((n + 1 : ℤ) : ℂ) * P = (w + (n : ℂ) * P) + P := by push_cast; ring
    have ih' : f (w + (n : ℂ) * P) = c ^ (n : ℤ) * f w := by simpa using ih w
    rw [h1, hstep, ih', zpow_add_one₀ hc]; ring
  · have hsub : ∀ u : ℂ, f (u - P) = c⁻¹ * f u := fun u ↦ by
      have h := hstep (u - P); rw [sub_add_cancel] at h
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have h1 : w + ((-n - 1 : ℤ) : ℂ) * P = (w + ((-n : ℤ) : ℂ) * P) - P := by push_cast; ring
    have ih' : f (w + ((-n : ℤ) : ℂ) * P) = c ^ (-n : ℤ) * f w := by simpa using ih w
    rw [h1, hsub, ih', zpow_sub_one₀ hc]; ring

private lemma period_iterate {f : ℂ → ℂ} {P : ℂ}
    (hstep : ∀ w : ℂ, f (w + P) = f w) (n : ℤ) (w : ℂ) :
    f (w + (n : ℂ) * P) = f w := by
  simpa using period_iterate_mul (one_ne_zero : (1 : ℂ) ≠ 0)
    (fun u ↦ by rw [one_mul]; exact hstep u) n w

private lemma dense_ne_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne0 : ∃ z₀ : ℂ, f z₀ ≠ 0) : Dense {w : ℂ | f w ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨w₀, hw₀⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  rcases (hf.analyticAt w₀).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · obtain ⟨z₀, hz₀⟩ := hne0
    have h0_all : AnalyticOnNhd ℂ f univ := fun x _ ↦ hf.analyticAt x
    exact hz₀ (h0_all.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_univ (mem_univ w₀)
      (h0.filter_mono nhdsWithin_le_nhds).frequently (mem_univ z₀))
  · obtain ⟨w₁, hw₁_ne, hw₁_U⟩ := (hne.and (nhdsWithin_le_nhds (hU.mem_nhds hw₀))).exists
    have hmem : w₁ ∈ U ∩ {w : ℂ | f w ≠ 0} := ⟨hw₁_U, hw₁_ne⟩
    rw [hdisj] at hmem; exact Set.notMem_empty w₁ hmem

private lemma eqOn_open_of_dense {U S : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U)
    (hdense : Dense S) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : EqOn f g (U ∩ S)) : EqOn f g U := by
  intro z hz
  by_contra hne
  have hsub_ne : f z - g z ≠ 0 := sub_ne_zero.2 hne
  have hcont : ContinuousAt (fun w ↦ f w - g w) z :=
    (hf.continuousAt (hU.mem_nhds hz)).sub (hg.continuousAt (hU.mem_nhds hz))
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hsub_ne))
  obtain ⟨w, hw⟩ := hdense.inter_open_nonempty (W ∩ U) (hW_open.inter hU) ⟨z, hzW, hz⟩
  exact hW_sub hw.1.1 (sub_eq_zero.2 (heq ⟨hw.1.2, hw.2⟩))

private lemma isBounded_of_two_periods {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {G : ℂ → ℂ}
    (hG_cont : Continuous G) (hperK : ∀ w : ℂ, G (w + 2 * (legendreK k : ℂ)) = G w)
    (hperI : ∀ w : ℂ,
      G (w + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) = G w) :
    Bornology.IsBounded (range G) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ)
    (2 * legendreK k + 2 * legendreK (complementaryModulus k))).exists_bound_of_continuousOn
    hG_cont.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hK_pos : 0 < 2 * legendreK k := mul_pos two_pos (legendreK_pos_of_Ioo hk0 hk1)
  have hK'_pos : 0 < 2 * legendreK (complementaryModulus k) :=
    mul_pos two_pos (legendreK_compl_pos_of_Ioo hk0 hk1)
  set n : ℤ := ⌊w.re / (2 * legendreK k)⌋
  set m : ℤ := ⌊w.im / (2 * legendreK (complementaryModulus k))⌋
  set u : ℂ := w - (n : ℂ) * (2 * (legendreK k : ℂ)) -
    (m : ℂ) * (2 * Complex.I * (legendreK (complementaryModulus k) : ℂ))
  have hu_ball : u ∈ closedBall (0 : ℂ)
      (2 * legendreK k + 2 * legendreK (complementaryModulus k)) := by
    rw [mem_closedBall, dist_zero_right]
    have hre : u.re = w.re - (n : ℝ) * (2 * legendreK k) := by simp [u, sub_re, mul_re]
    have him : u.im = w.im - (m : ℝ) * (2 * legendreK (complementaryModulus k)) := by
      simp [u, sub_im, mul_im]
    have hre_nonneg : 0 ≤ u.re := by
      have h := (le_div_iff₀ hK_pos).1 (Int.floor_le (w.re / (2 * legendreK k))); linarith
    have hre_lt : u.re ≤ 2 * legendreK k := by
      have h := (div_lt_iff₀ hK_pos).1 (Int.lt_floor_add_one (w.re / (2 * legendreK k))); linarith
    have him_nonneg : 0 ≤ u.im := by
      have h := (le_div_iff₀ hK'_pos).1
        (Int.floor_le (w.im / (2 * legendreK (complementaryModulus k)))); linarith
    have him_lt : u.im ≤ 2 * legendreK (complementaryModulus k) := by
      have h := (div_lt_iff₀ hK'_pos).1
        (Int.lt_floor_add_one (w.im / (2 * legendreK (complementaryModulus k)))); linarith
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ = u.re + u.im := by rw [abs_of_nonneg hre_nonneg, abs_of_nonneg him_nonneg]
      _ ≤ 2 * legendreK k + 2 * legendreK (complementaryModulus k) := add_le_add hre_lt him_lt
  have hw_eq : w = (u + (n : ℂ) * (2 * (legendreK k : ℂ))) +
      (m : ℂ) * (2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) := by
    dsimp only [u]; ring
  rw [hw_eq, period_iterate hperI m, period_iterate hperK n]
  exact hC u hu_ball

private lemma deriv_thetaSn_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    deriv (thetaSn k) z = deriv (thetaSn k) 0 * thetaCn k z * thetaDn k z := by
  let K : ℂ := (legendreK k : ℂ)
  let K' : ℂ := (legendreK (complementaryModulus k) : ℂ)
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have habs : |k| = k := abs_of_pos hk0
  have hK_pos : 0 < legendreK k := legendreK_pos_of_Ioo hk0 hk1
  have hK'_pos : 0 < legendreK (complementaryModulus k) := legendreK_compl_pos_of_Ioo hk0 hk1
  have h4_open : IsOpen {w : ℂ | rawTheta4 k w ≠ 0} :=
    isOpen_ne.preimage (differentiable_rawTheta4 hk0 hk1).continuous
  have hSn_diffOn : DifferentiableOn ℂ (thetaSn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaSn k = fun u ↦ (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k u / rawTheta4 k u)
      from funext (thetaSn_def k)]
    exact fun w hw ↦ (((differentiable_rawTheta1 hk0 hk1 w).div
      (differentiable_rawTheta4 hk0 hk1 w) hw).const_mul _).differentiableWithinAt
  have hCn_diffOn : DifferentiableOn ℂ (thetaCn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaCn k = fun u ↦ (rawTheta4 k 0 / rawTheta2 k 0) * (rawTheta2 k u / rawTheta4 k u)
      from funext (thetaCn_def k)]
    exact fun w hw ↦ (((differentiable_rawTheta2 hk0 hk1 w).div
      (differentiable_rawTheta4 hk0 hk1 w) hw).const_mul _).differentiableWithinAt
  have hDn_diffOn : DifferentiableOn ℂ (thetaDn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaDn k = fun u ↦ (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k u / rawTheta4 k u)
      from funext (thetaDn_def k)]
    exact fun w hw ↦ (((differentiable_rawTheta3 hk0 hk1 w).div
      (differentiable_rawTheta4 hk0 hk1 w) hw).const_mul _).differentiableWithinAt
  have hdSn_diffOn : DifferentiableOn ℂ (deriv (thetaSn k)) {w : ℂ | rawTheta4 k w ≠ 0} :=
    (hSn_diffOn.analyticOnNhd h4_open).deriv.differentiableOn
  let F : ℂ → ℂ := fun w ↦ deriv (thetaSn k) w / (thetaCn k w * thetaDn k w)
  have hF_diffOn : DifferentiableOn ℂ F
      {w : ℂ | rawTheta2 k w ≠ 0 ∧ rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0} := by
    intro w ⟨hw2, hw3, hw4⟩
    have hcn_ne : thetaCn k w ≠ 0 := by
      rw [thetaCn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta2_zero_ne_zero hk0 hk1)) (div_ne_zero hw2 hw4)
    have hdn_ne : thetaDn k w ≠ 0 := by
      rw [thetaDn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta3_zero_ne_zero hk0 hk1)) (div_ne_zero hw3 hw4)
    exact ((hdSn_diffOn w hw4).div ((hCn_diffOn w hw4).mul (hDn_diffOn w hw4))
      (mul_ne_zero hcn_ne hdn_ne)).mono fun _ h ↦ h.2.2
  have hF_halfI : ∀ u : ℂ, rawTheta1 k u ≠ 0 → rawTheta2 k u ≠ 0 →
      rawTheta3 k u ≠ 0 → rawTheta4 k u ≠ 0 → F (u + Complex.I * K') = F u := by
    intro u hu1 hu2 hu3 hu4
    have hu4_mem : {w : ℂ | rawTheta4 k w ≠ 0} ∈ 𝓝 u := h4_open.mem_nhds hu4
    have hev : (fun v ↦ (thetaKappa k * thetaSn k v)⁻¹) =ᶠ[𝓝 u]
        (fun v ↦ thetaSn k (v + Complex.I * K')) := by
      filter_upwards [(isOpen_ne.preimage (differentiable_rawTheta1 hk0 hk1).continuous).mem_nhds
        hu1] with v hv1
      exact (thetaSn_add_I_mul_legendreK_compl hk0 hk1 hv1).symm
    have hd_lhs : HasDerivAt (fun v ↦ thetaSn k (v + Complex.I * K'))
        (deriv (thetaSn k) (u + Complex.I * K')) u := by
      have h4s : rawTheta4 k (u + Complex.I * K') ≠ 0 := by
        dsimp only [K']; rw [rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) hu1
      have hc := (hSn_diffOn.differentiableAt (h4_open.mem_nhds h4s)).hasDerivAt.comp u
        ((hasDerivAt_id u).add_const (Complex.I * K'))
      simpa [Function.comp_def] using hc
    have hsn_ne : thetaSn k u ≠ 0 := by
      rw [thetaSn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1)
        (rawTheta2_zero_ne_zero hk0 hk1)) (div_ne_zero hu1 hu4)
    have hks_ne : thetaKappa k * thetaSn k u ≠ 0 :=
      mul_ne_zero (thetaKappa_ne_zero hk0 hk1) hsn_ne
    have hd_rhs : HasDerivAt (fun v ↦ (thetaKappa k * thetaSn k v)⁻¹)
        (-(thetaKappa k * deriv (thetaSn k) u) * ((thetaKappa k * thetaSn k u) ^ 2)⁻¹) u :=
      ((hSn_diffOn.differentiableAt hu4_mem).hasDerivAt.const_mul (thetaKappa k)).inv hks_ne
    have hderiv_eq : deriv (thetaSn k) (u + Complex.I * K') =
        -(thetaKappa k * deriv (thetaSn k) u) * ((thetaKappa k * thetaSn k u) ^ 2)⁻¹ :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev.symm)
    have hcn_s := thetaCn_add_I_mul_legendreK_compl hk0 hk1 hu1 hu4
    have hdn_s := thetaDn_add_I_mul_legendreK_compl hk0 hk1 hu1 hu4
    have hcn_ne : thetaCn k u ≠ 0 := by
      rw [thetaCn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta2_zero_ne_zero hk0 hk1)) (div_ne_zero hu2 hu4)
    have hdn_ne : thetaDn k u ≠ 0 := by
      rw [thetaDn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta3_zero_ne_zero hk0 hk1)) (div_ne_zero hu3 hu4)
    have hkap := thetaKappa_ne_zero hk0 hk1
    dsimp only [F, K'] at *
    rw [hderiv_eq, hcn_s, hdn_s]
    field_simp [hkap, hsn_ne, hcn_ne, hdn_ne]
    ring_nf; rw [Complex.I_sq]; ring
  have h1_lat : ∀ n m : ℤ,
      rawTheta2 k (2 * (n : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K')) ≠ 0 ∧
      rawTheta3 k (2 * (n : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K')) ≠ 0 ∧
      rawTheta4 k (2 * (n : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K')) ≠ 0 := by
    intro n m
    set u₀ : ℂ := 2 * (n : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K')
    refine ⟨?_, ?_, ?_⟩
    · intro h2
      have h1 : rawTheta1 k (u₀ + K) = 0 := by
        dsimp only [K]; rw [rawTheta1_add_legendreK hk0 hk1]; exact h2
      obtain ⟨n', m', hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
      have hre := congr_arg Complex.re (hlat.symm.trans (by dsimp only [u₀]))
      simp only [K, K', add_re, mul_re, mul_im, re_ofNat, im_ofNat, intCast_re, intCast_im,
        ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero,
        zero_add, one_mul] at hre
      have hmul : (2 * (n' : ℝ)) * legendreK k = (2 * (n : ℝ) + 1) * legendreK k := by linarith
      have hint : (2 * (n' : ℝ)) = 2 * (n : ℝ) + 1 := mul_right_cancel₀ hK_pos.ne' hmul
      norm_cast at hint; omega
    · intro h3
      have h4 : rawTheta4 k (u₀ + K) = 0 := by
        dsimp only [K]; rw [rawTheta4_add_legendreK hk0 hk1]; exact h3
      have h1 : rawTheta1 k (u₀ + K + Complex.I * K') = 0 := by
        dsimp only [K']; rw [rawTheta1_add_I_mul_legendreK_compl hk0 hk1, h4, mul_zero]
      obtain ⟨n', m', hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
      have hre := congr_arg Complex.re (hlat.symm.trans (by dsimp only [u₀]))
      simp only [K, K', add_re, mul_re, mul_im, re_ofNat, im_ofNat, intCast_re, intCast_im,
        ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero,
        zero_add, one_mul] at hre
      have hmul : (2 * (n' : ℝ)) * legendreK k = (2 * (n : ℝ) + 1) * legendreK k := by linarith
      have hint : (2 * (n' : ℝ)) = 2 * (n : ℝ) + 1 := mul_right_cancel₀ hK_pos.ne' hmul
      norm_cast at hint; omega
    · intro h4
      have h1 : rawTheta1 k (u₀ + Complex.I * K') = 0 := by
        dsimp only [K']; rw [rawTheta1_add_I_mul_legendreK_compl hk0 hk1, h4, mul_zero]
      obtain ⟨n', m', hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
      have him := congr_arg Complex.im (hlat.symm.trans (by dsimp only [u₀]))
      simp only [K, K', add_im, mul_im, mul_re, re_ofNat, im_ofNat, intCast_re, intCast_im,
        ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero,
        zero_add, one_mul] at him
      have hmul : (2 * (m' : ℝ)) * legendreK (complementaryModulus k) =
          (2 * (m : ℝ) + 1) * legendreK (complementaryModulus k) := by linarith
      have hint : (2 * (m' : ℝ)) = 2 * (m : ℝ) + 1 := mul_right_cancel₀ hK'_pos.ne' hmul
      norm_cast at hint; omega
  have hperK_sn : ∀ w : ℂ, thetaSn k (w + 2 * K) = -thetaSn k w := fun w ↦ by
    have h := complexJacobiSn_add_two_mul_legendreK k w
    rwa [complexJacobiSn_eq_thetaSn hk_sq hk0.ne',
      complexJacobiSn_eq_thetaSn hk_sq hk0.ne', habs] at h
  have hperK_cn : ∀ w : ℂ, thetaCn k (w + 2 * K) = -thetaCn k w := fun w ↦ by
    have h := complexJacobiCn_add_two_mul_legendreK hk_sq w
    rwa [complexJacobiCn_eq_thetaCn hk_sq hk0.ne',
      complexJacobiCn_eq_thetaCn hk_sq hk0.ne', habs] at h
  have hperK_dn : ∀ w : ℂ, thetaDn k (w + 2 * K) = thetaDn k w := fun w ↦ by
    have h := complexJacobiDn_add_two_mul_legendreK k w
    rwa [complexJacobiDn_eq_thetaDn hk_sq hk0.ne',
      complexJacobiDn_eq_thetaDn hk_sq hk0.ne', habs] at h
  have hperI_sn : ∀ w : ℂ, thetaSn k (w + 2 * Complex.I * K') = thetaSn k w := fun w ↦ by
    have h := complexJacobiSn_add_two_mul_I_mul_legendreK_compl hk0.ne' hk_sq w
    rwa [complexJacobiSn_eq_thetaSn hk_sq hk0.ne',
      complexJacobiSn_eq_thetaSn hk_sq hk0.ne', habs] at h
  have hperI_cn : ∀ w : ℂ, thetaCn k (w + 2 * Complex.I * K') = -thetaCn k w := fun w ↦ by
    have h := complexJacobiCn_add_two_mul_I_mul_legendreK_compl hk0.ne' hk_sq w
    rwa [complexJacobiCn_eq_thetaCn hk_sq hk0.ne',
      complexJacobiCn_eq_thetaCn hk_sq hk0.ne', habs] at h
  have hperI_dn : ∀ w : ℂ, thetaDn k (w + 2 * Complex.I * K') = -thetaDn k w := fun w ↦ by
    have h := complexJacobiDn_add_two_mul_I_mul_legendreK_compl hk0.ne' hk_sq w
    rwa [complexJacobiDn_eq_thetaDn hk_sq hk0.ne',
      complexJacobiDn_eq_thetaDn hk_sq hk0.ne', habs] at h
  let H2 : ℂ → ℂ := fun w ↦
    if rawTheta2 k w = 0 then
      dslope (deriv (thetaSn k)) w w / (dslope (thetaCn k) w w * thetaDn k w)
    else F w
  have hH2_diff : DifferentiableOn ℂ H2
      {w : ℂ | rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0} := by
    intro w₀ ⟨hw3, hw4⟩
    by_cases hw2 : rawTheta2 k w₀ = 0
    · have hw1_plus : rawTheta1 k (w₀ + K) = 0 := by
        dsimp only [K]; rw [rawTheta1_add_legendreK hk0 hk1]; exact hw2
      obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 hw1_plus
      set u₀ : ℂ := 2 * (n : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K')
      have hw₀_eq2 : w₀ = (u₀ - 2 * K) + K := by
        have h1 : w₀ = u₀ - K := eq_sub_of_add_eq hlat
        rw [h1]; ring
      have hu₀_sub2 : u₀ - 2 * K =
          2 * ((n - 1 : ℤ) : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K') := by
        push_cast; ring
      obtain ⟨_, hu₀_3, hu₀_4⟩ := h1_lat (n - 1) m
      rw [← hu₀_sub2] at hu₀_3 hu₀_4
      have hw₄_mem : {w : ℂ | rawTheta4 k w ≠ 0} ∈ 𝓝 w₀ := h4_open.mem_nhds hw4
      have hd1_dsn : DifferentiableAt ℂ (dslope (deriv (thetaSn k)) w₀) w₀ :=
        ((Complex.differentiableOn_dslope hw₄_mem).2 hdSn_diffOn).differentiableAt hw₄_mem
      have hd1_cn : DifferentiableAt ℂ (dslope (thetaCn k) w₀) w₀ :=
        ((Complex.differentiableOn_dslope hw₄_mem).2 hCn_diffOn).differentiableAt hw₄_mem
      have hdn_ne : thetaDn k w₀ ≠ 0 := by
        rw [thetaDn_def]
        exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
          (rawTheta3_zero_ne_zero hk0 hk1)) (div_ne_zero hw3 hw4)
      have hred_sn : ∀ v : ℂ, thetaSn k (w₀ + v) =
          (-1 : ℂ) ^ (n - 1) * thetaSn k (K + v) := fun v ↦ by
        have heq : w₀ + v = ((K + v) + ((n - 1 : ℤ) : ℂ) * (2 * K)) +
            (m : ℂ) * (2 * Complex.I * K') := by
          rw [hw₀_eq2, hu₀_sub2]; ring
        rw [heq, period_iterate hperI_sn m,
          period_iterate_mul (f := thetaSn k) (by norm_num : (-1 : ℂ) ≠ 0)
            (fun u ↦ by rw [hperK_sn]; ring) (n - 1)]
      have hred_cn : ∀ v : ℂ, thetaCn k (w₀ + v) =
          (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (n - 1) * thetaCn k (K + v)) := fun v ↦ by
        have heq : w₀ + v = ((K + v) + ((n - 1 : ℤ) : ℂ) * (2 * K)) +
            (m : ℂ) * (2 * Complex.I * K') := by
          rw [hw₀_eq2, hu₀_sub2]; ring
        rw [heq, period_iterate_mul (f := thetaCn k) (by norm_num : (-1 : ℂ) ≠ 0)
            (fun u ↦ by rw [hperI_cn]; ring) m,
          period_iterate_mul (f := thetaCn k) (by norm_num : (-1 : ℂ) ≠ 0)
            (fun u ↦ by rw [hperK_cn]; ring) (n - 1)]
      have hderiv_sn_w₀ : deriv (thetaSn k) w₀ = 0 := by
        have hshift_even : ∀ᶠ h in 𝓝 (0 : ℂ),
            thetaSn k (w₀ + h) = thetaSn k (w₀ - h) := by
          have hu_open : IsOpen {h : ℂ | rawTheta3 k h ≠ 0 ∧ rawTheta4 k h ≠ 0} :=
            (isOpen_ne.preimage (differentiable_rawTheta3 hk0 hk1).continuous).inter h4_open
          have h0_mem : (0 : ℂ) ∈ {h : ℂ | rawTheta3 k h ≠ 0 ∧ rawTheta4 k h ≠ 0} :=
            ⟨rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1⟩
          filter_upwards [hu_open.mem_nhds h0_mem] with h ⟨h3h, h4h⟩
          rw [sub_eq_add_neg, hred_sn (-h), hred_sn h]
          dsimp only [K]
          rw [← sub_eq_add_neg, thetaSn_even_about_K hk0 hk1 h3h h4h]
        have hd_lhs : HasDerivAt (fun h ↦ thetaSn k (w₀ - h)) (-deriv (thetaSn k) w₀) 0 := by
          have hd0 : HasDerivAt (thetaSn k) (deriv (thetaSn k) w₀) (w₀ - 0) := by
            simpa only [sub_zero] using (hSn_diffOn.differentiableAt hw₄_mem).hasDerivAt
          have hc := hd0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_sub w₀)
          simpa [Function.comp_def] using hc
        have hd_rhs : HasDerivAt (fun h ↦ thetaSn k (w₀ + h)) (deriv (thetaSn k) w₀) 0 := by
          have hd0 : HasDerivAt (thetaSn k) (deriv (thetaSn k) w₀) (w₀ + 0) := by
            simpa only [add_zero] using (hSn_diffOn.differentiableAt hw₄_mem).hasDerivAt
          have hc := hd0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add w₀)
          simpa [Function.comp_def] using hc
        have heq_d := hd_lhs.unique
          (hd_rhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hshift_even))
        linear_combination -heq_d / 2
      have hcn_w₀ : thetaCn k w₀ = 0 := by simp [thetaCn_def, hw2]
      have hdslope_cn_ne : dslope (thetaCn k) w₀ w₀ ≠ 0 := by
        rw [dslope_same]
        have hcn_shift : ∀ᶠ v in 𝓝 (0 : ℂ),
            (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (n - 1) *
              (-(rawTheta4 k 0 / rawTheta3 k 0) ^ 2 * (thetaSn k v / thetaDn k v))) =
            thetaCn k (w₀ + v) := by
          have hu_open : IsOpen {v : ℂ | rawTheta3 k v ≠ 0 ∧ rawTheta4 k v ≠ 0} :=
            (isOpen_ne.preimage (differentiable_rawTheta3 hk0 hk1).continuous).inter h4_open
          filter_upwards [hu_open.mem_nhds
            ⟨rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1⟩] with v ⟨hv3, hv4⟩
          rw [hred_cn v, add_comm K v]
          congr 2
          exact (thetaCn_add_legendreK hk0 hk1 hv3 hv4).symm
        have hd_lhs : HasDerivAt (fun v ↦ thetaCn k (w₀ + v)) (deriv (thetaCn k) w₀) 0 := by
          have hd0 : HasDerivAt (thetaCn k) (deriv (thetaCn k) w₀) (w₀ + 0) := by
            simpa only [add_zero] using (hCn_diffOn.differentiableAt hw₄_mem).hasDerivAt
          have hc := hd0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add w₀)
          simpa [Function.comp_def] using hc
        have h0_mem : {w : ℂ | rawTheta4 k w ≠ 0} ∈ 𝓝 (0 : ℂ) :=
          h4_open.mem_nhds (rawTheta4_zero_ne_zero hk0 hk1)
        have hdn0_ne : thetaDn k 0 ≠ 0 := by
          rw [thetaDn_def]
          exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
            (rawTheta3_zero_ne_zero hk0 hk1))
            (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta4_zero_ne_zero hk0 hk1))
        have hsn0 : thetaSn k 0 = 0 := by simp [thetaSn_def, rawTheta1_zero]
        have hd_quot := ((hSn_diffOn.differentiableAt h0_mem).hasDerivAt.div
          (hDn_diffOn.differentiableAt h0_mem).hasDerivAt hdn0_ne).const_mul
          ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ (n - 1) * -(rawTheta4 k 0 / rawTheta3 k 0) ^ 2))
        simp only [Pi.div_apply] at hd_quot
        rw [hsn0, zero_mul, sub_zero] at hd_quot
        have heq_d := hd_lhs.unique
          (hd_quot.congr_of_eventuallyEq (Filter.Eventually.mono hcn_shift fun _ hv ↦
            by linear_combination -hv))
        rw [heq_d]
        exact mul_ne_zero
          (mul_ne_zero (zpow_ne_zero _ (by norm_num))
            (mul_ne_zero (zpow_ne_zero _ (by norm_num))
              (neg_ne_zero.2 (pow_ne_zero 2 (div_ne_zero
                (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1))))))
          (div_ne_zero (mul_ne_zero (deriv_thetaSn_zero_ne_zero hk0 hk1) hdn0_ne)
            (pow_ne_zero 2 hdn0_ne))
      let Q : ℂ → ℂ := fun w ↦
        dslope (deriv (thetaSn k)) w₀ w / (dslope (thetaCn k) w₀ w * thetaDn k w)
      have hQ_diff : DifferentiableAt ℂ Q w₀ :=
        hd1_dsn.div (hd1_cn.mul (hDn_diffOn.differentiableAt hw₄_mem))
          (mul_ne_zero hdslope_cn_ne hdn_ne)
      have hHQ : H2 =ᶠ[𝓝 w₀] Q := by
        have hw2_ev : ∀ᶠ w in 𝓝[≠] w₀, rawTheta2 k w ≠ 0 :=
          ((differentiable_rawTheta2 hk0 hk1).analyticAt
            w₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left
            (fun h0 ↦ by
              have h0_all : AnalyticOnNhd ℂ (rawTheta2 k) univ :=
                fun x _ ↦ (differentiable_rawTheta2 hk0 hk1).analyticAt x
              exact rawTheta2_zero_ne_zero hk0 hk1
                (h0_all.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
                  isPreconnected_univ (mem_univ w₀)
                  (h0.filter_mono nhdsWithin_le_nhds).frequently (mem_univ 0)))
        rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hw2_ev
        obtain ⟨U, hU_sub, hU_open, hw₀U⟩ := hw2_ev
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨U ∩ {w : ℂ | rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0},
          inter_mem (hU_open.mem_nhds hw₀U)
            (((isOpen_ne.preimage (differentiable_rawTheta3 hk0 hk1).continuous).inter
              h4_open).mem_nhds ⟨hw3, hw4⟩), fun w ⟨hwU, hw3', hw4'⟩ ↦ ?_⟩
        by_cases hw_eq : w = w₀
        · subst hw_eq; simp [H2, hw2, Q]
        · have hw2' : rawTheta2 k w ≠ 0 := hU_sub w hwU hw_eq
          have hwu₀ : w - w₀ ≠ 0 := sub_ne_zero.2 hw_eq
          have hcn_w : thetaCn k w ≠ 0 := by
            rw [thetaCn_def]
            exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
              (rawTheta2_zero_ne_zero hk0 hk1)) (div_ne_zero hw2' hw4')
          have hdn_w : thetaDn k w ≠ 0 := by
            rw [thetaDn_def]
            exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
              (rawTheta3_zero_ne_zero hk0 hk1)) (div_ne_zero hw3' hw4')
          simp only [H2, hw2', ↓reduceIte, F, Q,
            dslope_of_ne _ hw_eq, slope_def_field, hderiv_sn_w₀, hcn_w₀, sub_zero]
          field_simp [hwu₀, hcn_w, hdn_w]
      exact (hQ_diff.congr_of_eventuallyEq hHQ).differentiableWithinAt
    · have hw2_nhd : ∀ᶠ w in 𝓝 w₀, rawTheta2 k w ≠ 0 :=
        (differentiable_rawTheta2 hk0 hk1).continuous.continuousAt.eventually_ne hw2
      have hdom_nhd : {w : ℂ | rawTheta2 k w ≠ 0 ∧ rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0} ∈
          𝓝 w₀ :=
        inter_mem hw2_nhd (((isOpen_ne.preimage (differentiable_rawTheta3 hk0 hk1).continuous).inter
          h4_open).mem_nhds ⟨hw3, hw4⟩)
      exact ((hF_diffOn.differentiableAt hdom_nhd).congr_of_eventuallyEq
        (by filter_upwards [hw2_nhd] with w hw; simp [H2, hw])).differentiableWithinAt
  have hH2_open : IsOpen {w : ℂ | rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0} :=
    (isOpen_ne.preimage (differentiable_rawTheta3 hk0 hk1).continuous).inter h4_open
  let G : ℂ → ℂ := fun w ↦
    if rawTheta3 k w = 0 ∨ rawTheta4 k w = 0 then H2 (w - Complex.I * K') else H2 w
  have hG_diff : Differentiable ℂ G := by
    intro w₀
    by_cases h34 : rawTheta3 k w₀ = 0 ∨ rawTheta4 k w₀ = 0
    · set u₀ : ℂ := w₀ - Complex.I * K'
      have hu₀_add : u₀ + Complex.I * K' = w₀ := sub_add_cancel _ _
      have hu₀_dom : rawTheta3 k u₀ ≠ 0 ∧ rawTheta4 k u₀ ≠ 0 := by
        rcases h34 with h3 | h4
        · have h2 : rawTheta2 k u₀ = 0 := by
            have h := rawTheta3_add_I_mul_legendreK_compl hk0 hk1 u₀
            rw [hu₀_add, h3] at h
            exact (mul_eq_zero.1 h.symm).resolve_left (Complex.exp_ne_zero _)
          have h1 : rawTheta1 k (u₀ + K) = 0 := by
            dsimp only [K]; rw [rawTheta1_add_legendreK hk0 hk1]; exact h2
          obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
          refine ⟨?_, ?_⟩
          · intro h3u
            have h4u : rawTheta4 k (u₀ + K) = 0 := by
              dsimp only [K]; rw [rawTheta4_add_legendreK hk0 hk1]; exact h3u
            rw [hlat] at h4u
            exact (h1_lat n m).2.2 h4u
          · intro h4u
            have h3u : rawTheta3 k (u₀ + K) = 0 := by
              dsimp only [K]; rw [rawTheta3_add_legendreK hk0 hk1]; exact h4u
            rw [hlat] at h3u
            exact (h1_lat n m).2.1 h3u
        · have h1 : rawTheta1 k u₀ = 0 := by
            have h := rawTheta4_add_I_mul_legendreK_compl hk0 hk1 u₀
            rw [hu₀_add, h4] at h
            exact (mul_eq_zero.1 h.symm).resolve_left
              (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
          obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
          rw [hlat]
          exact ⟨(h1_lat n m).2.1, (h1_lat n m).2.2⟩
      have hshift_diff : DifferentiableAt ℂ (fun w ↦ H2 (w - Complex.I * K')) w₀ :=
        (hH2_diff.differentiableAt (hH2_open.mem_nhds hu₀_dom)).comp w₀
          (differentiableAt_id.sub (differentiableAt_const _))
      have hGH2 : G =ᶠ[𝓝 w₀] (fun w ↦ H2 (w - Complex.I * K')) := by
        have hdom_shift : {w : ℂ | rawTheta3 k (w - Complex.I * K') ≠ 0 ∧
            rawTheta4 k (w - Complex.I * K') ≠ 0} ∈ 𝓝 w₀ :=
          (hH2_open.preimage (continuous_id.sub continuous_const)).mem_nhds hu₀_dom
        filter_upwards [hdom_shift] with w ⟨hw3u, hw4u⟩
        by_cases hw34 : rawTheta3 k w = 0 ∨ rawTheta4 k w = 0
        · simp [G, hw34]
        · push Not at hw34
          simp only [G, hw34.1, hw34.2, or_self, ↓reduceIte]
          have hw1u : rawTheta1 k (w - Complex.I * K') ≠ 0 := by
            intro h1u
            have h4w : rawTheta4 k w = 0 := by
              have h := rawTheta4_add_I_mul_legendreK_compl hk0 hk1 (w - Complex.I * K')
              rw [sub_add_cancel] at h
              rw [h, h1u, mul_zero]
            exact hw34.2 h4w
          have hw2u : rawTheta2 k (w - Complex.I * K') ≠ 0 := by
            intro h2u
            have h3w : rawTheta3 k w = 0 := by
              have h := rawTheta3_add_I_mul_legendreK_compl hk0 hk1 (w - Complex.I * K')
              rw [sub_add_cancel] at h
              rw [h, h2u, mul_zero]
            exact hw34.1 h3w
          have hw2 : rawTheta2 k w ≠ 0 := by
            intro h2w
            have h3u : rawTheta3 k (w - Complex.I * K') = 0 := by
              have h := rawTheta2_add_I_mul_legendreK_compl hk0 hk1 (w - Complex.I * K')
              rw [sub_add_cancel, h2w] at h
              exact (mul_eq_zero.1 h.symm).resolve_left
                (mul_ne_zero (inv_ne_zero (halfNome_ne_zero k)) (Complex.exp_ne_zero _))
            exact hw3u h3u
          simp only [H2, hw2, hw2u, ↓reduceIte]
          have h := hF_halfI (w - Complex.I * K') hw1u hw2u hw3u hw4u
          rw [sub_add_cancel] at h
          exact h
      exact hshift_diff.congr_of_eventuallyEq hGH2
    · push Not at h34
      have h34_nhd : ∀ᶠ w in 𝓝 w₀, ¬(rawTheta3 k w = 0 ∨ rawTheta4 k w = 0) := by
        filter_upwards [hH2_open.mem_nhds h34] with w ⟨hw3, hw4⟩
        push Not; exact ⟨hw3, hw4⟩
      exact (hH2_diff.differentiableAt (hH2_open.mem_nhds h34)).congr_of_eventuallyEq
        (by filter_upwards [h34_nhd] with w hw; simp [G, hw])
  have hdense : Dense {w : ℂ | rawTheta2 k w ≠ 0 ∧ rawTheta3 k w ≠ 0 ∧ rawTheta4 k w ≠ 0} := by
    have hprod_diff : Differentiable ℂ (fun u : ℂ ↦
        rawTheta2 k u * rawTheta3 k u * rawTheta4 k u) :=
      ((differentiable_rawTheta2 hk0 hk1).mul (differentiable_rawTheta3 hk0 hk1)).mul
        (differentiable_rawTheta4 hk0 hk1)
    have hne0 : (fun u : ℂ ↦ rawTheta2 k u * rawTheta3 k u * rawTheta4 k u) 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rawTheta2_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1))
        (rawTheta4_zero_ne_zero hk0 hk1)
    refine (dense_ne_zero_of_differentiable hprod_diff ⟨0, hne0⟩).mono fun u hu ↦ ?_
    simp only [mem_ofPred_eq] at hu
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hu),
      right_ne_zero_of_mul (left_ne_zero_of_mul hu), right_ne_zero_of_mul hu⟩
  have hF_perK : ∀ w : ℂ, rawTheta2 k w ≠ 0 → rawTheta3 k w ≠ 0 → rawTheta4 k w ≠ 0 →
      F (w + 2 * K) = F w := by
    intro w hw2 hw3 hw4
    have hd_shift : deriv (thetaSn k) (w + 2 * K) = -deriv (thetaSn k) w := by
      have hw4_mem : {u : ℂ | rawTheta4 k u ≠ 0} ∈ 𝓝 w := h4_open.mem_nhds hw4
      have hw4' : rawTheta4 k (w + 2 * K) ≠ 0 := by
        intro h4'
        have h := hperK_sn w
        rw [thetaSn_def, thetaSn_def, h4', div_zero, mul_zero] at h
        have h1 : rawTheta1 k w = 0 := by
          have h0 := (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
            (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
          exact (div_eq_zero_iff.1 h0).resolve_right hw4
        obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
        have hlat' : w + 2 * K = 2 * ((n + 1 : ℤ) : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K') := by
          rw [hlat]; dsimp only [K, K']; push_cast; ring
        rw [hlat'] at h4'
        exact (h1_lat (n + 1) m).2.2 h4'
      have hd1 : HasDerivAt (fun u ↦ thetaSn k (u + 2 * K))
          (deriv (thetaSn k) (w + 2 * K)) w := by
        have hc := (hSn_diffOn.differentiableAt (h4_open.mem_nhds hw4')).hasDerivAt.comp w
          ((hasDerivAt_id w).add_const (2 * K))
        simpa [Function.comp_def] using hc
      have hd2 : HasDerivAt (fun u ↦ -thetaSn k u) (-deriv (thetaSn k) w) w :=
        (hSn_diffOn.differentiableAt hw4_mem).hasDerivAt.neg
      exact hd1.unique (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ hperK_sn u))
    dsimp only [F]; rw [hd_shift, hperK_cn, hperK_dn]; ring
  have hF_perI : ∀ w : ℂ, rawTheta2 k w ≠ 0 → rawTheta3 k w ≠ 0 → rawTheta4 k w ≠ 0 →
      F (w + 2 * Complex.I * K') = F w := by
    intro w hw2 hw3 hw4
    have hd_shift : deriv (thetaSn k) (w + 2 * Complex.I * K') = deriv (thetaSn k) w := by
      have hw4_mem : {u : ℂ | rawTheta4 k u ≠ 0} ∈ 𝓝 w := h4_open.mem_nhds hw4
      have hw4' : rawTheta4 k (w + 2 * Complex.I * K') ≠ 0 := by
        intro h4'
        have h := hperI_sn w
        rw [thetaSn_def, thetaSn_def, h4', div_zero, mul_zero] at h
        have h1 : rawTheta1 k w = 0 := by
          have h0 := (mul_eq_zero.1 h.symm).resolve_left
            (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
          exact (div_eq_zero_iff.1 h0).resolve_right hw4
        obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
        have hlat' : w + 2 * Complex.I * K' =
            2 * (n : ℂ) * K + 2 * ((m + 1 : ℤ) : ℂ) * (Complex.I * K') := by
          rw [hlat]; dsimp only [K, K']; push_cast; ring
        rw [hlat'] at h4'
        exact (h1_lat n (m + 1)).2.2 h4'
      have hd1 : HasDerivAt (fun u ↦ thetaSn k (u + 2 * Complex.I * K'))
          (deriv (thetaSn k) (w + 2 * Complex.I * K')) w := by
        have hc := (hSn_diffOn.differentiableAt (h4_open.mem_nhds hw4')).hasDerivAt.comp w
          ((hasDerivAt_id w).add_const (2 * Complex.I * K'))
        simpa [Function.comp_def] using hc
      exact hd1.unique ((hSn_diffOn.differentiableAt hw4_mem).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ hperI_sn u))
    dsimp only [F]; rw [hd_shift, hperI_cn, hperI_dn]; ring
  have hG_perK : ∀ w : ℂ, G (w + 2 * K) = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous (fun u ⟨hu2, hu3, hu4⟩ ↦ by
        have h2' : rawTheta2 k (u + 2 * K) ≠ 0 := by
          intro h2'; have h := hperK_cn u
          rw [thetaCn_def, thetaCn_def, h2', zero_div, mul_zero] at h
          have h0 := (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
            (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
          exact hu2 ((div_eq_zero_iff.1 h0).resolve_right hu4)
        have h3' : rawTheta3 k (u + 2 * K) ≠ 0 := by
          intro h3'; have h := hperK_dn u
          rw [thetaDn_def, thetaDn_def, h3', zero_div, mul_zero] at h
          have h0 := (mul_eq_zero.1 h.symm).resolve_left
            (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1))
          exact hu3 ((div_eq_zero_iff.1 h0).resolve_right hu4)
        have h4' : rawTheta4 k (u + 2 * K) ≠ 0 := by
          intro h4'; have h := hperK_sn u
          rw [thetaSn_def, thetaSn_def, h4', div_zero, mul_zero] at h
          have h1 : rawTheta1 k u = 0 := by
            have h0 := (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
              (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
            exact (div_eq_zero_iff.1 h0).resolve_right hu4
          obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
          have hlat' : u + 2 * K = 2 * ((n + 1 : ℤ) : ℂ) * K + 2 * (m : ℂ) * (Complex.I * K') := by
            rw [hlat]; dsimp only [K, K']; push_cast; ring
          rw [hlat'] at h4'
          exact (h1_lat (n + 1) m).2.2 h4'
        change G (u + 2 * K) = G u
        simp only [G, H2, hu2, hu3, hu4, h2', h3', h4', or_self, ↓reduceIte]
        exact hF_perK u hu2 hu3 hu4)) w
  have hG_perI : ∀ w : ℂ, G (w + 2 * Complex.I * K') = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous (fun u ⟨hu2, hu3, hu4⟩ ↦ by
        have h2' : rawTheta2 k (u + 2 * Complex.I * K') ≠ 0 := by
          intro h2'; have h := hperI_cn u
          rw [thetaCn_def, thetaCn_def, h2', zero_div, mul_zero] at h
          have h0 := (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
            (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
          exact hu2 ((div_eq_zero_iff.1 h0).resolve_right hu4)
        have h3' : rawTheta3 k (u + 2 * Complex.I * K') ≠ 0 := by
          intro h3'; have h := hperI_dn u
          rw [thetaDn_def, thetaDn_def, h3', zero_div, mul_zero] at h
          have h0 := (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left
            (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1))
          exact hu3 ((div_eq_zero_iff.1 h0).resolve_right hu4)
        have h4' : rawTheta4 k (u + 2 * Complex.I * K') ≠ 0 := by
          intro h4'; have h := hperI_sn u
          rw [thetaSn_def, thetaSn_def, h4', div_zero, mul_zero] at h
          have h1 : rawTheta1 k u = 0 := by
            have h0 := (mul_eq_zero.1 h.symm).resolve_left
              (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
            exact (div_eq_zero_iff.1 h0).resolve_right hu4
          obtain ⟨n, m, hlat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1
          have hlat' : u + 2 * Complex.I * K' =
              2 * (n : ℂ) * K + 2 * ((m + 1 : ℤ) : ℂ) * (Complex.I * K') := by
            rw [hlat]; dsimp only [K, K']; push_cast; ring
          rw [hlat'] at h4'
          exact (h1_lat n (m + 1)).2.2 h4'
        change G (u + 2 * Complex.I * K') = G u
        simp only [G, H2, hu2, hu3, hu4, h2', h3', h4', or_self, ↓reduceIte]
        exact hF_perI u hu2 hu3 hu4)) w
  have hG_bound : Bornology.IsBounded (range G) :=
    isBounded_of_two_periods hk0 hk1 hG_diff.continuous hG_perK hG_perI
  have hG_zero : G 0 = deriv (thetaSn k) 0 := by
    simp only [G, H2, rawTheta2_zero_ne_zero hk0 hk1, rawTheta3_zero_ne_zero hk0 hk1,
      rawTheta4_zero_ne_zero hk0 hk1, or_self, ↓reduceIte, F, thetaCn_def, thetaDn_def]
    field_simp [rawTheta2_zero_ne_zero hk0 hk1, rawTheta3_zero_ne_zero hk0 hk1,
      rawTheta4_zero_ne_zero hk0 hk1]
  have hG_eq : ∀ w : ℂ, G w = deriv (thetaSn k) 0 := fun w ↦ by
    rw [← hG_zero]; exact hG_diff.apply_eq_apply_of_bounded hG_bound w 0
  have hstrip_diff1 : DifferentiableOn ℂ (deriv (thetaSn k))
      {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
    ((differentiableOn_thetaSn_strip hk0 hk1).analyticOnNhd
      (isOpen_strip k)).deriv.differentiableOn
  have hstrip_diff2 : DifferentiableOn ℂ
      (fun w ↦ deriv (thetaSn k) 0 * thetaCn k w * thetaDn k w)
      {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
    ((differentiableOn_thetaCn_strip hk0 hk1).const_mul _).mul
      (differentiableOn_thetaDn_strip hk0 hk1)
  have heq_on : EqOn (deriv (thetaSn k))
      (fun w ↦ deriv (thetaSn k) 0 * thetaCn k w * thetaDn k w)
      {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
    refine eqOn_open_of_dense (isOpen_strip k) hdense
      hstrip_diff1.continuousOn hstrip_diff2.continuousOn ?_
    intro w ⟨_, hw2, hw3, hw4⟩
    have hGw := hG_eq w
    simp only [G, H2, hw2, hw3, hw4, or_self, ↓reduceIte, F] at hGw
    have hcn_w : thetaCn k w ≠ 0 := by
      rw [thetaCn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta2_zero_ne_zero hk0 hk1)) (div_ne_zero hw2 hw4)
    have hdn_w : thetaDn k w ≠ 0 := by
      rw [thetaDn_def]
      exact mul_ne_zero (div_ne_zero (rawTheta4_zero_ne_zero hk0 hk1)
        (rawTheta3_zero_ne_zero hk0 hk1)) (div_ne_zero hw3 hw4)
    exact (div_eq_iff (mul_ne_zero hcn_w hdn_w)).1 hGw |>.trans (by ring)
  exact heq_on hz

private lemma dense_strip_ne_zero_of_analyticOnNhd {k : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w : ℂ | |w.im| < legendreK (complementaryModulus k)})
    (h0 : f 0 ≠ 0) (hk : k ^ 2 < 1) (hk0 : k ≠ 0) :
    Dense {w : ℂ | |w.im| < legendreK (complementaryModulus k) → f w ≠ 0} := by
  have hk_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
  have hK' : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (by rw [complementaryModulus_sq hk.le]; linarith)
  have hconv : Convex ℝ {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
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
  rw [dense_iff_inter_open]
  intro V hV ⟨w₀, hw₀V⟩
  by_cases hw₀S : |w₀.im| < legendreK (complementaryModulus k)
  · by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    rcases (hf w₀ hw₀S).eventually_eq_zero_or_eventually_ne_zero with hz | hne'
    · exact h0 (hf.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        hconv.isPreconnected hw₀S (hz.filter_mono nhdsWithin_le_nhds).frequently
        (by simpa using hK'))
    · obtain ⟨w₁, hw₁_ne, hw₁_VU⟩ :=
        (hne'.and (nhdsWithin_le_nhds ((hV.inter (isOpen_strip k)).mem_nhds ⟨hw₀V, hw₀S⟩))).exists
      have hmem : w₁ ∈ V ∩ {w : ℂ | |w.im| < legendreK (complementaryModulus k) → f w ≠ 0} :=
        ⟨hw₁_VU.1, fun _ ↦ hw₁_ne⟩
      rw [hdisj] at hmem; exact Set.notMem_empty w₁ hmem
  · exact ⟨w₀, hw₀V, fun h ↦ False.elim (hw₀S h)⟩

/-! ### Public unnormalized complex differential system -/

/-- Unnormalized complex derivative of `complexJacobiSn k` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiSn_scaled {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiSn k)
      ((jacobiDerivScale k : ℂ) * complexJacobiCn k z * complexJacobiDn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : complexJacobiSn 0 = Complex.sin := funext complexJacobiSn_zero_modulus
    have hd_scale : (jacobiDerivScale 0 : ℂ) = 1 := by
      have hd1 := hasDerivAt_complexJacobiSn_zero hk
      rw [heq] at hd1
      exact hd1.unique (Complex.hasDerivAt_sin (0 : ℂ)) |>.trans (by simp)
    rw [heq, hd_scale]
    simpa using Complex.hasDerivAt_sin z
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    have heq : complexJacobiSn k = thetaSn |k| :=
      funext (complexJacobiSn_eq_thetaSn hk hk0)
    have hd0 : deriv (thetaSn |k|) 0 = (jacobiDerivScale k : ℂ) := by
      have hd := hasDerivAt_complexJacobiSn_zero hk
      rw [heq] at hd
      exact hd.deriv
    rw [heq, complexJacobiCn_eq_thetaCn hk hk0, complexJacobiDn_eq_thetaDn hk hk0, ← hd0,
      ← deriv_thetaSn_eq ha0 ha1 hz']
    exact ((differentiableOn_thetaSn_strip ha0 ha1).differentiableAt
      ((isOpen_strip |k|).mem_nhds hz')).hasDerivAt

/-- Unnormalized complex derivative of `complexJacobiCn k` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiCn_scaled {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiCn k)
      (-(jacobiDerivScale k : ℂ) * complexJacobiSn k z * complexJacobiDn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq_cn : complexJacobiCn 0 = Complex.cos := funext complexJacobiCn_zero_modulus
    have heq_sn : complexJacobiSn 0 = Complex.sin := funext complexJacobiSn_zero_modulus
    have hd_scale : (jacobiDerivScale 0 : ℂ) = 1 := by
      have hd1 := hasDerivAt_complexJacobiSn_zero hk
      rw [heq_sn] at hd1
      exact hd1.unique (Complex.hasDerivAt_sin (0 : ℂ)) |>.trans (by simp)
    rw [heq_cn, heq_sn, hd_scale, complexJacobiDn_zero_modulus]
    simpa using Complex.hasDerivAt_cos z
  · have hcn_diff : DifferentiableOn ℂ (complexJacobiCn k)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      differentiableOn_complexJacobiCn_strip hk
    have hdcn_diff : DifferentiableOn ℂ (deriv (complexJacobiCn k))
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      (hcn_diff.analyticOnNhd (isOpen_strip k)).deriv.differentiableOn
    have hrhs_diff : DifferentiableOn ℂ
        (fun w ↦ -(jacobiDerivScale k : ℂ) * complexJacobiSn k w * complexJacobiDn k w)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      ((differentiableOn_complexJacobiSn_strip hk).const_mul _).mul
        (differentiableOn_complexJacobiDn_strip hk)
    have hdense_cn := dense_strip_ne_zero_of_analyticOnNhd
      (hcn_diff.analyticOnNhd (isOpen_strip k)) (by simp) hk hk0
    have heq_on : EqOn (deriv (complexJacobiCn k))
        (fun w ↦ -(jacobiDerivScale k : ℂ) * complexJacobiSn k w * complexJacobiDn k w)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
      refine eqOn_open_of_dense (isOpen_strip k) hdense_cn hdcn_diff.continuousOn
        hrhs_diff.continuousOn ?_
      intro w ⟨hw_strip, hcn_imp⟩
      have hcn_ne : complexJacobiCn k w ≠ 0 := hcn_imp hw_strip
      have hpyth : (fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[𝓝 w]
          (fun u ↦ complexJacobiSn k u ^ 2 + complexJacobiCn k u ^ 2) := by
        filter_upwards [(isOpen_strip k).mem_nhds hw_strip] with u hu
        exact (complexJacobiSn_sq_add_complexJacobiCn_sq hk hu).symm
      have hd1 : HasDerivAt (fun u ↦ complexJacobiSn k u ^ 2 + complexJacobiCn k u ^ 2)
          (2 * complexJacobiSn k w *
              ((jacobiDerivScale k : ℂ) * complexJacobiCn k w * complexJacobiDn k w) +
            2 * complexJacobiCn k w * deriv (complexJacobiCn k) w) w := by
        have hsn := ((hasDerivAt_complexJacobiSn_scaled hk hw_strip).pow 2)
        have hcn :=
          ((hcn_diff.differentiableAt ((isOpen_strip k).mem_nhds hw_strip)).hasDerivAt.pow 2)
        convert hsn.add hcn using 1; ring
      have hzero : 2 * complexJacobiSn k w *
          ((jacobiDerivScale k : ℂ) * complexJacobiCn k w * complexJacobiDn k w) +
          2 * complexJacobiCn k w * deriv (complexJacobiCn k) w = 0 :=
        hd1.unique ((hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hpyth.symm)
      have hfac : 2 * complexJacobiCn k w *
          (deriv (complexJacobiCn k) w -
            -(jacobiDerivScale k : ℂ) * complexJacobiSn k w * complexJacobiDn k w) = 0 := by
        linear_combination hzero
      exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left (mul_ne_zero two_ne_zero hcn_ne))
    have hderiv_z : deriv (complexJacobiCn k) z =
        -(jacobiDerivScale k : ℂ) * complexJacobiSn k z * complexJacobiDn k z := heq_on hz
    rw [← hderiv_z]
    exact (hcn_diff.differentiableAt ((isOpen_strip k).mem_nhds hz)).hasDerivAt

/-- Unnormalized complex derivative of `complexJacobiDn k` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem hasDerivAt_complexJacobiDn_scaled {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    HasDerivAt (complexJacobiDn k)
      (-(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
        complexJacobiSn k z * complexJacobiCn k z) z := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq_dn : complexJacobiDn 0 = fun _ ↦ 1 := funext complexJacobiDn_zero_modulus
    have heq_sn : complexJacobiSn 0 = Complex.sin := funext complexJacobiSn_zero_modulus
    have hquad0 : jacobiQuadParam 0 = 0 := by
      have h1_strip : |(1 : ℂ).im| < legendreK (complementaryModulus 0) := by
        simp only [Complex.one_im, abs_zero]
        exact lt_of_le_of_lt (abs_nonneg z.im) hz
      have hq := complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk h1_strip
      rw [heq_dn, heq_sn] at hq
      have hmul0 : (jacobiQuadParam 0 : ℂ) * Complex.sin 1 ^ 2 = 0 := by linear_combination hq
      rcases mul_eq_zero.1 hmul0 with hq0 | hsin1
      · exact Complex.ofReal_eq_zero.1 hq0
      · have hsin1' : Complex.sin 1 = 0 := sq_eq_zero_iff.1 hsin1
        have hsin1_r : Real.sin 1 = 0 := by
          have h : (Complex.sin (1 : ℝ)).re = 0 := by simpa using congr_arg Complex.re hsin1'
          rwa [Complex.sin_ofReal_re] at h
        exact False.elim
          ((Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hsin1_r)
    rw [heq_dn, hquad0]
    simpa using hasDerivAt_const z (1 : ℂ)
  · have hdn_diff : DifferentiableOn ℂ (complexJacobiDn k)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      differentiableOn_complexJacobiDn_strip hk
    have hddn_diff : DifferentiableOn ℂ (deriv (complexJacobiDn k))
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      (hdn_diff.analyticOnNhd (isOpen_strip k)).deriv.differentiableOn
    have hrhs_diff : DifferentiableOn ℂ
        (fun w ↦ -(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
          complexJacobiSn k w * complexJacobiCn k w)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      ((differentiableOn_complexJacobiSn_strip hk).const_mul _).mul
        (differentiableOn_complexJacobiCn_strip hk)
    have hdense_dn := dense_strip_ne_zero_of_analyticOnNhd
      (hdn_diff.analyticOnNhd (isOpen_strip k)) (by simp) hk hk0
    have heq_on : EqOn (deriv (complexJacobiDn k))
        (fun w ↦ -(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
          complexJacobiSn k w * complexJacobiCn k w)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} := by
      refine eqOn_open_of_dense (isOpen_strip k) hdense_dn hddn_diff.continuousOn
        hrhs_diff.continuousOn ?_
      intro w ⟨hw_strip, hdn_imp⟩
      have hdn_ne : complexJacobiDn k w ≠ 0 := hdn_imp hw_strip
      have hpyth : (fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[𝓝 w]
          (fun u ↦ complexJacobiDn k u ^ 2 +
            (jacobiQuadParam k : ℂ) * complexJacobiSn k u ^ 2) := by
        filter_upwards [(isOpen_strip k).mem_nhds hw_strip] with u hu
        exact (complexJacobiDn_sq_add_quadParam_mul_complexJacobiSn_sq hk hu).symm
      have hd1 : HasDerivAt
          (fun u ↦ complexJacobiDn k u ^ 2 + (jacobiQuadParam k : ℂ) * complexJacobiSn k u ^ 2)
          (2 * complexJacobiDn k w * deriv (complexJacobiDn k) w +
            (jacobiQuadParam k : ℂ) * (2 * complexJacobiSn k w *
              ((jacobiDerivScale k : ℂ) * complexJacobiCn k w * complexJacobiDn k w))) w := by
        have hdn :=
          ((hdn_diff.differentiableAt ((isOpen_strip k).mem_nhds hw_strip)).hasDerivAt.pow 2)
        have hsn := (((hasDerivAt_complexJacobiSn_scaled hk hw_strip).pow 2).const_mul
          (jacobiQuadParam k : ℂ))
        convert hdn.add hsn using 1; ring
      have hzero : 2 * complexJacobiDn k w * deriv (complexJacobiDn k) w +
          (jacobiQuadParam k : ℂ) * (2 * complexJacobiSn k w *
            ((jacobiDerivScale k : ℂ) * complexJacobiCn k w * complexJacobiDn k w)) = 0 :=
        hd1.unique ((hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hpyth.symm)
      have hfac : 2 * complexJacobiDn k w *
          (deriv (complexJacobiDn k) w -
            -(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
              complexJacobiSn k w * complexJacobiCn k w) = 0 := by
        linear_combination hzero
      exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left (mul_ne_zero two_ne_zero hdn_ne))
    have hderiv_z : deriv (complexJacobiDn k) z =
        -(jacobiDerivScale k : ℂ) * (jacobiQuadParam k : ℂ) *
          complexJacobiSn k z * complexJacobiCn k z := heq_on hz
    rw [← hderiv_z]
    exact (hdn_diff.differentiableAt ((isOpen_strip k).mem_nhds hz)).hasDerivAt

end JacobiElliptic

end
