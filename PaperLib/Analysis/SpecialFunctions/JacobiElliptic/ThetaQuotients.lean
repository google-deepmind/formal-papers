module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Landen
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex Jacobi Elliptic Functions via Theta-Product Quotients

For a real elliptic modulus `k : ℝ` with `k ^ 2 < 1`, this module defines the complex Jacobi
elliptic functions `JacobiElliptic.complexJacobiSn`, `JacobiElliptic.complexJacobiCn`, and
`JacobiElliptic.complexJacobiDn` as quotients of Jacobi theta products (`TauCeti.qTheta`) and
establishes their basic symmetries, holomorphy on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}`, double periodicity, and fundamental
Pythagorean identity `sn(z, k)^2 + cn(z, k)^2 = 1`.

## Source correspondence

- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§22.1–22.2 (theta-function definitions, periodicity, and Pythagorean identity).

## References

* Luc Haine, *On a generalization of Jacobi's elegantissima*, arXiv:2305.06717 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real

namespace JacobiElliptic

open Complex Filter Metric Set TauCeti TauCeti.Real Topology

/-! ### Private auxiliary theta-product machinery -/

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
  rw [thetaS_def]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')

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

private lemma nome_mul_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    (ellipticNome k : ℂ) * thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
          (2 * (legendreK k : ℂ)))) := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  rw [hq, thetaW_def, ← Complex.exp_add]; congr 1; rw [thetaU_def]; field_simp [hK]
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
    _ = _ := by rw [hexp]; ring

private lemma rawTheta2_neg (k : ℝ) (z : ℂ) : rawTheta2 k (-z) = rawTheta2 k z := by
  rw [rawTheta2_def, rawTheta2_def, thetaW_neg, neg_inv,
    qTheta_inv_arg (neg_ne_zero.2 (thetaW_ne_zero k z))]
  have hexp : Complex.exp (-Complex.I * thetaU k (-z)) * -(-thetaW k z)⁻¹ =
      Complex.exp (-Complex.I * thetaU k z) := by
    rw [neg_inv, neg_neg, thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg,
      mul_neg, ← Complex.exp_add]
    congr 1; ring
  calc Complex.exp (-Complex.I * thetaU k (-z)) *
        (-(-thetaW k z)⁻¹ * qTheta (thetaS k) (-thetaW k z))
      = (Complex.exp (-Complex.I * thetaU k (-z)) * -(-thetaW k z)⁻¹) *
        qTheta (thetaS k) (-thetaW k z) := by ring_nf
    _ = _ := by rw [hexp]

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

private lemma thetaU_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaU k (z + (legendreK k : ℂ)) = thetaU k z + (Real.pi : ℂ) / 2 := by
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
  rw [thetaU_def, thetaU_def]; field_simp [hK]

private lemma exp_neg_I_mul_thetaU_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    Complex.exp (-Complex.I * thetaU k (z + (legendreK k : ℂ))) =
      -Complex.I * Complex.exp (-Complex.I * thetaU k z) := by
  rw [thetaU_add_legendreK hk0 hk1, mul_add, Complex.exp_add,
    show -Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero]
  linear_combination Complex.I_sq

private lemma thetaW_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaW k (z + (legendreK k : ℂ)) = -thetaW k z := by
  rw [thetaW_def, thetaW_def, thetaU_add_legendreK hk0 hk1, mul_add, Complex.exp_add,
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

private lemma rawTheta1_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta1 k (z + 2 * (legendreK k : ℂ)) = -rawTheta1 k z := by
  rw [show z + 2 * (legendreK k : ℂ) = z + (legendreK k : ℂ) + (legendreK k : ℂ) by ring,
    rawTheta1_add_legendreK hk0 hk1, rawTheta2_add_legendreK hk0 hk1]

private lemma rawTheta2_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta2 k (z + 2 * (legendreK k : ℂ)) = -rawTheta2 k z := by
  rw [show z + 2 * (legendreK k : ℂ) = z + (legendreK k : ℂ) + (legendreK k : ℂ) by ring,
    rawTheta2_add_legendreK hk0 hk1, rawTheta1_add_legendreK hk0 hk1]

private lemma rawTheta3_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta3 k (z + 2 * (legendreK k : ℂ)) = rawTheta3 k z := by
  rw [show z + 2 * (legendreK k : ℂ) = z + (legendreK k : ℂ) + (legendreK k : ℂ) by ring,
    rawTheta3_add_legendreK hk0 hk1, rawTheta4_add_legendreK hk0 hk1]

private lemma rawTheta4_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    rawTheta4 k (z + 2 * (legendreK k : ℂ)) = rawTheta4 k z := by
  rw [show z + 2 * (legendreK k : ℂ) = z + (legendreK k : ℂ) + (legendreK k : ℂ) by ring,
    rawTheta4_add_legendreK hk0 hk1, rawTheta3_add_legendreK hk0 hk1]

private def halfNome (k : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
    (2 * (legendreK k : ℂ)))

private lemma halfNome_def (k : ℝ) :
    halfNome k = Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (2 * (legendreK k : ℂ))) := rfl

private lemma halfNome_ne_zero (k : ℝ) : halfNome k ≠ 0 := by
  rw [halfNome_def]; exact Complex.exp_ne_zero _

private lemma halfNome_sq (k : ℝ) : halfNome k ^ 2 = (ellipticNome k : ℂ) := by
  rw [halfNome_def, ← exp_natCast_mul, ellipticNome_def, Complex.ofReal_exp]
  congr 1; push_cast; ring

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

private def shiftFactor2I (k : ℝ) (z : ℂ) : ℂ :=
  -Complex.exp (-2 * Complex.I * thetaU k z) * (ellipticNome k : ℂ)⁻¹

private lemma shiftFactor2I_def (k : ℝ) (z : ℂ) :
    shiftFactor2I k z = -Complex.exp (-2 * Complex.I * thetaU k z) * (ellipticNome k : ℂ)⁻¹ := rfl

private lemma shiftFactor2I_ne_zero (k : ℝ) (z : ℂ) : shiftFactor2I k z ≠ 0 := by
  rw [shiftFactor2I_def]
  exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _))
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne'))

private lemma halfNome_inv_sq (k : ℝ) : (halfNome k)⁻¹ ^ 2 = (ellipticNome k : ℂ)⁻¹ := by
  rw [inv_pow, halfNome_sq]

private lemma exp_neg_I_thetaU_sq (k : ℝ) (z : ℂ) :
    Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z) =
      Complex.exp (-2 * Complex.I * thetaU k z) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma rawTheta1_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    rawTheta1 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      shiftFactor2I k z * rawTheta1 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    rawTheta1_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1,
    exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1, shiftFactor2I_def]
  have h1 : Complex.I * (halfNome k)⁻¹ * ((halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z)) *
        (Complex.I * Complex.exp (-Complex.I * thetaU k z) * rawTheta1 k z) =
      Complex.I ^ 2 * (Complex.exp (-Complex.I * thetaU k z) *
        Complex.exp (-Complex.I * thetaU k z)) * ((halfNome k)⁻¹ ^ 2) * rawTheta1 k z := by ring
  rw [h1, Complex.I_sq, exp_neg_I_thetaU_sq, halfNome_inv_sq]; ring

private lemma rawTheta2_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    rawTheta2 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -shiftFactor2I k z * rawTheta2 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    rawTheta2_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta3_add_I_mul_legendreK_compl hk0 hk1,
    exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1, shiftFactor2I_def]
  have h1 : (halfNome k)⁻¹ * ((halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z)) *
        (Complex.exp (-Complex.I * thetaU k z) * rawTheta2 k z) =
      (Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z)) *
        ((halfNome k)⁻¹ ^ 2) * rawTheta2 k z := by ring
  rw [h1, exp_neg_I_thetaU_sq, halfNome_inv_sq]; ring

private lemma rawTheta3_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    rawTheta3 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -shiftFactor2I k z * rawTheta3 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    rawTheta3_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta2_add_I_mul_legendreK_compl hk0 hk1,
    exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1, shiftFactor2I_def]
  have h1 : (halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) *
        ((halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) * rawTheta3 k z) =
      (Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z)) *
        ((halfNome k)⁻¹ ^ 2) * rawTheta3 k z := by ring
  rw [h1, exp_neg_I_thetaU_sq, halfNome_inv_sq]; ring

private lemma rawTheta4_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    rawTheta4 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      shiftFactor2I k z * rawTheta4 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta1_add_I_mul_legendreK_compl hk0 hk1,
    exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1, shiftFactor2I_def]
  have h1 : Complex.I * ((halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z)) *
        (Complex.I * (halfNome k)⁻¹ * Complex.exp (-Complex.I * thetaU k z) * rawTheta4 k z) =
      Complex.I ^ 2 * (Complex.exp (-Complex.I * thetaU k z) *
        Complex.exp (-Complex.I * thetaU k z)) * ((halfNome k)⁻¹ ^ 2) * rawTheta4 k z := by ring
  rw [h1, Complex.I_sq, exp_neg_I_thetaU_sq, halfNome_inv_sq]; ring

private def thetaKappa (k : ℝ) : ℂ :=
  halfNome k * (rawTheta2 k 0 / rawTheta3 k 0) ^ 2

private lemma thetaKappa_def (k : ℝ) :
    thetaKappa k = halfNome k * (rawTheta2 k 0 / rawTheta3 k 0) ^ 2 := rfl

private lemma thetaKappa_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    thetaKappa k ≠ 0 := by
  rw [thetaKappa_def]
  exact mul_ne_zero (halfNome_ne_zero k)
    (pow_ne_zero 2 (div_ne_zero (rawTheta2_zero_ne_zero hk0 hk1) (rawTheta3_zero_ne_zero hk0 hk1)))

private lemma thetaSn_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : rawTheta1 k z ≠ 0) :
    thetaSn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (thetaKappa k * thetaSn k z)⁻¹ := by
  have hexp : Complex.exp (-Complex.I * thetaU k z) ≠ 0 := Complex.exp_ne_zero _
  rw [thetaSn_def, thetaSn_def, thetaKappa_def,
    rawTheta1_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
  field_simp [hz, hexp, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1, halfNome_ne_zero k]

private lemma thetaCn_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : rawTheta1 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaCn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -Complex.I * thetaDn k z / (thetaKappa k * thetaSn k z) := by
  have hexp : Complex.exp (-Complex.I * thetaU k z) ≠ 0 := Complex.exp_ne_zero _
  rw [thetaCn_def, thetaDn_def, thetaSn_def, thetaKappa_def,
    rawTheta2_add_I_mul_legendreK_compl hk0 hk1,
    rawTheta4_add_I_mul_legendreK_compl hk0 hk1]
  field_simp [hz, hz4, hexp, rawTheta2_zero_ne_zero hk0 hk1,
    rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1, halfNome_ne_zero k]
  ring_nf; rw [Complex.I_sq]; ring

private lemma thetaSn_sq_add_thetaCn_sq_shift {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : rawTheta1 k z ≠ 0) (hz4 : rawTheta4 k z ≠ 0) :
    thetaSn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) ^ 2 +
      thetaCn k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) ^ 2 =
      (1 - thetaDn k z ^ 2) / (thetaKappa k * thetaSn k z) ^ 2 := by
  rw [thetaSn_add_I_mul_legendreK_compl hk0 hk1 hz,
    thetaCn_add_I_mul_legendreK_compl hk0 hk1 hz hz4]
  have hsn : thetaSn k z ≠ 0 := by
    rw [thetaSn_def]
    exact mul_ne_zero
      (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
      (div_ne_zero hz hz4)
  field_simp [thetaKappa_ne_zero hk0 hk1, hsn]
  linear_combination (thetaDn k z ^ 2) * Complex.I_sq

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
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  have hs : thetaS k ^ m =
      Complex.exp (-2 * (m : ℂ) * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ)) := by
    rw [thetaS_def, ← zpow_natCast, ← zpow_mul, hq, ← exp_intCast_mul]
    congr 1; push_cast; ring
  rw [thetaW_def, thetaU_def, hs] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hm
  refine hnot ⟨n, m, ?_⟩
  have hmul := congr_arg (fun w : ℂ ↦ w * (legendreK k : ℂ) / ((Real.pi : ℂ) * Complex.I)) hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hK, hpi, Complex.I_ne_zero] at hmul
  have hmul2 := congr_arg (fun w : ℂ ↦ -Complex.I * w) hmul
  linear_combination hmul2 + (z - 2 * (n : ℂ) * (legendreK k : ℂ)) * Complex.I_sq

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

private lemma thetaSn_add_lattice {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (n m : ℤ) (z : ℂ) :
    thetaSn k (z + 2 * (n : ℂ) * (legendreK k : ℂ) +
        2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ))) =
      (-1 : ℂ) ^ n * thetaSn k z := by
  have hK := period_iterate_mul (f := thetaSn k) (by norm_num : (-1 : ℂ) ≠ 0) (fun w ↦ by
    rw [thetaSn_def, thetaSn_def, rawTheta1_add_two_mul_legendreK hk0 hk1,
      rawTheta4_add_two_mul_legendreK hk0 hk1]; ring) n z
  have hI := period_iterate (f := thetaSn k) (fun w ↦ by
    rw [thetaSn_def, thetaSn_def, rawTheta1_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      rawTheta4_add_two_mul_I_mul_legendreK_compl hk0 hk1]
    field_simp [shiftFactor2I_ne_zero k w]) m (z + (n : ℂ) * (2 * (legendreK k : ℂ)))
  have hrew : z + 2 * (n : ℂ) * (legendreK k : ℂ) +
      2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (z + (n : ℂ) * (2 * (legendreK k : ℂ))) +
        (m : ℂ) * (2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) := by ring
  rw [hrew, hI]
  simpa [mul_assoc, mul_left_comm] using hK

private lemma thetaDn_add_lattice {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (n m : ℤ) (z : ℂ) :
    thetaDn k (z + 2 * (n : ℂ) * (legendreK k : ℂ) +
        2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ))) =
      (-1 : ℂ) ^ m * thetaDn k z := by
  have hK := period_iterate (f := thetaDn k) (fun w ↦ by
    rw [thetaDn_def, thetaDn_def, rawTheta3_add_two_mul_legendreK hk0 hk1,
      rawTheta4_add_two_mul_legendreK hk0 hk1]) n z
  have hI := period_iterate_mul (f := thetaDn k) (by norm_num : (-1 : ℂ) ≠ 0) (fun w ↦ by
    rw [thetaDn_def, thetaDn_def, rawTheta3_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      rawTheta4_add_two_mul_I_mul_legendreK_compl hk0 hk1]
    field_simp [shiftFactor2I_ne_zero k w]) m (z + (n : ℂ) * (2 * (legendreK k : ℂ)))
  have hrew : z + 2 * (n : ℂ) * (legendreK k : ℂ) +
      2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (z + (n : ℂ) * (2 * (legendreK k : ℂ))) +
        (m : ℂ) * (2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) := by ring
  rw [hrew, hI, hK]

private lemma deriv_thetaSn_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    deriv (thetaSn k) 0 ≠ 0 := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have hK : (legendreK k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (legendreK_pos_of_Ioo hk0 hk1).ne'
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
  exact mul_ne_zero (div_ne_zero (rawTheta3_zero_ne_zero hk0 hk1) (rawTheta2_zero_ne_zero hk0 hk1))
    (div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.2
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
          Complex.I_ne_zero))
        (pow_ne_zero 2 (tprod_one_sub_pow_ne_zero hq)))
        (one_div_ne_zero (mul_ne_zero two_ne_zero hK))))
      (rawTheta4_zero_ne_zero hk0 hk1))
      (pow_ne_zero 2 (rawTheta4_zero_ne_zero hk0 hk1)))

private lemma differentiableOn_thetaQuot {num den : ℂ → ℂ} (hnum : Differentiable ℂ num)
    (hden : Differentiable ℂ den) (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ c * (num w / den w)) {w | den w ≠ 0} :=
  fun w hw ↦ (((hnum w).div (hden w) hw).const_mul c).differentiableWithinAt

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

private lemma thetaSn_sq_add_thetaCn_sq_eq_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : rawTheta4 k z ≠ 0) :
    thetaSn k z ^ 2 + thetaCn k z ^ 2 = 1 := by
  let F : ℂ → ℂ := fun w ↦ thetaSn k w ^ 2 + thetaCn k w ^ 2
  let K' : ℂ := (legendreK (complementaryModulus k) : ℂ)
  have hF_open : IsOpen {w : ℂ | rawTheta4 k w ≠ 0} :=
    isOpen_ne.preimage (differentiable_rawTheta4 hk0 hk1).continuous
  have hSn_diffOn : DifferentiableOn ℂ (thetaSn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaSn k = fun u ↦ (rawTheta3 k 0 / rawTheta2 k 0) * (rawTheta1 k u / rawTheta4 k u)
      from funext (thetaSn_def k)]
    exact differentiableOn_thetaQuot (differentiable_rawTheta1 hk0 hk1)
      (differentiable_rawTheta4 hk0 hk1) _
  have hCn_diffOn : DifferentiableOn ℂ (thetaCn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaCn k = fun u ↦ (rawTheta4 k 0 / rawTheta2 k 0) * (rawTheta2 k u / rawTheta4 k u)
      from funext (thetaCn_def k)]
    exact differentiableOn_thetaQuot (differentiable_rawTheta2 hk0 hk1)
      (differentiable_rawTheta4 hk0 hk1) _
  have hDn_diffOn : DifferentiableOn ℂ (thetaDn k) {w : ℂ | rawTheta4 k w ≠ 0} := by
    rw [show thetaDn k = fun u ↦ (rawTheta4 k 0 / rawTheta3 k 0) * (rawTheta3 k u / rawTheta4 k u)
      from funext (thetaDn_def k)]
    exact differentiableOn_thetaQuot (differentiable_rawTheta3 hk0 hk1)
      (differentiable_rawTheta4 hk0 hk1) _
  have hF_diffOn : DifferentiableOn ℂ F {w : ℂ | rawTheta4 k w ≠ 0} :=
    (hSn_diffOn.pow 2).add (hCn_diffOn.pow 2)
  let G : ℂ → ℂ := fun w ↦
    if rawTheta4 k w = 0 then
      let u₀ := w - Complex.I * K'
      dslope (dslope (fun u ↦ 1 - thetaDn k u ^ 2) u₀) u₀ u₀ /
        (thetaKappa k * dslope (thetaSn k) u₀ u₀) ^ 2
    else F w
  have hG_diff : Differentiable ℂ G := by
    intro w₀
    by_cases h4 : rawTheta4 k w₀ = 0
    · set u₀ : ℂ := w₀ - Complex.I * K'
      have hu₀_add : u₀ + Complex.I * K' = w₀ := sub_add_cancel _ _
      have h1_u₀ : rawTheta1 k u₀ = 0 := by
        have h := rawTheta4_add_I_mul_legendreK_compl hk0 hk1 u₀
        rw [hu₀_add, h4] at h
        exact (mul_eq_zero.1 h.symm).resolve_left
          (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
      obtain ⟨n, m, hu₀_lat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h1_u₀
      have h4_u₀ : rawTheta4 k u₀ ≠ 0 := by
        intro h4u
        have h := rawTheta1_add_I_mul_legendreK_compl hk0 hk1 u₀
        rw [hu₀_add, h4u, mul_zero] at h
        obtain ⟨n', m', hw₀_lat⟩ := rawTheta1_eq_zero_imp_lattice hk0 hk1 h
        have him := congr_arg Complex.im (hw₀_lat.symm.trans (hu₀_add.symm.trans
          (congr_arg (· + Complex.I * K') hu₀_lat)))
        have hK'_pos : 0 < legendreK (complementaryModulus k) :=
          legendreK_compl_pos_of_Ioo hk0 hk1
        simp only [K', add_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
          intCast_re, intCast_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero,
          zero_add, one_mul] at him
        have hint : (2 * m' : ℤ) = 2 * m + 1 := by
          exact_mod_cast mul_right_cancel₀ hK'_pos.ne'
            (by linarith : (2 * (m' : ℝ)) * legendreK (complementaryModulus k) =
              (2 * (m : ℝ) + 1) * legendreK (complementaryModulus k))
        omega
      have hu₀_mem : {w : ℂ | rawTheta4 k w ≠ 0} ∈ 𝓝 u₀ := hF_open.mem_nhds h4_u₀
      have hd1_sn : DifferentiableAt ℂ (dslope (thetaSn k) u₀) u₀ :=
        ((Complex.differentiableOn_dslope hu₀_mem).2 hSn_diffOn).differentiableAt hu₀_mem
      have hd2_dn : DifferentiableAt ℂ
          (dslope (dslope (fun u ↦ 1 - thetaDn k u ^ 2) u₀) u₀) u₀ :=
        ((Complex.differentiableOn_dslope hu₀_mem).2
          ((Complex.differentiableOn_dslope hu₀_mem).2
            ((differentiableOn_const 1).sub (hDn_diffOn.pow 2)))).differentiableAt hu₀_mem
      have hsn_u₀ : thetaSn k u₀ = 0 := by simp [thetaSn_def, h1_u₀]
      have hdn_u₀ : 1 - thetaDn k u₀ ^ 2 = 0 := by
        have hdn := thetaDn_add_lattice hk0 hk1 n m 0
        rw [zero_add, ← hu₀_lat] at hdn
        have hdn0 : thetaDn k 0 = 1 := by
          rw [thetaDn_def]
          field_simp [rawTheta3_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]
        rw [hdn, hdn0, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm m (2 : ℕ), zpow_mul]
        norm_num
      have hderiv_dn_u₀ : deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀ = 0 := by
        have heven : (fun h ↦ 1 - thetaDn k (u₀ - h) ^ 2) =
            (fun h ↦ 1 - thetaDn k (u₀ + h) ^ 2) := funext fun h ↦ by
          have hp := thetaDn_add_lattice hk0 hk1 n m h
          have hm := thetaDn_add_lattice hk0 hk1 n m (-h)
          have hneg : thetaDn k (-h) = thetaDn k h := by
            rw [thetaDn_def, thetaDn_def, rawTheta3_neg hk0 hk1, rawTheta4_neg hk0 hk1]
          rw [hneg] at hm
          rw [show u₀ - h = (-h) + 2 * (n : ℂ) * (legendreK k : ℂ) +
              2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ)) by
              rw [hu₀_lat]; ring,
            show u₀ + h = h + 2 * (n : ℂ) * (legendreK k : ℂ) +
              2 * (m : ℂ) * (Complex.I * (legendreK (complementaryModulus k) : ℂ)) by
              rw [hu₀_lat]; ring, hp, hm]
        have hd_pos : HasDerivAt (fun u ↦ 1 - thetaDn k u ^ 2)
            (deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀) u₀ :=
          ((differentiableAt_const 1).sub ((hDn_diffOn.differentiableAt hu₀_mem).pow 2)).hasDerivAt
        have hd_pos_sub : HasDerivAt (fun u ↦ 1 - thetaDn k u ^ 2)
            (deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀) (u₀ - 0) := by
          simpa only [sub_zero] using hd_pos
        have hd_pos_add : HasDerivAt (fun u ↦ 1 - thetaDn k u ^ 2)
            (deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀) (u₀ + 0) := by
          simpa only [add_zero] using hd_pos
        have hd_neg : HasDerivAt (fun h ↦ 1 - thetaDn k (u₀ - h) ^ 2)
            (-deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀) 0 := by
          have hs : HasDerivAt (fun h : ℂ ↦ u₀ - h) (-1) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub u₀
          simpa [Function.comp_def] using hd_pos_sub.comp (0 : ℂ) hs
        have hd_plus : HasDerivAt (fun h ↦ 1 - thetaDn k (u₀ + h) ^ 2)
            (deriv (fun u ↦ 1 - thetaDn k u ^ 2) u₀) 0 := by
          have hs : HasDerivAt (fun h : ℂ ↦ u₀ + h) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_add u₀
          simpa [Function.comp_def] using hd_pos_add.comp (0 : ℂ) hs
        rw [heven] at hd_neg
        have huniq := hd_neg.unique hd_plus
        linear_combination -huniq / 2
      have hderiv_sn_u₀ : dslope (thetaSn k) u₀ u₀ ≠ 0 := by
        rw [dslope_same]
        have hlat_fn : (fun h ↦ thetaSn k (u₀ + h)) = (fun h ↦ (-1 : ℂ) ^ n * thetaSn k h) :=
          funext fun h ↦ by
            rw [show u₀ + h = h + 2 * (n : ℂ) * (legendreK k : ℂ) +
              2 * (m : ℂ) * (Complex.I * K') by rw [hu₀_lat]; ring]
            exact thetaSn_add_lattice hk0 hk1 n m h
        have hd0 : HasDerivAt (thetaSn k) (deriv (thetaSn k) 0) 0 :=
          (hSn_diffOn.differentiableAt
            (hF_open.mem_nhds (rawTheta4_zero_ne_zero hk0 hk1))).hasDerivAt
        have hs : HasDerivAt (fun h : ℂ ↦ u₀ + h) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_add u₀
        have hdu0 : HasDerivAt (thetaSn k) (deriv (thetaSn k) u₀) (u₀ + 0) := by
          simpa only [add_zero] using (hSn_diffOn.differentiableAt hu₀_mem).hasDerivAt
        have hdu : HasDerivAt (fun h ↦ thetaSn k (u₀ + h)) (deriv (thetaSn k) u₀) 0 := by
          simpa [Function.comp_def] using hdu0.comp (0 : ℂ) hs
        rw [hlat_fn] at hdu
        rw [hdu.unique (hd0.const_mul ((-1 : ℂ) ^ n))]
        exact mul_ne_zero (zpow_ne_zero n (by norm_num)) (deriv_thetaSn_zero_ne_zero hk0 hk1)
      let Q : ℂ → ℂ := fun w ↦
        dslope (dslope (fun u ↦ 1 - thetaDn k u ^ 2) u₀) u₀ (w - Complex.I * K') /
          (thetaKappa k * dslope (thetaSn k) u₀ (w - Complex.I * K')) ^ 2
      have hQ_diff : DifferentiableAt ℂ Q w₀ := by
        have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - Complex.I * K') w₀ :=
          differentiableAt_id.sub (differentiableAt_const _)
        exact (hd2_dn.comp w₀ hsub).div (((hd1_sn.comp w₀ hsub).const_mul _).pow 2)
          (pow_ne_zero 2 (mul_ne_zero (thetaKappa_ne_zero hk0 hk1) hderiv_sn_u₀))
      have h1_punc : ∀ᶠ w in 𝓝[≠] w₀, rawTheta1 k (w - Complex.I * K') ≠ 0 := by
        have hsub_tendsto : Tendsto (fun w : ℂ ↦ w - Complex.I * K') (𝓝[≠] w₀) (𝓝 u₀) := by
          have hc : Continuous (fun w : ℂ ↦ w - Complex.I * K') :=
            continuous_id.sub continuous_const
          exact (hc.tendsto w₀).mono_left nhdsWithin_le_nhds
        have hne_ev := hsub_tendsto.eventually (hd1_sn.continuousAt.eventually_ne hderiv_sn_u₀)
        filter_upwards [hne_ev, self_mem_nhdsWithin] with w hds hw h1w
        rw [mem_compl_singleton_iff] at hw
        apply hds
        have hw_ne_u₀ : w - Complex.I * K' ≠ u₀ := fun heq ↦ hw (by linear_combination heq)
        rw [dslope_of_ne _ hw_ne_u₀, slope_def_field, hsn_u₀, sub_zero, thetaSn_def, h1w,
          zero_div, mul_zero, zero_div]
      have h4_punc : ∀ᶠ w in 𝓝[≠] w₀, rawTheta4 k w ≠ 0 := by
        filter_upwards [h1_punc] with w hw h4w
        have h := rawTheta4_add_I_mul_legendreK_compl hk0 hk1 (w - Complex.I * K')
        rw [sub_add_cancel, h4w] at h
        exact hw ((mul_eq_zero.1 h.symm).resolve_left
          (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))
      have h4_u_nhd : ∀ᶠ w in 𝓝 w₀, rawTheta4 k (w - Complex.I * K') ≠ 0 :=
        ((continuous_id.sub continuous_const).tendsto w₀).eventually
          ((differentiable_rawTheta4 hk0 hk1).continuous.continuousAt.eventually_ne h4_u₀)
      have hGQ : G =ᶠ[𝓝 w₀] Q := by
        filter_upwards [eventually_nhdsWithin_iff.1 h4_punc,
          eventually_nhdsWithin_iff.1 h1_punc, h4_u_nhd] with w hw₁ hw₂ h4uw
        by_cases hweq : w = w₀
        · subst hweq; simp [G, Q, h4, u₀]
        · have h4w := hw₁ hweq
          have h1w := hw₂ hweq
          have hw_ne_u₀ : w - Complex.I * K' ≠ u₀ := fun heq ↦ hweq (by linear_combination heq)
          have hF_shift : F w =
              (1 - thetaDn k (w - Complex.I * K') ^ 2) /
                (thetaKappa k * thetaSn k (w - Complex.I * K')) ^ 2 := by
            dsimp only [F, K']
            conv_lhs =>
              rw [← sub_add_cancel w (Complex.I * (legendreK (complementaryModulus k) : ℂ))]
            exact thetaSn_sq_add_thetaCn_sq_shift hk0 hk1 h1w h4uw
          simp only [G, h4w, ↓reduceIte, Q]
          rw [hF_shift,
            dslope_of_ne _ hw_ne_u₀, dslope_of_ne _ hw_ne_u₀,
            slope_def_field, slope_def_field,
            dslope_same, hderiv_dn_u₀, dslope_of_ne _ hw_ne_u₀, slope_def_field,
            hdn_u₀, hsn_u₀, sub_zero, sub_zero, sub_zero]
          have hwu₀ : w - Complex.I * K' - u₀ ≠ 0 := sub_ne_zero.2 hw_ne_u₀
          have hks : thetaKappa k * thetaSn k (w - Complex.I * K') ≠ 0 :=
            mul_ne_zero (thetaKappa_ne_zero hk0 hk1) (by
              simp [thetaSn_def, h1w, h4uw, rawTheta3_zero_ne_zero hk0 hk1,
                rawTheta2_zero_ne_zero hk0 hk1])
          field_simp [hwu₀, hks]
      exact hQ_diff.congr_of_eventuallyEq hGQ
    · have h4_nhd : ∀ᶠ w in 𝓝 w₀, rawTheta4 k w ≠ 0 :=
        (differentiable_rawTheta4 hk0 hk1).continuous.continuousAt.eventually_ne h4
      exact (hF_diffOn.differentiableAt (hF_open.mem_nhds h4)).congr_of_eventuallyEq
        (by filter_upwards [h4_nhd] with w hw; simp [G, hw])
  have hF_perK : ∀ w : ℂ, F (w + 2 * (legendreK k : ℂ)) = F w := fun w ↦ by
    simp only [F, thetaSn_def, thetaCn_def,
      rawTheta1_add_two_mul_legendreK hk0 hk1, rawTheta2_add_two_mul_legendreK hk0 hk1,
      rawTheta4_add_two_mul_legendreK hk0 hk1]; ring
  have hF_perI : ∀ w : ℂ, F (w + 2 * Complex.I * K') = F w := fun w ↦ by
    have hsf := shiftFactor2I_ne_zero k w
    simp only [F, thetaSn_def, thetaCn_def, K',
      rawTheta1_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      rawTheta2_add_two_mul_I_mul_legendreK_compl hk0 hk1,
      rawTheta4_add_two_mul_I_mul_legendreK_compl hk0 hk1]; field_simp [hsf]
  have hdense : Dense {w : ℂ | rawTheta4 k w ≠ 0} :=
    dense_ne_zero_of_differentiable (differentiable_rawTheta4 hk0 hk1)
      ⟨0, rawTheta4_zero_ne_zero hk0 hk1⟩
  have hG_perK : ∀ w : ℂ, G (w + 2 * (legendreK k : ℂ)) = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous (fun u hu ↦ by
        have hu' : rawTheta4 k u ≠ 0 := hu
        have h4' : rawTheta4 k (u + 2 * (legendreK k : ℂ)) ≠ 0 := by
          rw [rawTheta4_add_two_mul_legendreK hk0 hk1]; exact hu'
        change G (u + 2 * (legendreK k : ℂ)) = G u
        simp only [G, hu', h4', ↓reduceIte, hF_perK])) w
  have hG_perI : ∀ w : ℂ, G (w + 2 * Complex.I * K') = G w := fun w ↦
    congr_fun ((hG_diff.continuous.comp (continuous_id.add continuous_const)).ext_on hdense
      hG_diff.continuous (fun u hu ↦ by
        have hu' : rawTheta4 k u ≠ 0 := hu
        have h4' : rawTheta4 k (u + 2 * Complex.I * K') ≠ 0 := by
          dsimp only [K']; rw [rawTheta4_add_two_mul_I_mul_legendreK_compl hk0 hk1]
          exact mul_ne_zero (shiftFactor2I_ne_zero k u) hu'
        change G (u + 2 * Complex.I * K') = G u
        simp only [G, hu', h4', ↓reduceIte, hF_perI])) w
  have hG_bound : Bornology.IsBounded (range G) :=
    isBounded_of_two_periods hk0 hk1 hG_diff.continuous hG_perK hG_perI
  have hG_const := hG_diff.apply_eq_apply_of_bounded hG_bound z 0
  have hG_zero : G 0 = 1 := by
    simp only [G, rawTheta4_zero_ne_zero hk0 hk1, ↓reduceIte, F, thetaSn_def, thetaCn_def,
      rawTheta1_zero, zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    field_simp [rawTheta2_zero_ne_zero hk0 hk1, rawTheta4_zero_ne_zero hk0 hk1]
  rw [hG_zero] at hG_const
  simpa only [G, hz, ↓reduceIte, F] using hG_const

/-! ### Public definitions and basic properties -/

/-- **Complex Jacobi elliptic sine** `sn(z, k)` on `ℂ`, agreeing with `TauCeti.Real.jacobiSn k`
along the real axis for `k ^ 2 < 1` and reducing to `Complex.sin z` at `k = 0`. -/
def complexJacobiSn (k : ℝ) (z : ℂ) : ℂ :=
  if k ^ 2 < 1 then if k = 0 then Complex.sin z else thetaSn |k| z else 0

/-- **Complex Jacobi elliptic cosine** `cn(z, k)` on `ℂ`, agreeing with `TauCeti.Real.jacobiCn k`
along the real axis for `k ^ 2 < 1` and reducing to `Complex.cos z` at `k = 0`. -/
def complexJacobiCn (k : ℝ) (z : ℂ) : ℂ :=
  if k ^ 2 < 1 then if k = 0 then Complex.cos z else thetaCn |k| z else 1

/-- **Complex Jacobi delta amplitude** `dn(z, k)` on `ℂ`, agreeing with `TauCeti.Real.jacobiDn k`
along the real axis for `k ^ 2 < 1` and reducing to `1` at `k = 0`. -/
def complexJacobiDn (k : ℝ) (z : ℂ) : ℂ :=
  if k ^ 2 < 1 then if k = 0 then 1 else thetaDn |k| z else 1

/-- Explicit `qTheta`-product representation of `complexJacobiSn k z` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiSn_def {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiSn k z =
      let s : ℂ := (ellipticNome |k| : ℂ) ^ 2
      let w : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK |k| : ℂ))
      (qTheta s (-(ellipticNome |k| : ℂ)) / qTheta s (-1)) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK |k| : ℂ))) *
          qTheta s w / qTheta s ((ellipticNome |k| : ℂ) * w)) := by
  dsimp only
  simp only [complexJacobiSn, hk, hk0, ↓reduceIte, thetaSn_def, rawTheta1_def, rawTheta2_def,
    rawTheta3_def, rawTheta4_def, thetaS_def, thetaW_def, thetaU_def]
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

/-- Explicit `qTheta`-product representation of `complexJacobiCn k z` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiCn_def {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiCn k z =
      let s : ℂ := (ellipticNome |k| : ℂ) ^ 2
      let w : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK |k| : ℂ))
      (qTheta s (ellipticNome |k| : ℂ) / qTheta s (-1)) *
        (Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK |k| : ℂ))) *
          qTheta s (-w) / qTheta s ((ellipticNome |k| : ℂ) * w)) := by
  dsimp only
  simp only [complexJacobiCn, hk, hk0, ↓reduceIte, thetaCn_def, rawTheta2_def,
    rawTheta4_def, thetaS_def, thetaW_def, thetaU_def]
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

/-- Explicit `qTheta`-product representation of `complexJacobiDn k z` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiDn_def {k : ℝ} (hk : k ^ 2 < 1) (hk0 : k ≠ 0) (z : ℂ) :
    complexJacobiDn k z =
      let s : ℂ := (ellipticNome |k| : ℂ) ^ 2
      let w : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (legendreK |k| : ℂ))
      (qTheta s (ellipticNome |k| : ℂ) / qTheta s (-(ellipticNome |k| : ℂ))) *
        (qTheta s (-(ellipticNome |k| : ℂ) * w) / qTheta s ((ellipticNome |k| : ℂ) * w)) := by
  dsimp only
  simp only [complexJacobiDn, hk, hk0, ↓reduceIte, thetaDn_def, rawTheta3_def,
    rawTheta4_def, thetaS_def, thetaW_def, thetaU_def]
  simp only [mul_zero, zero_div, Complex.exp_zero, mul_one]
  congr 2 <;> ring_nf

@[simp, grind =]
theorem complexJacobiSn_neg_modulus (k : ℝ) (z : ℂ) :
    complexJacobiSn (-k) z = complexJacobiSn k z := by
  simp [complexJacobiSn]

@[simp, grind =]
theorem complexJacobiCn_neg_modulus (k : ℝ) (z : ℂ) :
    complexJacobiCn (-k) z = complexJacobiCn k z := by
  simp [complexJacobiCn]

@[simp, grind =]
theorem complexJacobiDn_neg_modulus (k : ℝ) (z : ℂ) :
    complexJacobiDn (-k) z = complexJacobiDn k z := by
  simp [complexJacobiDn]

@[simp, grind =]
theorem complexJacobiSn_zero_modulus (z : ℂ) : complexJacobiSn 0 z = Complex.sin z := by
  simp [complexJacobiSn]

@[simp, grind =]
theorem complexJacobiCn_zero_modulus (z : ℂ) : complexJacobiCn 0 z = Complex.cos z := by
  simp [complexJacobiCn]

@[simp, grind =]
theorem complexJacobiDn_zero_modulus (z : ℂ) : complexJacobiDn 0 z = 1 := by
  simp [complexJacobiDn]

@[simp, grind =]
theorem complexJacobiSn_zero (k : ℝ) : complexJacobiSn k 0 = 0 := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0 <;> simp [complexJacobiSn, hk, hk0, thetaSn_def, rawTheta1_zero]
  · simp [complexJacobiSn, hk]

@[simp, grind =]
theorem complexJacobiCn_zero (k : ℝ) : complexJacobiCn k 0 = 1 := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0; · simp [hk0]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      simp only [complexJacobiCn, hk, hk0, ↓reduceIte, thetaCn_def]
      field_simp [rawTheta2_zero_ne_zero ha0 ha1, rawTheta4_zero_ne_zero ha0 ha1]
  · simp [complexJacobiCn, hk]

@[simp, grind =]
theorem complexJacobiDn_zero (k : ℝ) : complexJacobiDn k 0 = 1 := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0; · simp [hk0]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      simp only [complexJacobiDn, hk, hk0, ↓reduceIte, thetaDn_def]
      field_simp [rawTheta3_zero_ne_zero ha0 ha1, rawTheta4_zero_ne_zero ha0 ha1]
  · simp [complexJacobiDn, hk]

@[simp, grind =]
theorem complexJacobiSn_neg (k : ℝ) (z : ℂ) : complexJacobiSn k (-z) = -complexJacobiSn k z := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0; · simp [hk0]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      simp only [complexJacobiSn, hk, hk0, ↓reduceIte, thetaSn_def,
        rawTheta1_neg, rawTheta4_neg ha0 ha1]
      ring
  · simp [complexJacobiSn, hk]

@[simp, grind =]
theorem complexJacobiCn_neg (k : ℝ) (z : ℂ) : complexJacobiCn k (-z) = complexJacobiCn k z := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0; · simp [hk0]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      simp only [complexJacobiCn, hk, hk0, ↓reduceIte, thetaCn_def,
        rawTheta2_neg, rawTheta4_neg ha0 ha1]
  · simp [complexJacobiCn, hk]

@[simp, grind =]
theorem complexJacobiDn_neg (k : ℝ) (z : ℂ) : complexJacobiDn k (-z) = complexJacobiDn k z := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0; · simp [hk0]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      simp only [complexJacobiDn, hk, hk0, ↓reduceIte, thetaDn_def,
        rawTheta3_neg ha0 ha1, rawTheta4_neg ha0 ha1]
  · simp [complexJacobiDn, hk]

/-- Holomorphy of `complexJacobiSn k` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem differentiableOn_complexJacobiSn_strip {k : ℝ} (hk : k ^ 2 < 1) :
    DifferentiableOn ℂ (complexJacobiSn k)
      {z : ℂ | |z.im| < legendreK (complementaryModulus k)} := by
  by_cases hk0 : k = 0
  · subst hk0; rw [show complexJacobiSn 0 = Complex.sin from funext complexJacobiSn_zero_modulus]
    exact Complex.differentiable_sin.differentiableOn
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    intro z hz
    rw [show complexJacobiSn k = fun w ↦ (rawTheta3 |k| 0 / rawTheta2 |k| 0) *
      (rawTheta1 |k| w / rawTheta4 |k| w) from funext fun w ↦ by
        simp [complexJacobiSn, hk, hk0, thetaSn_def]]
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    exact (((differentiable_rawTheta1 ha0 ha1 z).div (differentiable_rawTheta4 ha0 ha1 z)
      (rawTheta4_ne_zero_of_abs_im_lt ha0 ha1 hz')).const_mul _).differentiableWithinAt

/-- Holomorphy of `complexJacobiCn k` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem differentiableOn_complexJacobiCn_strip {k : ℝ} (hk : k ^ 2 < 1) :
    DifferentiableOn ℂ (complexJacobiCn k)
      {z : ℂ | |z.im| < legendreK (complementaryModulus k)} := by
  by_cases hk0 : k = 0
  · subst hk0; rw [show complexJacobiCn 0 = Complex.cos from funext complexJacobiCn_zero_modulus]
    exact Complex.differentiable_cos.differentiableOn
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    intro z hz
    rw [show complexJacobiCn k = fun w ↦ (rawTheta4 |k| 0 / rawTheta2 |k| 0) *
      (rawTheta2 |k| w / rawTheta4 |k| w) from funext fun w ↦ by
        simp [complexJacobiCn, hk, hk0, thetaCn_def]]
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    exact (((differentiable_rawTheta2 ha0 ha1 z).div (differentiable_rawTheta4 ha0 ha1 z)
      (rawTheta4_ne_zero_of_abs_im_lt ha0 ha1 hz')).const_mul _).differentiableWithinAt

/-- Holomorphy of `complexJacobiDn k` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem differentiableOn_complexJacobiDn_strip {k : ℝ} (hk : k ^ 2 < 1) :
    DifferentiableOn ℂ (complexJacobiDn k)
      {z : ℂ | |z.im| < legendreK (complementaryModulus k)} := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [show complexJacobiDn 0 = fun _ ↦ (1 : ℂ) from funext complexJacobiDn_zero_modulus]
    exact differentiableOn_const (1 : ℂ)
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    intro z hz
    rw [show complexJacobiDn k = fun w ↦ (rawTheta4 |k| 0 / rawTheta3 |k| 0) *
      (rawTheta3 |k| w / rawTheta4 |k| w) from funext fun w ↦ by
        simp [complexJacobiDn, hk, hk0, thetaDn_def]]
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [complementaryModulus_abs]
    exact (((differentiable_rawTheta3 ha0 ha1 z).div (differentiable_rawTheta4 ha0 ha1 z)
      (rawTheta4_ne_zero_of_abs_im_lt ha0 ha1 hz')).const_mul _).differentiableWithinAt

/-- Antiperiodicity of `complexJacobiSn k` under shifts by `2 * legendreK k`. -/
theorem complexJacobiSn_add_two_mul_legendreK (k : ℝ) (z : ℂ) :
    complexJacobiSn k (z + 2 * (legendreK k : ℂ)) = -complexJacobiSn k z := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [complexJacobiSn_zero_modulus, legendreK_zero, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      rw [show z + 2 * ((Real.pi : ℂ) / 2) = z + Real.pi by ring, Complex.sin_add_pi]
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      have hK : legendreK |k| = legendreK k := legendreK_abs k
      simp only [complexJacobiSn, hk, hk0, ↓reduceIte, thetaSn_def, ← hK,
        rawTheta1_add_two_mul_legendreK ha0 ha1, rawTheta4_add_two_mul_legendreK ha0 ha1]
      ring
  · simp [complexJacobiSn, hk]

/-- Antiperiodicity of `complexJacobiCn k` under shifts by `2 * legendreK k` for `k ^ 2 < 1`. -/
theorem complexJacobiCn_add_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (z : ℂ) :
    complexJacobiCn k (z + 2 * (legendreK k : ℂ)) = -complexJacobiCn k z := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [complexJacobiCn_zero_modulus, legendreK_zero, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [show z + 2 * ((Real.pi : ℂ) / 2) = z + Real.pi by ring, Complex.cos_add_pi]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hK : legendreK |k| = legendreK k := legendreK_abs k
    simp only [complexJacobiCn, hk, hk0, ↓reduceIte, thetaCn_def, ← hK,
      rawTheta2_add_two_mul_legendreK ha0 ha1, rawTheta4_add_two_mul_legendreK ha0 ha1]
    ring

/-- Periodicity of `complexJacobiDn k` under shifts by `2 * legendreK k`. -/
theorem complexJacobiDn_add_two_mul_legendreK (k : ℝ) (z : ℂ) :
    complexJacobiDn k (z + 2 * (legendreK k : ℂ)) = complexJacobiDn k z := by
  by_cases hk : k ^ 2 < 1
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have ha0 : 0 < |k| := abs_pos.2 hk0
      have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
      have hK : legendreK |k| = legendreK k := legendreK_abs k
      simp only [complexJacobiDn, hk, hk0, ↓reduceIte, thetaDn_def, ← hK,
        rawTheta3_add_two_mul_legendreK ha0 ha1, rawTheta4_add_two_mul_legendreK ha0 ha1]
  · simp [complexJacobiDn, hk]

/-- Periodicity of `complexJacobiSn k` under imaginary shifts by
`2 * Complex.I * legendreK (complementaryModulus k)` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiSn_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiSn k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      complexJacobiSn k z := by
  have ha0 : 0 < |k| := abs_pos.2 hk0
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
  have hcomp : complementaryModulus |k| = complementaryModulus k := complementaryModulus_abs k
  simp only [complexJacobiSn, hk, hk0, ↓reduceIte, thetaSn_def, ← hcomp,
    rawTheta1_add_two_mul_I_mul_legendreK_compl ha0 ha1,
    rawTheta4_add_two_mul_I_mul_legendreK_compl ha0 ha1]
  field_simp [shiftFactor2I_ne_zero |k| z]

/-- Antiperiodicity of `complexJacobiCn k` under imaginary shifts by
`2 * Complex.I * legendreK (complementaryModulus k)` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiCn_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiCn k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -complexJacobiCn k z := by
  have ha0 : 0 < |k| := abs_pos.2 hk0
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
  have hcomp : complementaryModulus |k| = complementaryModulus k := complementaryModulus_abs k
  simp only [complexJacobiCn, hk, hk0, ↓reduceIte, thetaCn_def, ← hcomp,
    rawTheta2_add_two_mul_I_mul_legendreK_compl ha0 ha1,
    rawTheta4_add_two_mul_I_mul_legendreK_compl ha0 ha1]
  field_simp [shiftFactor2I_ne_zero |k| z]

/-- Antiperiodicity of `complexJacobiDn k` under imaginary shifts by
`2 * Complex.I * legendreK (complementaryModulus k)` for `0 < k ^ 2 < 1`. -/
theorem complexJacobiDn_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (z : ℂ) :
    complexJacobiDn k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -complexJacobiDn k z := by
  have ha0 : 0 < |k| := abs_pos.2 hk0
  have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
  have hcomp : complementaryModulus |k| = complementaryModulus k := complementaryModulus_abs k
  simp only [complexJacobiDn, hk, hk0, ↓reduceIte, thetaDn_def, ← hcomp,
    rawTheta3_add_two_mul_I_mul_legendreK_compl ha0 ha1,
    rawTheta4_add_two_mul_I_mul_legendreK_compl ha0 ha1]
  field_simp [shiftFactor2I_ne_zero |k| z]

/-- Fundamental Pythagorean identity `sn(z, k)^2 + cn(z, k)^2 = 1` on the strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `k ^ 2 < 1`. -/
theorem complexJacobiSn_sq_add_complexJacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiSn k z ^ 2 + complexJacobiCn k z ^ 2 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [Complex.sin_sq_add_cos_sq]
  · have ha0 : 0 < |k| := abs_pos.2 hk0
    have ha1 : |k| < 1 := (sq_lt_one_iff_abs_lt_one k).1 hk
    have hcomp : complementaryModulus |k| = complementaryModulus k := complementaryModulus_abs k
    have hz' : |z.im| < legendreK (complementaryModulus |k|) := by rwa [hcomp]
    simp only [complexJacobiSn, complexJacobiCn, hk, hk0, ↓reduceIte]
    exact thetaSn_sq_add_thetaCn_sq_eq_one ha0 ha1 (rawTheta4_ne_zero_of_abs_im_lt ha0 ha1 hz')

end JacobiElliptic

end
