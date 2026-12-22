module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant

import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo

/-!
# Elliptic Lambda Function, Klein's Invariant, and Ramanujan's Class Invariants

Theory of Jacobi's theta constants $\theta_2$ and Mathlib's `jacobiTheta` ($\theta_3$), the
elliptic modular lambda function $\lambda(\tau)$, Klein's absolute invariant $J(\tau)$ and its
bridge $1728 J(\tau) = j(\tau)$ via Weber's level-$2$ Siegel functions, the elliptic singular value
function $\lambda^*(r)$, and Ramanujan's class invariants $G_r$ and $g_r$.

## Main declarations

* `Real.jacobiTheta2`, `Real.jacobiTheta3`, `Real.jacobiTheta2_zero_eq_tprod`,
  `Real.jacobiTheta3_zero_eq_tprod`, `Real.jacobiTheta2_zero_pos`, `Real.jacobiTheta3_zero_pos`.
* `ModularForm.jacobiTheta2Zero`, `ModularForm.tsum_jacobiTheta3_zero_eq_tprod`,
  `ModularForm.tsum_jacobiTheta2_zero_eq_tprod`, `ModularForm.jacobiTheta2Zero_eq_tprod`,
  `ModularForm.jacobiTheta_eq_tprod`, `ModularForm.jacobiTheta2Zero_imag_sqrt`,
  `ModularForm.jacobiTheta_imag_sqrt`, `ModularForm.jacobiTheta_ne_zero`.
* `ModularForm.ellipticLambda`, `ModularForm.kleinInvariant`, `Real.ellipticLambdaStar`,
  `ModularForm.ellipticLambda_eq_neg_siegelFunction_div`,
  `ModularForm.one_sub_ellipticLambda_eq_neg_siegelFunction_div`,
  `ModularForm.ellipticLambda_ne_zero`, `ModularForm.ellipticLambda_ne_one`,
  `ModularForm.mdifferentiable_ellipticLambda`, `ModularForm.mul_kleinInvariant_eq_j`,
  `ModularForm.ellipticLambda_imag_sqrt`, `ModularForm.j_imag_sqrt_eq_ellipticLambdaStar`,
  `ModularForm.ellipticLambda_imag_sqrt_eq_ramanujang`, `Real.ellipticLambdaStar_pos`,
  `Real.ellipticLambdaStar_lt_one`.
* `Real.ramanujanG`, `Real.ramanujang`, `Real.ramanujanG_eq_one_div_mul_tprod`,
  `Real.ramanujang_eq_one_div_mul_tprod`, `ModularForm.siegelFunction_half_half_imag_sqrt`,
  `ModularForm.siegelFunction_half_half_pow_four_imag_sqrt`,
  `ModularForm.siegelFunction_half_zero_imag_sqrt`,
  `ModularForm.siegelFunction_half_zero_pow_four_imag_sqrt`,
  `ModularForm.siegelFunction_zero_half_pow_four_imag_sqrt`.
* `Real.ramanujang_pos`, `Real.ramanujanG_pos`, `Real.ramanujang_lt_ramanujanG`,
  `Real.one_le_ramanujanG`, `Real.ramanujanG_one`, `Real.ramanujanG_eq_one_iff`,
  `Real.ramanujanG_one_div`, `Real.ramanujang_four_div`, `ModularForm.j_imag_sqrt_eq_ramanujanG`,
  `ModularForm.j_imag_sqrt_eq_ramanujang`, `Real.four_mul_ramanujang_pow_eight_mul`,
  `Real.ramanujang_four_mul`, `Real.ramanujanG_eq_of_ramanujang`,
  `Real.two_mul_ramanujang_four_mul_pow_eight`, `Real.ellipticLambdaStar_eq_sqrt_ramanujang`,
  `Real.ellipticLambdaStar_eq_ramanujang_pow_six_mul`, `Real.four_mul_ellipticLambdaStar_sq_mul`,
  `Real.ramanujanG_eq_of_ellipticLambdaStar`, `Real.ellipticLambdaStar_one_div_sq`,
  `Real.ellipticLambdaStar_one`, `Real.strictAntiOn_ellipticLambdaStar`,
  `Real.ellipticLambdaStar_eq_of_one_le`, `Real.ellipticLambdaStar_eq_of_lt_one`,
  `Real.ramanujanG_one_fourth`, `Real.ellipticLambdaStar_four`,
  `Real.ellipticLambdaStar_one_fourth`, `Real.ellipticLambdaStar_one_fourth_ne_sub`,
  `Real.ellipticLambdaStar_div_four`, `Real.ellipticLambdaStar_eq_of_four_mul`.

## References

* John M. Campbell, *Applications of the icosahedral equation for the Rogers-Ramanujan continued
  fraction*, arXiv:2402.02546 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section JacobiTripleProductHelpers

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_sq_lt_one {s : 𝕜} (hs : ‖s‖ < 1) : ‖s ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs two_ne_zero

private lemma summable_norm_pow_succ_sq {s : 𝕜} (hs : ‖s‖ < 1) :
    Summable fun n : ℕ ↦ ‖s ^ ((n + 1) ^ 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg s) hs)
  rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg s) hs.le (by nlinarith)

private lemma summable_norm_pow_mul_succ {s : 𝕜} (hs : ‖s‖ < 1) :
    Summable fun n : ℕ ↦ ‖s ^ (n * (n + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg s) hs)
  rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg s) hs.le
    (Nat.le_mul_of_pos_right n (by omega))

variable [CompleteSpace 𝕜]

private lemma multipliable_one_sub_even {s : 𝕜} (hs : ‖s‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 2) :=
  (TauCeti.multipliable_one_sub_pow_mul (norm_sq_lt_one hs) 1).congr fun _ ↦ by ring

private lemma multipliable_one_add_even {s : 𝕜} (hs : ‖s‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 2) :=
  (TauCeti.multipliable_one_add_pow (norm_sq_lt_one hs)).congr fun _ ↦ by ring

private lemma tsum_jacobiTheta3_zero_aux {s : 𝕜} (hs : ‖s‖ < 1) :
    1 + 2 * ∑' n : ℕ, s ^ ((n + 1) ^ 2) =
      ∏' n : ℕ, (1 - s ^ (2 * n + 2)) * (1 + s ^ (2 * n + 1)) ^ 2 := by
  have hnat := (TauCeti.hasSum_zpow_sq hs).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hnat
  have hsum : HasSum (fun n : ℕ ↦ 2 * s ^ ((n + 1) ^ 2))
      ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) - 1) := by
    convert hnat.congr_fun (fun n ↦ ?_) using 1
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, neg_sq]
      norm_cast
      ring
  have hts : 1 + 2 * ∑' n : ℕ, s ^ ((n + 1) ^ 2) =
      (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    have := hsum.tsum_eq
    rw [tsum_mul_left] at this
    linear_combination this
  have hsub : (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) = ∏' n : ℕ, (1 - s ^ (2 * n + 2)) :=
    tprod_congr fun _ ↦ by ring
  have hm1 := multipliable_one_sub_even hs
  have hm_odd := TauCeti.multipliable_one_add_pow_odd hs
  rw [hts, hsub, mul_comm, sq (∏' n : ℕ, _), ← hm_odd.tprod_mul hm_odd,
    ← hm1.tprod_mul (hm_odd.mul hm_odd)]
  exact tprod_congr fun _ ↦ by rw [sq]

private lemma tsum_jacobiTheta2_zero_aux {s : 𝕜} (hs : ‖s‖ < 1) :
    2 * ∑' n : ℕ, s ^ (n * (n + 1)) =
      2 * ∏' n : ℕ, (1 - s ^ (2 * n + 2)) * (1 + s ^ (2 * n + 2)) ^ 2 := by
  have hjtp := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).mpr
    (TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow (norm_sq_lt_one hs)
      (neg_ne_zero.mpr one_ne_zero))
  have hsum := hjtp.nat_add_neg_add_one
  have hterm : ∀ n : ℕ,
      2 * s ^ (n * (n + 1)) =
        ((-1 : 𝕜) ^ ((n : ℤ) + 1) * (s ^ 2) ^ (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2) *
            (-1 : 𝕜) ^ ((n : ℤ) + 1)) +
          ((-1 : 𝕜) ^ (-((n : ℤ) + 1) + 1) *
            (s ^ 2) ^ ((-((n : ℤ) + 1) + 1) * (-((n : ℤ) + 1) + 1 - 1) / 2) *
            (-1 : 𝕜) ^ (-((n : ℤ) + 1) + 1)) := fun n ↦ by
    have hev : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hpos : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have h1 : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h1]; omega
    have hneg : (-((n : ℤ) + 1) + 1) * (-((n : ℤ) + 1) + 1 - 1) / 2 =
        ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have h1 : (-((n : ℤ) + 1) + 1) * (-((n : ℤ) + 1) + 1 - 1) = ((n * (n + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1]; omega
    have hneg1 : ∀ k : ℤ, (-1 : 𝕜) ^ k * (s ^ 2) ^ ((n * (n + 1) / 2 : ℕ) : ℤ) * (-1 : 𝕜) ^ k =
        s ^ (n * (n + 1)) := fun k ↦ by
      rw [mul_right_comm, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul, zpow_natCast,
        ← pow_mul, Nat.mul_div_cancel' hev]
    rw [hpos, hneg, hneg1, hneg1, two_mul]
  have hts : 2 * ∑' n : ℕ, s ^ (n * (n + 1)) =
      TauCeti.qTheta (s ^ 2) (-1) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [← tsum_mul_left, ← (hsum.congr_fun hterm).tsum_eq]
  have hqtheta : TauCeti.qTheta (s ^ 2) (-1) = 2 * ∏' n : ℕ, (1 + s ^ (2 * n + 2)) ^ 2 := by
    rw [TauCeti.qTheta_def, inv_neg, inv_one]
    exact congrArg₂ (· * ·) (by ring) (tprod_congr fun _ ↦ by ring)
  have hsub : (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) = ∏' n : ℕ, (1 - s ^ (2 * n + 2)) :=
    tprod_congr fun _ ↦ by ring
  have hm1 := multipliable_one_sub_even hs
  have hm2 := multipliable_one_add_even hs
  have hm2sq : Multipliable fun n : ℕ ↦ (1 + s ^ (2 * n + 2)) ^ 2 :=
    (hm2.mul hm2).congr fun _ ↦ (sq _).symm
  rw [hts, hqtheta, hsub, mul_assoc, mul_comm (∏' n : ℕ, (1 + s ^ (2 * n + 2)) ^ 2),
    ← hm1.tprod_mul hm2sq]

end JacobiTripleProductHelpers

private lemma cexp_pi_I_mul_imag_sqrt (r : ℝ) :
    Complex.exp (Real.pi * Complex.I * (Complex.I * (Real.sqrt r : ℂ))) =
      (Real.exp (-Real.pi * Real.sqrt r) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1
  rw [show (Real.pi : ℂ) * Complex.I * (Complex.I * (Real.sqrt r : ℂ)) =
    Real.pi * (Complex.I * Complex.I) * Real.sqrt r by ring, Complex.I_mul_I]
  push_cast; ring

private lemma neg_one_div_imag_sqrt {r : ℝ} (hr : 0 < r) :
    (-1 : ℂ) / (Complex.I * (Real.sqrt r : ℂ)) = Complex.I * (Real.sqrt (1 / r) : ℂ) := by
  have hsr : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; push_cast
  field_simp [hsr, Complex.I_ne_zero]; linear_combination -Complex.I_sq

private lemma two_rpow_quarter_pow_eight : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 8 = 4 := by
  rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul zero_le_two]; norm_num

/-! ### Part 1: Jacobi Theta Series and Theta Constants -/

namespace Real

/-- The real Jacobi theta series
$\theta_2(z, q) = 2 q^{1/4} \sum_{n=0}^\infty q^{n(n+1)} \cos((2n+1) z)$. -/
noncomputable def jacobiTheta2 (z q : ℝ) : ℝ :=
  2 * q ^ ((1 : ℝ) / 4) * ∑' n : ℕ, q ^ (n * (n + 1)) * Real.cos ((2 * n + 1) * z)

/-- Defining series of `Real.jacobiTheta2`. -/
theorem jacobiTheta2_def (z q : ℝ) : jacobiTheta2 z q =
    2 * q ^ ((1 : ℝ) / 4) * ∑' n : ℕ, q ^ (n * (n + 1)) * Real.cos ((2 * n + 1) * z) := rfl

@[simp, grind =] theorem jacobiTheta2_zero_right (z : ℝ) : jacobiTheta2 z 0 = 0 := by
  rw [jacobiTheta2_def, Real.zero_rpow (by norm_num), mul_zero, zero_mul]

/-- Evaluation of `Real.jacobiTheta2` at $z = 0$. -/
theorem jacobiTheta2_zero_left (q : ℝ) :
    jacobiTheta2 0 q = 2 * q ^ ((1 : ℝ) / 4) * ∑' n : ℕ, q ^ (n * (n + 1)) := by
  simp [jacobiTheta2_def]

/-- The real Jacobi theta series
$\theta_3(z, q) = 1 + 2 \sum_{n=1}^\infty q^{n^2} \cos(2n z)$. -/
noncomputable def jacobiTheta3 (z q : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * Real.cos (2 * (n + 1) * z)

/-- Defining series of `Real.jacobiTheta3`. -/
theorem jacobiTheta3_def (z q : ℝ) : jacobiTheta3 z q =
    1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * Real.cos (2 * (n + 1) * z) := rfl

@[simp, grind =] theorem jacobiTheta3_zero_right (z : ℝ) : jacobiTheta3 z 0 = 1 := by
  have h0 : ∀ n : ℕ, (0 : ℝ) ^ ((n + 1) ^ 2) = 0 := fun _ ↦ zero_pow (by positivity)
  simp [jacobiTheta3_def, h0]

/-- Evaluation of `Real.jacobiTheta3` at $z = 0$. -/
theorem jacobiTheta3_zero_left (q : ℝ) :
    jacobiTheta3 0 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by simp [jacobiTheta3_def]

/-- Jacobi infinite-product representation of $\theta_2(0, q)$ for $0 < q < 1$. -/
theorem jacobiTheta2_zero_eq_tprod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    jacobiTheta2 0 q =
      2 * q ^ ((1 : ℝ) / 4) * ∏' n : ℕ, (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2)) ^ 2 := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  rw [jacobiTheta2_zero_left]; linear_combination q ^ ((1 : ℝ) / 4) * tsum_jacobiTheta2_zero_aux hqn

/-- Jacobi infinite-product representation of $\theta_3(0, q)$ for $0 \le q < 1$. -/
theorem jacobiTheta3_zero_eq_tprod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta3 0 q = ∏' n : ℕ, (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 1)) ^ 2 := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  rw [jacobiTheta3_zero_left]; exact tsum_jacobiTheta3_zero_aux hqn

/-- Strict positivity $0 < \theta_2(0, q)$ for $0 < q < 1$. -/
theorem jacobiTheta2_zero_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < jacobiTheta2 0 q := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hsum : Summable fun n : ℕ ↦ q ^ (n * (n + 1)) := (summable_norm_pow_mul_succ hqn).of_norm
  have hts : 0 < ∑' n : ℕ, q ^ (n * (n + 1)) := by
    rw [hsum.tsum_eq_zero_add]
    have hnn : 0 ≤ ∑' n : ℕ, q ^ ((n + 1) * (n + 1 + 1)) := tsum_nonneg fun _ ↦ pow_nonneg hq0.le _
    simp only [zero_mul, pow_zero]; linarith
  rw [jacobiTheta2_zero_left]; exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hq0 _)) hts

/-- Strict positivity $0 < \theta_3(0, q)$ for $0 \le q < 1$. -/
theorem jacobiTheta3_zero_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < jacobiTheta3 0 q := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hsum : Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) := (summable_norm_pow_succ_sq hqn).of_norm
  rw [jacobiTheta3_zero_left, hsum.tsum_eq_zero_add]
  have hnn : 0 ≤ ∑' n : ℕ, q ^ ((n + 1 + 1) ^ 2) := tsum_nonneg fun _ ↦ pow_nonneg hq0 _
  linarith [pow_nonneg hq0 ((0 + 1) ^ 2)]

/-- The elliptic lambda singular value function
$\lambda^*(r) = \theta_2(0, e^{-\pi\sqrt{r}})^2 / \theta_3(0, e^{-\pi\sqrt{r}})^2$. -/
noncomputable def ellipticLambdaStar (r : ℝ) : ℝ :=
  jacobiTheta2 0 (Real.exp (-Real.pi * Real.sqrt r)) ^ 2 /
    jacobiTheta3 0 (Real.exp (-Real.pi * Real.sqrt r)) ^ 2

/-- Defining quotient of `Real.ellipticLambdaStar`. -/
theorem ellipticLambdaStar_def (r : ℝ) : ellipticLambdaStar r =
    jacobiTheta2 0 (Real.exp (-Real.pi * Real.sqrt r)) ^ 2 /
      jacobiTheta3 0 (Real.exp (-Real.pi * Real.sqrt r)) ^ 2 := rfl

/-- Strict positivity $0 < \lambda^*(r)$ for $0 < r$. -/
theorem ellipticLambdaStar_pos {r : ℝ} (hr : 0 < r) : 0 < ellipticLambdaStar r := by
  have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt r) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * Real.sqrt r) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, Real.sqrt_pos.mpr hr])
  rw [ellipticLambdaStar_def]; exact div_pos (sq_pos_of_pos (jacobiTheta2_zero_pos hq0 hq1))
    (sq_pos_of_pos (jacobiTheta3_zero_pos hq0.le hq1))

end Real

namespace ModularForm

open UpperHalfPlane hiding I
open scoped Manifold

/-- Jacobi's theta constant
$\theta_2(0, e^{\pi i\tau}) = 2 e^{\pi i\tau / 4} \sum_{n=0}^\infty e^{\pi i\tau n(n+1)}$. -/
noncomputable def jacobiTheta2Zero (τ : UpperHalfPlane) : ℂ :=
  2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
    ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (τ : ℂ)) ^ (n * (n + 1))

/-- Defining series of `ModularForm.jacobiTheta2Zero`. -/
theorem jacobiTheta2Zero_def (τ : UpperHalfPlane) : jacobiTheta2Zero τ =
    2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
      ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (τ : ℂ)) ^ (n * (n + 1)) := rfl

/-- Jacobi triple product formula for $\theta_3(0, s)$ on $\lVert s \rVert < 1$. -/
theorem tsum_jacobiTheta3_zero_eq_tprod {s : ℂ} (hs : ‖s‖ < 1) :
    1 + 2 * ∑' n : ℕ, s ^ ((n + 1) ^ 2) =
      ∏' n : ℕ, (1 - s ^ (2 * n + 2)) * (1 + s ^ (2 * n + 1)) ^ 2 :=
  tsum_jacobiTheta3_zero_aux hs

/-- Jacobi triple product formula for $2 \sum_{n=0}^\infty s^{n(n+1)}$ on $\lVert s \rVert < 1$. -/
theorem tsum_jacobiTheta2_zero_eq_tprod {s : ℂ} (hs : ‖s‖ < 1) :
    2 * ∑' n : ℕ, s ^ (n * (n + 1)) =
      2 * ∏' n : ℕ, (1 - s ^ (2 * n + 2)) * (1 + s ^ (2 * n + 2)) ^ 2 :=
  tsum_jacobiTheta2_zero_aux hs

/-- Jacobi infinite-product representation of `ModularForm.jacobiTheta2Zero` on `UpperHalfPlane`. -/
theorem jacobiTheta2Zero_eq_tprod (τ : UpperHalfPlane) :
    jacobiTheta2Zero τ =
      2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
        ∏' n : ℕ, (1 - Complex.exp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 2)) *
          (1 + Complex.exp (Real.pi * Complex.I * (τ : ℂ)) ^ (2 * n + 2)) ^ 2 := by
  have h := tsum_jacobiTheta2_zero_eq_tprod
    (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos)
  rw [jacobiTheta2Zero_def]; linear_combination Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) * h

/-- Jacobi infinite-product representation of Mathlib's `jacobiTheta` on the upper half-plane. -/
theorem jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∏' n : ℕ, (1 - Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 2)) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1)) ^ 2 := by
  rw [jacobiTheta_eq_tsum_nat hτ,
    ← tsum_jacobiTheta3_zero_eq_tprod
      (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)]
  refine congrArg (1 + 2 * ·) (tsum_congr fun n ↦ ?_)
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- Compatibility of `ModularForm.jacobiTheta2Zero` along $\tau = i\sqrt{r}$ ($r > 0$) with
`Real.jacobiTheta2`. -/
theorem jacobiTheta2Zero_imag_sqrt {r : ℝ} (hr : 0 < r) :
    jacobiTheta2Zero ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      (Real.jacobiTheta2 0 (Real.exp (-Real.pi * Real.sqrt r)) : ℂ) := by
  have hexp4 : Complex.exp (Real.pi * Complex.I * (Complex.I * (Real.sqrt r : ℂ)) / 4) =
      (((Real.exp (-Real.pi * Real.sqrt r)) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Real.exp_mul, Complex.ofReal_exp]; congr 1
    rw [show (Real.pi : ℂ) * Complex.I * (Complex.I * (Real.sqrt r : ℂ)) / 4 =
      Real.pi * (Complex.I * Complex.I) * Real.sqrt r / 4 by ring, Complex.I_mul_I]
    push_cast; ring
  rw [jacobiTheta2Zero_def, Real.jacobiTheta2_zero_left]
  simp only [cexp_pi_I_mul_imag_sqrt r, hexp4, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_tsum, Complex.ofReal_pow]

/-- Compatibility of `jacobiTheta` along $\tau = i\sqrt{r}$ ($r > 0$) with
`Real.jacobiTheta3`. -/
theorem jacobiTheta_imag_sqrt {r : ℝ} (hr : 0 < r) :
    jacobiTheta (Complex.I * Real.sqrt r) =
      (Real.jacobiTheta3 0 (Real.exp (-Real.pi * Real.sqrt r)) : ℂ) := by
  rw [jacobiTheta_eq_tsum_nat (by simp [hr]), Real.jacobiTheta3_zero_left]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_tsum, Complex.ofReal_pow, ← cexp_pi_I_mul_imag_sqrt r]
  refine congrArg (1 + 2 * ·) (tsum_congr fun n ↦ ?_)
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- `jacobiTheta` vanishes nowhere on the upper half-plane. -/
theorem jacobiTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  have h : jacobiTheta τ = ∑' k : ℤ, Complex.exp (Real.pi * Complex.I * τ) ^ (k ^ 2) := by
    rw [jacobiTheta]
    refine tsum_congr fun k ↦ ?_
    rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  rw [h]
  exact TauCeti.tsum_zpow_sq_ne_zero
    (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)

/-! ### Part 2: Elliptic Lambda Function and Klein's Absolute Invariant -/

/-- The elliptic modular lambda function
$\lambda(\tau) = \theta_2(0, e^{\pi i\tau})^4 / \theta_3(0, e^{\pi i\tau})^4$ on `UpperHalfPlane`.
-/
noncomputable def ellipticLambda (τ : UpperHalfPlane) : ℂ :=
  jacobiTheta2Zero τ ^ 4 / jacobiTheta (τ : ℂ) ^ 4

/-- Defining quotient of `ModularForm.ellipticLambda`. -/
theorem ellipticLambda_def (τ : UpperHalfPlane) :
    ellipticLambda τ = jacobiTheta2Zero τ ^ 4 / jacobiTheta (τ : ℂ) ^ 4 := rfl

/-- Klein's absolute invariant
$J(\tau) = \frac{4}{27} \frac{(1 - \lambda(\tau) + \lambda(\tau)^2)^3}
{\lambda(\tau)^2 (1 - \lambda(\tau))^2}$ on `UpperHalfPlane`. -/
noncomputable def kleinInvariant (τ : UpperHalfPlane) : ℂ :=
  (4 / 27 : ℂ) * (1 - ellipticLambda τ + ellipticLambda τ ^ 2) ^ 3 /
    (ellipticLambda τ ^ 2 * (1 - ellipticLambda τ) ^ 2)

/-- Defining rational expression of `ModularForm.kleinInvariant`. -/
theorem kleinInvariant_def (τ : UpperHalfPlane) : kleinInvariant τ =
    (4 / 27 : ℂ) * (1 - ellipticLambda τ + ellipticLambda τ ^ 2) ^ 3 /
      (ellipticLambda τ ^ 2 * (1 - ellipticLambda τ) ^ 2) := rfl

private lemma siegelFunction_level2_pow_four_ne_zero (τ : UpperHalfPlane) :
    TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 ≠ 0 ∧
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4 ≠ 0 ∧
      TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4 ≠ 0 := by
  have h : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 *
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4 *
      TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4 ≠ 0 := by
    rw [TauCeti.ModularForm.siegelFunction_pow_four_mul_mul τ]; norm_num
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul h⟩

/-- Level-$2$ Siegel quotient representation
$\lambda(\tau) = -g_{(0, 1/2)}(\tau)^4 / g_{(1/2, 1/2)}(\tau)^4$. -/
theorem ellipticLambda_eq_neg_siegelFunction_div (τ : UpperHalfPlane) :
    ellipticLambda τ = -(TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4) /
      (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * (τ : ℂ))
  have hs : ‖s‖ < 1 := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos
  have hm_sub := multipliable_one_sub_even hs; have hm_even := multipliable_one_add_even hs
  have hm_odd := TauCeti.multipliable_one_add_pow_odd hs
  set E_sub : ℂ := ∏' n : ℕ, (1 - s ^ (2 * n + 2))
  set E_even : ℂ := ∏' n : ℕ, (1 + s ^ (2 * n + 2))
  set E_odd : ℂ := ∏' n : ℕ, (1 + s ^ (2 * n + 1))
  have hθ2 : jacobiTheta2Zero τ =
      2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) * (E_sub * E_even ^ 2) := by
    rw [jacobiTheta2Zero_eq_tprod]; congr 1
    rw [sq E_even, ← hm_even.tprod_mul hm_even, ← hm_sub.tprod_mul (hm_even.mul hm_even)]
    exact (tprod_congr fun _ ↦ by rw [sq]).symm
  have hθ3 : jacobiTheta (τ : ℂ) = E_sub * E_odd ^ 2 := by
    rw [jacobiTheta_eq_tprod τ.im_pos, sq E_odd, ← hm_odd.tprod_mul hm_odd,
      ← hm_sub.tprod_mul (hm_odd.mul hm_odd)]
    exact (tprod_congr fun _ ↦ by rw [sq]).symm
  have hprod_ne : E_sub * E_odd ^ 2 ≠ 0 := hθ3 ▸ jacobiTheta_ne_zero τ.im_pos
  have hsub_ne : E_sub ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hodd_ne : E_odd ≠ 0 := fun h ↦ right_ne_zero_of_mul hprod_ne (by simp [h])
  have hg0 : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 =
      16 * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 3) * E_even ^ 8 := by
    rw [TauCeti.ModularForm.siegelFunction_zero_half τ.im_pos]
    have hq_even : (∏' n : ℕ, (1 + Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1))) =
        E_even := by
      rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
      exact tprod_congr fun _ ↦ by dsimp only [s]; ring
    have hI4 : (2 * Complex.I : ℂ) ^ 4 = 16 := by rw [mul_pow, Complex.I_pow_four]; norm_num
    have hexp4 : Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 6) ^ 4 =
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 3) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hq_even, mul_pow, mul_pow, hI4, hexp4, ← pow_mul]
  have hg2 : TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4 =
      -Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 3)) * E_odd ^ 8 := by
    rw [TauCeti.ModularForm.siegelFunction_half_half τ.im_pos]
    have h4 : Complex.exp (-(Real.pi * Complex.I / 4)) ^ 4 = -1 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_neg_pi_mul_I]; congr 1; push_cast; ring
    have hexp4 : Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 12)) ^ 4 =
        Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 3)) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    dsimp only [E_odd, s]; rw [mul_pow, mul_pow, neg_pow, h4, hexp4, ← pow_mul]; norm_num
  have hexp_s : Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) ^ 4 *
      Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 3)) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 3) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have he3_ne : Complex.exp (-(Real.pi * Complex.I * (τ : ℂ) / 3)) ≠ 0 := Complex.exp_ne_zero _
  rw [ellipticLambda_def, hθ2, hθ3, hg0, hg2]; field_simp [hsub_ne, hodd_ne, he3_ne]
  linear_combination 16 * E_even ^ 8 * hexp_s

/-- Level-$2$ Siegel quotient representation
$1 - \lambda(\tau) = -g_{(1/2, 0)}(\tau)^4 / g_{(1/2, 1/2)}(\tau)^4$. -/
theorem one_sub_ellipticLambda_eq_neg_siegelFunction_div (τ : UpperHalfPlane) :
    1 - ellipticLambda τ = -(TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4) /
      (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) := by
  have hw := TauCeti.ModularForm.siegelFunction_pow_four_add_add τ
  have hg2 := (siegelFunction_level2_pow_four_ne_zero τ).2.2
  rw [ellipticLambda_eq_neg_siegelFunction_div]
  generalize TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 = u,
    TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4 = v,
    TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4 = w at hw hg2 ⊢
  field_simp [hg2]; linear_combination hw

/-- `ModularForm.ellipticLambda` vanishes nowhere on `UpperHalfPlane`. -/
@[simp] theorem ellipticLambda_ne_zero (τ : UpperHalfPlane) : ellipticLambda τ ≠ 0 := by
  rw [ellipticLambda_eq_neg_siegelFunction_div]
  exact div_ne_zero (neg_ne_zero.mpr (siegelFunction_level2_pow_four_ne_zero τ).1)
    (siegelFunction_level2_pow_four_ne_zero τ).2.2

/-- `ModularForm.ellipticLambda` never takes the value $1$ on `UpperHalfPlane`. -/
theorem ellipticLambda_ne_one (τ : UpperHalfPlane) : ellipticLambda τ ≠ 1 := fun h ↦ by
  have h1 := one_sub_ellipticLambda_eq_neg_siegelFunction_div τ; rw [h, sub_self] at h1
  exact div_ne_zero (neg_ne_zero.mpr (siegelFunction_level2_pow_four_ne_zero τ).2.1)
    (siegelFunction_level2_pow_four_ne_zero τ).2.2 h1.symm

/-- `ModularForm.ellipticLambda` is holomorphic on `UpperHalfPlane`. -/
theorem mdifferentiable_ellipticLambda : MDiff ellipticLambda := by
  have hg0 := (TauCeti.ModularForm.mdifferentiable_siegelFunction ![0, 1 / 2]).pow 4
  have hg2 := (TauCeti.ModularForm.mdifferentiable_siegelFunction ![1 / 2, 1 / 2]).pow 4
  convert hg0.neg.mul (hg2.inv fun τ ↦ (siegelFunction_level2_pow_four_ne_zero τ).2.2) using 1
  ext τ; simp only [ellipticLambda_eq_neg_siegelFunction_div, div_eq_mul_inv, Pi.mul_apply,
    Pi.neg_apply, Pi.pow_apply, Pi.inv_apply]

/-- Bridge between Klein's absolute invariant and the modular $j$-invariant:
$1728 J(\tau) = j(\tau)$ for all $\tau \in \mathbb{H}$. -/
theorem mul_kleinInvariant_eq_j (τ : UpperHalfPlane) :
    (1728 : ℂ) * kleinInvariant τ = TauCeti.ModularForm.j τ := by
  have h_sum := TauCeti.ModularForm.siegelFunction_pow_four_add_add τ
  have h_prod := TauCeti.ModularForm.siegelFunction_pow_four_mul_mul τ
  have h_cub : ((TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) ^ 3 + 16) ^ 3 =
      TauCeti.ModularForm.j τ * (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) ^ 3 := by
    simpa only [← pow_mul] using
      TauCeti.ModularForm.siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ
  have hne := siegelFunction_level2_pow_four_ne_zero τ
  have h1 := one_sub_ellipticLambda_eq_neg_siegelFunction_div τ
  have h0 := ellipticLambda_eq_neg_siegelFunction_div τ
  rw [kleinInvariant_def]
  have h_num : 1 - ellipticLambda τ + ellipticLambda τ ^ 2 =
      1 - ellipticLambda τ + (-TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 /
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4) ^ 2 := by rw [h0]
  rw [h_num, h1, h0]
  generalize TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ ^ 4 = u,
    TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ ^ 4 = v,
    TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ ^ 4 = w at h_sum h_prod h_cub hne ⊢
  rcases hne with ⟨hu, hv, hw⟩; field_simp [hu, hv, hw]
  have h_quad : w * (-v * w + u ^ 2) = w ^ 3 + 16 := by
    linear_combination (u - w) * w * h_sum - h_prod
  have h_pow3 : w ^ 3 * (-v * w + u ^ 2) ^ 3 = TauCeti.ModularForm.j τ * w ^ 3 := by
    calc w ^ 3 * (-v * w + u ^ 2) ^ 3 = (w * (-v * w + u ^ 2)) ^ 3 := by ring
      _ = (w ^ 3 + 16) ^ 3 := by rw [h_quad]
      _ = TauCeti.ModularForm.j τ * w ^ 3 := h_cub
  have h_j : (-v * w + u ^ 2) ^ 3 = TauCeti.ModularForm.j τ :=
    mul_left_cancel₀ (pow_ne_zero 3 hw) (by linear_combination h_pow3)
  have h_uv : u ^ 2 * v ^ 2 * w ^ 2 = 256 := by linear_combination (u * v * w - 16) * h_prod
  linear_combination 6912 * h_j - 27 * TauCeti.ModularForm.j τ * h_uv

/-- Compatibility of `ModularForm.ellipticLambda` along $\tau = i\sqrt{r}$ ($r > 0$) with
`Real.ellipticLambdaStar`: $\lambda(i\sqrt{r}) = \lambda^*(r)^2$. -/
theorem ellipticLambda_imag_sqrt {r : ℝ} (hr : 0 < r) :
    ellipticLambda ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      ((Real.ellipticLambdaStar r : ℝ) : ℂ) ^ 2 := by
  rw [ellipticLambda_def, jacobiTheta2Zero_imag_sqrt hr, UpperHalfPlane.coe_mk,
    jacobiTheta_imag_sqrt hr, Real.ellipticLambdaStar_def]
  push_cast; ring

/-- Expression of $j(i\sqrt{r})$ in terms of `Real.ellipticLambdaStar r` for $r > 0$. -/
theorem j_imag_sqrt_eq_ellipticLambdaStar {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      ((256 * (1 - Real.ellipticLambdaStar r ^ 2 + Real.ellipticLambdaStar r ^ 4) ^ 3 /
        (Real.ellipticLambdaStar r ^ 4 * (1 - Real.ellipticLambdaStar r ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [← mul_kleinInvariant_eq_j, kleinInvariant_def, ellipticLambda_imag_sqrt hr]; push_cast; ring

end ModularForm

/-! ### Part 3: Ramanujan's Class Invariants $G_r$ and $g_r$ -/

namespace Real

/-- Ramanujan's class invariant
$G_r = 2^{-1/4} e^{\pi\sqrt{r}/24} \prod_{n=0}^\infty (1 + e^{-(2n+1)\pi\sqrt{r}})$. -/
noncomputable def ramanujanG (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r / 24) *
    ∏' n : ℕ, (1 + Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r))

/-- Defining infinite product of `Real.ramanujanG`. -/
theorem ramanujanG_def (r : ℝ) : ramanujanG r =
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r / 24) *
      ∏' n : ℕ, (1 + Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r)) := rfl

/-- Reciprocal-prefactor product form of `Real.ramanujanG`. -/
theorem ramanujanG_eq_one_div_mul_tprod (r : ℝ) :
    ramanujanG r = 1 / ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * Real.sqrt r / 24)) *
      ∏' j : ℕ, (1 + Real.exp (-(2 * (j : ℝ) + 1) * Real.pi * Real.sqrt r)) := by
  rw [ramanujanG_def, show -(1 / 4 : ℝ) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg zero_le_two,
    show -Real.pi * Real.sqrt r / 24 = -(Real.pi * Real.sqrt r / 24) by ring, Real.exp_neg]
  congr 1; field_simp

/-- Ramanujan's class invariant
$g_r = 2^{-1/4} e^{\pi\sqrt{r}/24} \prod_{n=0}^\infty (1 - e^{-(2n+1)\pi\sqrt{r}})$. -/
noncomputable def ramanujang (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r / 24) *
    ∏' n : ℕ, (1 - Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r))

/-- Defining infinite product of `Real.ramanujang`. -/
theorem ramanujang_def (r : ℝ) : ramanujang r =
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r / 24) *
      ∏' n : ℕ, (1 - Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r)) := rfl

/-- Reciprocal-prefactor product form of `Real.ramanujang`. -/
theorem ramanujang_eq_one_div_mul_tprod (r : ℝ) :
    ramanujang r = 1 / ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * Real.sqrt r / 24)) *
      ∏' j : ℕ, (1 - Real.exp (-(2 * (j : ℝ) + 1) * Real.pi * Real.sqrt r)) := by
  rw [ramanujang_def, show -(1 / 4 : ℝ) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg zero_le_two,
    show -Real.pi * Real.sqrt r / 24 = -(Real.pi * Real.sqrt r / 24) by ring, Real.exp_neg]
  congr 1; field_simp

private lemma exp_neg_odd_pi_sqrt (r : ℝ) (n : ℕ) :
    Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r) =
      Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1) := by
  rw [← exp_natCast_mul]; congr 1; push_cast; ring

private lemma tprod_one_add_exp_sqrt (r : ℝ) :
    (∏' n : ℕ, (1 + Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r))) =
      ∏' n : ℕ, (1 + Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1)) :=
  tprod_congr fun _ ↦ by rw [exp_neg_odd_pi_sqrt]

private lemma tprod_one_sub_exp_sqrt (r : ℝ) :
    (∏' n : ℕ, (1 - Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt r))) =
      ∏' n : ℕ, (1 - Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1)) :=
  tprod_congr fun _ ↦ by rw [exp_neg_odd_pi_sqrt]

private lemma norm_exp_neg_pi_sqrt_lt_one {r : ℝ} (hr : 0 < r) :
    ‖Real.exp (-Real.pi * Real.sqrt r)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, Real.sqrt_pos.mpr hr]

/-- Strict positivity $0 < g_r$ for $r > 0$. -/
theorem ramanujang_pos {r : ℝ} (hr : 0 < r) : 0 < ramanujang r := by
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  have hqn : ‖q‖ < 1 := norm_exp_neg_pi_sqrt_lt_one hr; have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0] at hqn
  have hm := TauCeti.multipliable_one_sub_pow_odd hqn
  have hle : 0 ≤ ∏' n : ℕ, (1 - q ^ (2 * n + 1)) :=
    ge_of_tendsto hm.tendsto_prod_tprod_nat (Filter.Eventually.of_forall fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
  rw [ramanujang_def, tprod_one_sub_exp_sqrt]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _))
    (lt_of_le_of_ne hle (TauCeti.tprod_one_sub_pow_odd_ne_zero hqn).symm)

/-- Strict positivity $0 < G_r$ for $r > 0$. -/
theorem ramanujanG_pos {r : ℝ} (hr : 0 < r) : 0 < ramanujanG r := by
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  have hqn : ‖q‖ < 1 := norm_exp_neg_pi_sqrt_lt_one hr; have hq0 : 0 < q := Real.exp_pos _
  have hm := TauCeti.multipliable_one_add_pow_odd hqn
  have hfn : ∀ N : ℕ, 1 ≤ ∏ n ∈ Finset.range N, (1 + q ^ (2 * n + 1)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ]; nlinarith [pow_pos hq0 (2 * N + 1)]
  rw [ramanujanG_def, tprod_one_add_exp_sqrt]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)) (zero_lt_one.trans_le
    (ge_of_tendsto hm.tendsto_prod_tprod_nat (Filter.Eventually.of_forall hfn)))

end Real

namespace ModularForm

open UpperHalfPlane hiding I

private lemma cexp_neg_pi_I_imag_sqrt_div_twelve (r : ℝ) :
    Complex.exp (-(Real.pi * Complex.I * (Complex.I * (Real.sqrt r : ℂ)) / 12)) =
      ((Real.exp (Real.pi * Real.sqrt r / 24) : ℂ) ^ 2) := by
  rw [← Complex.ofReal_pow, sq, ← Real.exp_add, Complex.ofReal_exp]; congr 1
  rw [show -((Real.pi : ℂ) * Complex.I * (Complex.I * (Real.sqrt r : ℂ)) / 12) =
    -(Real.pi * (Complex.I * Complex.I) * Real.sqrt r / 12) by ring, Complex.I_mul_I]
  push_cast; ring

private lemma sqrt_two_mul_rpow_neg_quarter_sq :
    (Real.sqrt 2 : ℂ) * (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ^ 2 = 1 := by
  have h2 : Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]; norm_num
  exact_mod_cast h2

private lemma sqrt_two_pow_four_complex : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  have hr2 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  exact_mod_cast hr2

private lemma ofReal_tprod {f : ℕ → ℝ} (hm : Multipliable f) :
    (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) :=
  (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq

/-- Evaluation of $g_{(1/2, 1/2)}(i\sqrt{r})$ ($r > 0$) in terms of `Real.ramanujanG`:
$g_{(1/2, 1/2)}(i\sqrt{r}) = -e^{-\pi i / 4} \sqrt{2}\, G_r^2$. -/
theorem siegelFunction_half_half_imag_sqrt {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt r) =
      -Complex.exp (-(Real.pi * Complex.I / 4)) * Real.sqrt 2 * (Real.ramanujanG r : ℂ) ^ 2 := by
  have him : 0 < (Complex.I * (Real.sqrt r : ℂ)).im := by simp [hr]
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  have htprod : (∏' n : ℕ, (1 + (q : ℂ) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 + q ^ (2 * n + 1)) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow] using
      ofReal_tprod (TauCeti.multipliable_one_add_pow_odd (Real.norm_exp_neg_pi_sqrt_lt_one hr))
  rw [TauCeti.ModularForm.siegelFunction_half_half him, cexp_pi_I_mul_imag_sqrt r,
    cexp_neg_pi_I_imag_sqrt_div_twelve r, htprod, Real.ramanujanG_def,
    Real.tprod_one_add_exp_sqrt r]
  simp only [Complex.ofReal_mul]
  linear_combination Complex.exp (-(Real.pi * Complex.I / 4)) *
    ((Real.exp (Real.pi * Real.sqrt r / 24) : ℂ) ^ 2 *
      ((∏' n : ℕ, (1 + q ^ (2 * n + 1)) : ℝ) : ℂ) ^ 2) * sqrt_two_mul_rpow_neg_quarter_sq

/-- Fourth-power evaluation $g_{(1/2, 1/2)}(i\sqrt{r})^4 = -4 G_r^8$ for $r > 0$. -/
theorem siegelFunction_half_half_pow_four_imag_sqrt {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt r) ^ 4 =
      -4 * (Real.ramanujanG r : ℂ) ^ 8 := by
  have h4 : Complex.exp (-(Real.pi * Complex.I / 4)) ^ 4 = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg_pi_mul_I]; congr 1; push_cast; ring
  rw [siegelFunction_half_half_imag_sqrt hr, mul_pow, mul_pow, neg_pow, h4,
    sqrt_two_pow_four_complex, ← pow_mul]; ring

/-- Evaluation of $g_{(1/2, 0)}(i\sqrt{r})$ ($r > 0$) in terms of `Real.ramanujang`:
$g_{(1/2, 0)}(i\sqrt{r}) = -\sqrt{2}\, g_r^2$. -/
theorem siegelFunction_half_zero_imag_sqrt {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) =
      -Real.sqrt 2 * (Real.ramanujang r : ℂ) ^ 2 := by
  have him : 0 < (Complex.I * (Real.sqrt r : ℂ)).im := by simp [hr]
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  have htprod : (∏' n : ℕ, (1 - (q : ℂ) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 - q ^ (2 * n + 1)) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using
      ofReal_tprod (TauCeti.multipliable_one_sub_pow_odd (Real.norm_exp_neg_pi_sqrt_lt_one hr))
  rw [TauCeti.ModularForm.siegelFunction_half_zero him, cexp_pi_I_mul_imag_sqrt r,
    cexp_neg_pi_I_imag_sqrt_div_twelve r, htprod, Real.ramanujang_def,
    Real.tprod_one_sub_exp_sqrt r]
  simp only [Complex.ofReal_mul]
  linear_combination ((Real.exp (Real.pi * Real.sqrt r / 24) : ℂ) ^ 2 *
    ((∏' n : ℕ, (1 - q ^ (2 * n + 1)) : ℝ) : ℂ) ^ 2) * sqrt_two_mul_rpow_neg_quarter_sq

/-- Fourth-power evaluation $g_{(1/2, 0)}(i\sqrt{r})^4 = 4 g_r^8$ for $r > 0$. -/
theorem siegelFunction_half_zero_pow_four_imag_sqrt {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) ^ 4 =
      4 * (Real.ramanujang r : ℂ) ^ 8 := by
  rw [siegelFunction_half_zero_imag_sqrt hr, mul_pow, neg_pow, sqrt_two_pow_four_complex, ← pow_mul]
  norm_num

/-- Fourth-power evaluation $g_{(0, 1/2)}(i\sqrt{r})^4 = 4 (G_r^8 - g_r^8)$ for $r > 0$. -/
theorem siegelFunction_zero_half_pow_four_imag_sqrt {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.siegelFunction ![0, 1 / 2] (Complex.I * Real.sqrt r) ^ 4 =
      4 * ((Real.ramanujanG r : ℂ) ^ 8 - (Real.ramanujang r : ℂ) ^ 8) := by
  have hw := TauCeti.ModularForm.siegelFunction_pow_four_add_add
    ⟨Complex.I * Real.sqrt r, by simp [hr]⟩
  simp only [siegelFunction_half_zero_pow_four_imag_sqrt hr,
    siegelFunction_half_half_pow_four_imag_sqrt hr] at hw
  linear_combination hw

/-- Weber-cubic formula $j(i\sqrt{r}) = 64 (4 G_r^{24} - 1)^3 / G_r^{24}$ for $r > 0$. -/
theorem j_imag_sqrt_eq_ramanujanG {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      ((64 * (4 * Real.ramanujanG r ^ 24 - 1) ^ 3 / Real.ramanujanG r ^ 24 : ℝ) : ℂ) := by
  have hcub := TauCeti.ModularForm.siegelFunction_half_half_pow_twelve_add_sixteen_pow_three
    ⟨Complex.I * Real.sqrt r, by simp [hr]⟩
  have hg2 : TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt r) ^ 12 =
      -64 * (Real.ramanujanG r : ℂ) ^ 24 := by
    calc TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt r) ^ 12
        = (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt r) ^ 4) ^ 3 :=
          by ring
      _ = -64 * (Real.ramanujanG r : ℂ) ^ 24 := by
          rw [siegelFunction_half_half_pow_four_imag_sqrt hr]; ring
  have hG_ne : (Real.ramanujanG r : ℂ) ^ 24 ≠ 0 :=
    pow_ne_zero 24 (Complex.ofReal_ne_zero.mpr (Real.ramanujanG_pos hr).ne')
  change _ = _ at hcub; rw [hg2] at hcub; push_cast; rw [eq_div_iff hG_ne]
  linear_combination hcub / 64

/-- Weber-cubic formula $j(i\sqrt{r}) = 64 (4 g_r^{24} + 1)^3 / g_r^{24}$ for $r > 0$. -/
theorem j_imag_sqrt_eq_ramanujang {r : ℝ} (hr : 0 < r) :
    TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      ((64 * (4 * Real.ramanujang r ^ 24 + 1) ^ 3 / Real.ramanujang r ^ 24 : ℝ) : ℂ) := by
  have hcub := TauCeti.ModularForm.siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three
    ⟨Complex.I * Real.sqrt r, by simp [hr]⟩
  have hg1 : TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) ^ 12 =
      64 * (Real.ramanujang r : ℂ) ^ 24 := by
    calc TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) ^ 12
        = (TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) ^ 4) ^ 3 :=
          by ring
      _ = 64 * (Real.ramanujang r : ℂ) ^ 24 := by
          rw [siegelFunction_half_zero_pow_four_imag_sqrt hr]; ring
  have hg_ne : (Real.ramanujang r : ℂ) ^ 24 ≠ 0 :=
    pow_ne_zero 24 (Complex.ofReal_ne_zero.mpr (Real.ramanujang_pos hr).ne')
  change _ = _ at hcub; rw [hg1] at hcub; push_cast; rw [eq_div_iff hg_ne]
  linear_combination -hcub / 64

end ModularForm

namespace Real

private lemma ellipticLambdaStar_sq_eq_ramanujan {r : ℝ} (hr : 0 < r) :
    ellipticLambdaStar r ^ 2 = (ramanujanG r ^ 8 - ramanujang r ^ 8) / ramanujanG r ^ 8 := by
  have hc := ModularForm.ellipticLambda_imag_sqrt hr
  rw [ModularForm.ellipticLambda_eq_neg_siegelFunction_div] at hc
  simp only [ModularForm.siegelFunction_zero_half_pow_four_imag_sqrt hr,
    ModularForm.siegelFunction_half_half_pow_four_imag_sqrt hr] at hc
  have hG_ne : (ramanujanG r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ramanujanG_pos hr).ne'
  exact Complex.ofReal_injective (by push_cast; rw [← hc]; field_simp [hG_ne])

private lemma one_sub_ellipticLambdaStar_sq_eq_ramanujan {r : ℝ} (hr : 0 < r) :
    1 - ellipticLambdaStar r ^ 2 = ramanujang r ^ 8 / ramanujanG r ^ 8 := by
  have hG : ramanujanG r ≠ 0 := (ramanujanG_pos hr).ne'
  rw [ellipticLambdaStar_sq_eq_ramanujan hr]; field_simp [hG]; ring

/-- Quartic coupling identity $4 g_r^8 G_r^8 (G_r^8 - g_r^8) = 1$ for $r > 0$. -/
theorem four_mul_ramanujang_pow_eight_mul {r : ℝ} (hr : 0 < r) :
    4 * ramanujang r ^ 8 * ramanujanG r ^ 8 * (ramanujanG r ^ 8 - ramanujang r ^ 8) = 1 := by
  have hp := TauCeti.ModularForm.siegelFunction_pow_four_mul_mul
    ⟨Complex.I * Real.sqrt r, by simp [hr]⟩
  simp only [ModularForm.siegelFunction_zero_half_pow_four_imag_sqrt hr,
    ModularForm.siegelFunction_half_zero_pow_four_imag_sqrt hr,
    ModularForm.siegelFunction_half_half_pow_four_imag_sqrt hr] at hp
  have hp_real : ((4 * (ramanujanG r ^ 8 - ramanujang r ^ 8) * (4 * ramanujang r ^ 8) *
      (-4 * ramanujanG r ^ 8) : ℝ) : ℂ) = ((-16 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow] using hp
  linarith [Complex.ofReal_injective hp_real]

/-- Strict inequality $g_r < G_r$ for all $r > 0$. -/
theorem ramanujang_lt_ramanujanG {r : ℝ} (hr : 0 < r) : ramanujang r < ramanujanG r := by
  have hcoup := four_mul_ramanujang_pow_eight_mul hr
  have hg8 : 0 < ramanujang r ^ 8 := pow_pos (ramanujang_pos hr) 8
  have hG8 : 0 < ramanujanG r ^ 8 := pow_pos (ramanujanG_pos hr) 8
  have hsub : 0 < ramanujanG r ^ 8 - ramanujang r ^ 8 := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * ramanujang r ^ 8 *
      ramanujanG r ^ 8) hle]
  exact lt_of_pow_lt_pow_left₀ 8 (ramanujanG_pos hr).le (sub_pos.mp hsub)

/-- Upper bound $\lambda^*(r) < 1$ for all $r > 0$. -/
theorem ellipticLambdaStar_lt_one {r : ℝ} (hr : 0 < r) : ellipticLambdaStar r < 1 := by
  have h1 : 0 < 1 - ellipticLambdaStar r ^ 2 := by
    rw [one_sub_ellipticLambdaStar_sq_eq_ramanujan hr]
    exact div_pos (pow_pos (ramanujang_pos hr) 8) (pow_pos (ramanujanG_pos hr) 8)
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith : ellipticLambdaStar r ^ 2 < 1 ^ 2)

/-- Inversion symmetry $G_{1/r} = G_r$ for $r > 0$. -/
theorem ramanujanG_one_div {r : ℝ} (hr : 0 < r) : ramanujanG (1 / r) = ramanujanG r := by
  have him : 0 < (Complex.I * (Real.sqrt r : ℂ)).im := by simp [hr]
  have hs := TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div him
  rw [neg_one_div_imag_sqrt hr] at hs
  have h4 := congrArg (· ^ 4) hs
  rw [ModularForm.siegelFunction_half_half_pow_four_imag_sqrt (one_div_pos.mpr hr),
    ModularForm.siegelFunction_half_half_pow_four_imag_sqrt hr] at h4
  have h8 : ramanujanG (1 / r) ^ 8 = ramanujanG r ^ 8 :=
    Complex.ofReal_injective (by push_cast; linear_combination -h4 / 4)
  exact (pow_left_inj₀ (ramanujanG_pos (one_div_pos.mpr hr)).le (ramanujanG_pos hr).le
    (by decide)).mp h8

/-- Inversion symmetry $g_{4/r} = g_r^{-1}$ for $r > 0$. -/
theorem ramanujang_four_div {r : ℝ} (hr : 0 < r) : ramanujang (4 / r) = (ramanujang r)⁻¹ := by
  have him : 0 < (Complex.I * (Real.sqrt r : ℂ)).im := by simp [hr]
  have hs := TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div him
  set z : ℂ := -1 / (Complex.I * (Real.sqrt r : ℂ))
  have hz_eq : z = Complex.I * (Real.sqrt (1 / r) : ℂ) := neg_one_div_imag_sqrt hr
  have hz_im : 0 < z.im := by rw [hz_eq]; simp [hr]
  have h2z : 2 * z = Complex.I * (Real.sqrt (4 / r) : ℂ) := by
    rw [hz_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    push_cast; ring
  have h2z_im : 0 < (2 * z).im := by rw [h2z]; simp [hr]
  have hq1 : Function.Periodic.qParam 1 z = Function.Periodic.qParam 2 (2 * z) := by
    simp only [Function.Periodic.qParam]; congr 1; push_cast; ring
  have hq3 : Function.Periodic.qParam 3 z * Complex.exp (-(Real.pi * Complex.I * (2 * z) / 3)) =
      1 := by
    rw [Function.Periodic.qParam, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hp_ne : (∏' n : ℕ, (1 - Function.Periodic.qParam 2 (2 * z) ^ (2 * n + 1))) ^ 8 ≠ 0 :=
    pow_ne_zero 8 (TauCeti.tprod_one_sub_pow_odd_ne_zero
      (Function.Periodic.norm_qParam_lt_one two_pos h2z_im))
  have hmul : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z ^ 4 *
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (2 * z) ^ 4 = 16 := by
    rw [TauCeti.ModularForm.siegelFunction_zero_half_pow_four hz_im,
      TauCeti.ModularForm.siegelFunction_half_zero_pow_four h2z_im, hq1,
      div_mul_eq_mul_div, div_eq_iff hp_ne]
    linear_combination 16 * (∏' n : ℕ, (1 - Function.Periodic.qParam 2 (2 * z) ^ (2 * n + 1))) ^ 8 *
      hq3
  have hs4 : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z ^ 4 =
      TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (Complex.I * Real.sqrt r) ^ 4 := by
    dsimp only [z]; rw [hs, mul_pow, neg_pow, Complex.I_pow_four]; ring
  rw [hs4, h2z, ModularForm.siegelFunction_half_zero_pow_four_imag_sqrt hr,
    ModularForm.siegelFunction_half_zero_pow_four_imag_sqrt (div_pos four_pos hr)] at hmul
  have hr8 : (ramanujang r * ramanujang (4 / r)) ^ 8 = 1 ^ 8 := by
    rw [one_pow]; exact Complex.ofReal_injective (by push_cast; linear_combination hmul / 16)
  exact eq_inv_of_mul_eq_one_right
    ((pow_left_inj₀ (mul_pos (ramanujang_pos hr) (ramanujang_pos (div_pos four_pos hr))).le
      zero_le_one (by decide)).mp hr8)

/-- Duplication identity $g_{4r} = 2^{1/4} g_r G_r$ for $r > 0$. -/
theorem ramanujang_four_mul {r : ℝ} (hr : 0 < r) :
    ramanujang (4 * r) = (2 : ℝ) ^ ((1 : ℝ) / 4) * ramanujang r * ramanujanG r := by
  have hqn : ‖Real.exp (-Real.pi * Real.sqrt r)‖ < 1 := norm_exp_neg_pi_sqrt_lt_one hr
  have hsqrt4 : Real.sqrt (4 * r) = 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have htprod : (∏' n : ℕ, (1 - Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 + Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * Real.sqrt (4 * r))) := by
    rw [TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hqn]
    refine tprod_congr fun n ↦ ?_; rw [exp_neg_odd_pi_sqrt (4 * r) n, hsqrt4]
    have hsq : Real.exp (-Real.pi * Real.sqrt r) ^ 2 = Real.exp (-Real.pi * (2 * Real.sqrt r)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have hexp : Real.exp (Real.pi * Real.sqrt r / 24) * Real.exp (Real.pi * Real.sqrt r / 24) =
      Real.exp (Real.pi * Real.sqrt (4 * r) / 24) := by rw [← Real.exp_add, hsqrt4]; congr 1; ring
  rw [ramanujang_def (4 * r), ramanujang_def r, ramanujanG_def r, tprod_one_sub_exp_sqrt r,
    tprod_one_add_exp_sqrt r, ← htprod, ← hexp]
  linear_combination -(Real.exp (Real.pi * Real.sqrt r / 24) ^ 2 *
    (∏' n : ℕ, (1 - Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 + Real.exp (-Real.pi * Real.sqrt r) ^ (2 * n + 1)))) * h2

/-- Expression of $G_r$ in terms of $g_r$ for $r > 0$. -/
theorem ramanujanG_eq_of_ramanujang {r : ℝ} (hr : 0 < r) :
    ramanujanG r = ((ramanujang r ^ 8 +
      Real.sqrt (ramanujang r ^ 8 * (1 + ramanujang r ^ 24)) / ramanujang r ^ 8) / 2) ^
        ((1 : ℝ) / 8) := by
  set x : ℝ := ramanujang r ^ 8; set y : ℝ := ramanujanG r ^ 8
  have hx : 0 < x := pow_pos (ramanujang_pos hr) 8
  have hxy : x < y := pow_lt_pow_left₀ (ramanujang_lt_ramanujanG hr) (ramanujang_pos hr).le
    (by decide)
  have hsq : (2 * x * y - x ^ 2) ^ 2 = x * (1 + ramanujang r ^ 24) := by
    have hx3 : x ^ 3 = ramanujang r ^ 24 := by dsimp only [x]; ring
    linear_combination x * four_mul_ramanujang_pow_eight_mul hr - x * hx3
  have hsqrt : Real.sqrt (x * (1 + ramanujang r ^ 24)) = 2 * x * y - x ^ 2 := by
    rw [← hsq, Real.sqrt_sq (by nlinarith)]
  have hy : y = (x + Real.sqrt (x * (1 + ramanujang r ^ 24)) / x) / 2 := by
    rw [hsqrt]; field_simp [hx.ne']; ring
  rw [← hy]; dsimp only [y]
  rw [← Real.rpow_natCast (ramanujanG r) 8, ← Real.rpow_mul (ramanujanG_pos hr).le]; norm_num

/-- Formula $\lambda^*(r) = \sqrt{g_r^{24} + 1} - g_r^{12}$ for $r > 0$. -/
theorem ellipticLambdaStar_eq_sqrt_ramanujang {r : ℝ} (hr : 0 < r) :
    ellipticLambdaStar r = Real.sqrt (ramanujang r ^ 24 + 1) - ramanujang r ^ 12 := by
  set L : ℝ := ellipticLambdaStar r; set g : ℝ := ramanujang r
  have hL0 : 0 < L := ellipticLambdaStar_pos hr; have hL1 : L < 1 := ellipticLambdaStar_lt_one hr
  have hg0 : 0 < g := ramanujang_pos hr; have hG_ne : ramanujanG r ≠ 0 := (ramanujanG_pos hr).ne'
  have hsq : (2 * g ^ 12 * L) ^ 2 = (1 - L ^ 2) ^ 2 := by
    rw [show (2 * g ^ 12 * L) ^ 2 = 4 * g ^ 24 * L ^ 2 by ring,
      one_sub_ellipticLambdaStar_sq_eq_ramanujan hr, ellipticLambdaStar_sq_eq_ramanujan hr]
    field_simp [hG_ne]; linear_combination g ^ 16 * four_mul_ramanujang_pow_eight_mul hr
  have hlin : 2 * g ^ 12 * L = 1 - L ^ 2 := by
    have hrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by nlinarith)] at hrt
  have hsum_sq : (L + g ^ 12) ^ 2 = g ^ 24 + 1 := by linear_combination hlin
  have hsum : L + g ^ 12 = Real.sqrt (g ^ 24 + 1) := by
    rw [← hsum_sq, Real.sqrt_sq (by positivity)]
  linarith

/-- Factored formula $\lambda^*(r) = g_r^6 (\sqrt{g_r^{12} + g_r^{-12}} - g_r^6)$ for $r > 0$. -/
theorem ellipticLambdaStar_eq_ramanujang_pow_six_mul {r : ℝ} (hr : 0 < r) :
    ellipticLambdaStar r = ramanujang r ^ 6 *
      (Real.sqrt (ramanujang r ^ 12 + (ramanujang r ^ 12)⁻¹) - ramanujang r ^ 6) := by
  have hg : 0 < ramanujang r := ramanujang_pos hr
  have hmul : ramanujang r ^ 6 * Real.sqrt (ramanujang r ^ 12 + (ramanujang r ^ 12)⁻¹) =
      Real.sqrt (ramanujang r ^ 24 + 1) := by
    rw [← Real.sqrt_sq (pow_nonneg hg.le 6), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hg.ne']
  rw [ellipticLambdaStar_eq_sqrt_ramanujang hr, mul_sub, hmul]; ring

/-- Quartic identity $4 \lambda^*(r)^2 (1 - \lambda^*(r)^2) = G_r^{-24}$ for $r > 0$. -/
theorem four_mul_ellipticLambdaStar_sq_mul {r : ℝ} (hr : 0 < r) :
    4 * ellipticLambdaStar r ^ 2 * (1 - ellipticLambdaStar r ^ 2) = (ramanujanG r ^ 24)⁻¹ := by
  have hG : ramanujanG r ≠ 0 := (ramanujanG_pos hr).ne'
  rw [one_sub_ellipticLambdaStar_sq_eq_ramanujan hr, ellipticLambdaStar_sq_eq_ramanujan hr]
  field_simp [hG]; linear_combination four_mul_ramanujang_pow_eight_mul hr

/-- Expression of $G_r$ in terms of $\lambda^*(r)$ for $r > 0$:
$G_r = 2^{-1/12} (\lambda^*(r)^2 - \lambda^*(r)^4)^{-1/24}$. -/
theorem ramanujanG_eq_of_ellipticLambdaStar {r : ℝ} (hr : 0 < r) :
    ramanujanG r = (2 : ℝ) ^ (-(1 / 12 : ℝ)) *
      (ellipticLambdaStar r ^ 2 - ellipticLambdaStar r ^ 4) ^ (-(1 / 24 : ℝ)) := by
  set L : ℝ := ellipticLambdaStar r
  have hL0 : 0 < L := ellipticLambdaStar_pos hr; have hL1 : L < 1 := ellipticLambdaStar_lt_one hr
  have hG0 : 0 < ramanujanG r := ramanujanG_pos hr
  have hdiff : 0 < L ^ 2 - L ^ 4 := by
    rw [show L ^ 2 - L ^ 4 = L ^ 2 * (1 - L) * (1 + L) by ring]; positivity
  have h4 := four_mul_ellipticLambdaStar_sq_mul hr
  rw [show 4 * L ^ 2 * (1 - L ^ 2) = 4 * (L ^ 2 - L ^ 4) by ring] at h4
  have hrpow := congrArg (fun x : ℝ ↦ x ^ (-(1 / 24 : ℝ))) h4
  have hlhs : (4 * (L ^ 2 - L ^ 4)) ^ (-(1 / 24 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 12 : ℝ)) * (L ^ 2 - L ^ 4) ^ (-(1 / 24 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hdiff.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
  have hrhs : ((ramanujanG r ^ 24)⁻¹) ^ (-(1 / 24 : ℝ)) = ramanujanG r := by
    rw [Real.inv_rpow (pow_nonneg hG0.le 24), ← Real.rpow_natCast (ramanujanG r) 24,
      ← Real.rpow_mul hG0.le, ← Real.rpow_neg hG0.le]; norm_num
  change _ = _ at hrpow; rw [hlhs, hrhs] at hrpow; exact hrpow.symm

/-- Lower bound $1 \le G_r$ for all $r > 0$. -/
theorem one_le_ramanujanG {r : ℝ} (hr : 0 < r) : 1 ≤ ramanujanG r := by
  have hG0 : 0 < ramanujanG r := ramanujanG_pos hr
  have hle1 : (ramanujanG r ^ 24)⁻¹ ≤ 1 := by
    rw [← four_mul_ellipticLambdaStar_sq_mul hr]
    nlinarith [sq_nonneg (2 * ellipticLambdaStar r ^ 2 - 1)]
  exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) hG0.le
    (by rw [one_pow]; exact (inv_le_one₀ (pow_pos hG0 24)).mp hle1)

/-- Inversion identity $\lambda^*(1 / r)^2 = 1 - \lambda^*(r)^2$ for $r > 0$. -/
theorem ellipticLambdaStar_one_div_sq {r : ℝ} (hr : 0 < r) :
    ellipticLambdaStar (1 / r) ^ 2 = 1 - ellipticLambdaStar r ^ 2 := by
  have him : 0 < (Complex.I * (Real.sqrt r : ℂ)).im := by simp [hr]
  have h0 := TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div him
  have h2 := TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div him
  rw [neg_one_div_imag_sqrt hr] at h0 h2
  have hdiv : ModularForm.ellipticLambda ⟨Complex.I * Real.sqrt (1 / r), by simp [hr]⟩ =
      1 - ModularForm.ellipticLambda ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ := by
    rw [ModularForm.ellipticLambda_eq_neg_siegelFunction_div,
      ModularForm.one_sub_ellipticLambda_eq_neg_siegelFunction_div,
      h0, h2, mul_pow, neg_pow, Complex.I_pow_four]; ring
  rw [ModularForm.ellipticLambda_imag_sqrt (one_div_pos.mpr hr),
    ModularForm.ellipticLambda_imag_sqrt hr] at hdiv
  exact Complex.ofReal_injective (by push_cast; linear_combination hdiv)

/-- Exact evaluation $\lambda^*(1) = 1 / \sqrt{2}$. -/
@[simp, grind =] theorem ellipticLambdaStar_one : ellipticLambdaStar 1 = 1 / Real.sqrt 2 := by
  have h := ellipticLambdaStar_one_div_sq zero_lt_one; rw [div_one] at h
  have hsq : ellipticLambdaStar 1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
  exact (pow_left_inj₀ (ellipticLambdaStar_pos zero_lt_one).le (by positivity) (by decide)).mp hsq

/-- Exact evaluation $G_1 = 1$. -/
@[simp, grind =] theorem ramanujanG_one : ramanujanG 1 = 1 := by
  have h := four_mul_ellipticLambdaStar_sq_mul zero_lt_one
  rw [ellipticLambdaStar_one, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h; norm_num at h
  have h24 : ramanujanG 1 ^ 24 = 1 ^ 24 := by rw [one_pow]; exact h
  exact (pow_left_inj₀ (ramanujanG_pos zero_lt_one).le zero_le_one (by decide)).mp h24

private lemma strictMonoOn_ramanujang : StrictMonoOn ramanujang (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt; rw [Set.mem_Ioi] at hr₁ hr₂
  have hsqrt : Real.sqrt r₁ < Real.sqrt r₂ := Real.sqrt_lt_sqrt hr₁.le hlt
  set q₁ : ℝ := Real.exp (-Real.pi * Real.sqrt r₁)
  set q₂ : ℝ := Real.exp (-Real.pi * Real.sqrt r₂)
  have hq₂_pos : 0 < q₂ := Real.exp_pos _
  have hq_lt : q₂ < q₁ := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hq₁_n : ‖q₁‖ < 1 := norm_exp_neg_pi_sqrt_lt_one hr₁
  have hq₂_n : ‖q₂‖ < 1 := norm_exp_neg_pi_sqrt_lt_one hr₂
  have hq₁_1 : q₁ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hq₁_n
  have hm₁ := TauCeti.multipliable_one_sub_pow_odd hq₁_n
  have hm₂ := TauCeti.multipliable_one_sub_pow_odd hq₂_n
  have hprod_le : (∏' n : ℕ, (1 - q₁ ^ (2 * n + 1))) ≤ ∏' n : ℕ, (1 - q₂ ^ (2 * n + 1)) :=
    le_of_tendsto_of_tendsto hm₁.tendsto_prod_tprod_nat hm₂.tendsto_prod_tprod_nat
      (Filter.Eventually.of_forall fun _ ↦ Finset.prod_le_prod₀
        (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hq₁_1.le))
        fun _ _ ↦ sub_le_sub_left (pow_le_pow_left₀ hq₂_pos.le hq_lt.le _) 1)
  have hprod₁_pos : 0 < ∏' n : ℕ, (1 - q₁ ^ (2 * n + 1)) := by
    have h0 := ramanujang_pos hr₁; rw [ramanujang_def, tprod_one_sub_exp_sqrt] at h0
    exact pos_of_mul_pos_right h0 (by positivity)
  have hpre_lt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r₁ / 24) <
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r₂ / 24) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos]))
      (Real.rpow_pos_of_pos two_pos _)
  rw [ramanujang_def r₁, ramanujang_def r₂, tprod_one_sub_exp_sqrt r₁, tprod_one_sub_exp_sqrt r₂]
  calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r₁ / 24) *
          ∏' n : ℕ, (1 - q₁ ^ (2 * n + 1))
      < (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r₂ / 24) *
          ∏' n : ℕ, (1 - q₁ ^ (2 * n + 1)) := mul_lt_mul_of_pos_right hpre_lt hprod₁_pos
    _ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt r₂ / 24) *
          ∏' n : ℕ, (1 - q₂ ^ (2 * n + 1)) := mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-- Strict antitonicity of `Real.ellipticLambdaStar` on $(0, \infty)$. -/
theorem strictAntiOn_ellipticLambdaStar : StrictAntiOn ellipticLambdaStar (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hg_lt : ramanujang r₁ < ramanujang r₂ := strictMonoOn_ramanujang hr₁ hr₂ hlt
  rw [Set.mem_Ioi] at hr₁ hr₂; have hg₁ : 0 < ramanujang r₁ := ramanujang_pos hr₁
  have hinv : ∀ r > 0, ellipticLambdaStar r =
      (Real.sqrt (ramanujang r ^ 24 + 1) + ramanujang r ^ 12)⁻¹ := fun r hr ↦ by
    rw [ellipticLambdaStar_eq_sqrt_ramanujang hr]; refine eq_inv_of_mul_eq_one_left ?_
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ ramanujang r ^ 24 + 1)
  rw [hinv r₁ hr₁, hinv r₂ hr₂]; refine inv_strictAnti₀ (by positivity) ?_; gcongr

/-- Characterization $G_r = 1 \iff r = 1$ for $r > 0$. -/
theorem ramanujanG_eq_one_iff {r : ℝ} (hr : 0 < r) : ramanujanG r = 1 ↔ r = 1 := by
  refine ⟨fun hG ↦ ?_, fun hr1 ↦ hr1 ▸ ramanujanG_one⟩
  have h4 := four_mul_ellipticLambdaStar_sq_mul hr; rw [hG, one_pow, inv_one] at h4
  have hsq : (2 * ellipticLambdaStar r ^ 2 - 1) ^ 2 = 0 := by linear_combination -h4
  have hL2 : ellipticLambdaStar r ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith [sq_eq_zero_iff.mp hsq]
  have hL : ellipticLambdaStar r = ellipticLambdaStar 1 := by
    rw [ellipticLambdaStar_one]
    exact (pow_left_inj₀ (ellipticLambdaStar_pos hr).le (by positivity) (by decide)).mp hL2
  exact strictAntiOn_ellipticLambdaStar.injOn hr (Set.mem_Ioi.mpr zero_lt_one) hL

/-- Duplication formula for $2 g_{4r}^8$ in terms of $G_r$ for $r \ge 1$. -/
theorem two_mul_ramanujang_four_mul_pow_eight {r : ℝ} (hr : 1 ≤ r) :
    2 * ramanujang (4 * r) ^ 8 = 4 * ramanujanG r ^ 8 *
      (ramanujanG r ^ 8 + Real.sqrt (-(1 / ramanujanG r ^ 8) + ramanujanG r ^ 16)) := by
  have hr0 : 0 < r := by linarith
  set x : ℝ := ramanujang r ^ 8; set y : ℝ := ramanujanG r ^ 8
  have hy0 : 0 < y := pow_pos (ramanujanG_pos hr0) 8
  have hdup : ramanujang (4 * r) ^ 8 = 4 * x * y := by
    rw [ramanujang_four_mul hr0, mul_pow, mul_pow, two_rpow_quarter_pow_eight]
  have hL_le : ellipticLambdaStar r ≤ ellipticLambdaStar 1 :=
    strictAntiOn_ellipticLambdaStar.antitoneOn (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr hr0) hr
  have hL2_le : ellipticLambdaStar r ^ 2 ≤ 1 / 2 := by
    have h1 : ellipticLambdaStar r ^ 2 ≤ ellipticLambdaStar 1 ^ 2 :=
      pow_le_pow_left₀ (ellipticLambdaStar_pos hr0).le hL_le 2
    rwa [ellipticLambdaStar_one, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
  have h2xy : y ≤ 2 * x := by
    have hdiv := one_sub_ellipticLambdaStar_sq_eq_ramanujan hr0
    have hhalf : 1 / 2 ≤ x / y := by linarith
    rw [div_le_div_iff₀ two_pos hy0] at hhalf; linarith
  have hsq : (2 * x - y) ^ 2 = -(1 / y) + y ^ 2 := by
    field_simp [hy0.ne']; linear_combination -four_mul_ramanujang_pow_eight_mul hr0
  have hsqrt : Real.sqrt (-(1 / ramanujanG r ^ 8) + ramanujanG r ^ 16) = 2 * x - y := by
    rw [show ramanujanG r ^ 16 = y ^ 2 by dsimp only [y]; ring, ← hsq, Real.sqrt_sq (by linarith)]
  rw [hdup, hsqrt]; dsimp only [y]; ring

/-- Nested-radical formula $\lambda^*(r) = \sqrt{(1 - \sqrt{1 - G_r^{-24}}) / 2}$ for $r \ge 1$. -/
theorem ellipticLambdaStar_eq_sqrt_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    ellipticLambdaStar r = Real.sqrt ((1 - Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2) := by
  have hr0 : 0 < r := by linarith
  set L : ℝ := ellipticLambdaStar r; have hL0 : 0 < L := ellipticLambdaStar_pos hr0
  have hL_le : L ≤ ellipticLambdaStar 1 :=
    strictAntiOn_ellipticLambdaStar.antitoneOn (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr hr0) hr
  have hL2_le : L ^ 2 ≤ 1 / 2 := by
    have h1 : L ^ 2 ≤ ellipticLambdaStar 1 ^ 2 := pow_le_pow_left₀ hL0.le hL_le 2
    rwa [ellipticLambdaStar_one, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
  have hsq : (1 - 2 * L ^ 2) ^ 2 = 1 - (ramanujanG r ^ 24)⁻¹ := by
    linear_combination -four_mul_ellipticLambdaStar_sq_mul hr0
  have hrt : Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹) = 1 - 2 * L ^ 2 := by
    rw [← hsq, Real.sqrt_sq (by linarith)]
  rw [hrt, show (1 - (1 - 2 * L ^ 2)) / 2 = L ^ 2 by ring, Real.sqrt_sq hL0.le]

/-- Difference-of-radicals formula
$\lambda^*(r) = (\sqrt{1 + G_r^{-12}} - \sqrt{1 - G_r^{-12}}) / 2$ for $r \ge 1$. -/
theorem ellipticLambdaStar_eq_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    ellipticLambdaStar r =
      (Real.sqrt (1 + (ramanujanG r ^ 12)⁻¹) - Real.sqrt (1 - (ramanujanG r ^ 12)⁻¹)) / 2 := by
  have hr0 : 0 < r := by linarith
  set c : ℝ := (ramanujanG r ^ 12)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (pow_pos (ramanujanG_pos hr0) 12)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_ramanujanG hr0))
  have hsub_nn : 0 ≤ Real.sqrt (1 + c) - Real.sqrt (1 - c) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hsq : ((Real.sqrt (1 + c) - Real.sqrt (1 - c)) / 2) ^ 2 =
      (1 - Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2 := by
    have hc2 : c ^ 2 = (ramanujanG r ^ 24)⁻¹ := by
      dsimp only [c]; rw [← inv_pow, ← pow_mul, inv_pow]
    have hmul : Real.sqrt (1 + c) * Real.sqrt (1 - c) = Real.sqrt (1 - c ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    calc ((Real.sqrt (1 + c) - Real.sqrt (1 - c)) / 2) ^ 2
        = (Real.sqrt (1 + c) ^ 2 + Real.sqrt (1 - c) ^ 2 -
            2 * (Real.sqrt (1 + c) * Real.sqrt (1 - c))) / 4 := by ring
      _ = (1 - Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hmul, hc2]; ring
  rw [ellipticLambdaStar_eq_sqrt_of_one_le hr, ← hsq, Real.sqrt_sq (by positivity)]

/-- Nested-radical formula $\lambda^*(r) = \sqrt{(1 + \sqrt{1 - G_r^{-24}}) / 2}$ for
$0 < r < 1$. -/
theorem ellipticLambdaStar_eq_sqrt_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ellipticLambdaStar r = Real.sqrt ((1 + Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2) := by
  set L : ℝ := ellipticLambdaStar r; have hL0 : 0 < L := ellipticLambdaStar_pos hr0
  have hL_gt : ellipticLambdaStar 1 < L :=
    strictAntiOn_ellipticLambdaStar (Set.mem_Ioi.mpr hr0) (Set.mem_Ioi.mpr zero_lt_one) hr1
  have hL2_gt : 1 / 2 < L ^ 2 := by
    have h1 : ellipticLambdaStar 1 ^ 2 < L ^ 2 :=
      pow_lt_pow_left₀ hL_gt (ellipticLambdaStar_pos zero_lt_one).le two_ne_zero
    rwa [ellipticLambdaStar_one, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
  have hsq : (2 * L ^ 2 - 1) ^ 2 = 1 - (ramanujanG r ^ 24)⁻¹ := by
    linear_combination -four_mul_ellipticLambdaStar_sq_mul hr0
  have hrt : Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹) = 2 * L ^ 2 - 1 := by
    rw [← hsq, Real.sqrt_sq (by linarith)]
  rw [hrt, show (1 + (2 * L ^ 2 - 1)) / 2 = L ^ 2 by ring, Real.sqrt_sq hL0.le]

/-- Sum-of-radicals formula
$\lambda^*(r) = (\sqrt{1 + G_r^{-12}} + \sqrt{1 - G_r^{-12}}) / 2$ for $0 < r < 1$. -/
theorem ellipticLambdaStar_eq_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ellipticLambdaStar r =
      (Real.sqrt (1 + (ramanujanG r ^ 12)⁻¹) + Real.sqrt (1 - (ramanujanG r ^ 12)⁻¹)) / 2 := by
  set c : ℝ := (ramanujanG r ^ 12)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (pow_pos (ramanujanG_pos hr0) 12)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_ramanujanG hr0))
  have hsq : ((Real.sqrt (1 + c) + Real.sqrt (1 - c)) / 2) ^ 2 =
      (1 + Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2 := by
    have hc2 : c ^ 2 = (ramanujanG r ^ 24)⁻¹ := by
      dsimp only [c]; rw [← inv_pow, ← pow_mul, inv_pow]
    have hmul : Real.sqrt (1 + c) * Real.sqrt (1 - c) = Real.sqrt (1 - c ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    calc ((Real.sqrt (1 + c) + Real.sqrt (1 - c)) / 2) ^ 2
        = (Real.sqrt (1 + c) ^ 2 + Real.sqrt (1 - c) ^ 2 +
            2 * (Real.sqrt (1 + c) * Real.sqrt (1 - c))) / 4 := by ring
      _ = (1 + Real.sqrt (1 - (ramanujanG r ^ 24)⁻¹)) / 2 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hmul, hc2]; ring
  rw [ellipticLambdaStar_eq_sqrt_of_lt_one hr0 hr1, ← hsq, Real.sqrt_sq (by positivity)]

/-- Landen duplication formula $\lambda^*(r / 4) = 2\sqrt{\lambda^*(r)} / (1 + \lambda^*(r))$ for
$r > 0$. -/
theorem ellipticLambdaStar_div_four {r : ℝ} (hr : 0 < r) :
    ellipticLambdaStar (r / 4) =
      2 * Real.sqrt (ellipticLambdaStar r) / (1 + ellipticLambdaStar r) := by
  have hr4 : 0 < r / 4 := div_pos hr four_pos
  set x : ℝ := ramanujang (r / 4) ^ 8; set y : ℝ := ramanujanG (r / 4) ^ 8
  set g : ℝ := ramanujang r ^ 8; set L : ℝ := ellipticLambdaStar r
  have hx0 : 0 < x := pow_pos (ramanujang_pos hr4) 8
  have hy0 : 0 < y := pow_pos (ramanujanG_pos hr4) 8
  have hg0 : 0 < g := pow_pos (ramanujang_pos hr) 8; have hL0 : 0 < L := ellipticLambdaStar_pos hr
  have hg_xy : g = 4 * x * y := by
    have hd := ramanujang_four_mul hr4; rw [show 4 * (r / 4) = r by ring] at hd
    dsimp only [g, x, y]; rw [hd, mul_pow, mul_pow, two_rpow_quarter_pow_eight]
  have hy_sub_x : y - x = g⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [hg_xy]; exact four_mul_ramanujang_pow_eight_mul hr4)
  have hy_add_x : y + x = g⁻¹ * Real.sqrt (1 + ramanujang r ^ 24) := by
    have hsq : (y + x) ^ 2 = (g⁻¹ * Real.sqrt (1 + ramanujang r ^ 24)) ^ 2 := by
      have hg3 : g ^ 3 = ramanujang r ^ 24 := by dsimp only [g]; ring
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hg3]
      calc (y + x) ^ 2 = (y - x) ^ 2 + 4 * x * y := by ring
        _ = (g⁻¹) ^ 2 + g := by rw [hy_sub_x, ← hg_xy]
        _ = g⁻¹ ^ 2 * (1 + g ^ 3) := by field_simp [hg0.ne']
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide)).mp hsq
  have h2y : 2 * y = g⁻¹ * (Real.sqrt (1 + ramanujang r ^ 24) + 1) := by
    linear_combination hy_add_x + hy_sub_x
  have hLinv : L + L⁻¹ = 2 * Real.sqrt (1 + ramanujang r ^ 24) := by
    have hL_eq := ellipticLambdaStar_eq_sqrt_ramanujang hr
    have hinv_eq : L⁻¹ = Real.sqrt (ramanujang r ^ 24 + 1) + ramanujang r ^ 12 :=
      (eq_inv_of_mul_eq_one_right (by
        dsimp only [L]; rw [hL_eq]
        linear_combination Real.sq_sqrt (by positivity : 0 ≤ ramanujang r ^ 24 + 1))).symm
    rw [hinv_eq, show 1 + ramanujang r ^ 24 = ramanujang r ^ 24 + 1 by ring]
    dsimp only [L]; rw [hL_eq]; ring
  have hrt_L : Real.sqrt (1 + ramanujang r ^ 24) + 1 = (1 + L) ^ 2 / (2 * L) := by
    have hLinv' : L ^ 2 + 1 = 2 * L * Real.sqrt (1 + ramanujang r ^ 24) := by
      field_simp [hL0.ne'] at hLinv; linear_combination hLinv
    field_simp [hL0.ne']; linear_combination -hLinv'
  have hsq_final : ellipticLambdaStar (r / 4) ^ 2 = (2 * Real.sqrt L / (1 + L)) ^ 2 := by
    have h1L_ne : 1 + L ≠ 0 := by positivity
    rw [ellipticLambdaStar_sq_eq_ramanujan hr4]
    change (y - x) / y = (2 * Real.sqrt L / (1 + L)) ^ 2
    have hy_eq : y = g⁻¹ * ((1 + L) ^ 2 / (2 * L)) / 2 := by rw [← hrt_L]; linarith
    rw [hy_sub_x, hy_eq, div_pow, mul_pow, Real.sq_sqrt hL0.le]
    field_simp [hg0.ne', h1L_ne, hL0.ne']
  exact (pow_left_inj₀ (ellipticLambdaStar_pos hr4).le (by positivity) (by decide)).mp hsq_final

/-- Inverse Landen formula expressing `ellipticLambdaStar r` in terms of
$L = \lambda^*(4r)$ and $C = (1 / L - L)^2 / 16$ for $r > 0$. -/
theorem ellipticLambdaStar_eq_of_four_mul {r : ℝ} (hr : 0 < r) :
    let L := ellipticLambdaStar (4 * r)
    let C := (1 / L - L) ^ 2 / 16
    ellipticLambdaStar r = Real.sqrt (Real.sqrt (4 * C + 1) / C - 1 / C) / Real.sqrt 2 := by
  intro L C; have h4r : 0 < 4 * r := mul_pos four_pos hr
  have hL0 : 0 < L := ellipticLambdaStar_pos h4r; have hL1 : L < 1 := ellipticLambdaStar_lt_one h4r
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  have hC_eq : C = (1 - L) ^ 2 * (1 + L) ^ 2 / (16 * L ^ 2) := by
    dsimp only [C]; field_simp [hL0.ne']; ring
  have h4C1 : Real.sqrt (4 * C + 1) = (1 + L ^ 2) / (2 * L) := by
    have hsq : 4 * C + 1 = ((1 + L ^ 2) / (2 * L)) ^ 2 := by
      dsimp only [C]; field_simp [hL0.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hinner : Real.sqrt (4 * C + 1) / C - 1 / C = 8 * L / (1 + L) ^ 2 := by
    rw [h4C1, hC_eq]; field_simp [hL0.ne', h1L.ne', (by positivity : 1 + L ≠ 0)]; ring
  have hdup := ellipticLambdaStar_div_four h4r; rw [show 4 * r / 4 = r by ring] at hdup
  rw [hdup, hinner, show 8 * L / (1 + L) ^ 2 = (2 * Real.sqrt 2 / (1 + L)) ^ 2 * L by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  change 2 * Real.sqrt L / (1 + L) = 2 * Real.sqrt 2 / (1 + L) * Real.sqrt L / Real.sqrt 2
  field_simp [hs2, (by positivity : 1 + L ≠ 0)]

private lemma ramanujang_four_pow_eight : ramanujang 4 ^ 8 = 2 := by
  have hc1 := four_mul_ramanujang_pow_eight_mul zero_lt_one
  rw [ramanujanG_one, one_pow, mul_one] at hc1
  have hsq : (2 * ramanujang 1 ^ 8 - 1) ^ 2 = 0 := by linear_combination -hc1
  have hg1 : ramanujang 1 ^ 8 = 1 / 2 := by linarith [sq_eq_zero_iff.mp hsq]
  have hd := ramanujang_four_mul zero_lt_one; rw [mul_one, ramanujanG_one, mul_one] at hd
  rw [hd, mul_pow, hg1, two_rpow_quarter_pow_eight]; norm_num

/-- Exact evaluation $G_{1/4} = (1 + \frac{3}{4}\sqrt{2})^{1/8}$. -/
theorem ramanujanG_one_fourth :
    ramanujanG (1 / 4) = (1 + 3 / 4 * Real.sqrt 2) ^ ((1 : ℝ) / 8) := by
  have hc4 := four_mul_ramanujang_pow_eight_mul four_pos; rw [ramanujang_four_pow_eight] at hc4
  set y : ℝ := ramanujanG 4 ^ 8
  have hy_gt : 2 < y := by
    rw [← ramanujang_four_pow_eight]
    exact pow_lt_pow_left₀ (ramanujang_lt_ramanujanG four_pos) (ramanujang_pos four_pos).le
      (by decide)
  have hsq : (y - 1) ^ 2 = (3 / 4 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; linear_combination hc4 / 8
  have hy1 : y - 1 = 3 / 4 * Real.sqrt 2 :=
    (pow_left_inj₀ (by linarith) (by positivity) (by decide)).mp hsq
  have hy_eq : ramanujanG 4 ^ 8 = 1 + 3 / 4 * Real.sqrt 2 := by linarith
  rw [ramanujanG_one_div four_pos, ← hy_eq, ← Real.rpow_natCast (ramanujanG 4) 8,
    ← Real.rpow_mul (ramanujanG_pos four_pos).le]; norm_num

/-- Exact evaluation $\lambda^*(4) = 3 - 2\sqrt{2}$. -/
theorem ellipticLambdaStar_four : ellipticLambdaStar 4 = 3 - 2 * Real.sqrt 2 := by
  have hg24 : ramanujang 4 ^ 24 = 8 := by
    calc ramanujang 4 ^ 24 = (ramanujang 4 ^ 8) ^ 3 := by ring
      _ = 8 := by rw [ramanujang_four_pow_eight]; norm_num
  have hg12 : ramanujang 4 ^ 12 = 2 * Real.sqrt 2 := by
    have hsq : (ramanujang 4 ^ 12) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, ← pow_mul, hg24]; norm_num
    exact (pow_left_inj₀ (pow_nonneg (ramanujang_pos four_pos).le 12) (by positivity)
      (by decide)).mp hsq
  rw [ellipticLambdaStar_eq_sqrt_ramanujang four_pos, hg24, hg12,
    show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact evaluation $\lambda^*(1 / 4) = 2 \cdot 2^{1/4} (\sqrt{2} - 1)$. -/
theorem ellipticLambdaStar_one_fourth :
    ellipticLambdaStar (1 / 4) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.sqrt 2 - 1) := by
  have hd := ellipticLambdaStar_div_four zero_lt_one; rw [ellipticLambdaStar_one] at hd; rw [hd]
  have hs_rt : Real.sqrt (1 / Real.sqrt 2) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_mul zero_le_two]; norm_num
  have h2pow : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; norm_num
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hden : Real.sqrt 2 + 1 ≠ 0 := by positivity
  rw [hs_rt]; field_simp [hs2_ne, hden]; rw [h2pow]
  linear_combination -(2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sq_sqrt zero_le_two

/-- Sharpness of the $r \ge 1$ branch in `Real.ellipticLambdaStar_eq_of_one_le`: at $r = 1 / 4$,
the minus-branch formula evaluates to $\lambda^*(4) < \lambda^*(1 / 4)$. -/
theorem ellipticLambdaStar_one_fourth_ne_sub :
    ellipticLambdaStar (1 / 4) ≠
      (Real.sqrt (1 + (ramanujanG (1 / 4) ^ 12)⁻¹) -
        Real.sqrt (1 - (ramanujanG (1 / 4) ^ 12)⁻¹)) / 2 := by
  rw [ramanujanG_one_div four_pos, ← ellipticLambdaStar_eq_of_one_le (by norm_num : (1 : ℝ) ≤ 4)]
  exact (strictAntiOn_ellipticLambdaStar (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 4))
    (Set.mem_Ioi.mpr four_pos) (by norm_num)).ne'

end Real

namespace ModularForm

/-- Expression of $\lambda(i\sqrt{r})$ in terms of `Real.ramanujang r` for $r > 0$. -/
theorem ellipticLambda_imag_sqrt_eq_ramanujang {r : ℝ} (hr : 0 < r) :
    ellipticLambda ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      (((Real.sqrt (Real.ramanujang r ^ 24 + 1) - Real.ramanujang r ^ 12) ^ 2 : ℝ) : ℂ) := by
  rw [ellipticLambda_imag_sqrt hr, Real.ellipticLambdaStar_eq_sqrt_ramanujang hr]
  push_cast; rfl

end ModularForm
