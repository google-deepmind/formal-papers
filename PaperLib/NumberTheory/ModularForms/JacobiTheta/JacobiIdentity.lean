module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi's Quartic Identity, Modular Inversion, and Dedekind Eta on the Imaginary Axis

This module develops the real-variable theory of Jacobi's second theta function
$\vartheta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n + 1/2)^2 x}$ on $(0, \infty)$, establishes
its parity-splitting relations with $\vartheta_3(x/4)$ and $\vartheta_4(x/4)$ and **Jacobi's
quartic identity** $\vartheta_2(x)^4 + \vartheta_4(x)^4 = \vartheta_3(x)^4$, proves the modular
inversion formulas $\vartheta_4(1/x) = \sqrt{x}\,\vartheta_2(x)$ and
$\vartheta_2(1/x) = \sqrt{x}\,\vartheta_4(x)$ together with strict comparisons and special values
at $x = 1$, and evaluates Mathlib's Dedekind eta function `ModularForm.eta` on the positive
imaginary axis $\tau = i y$ ($y > 0$).

## Main declarations

- `Real.theta₂`, `Real.theta₂_def`,
  `Real.summable_exp_neg_pi_mul_add_half_sq_int`, `Real.hasSum_theta₂`,
  `Real.theta₂_pos`, `Real.theta₂_nonneg`,
  `Real.theta₂_eq_two_mul_exp_mul_tsum_tri`: definition, summability, `HasSum` witness,
  positivity, nonnegativity, and triangular-number series for $\vartheta_2(x)$.
- `Real.jacobiTheta₃_div_four_eq`, `Real.jacobiTheta₄_div_four_eq`: parity-splitting formulas
  $\vartheta_3(x / 4) = \vartheta_3(x) + \vartheta_2(x)$ and
  $\vartheta_4(x / 4) = \vartheta_3(x) - \vartheta_2(x)$ for $x > 0$.
- `Real.theta₂_pow_four_add_jacobiTheta₄_pow_four`: **Jacobi's quartic identity**
  $\vartheta_2(x)^4 + \vartheta_4(x)^4 = \vartheta_3(x)^4$ for $x > 0$.
- `Real.jacobiTheta₄_one_div`, `Real.theta₂_one_div`, `Real.jacobiTheta₄_lt_jacobiTheta₃`,
  `Real.theta₂_lt_jacobiTheta₃`, `Real.jacobiTheta₄_one_sq_eq`,
  `Real.theta₂_one_eq_jacobiTheta₄_one`: modular inversions under $x \mapsto 1/x$, strict
  ordering $\vartheta_4(x) < \vartheta_3(x)$ and $\vartheta_2(x) < \vartheta_3(x)$, and special
  values at $x = 1$.
- `Real.eta_I_mul_eq`, `Real.eta_I_mul_re_pos`, `Real.eta_I_mul_im`,
  `Real.eta_I_div_eq_sqrt_mul_eta_I_mul`: real product representation, positivity, reality, and
  modular inversion $\eta(i/y) = \sqrt{y}\,\eta(i y)$ on the positive imaginary axis $y > 0$.

## Formalization notes

None.

## References

* Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series*, arXiv:2304.13978
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Real

namespace Real

/-! ### Jacobi's Second Real Theta Function $\vartheta_2(x)$ -/

/-- The second real Jacobi theta function
$\vartheta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n + 1/2)^2 x}$. -/
def theta₂ (x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)

/-- Definitional unfolding of `Real.theta₂`. -/
lemma theta₂_def (x : ℝ) :
    theta₂ x = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := rfl

/-- For every $x > 0$, the half-integer Gaussian series
$\sum_{n \in \mathbb{Z}} e^{-\pi (n + 1/2)^2 x}$ is summable. -/
theorem summable_exp_neg_pi_mul_add_half_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := by
  refine (HurwitzKernelBounds.summable_f_int 0 (1 / 2) hx).congr fun n ↦ ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]

/-- `HasSum` witness for `Real.theta₂` at $x > 0$. -/
theorem hasSum_theta₂ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)) (theta₂ x) :=
  (summable_exp_neg_pi_mul_add_half_sq_int hx).hasSum

/-- Strict positivity $\vartheta_2(x) > 0$ for every $x > 0$. -/
theorem theta₂_pos {x : ℝ} (hx : 0 < x) : 0 < theta₂ x := by
  rw [theta₂_def]
  exact (summable_exp_neg_pi_mul_add_half_sq_int hx).tsum_pos (fun _ ↦ (Real.exp_pos _).le)
    0 (Real.exp_pos _)

/-- Nonnegativity of `Real.theta₂` for all real arguments. -/
theorem theta₂_nonneg (x : ℝ) : 0 ≤ theta₂ x :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Triangular-number series representation for $\vartheta_2(x)$ ($x > 0$):
$\vartheta_2(x) = 2 e^{-\pi x / 4} \sum_{k = 0}^{\infty} e^{-\pi k (k + 1) x}$. -/
theorem theta₂_eq_two_mul_exp_mul_tsum_tri {x : ℝ} (hx : 0 < x) :
    theta₂ x =
      2 * Real.exp (-Real.pi * x / 4) *
        ∑' k : ℕ, Real.exp (-Real.pi * ((k * (k + 1) : ℕ) : ℝ) * x) := by
  have hf := summable_exp_neg_pi_mul_add_half_sq_int hx
  rw [theta₂_def, ← tsum_nat_add_neg_add_one hf, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hneg :
      Real.exp (-Real.pi * (((-((k : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) ^ 2 * x) =
        Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 * x) := by
    congr 1
    push_cast
    ring
  have hpos :
      Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 * x) =
        Real.exp (-Real.pi * x / 4) * Real.exp (-Real.pi * ((k * (k + 1) : ℕ) : ℝ) * x) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Int.cast_natCast, hneg, hpos]
  ring

/-! ### Parity Splitting at $x / 4$ and Jacobi's Quartic Identity -/

/-- Parity splitting of $\vartheta_3(x / 4)$ for $x > 0$:
$\vartheta_3(x / 4) = \vartheta_3(x) + \vartheta_2(x)$. -/
theorem jacobiTheta₃_div_four_eq {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ (x / 4) = jacobiTheta₃ x + theta₂ x := by
  have hx4 : 0 < x / 4 := by positivity
  have h3 := summable_exp_neg_pi_mul_sq_int hx4
  rw [jacobiTheta₃_def, h3.tsum_int_eq_sum_fin_tsum 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have heven :
      (∑' q : ℤ, Real.exp (-Real.pi * ((q * 2 : ℤ) : ℝ) ^ 2 * (x / 4))) = jacobiTheta₃ x := by
    rw [jacobiTheta₃_def]
    refine tsum_congr fun q ↦ ?_
    congr 1
    push_cast
    ring
  have hodd :
      (∑' q : ℤ, Real.exp (-Real.pi * ((q * 2 + 1 : ℤ) : ℝ) ^ 2 * (x / 4))) = theta₂ x := by
    rw [theta₂_def]
    refine tsum_congr fun q ↦ ?_
    congr 1
    push_cast
    ring
  rw [heven, hodd]

/-- Parity splitting of $\vartheta_4(x / 4)$ for $x > 0$:
$\vartheta_4(x / 4) = \vartheta_3(x) - \vartheta_2(x)$. -/
theorem jacobiTheta₄_div_four_eq {x : ℝ} (hx : 0 < x) :
    jacobiTheta₄ (x / 4) = jacobiTheta₃ x - theta₂ x := by
  have hsum := jacobiTheta₃_add_jacobiTheta₄ (x := x / 4) (by positivity)
  rw [show 4 * (x / 4) = x by ring, jacobiTheta₃_div_four_eq hx] at hsum
  linarith

/-- **Jacobi's quartic identity** (*aequatio identica satis abstrusa*): for every $x > 0$,
$\vartheta_2(x)^4 + \vartheta_4(x)^4 = \vartheta_3(x)^4$. -/
theorem theta₂_pow_four_add_jacobiTheta₄_pow_four {x : ℝ} (hx : 0 < x) :
    theta₂ x ^ 4 + jacobiTheta₄ x ^ 4 = jacobiTheta₃ x ^ 4 := by
  have hx4 : 0 < x / 4 := by positivity
  have hx2 : 0 < x / 2 := by positivity
  have h3_half : jacobiTheta₃ (x / 2) ^ 2 = jacobiTheta₃ x ^ 2 + theta₂ x ^ 2 := by
    have h := jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hx4
    rw [show 2 * (x / 4) = x / 2 by ring, jacobiTheta₃_div_four_eq hx,
      jacobiTheta₄_div_four_eq hx] at h
    rw [← h]
    ring
  have h4_half : jacobiTheta₄ (x / 2) ^ 2 = jacobiTheta₃ x ^ 2 - theta₂ x ^ 2 := by
    have h := jacobiTheta₃_mul_jacobiTheta₄ hx4
    rw [show 2 * (x / 4) = x / 2 by ring, jacobiTheta₃_div_four_eq hx,
      jacobiTheta₄_div_four_eq hx] at h
    rw [← h]
    ring
  have h4_x : jacobiTheta₄ x ^ 2 = jacobiTheta₃ (x / 2) * jacobiTheta₄ (x / 2) := by
    simpa only [show 2 * (x / 2) = x by ring] using (jacobiTheta₃_mul_jacobiTheta₄ hx2).symm
  have h4_pow : jacobiTheta₄ x ^ 4 = jacobiTheta₃ (x / 2) ^ 2 * jacobiTheta₄ (x / 2) ^ 2 := by
    calc
      jacobiTheta₄ x ^ 4 = (jacobiTheta₄ x ^ 2) ^ 2 := by ring
      _ = (jacobiTheta₃ (x / 2) * jacobiTheta₄ (x / 2)) ^ 2 := by rw [h4_x]
      _ = jacobiTheta₃ (x / 2) ^ 2 * jacobiTheta₄ (x / 2) ^ 2 := by ring
  rw [h4_pow, h3_half, h4_half]
  ring

/-! ### Modular Inversion, Strict Inequalities, and Special Values at $x = 1$ -/

/-- Modular inversion of $\vartheta_4$: for every $x > 0$,
$\vartheta_4(1 / x) = \sqrt{x}\,\vartheta_2(x)$. -/
theorem jacobiTheta₄_one_div {x : ℝ} (hx : 0 < x) :
    jacobiTheta₄ (1 / x) = Real.sqrt x * theta₂ x := by
  have _ := hx
  apply Complex.ofReal_injective
  have hmod := TauCeti.jacobiTheta_one_add_I_mul (y := 1 / x)
  rw [← ofReal_jacobiTheta₄ (1 / x)] at hmod
  have htsum :
      (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (1 / x))) = theta₂ x := by
    rw [theta₂_def, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, div_div_eq_mul_div, div_one]
    congr 1
    ring
  have hsqrt_inv : Real.sqrt (1 / x) = (Real.sqrt x)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [htsum, hsqrt_inv, div_inv_eq_mul, mul_comm] at hmod
  exact hmod

/-- Modular inversion of $\vartheta_2$: for every $x > 0$,
$\vartheta_2(1 / x) = \sqrt{x}\,\vartheta_4(x)$. -/
theorem theta₂_one_div {x : ℝ} (hx : 0 < x) :
    theta₂ (1 / x) = Real.sqrt x * jacobiTheta₄ x := by
  have h := jacobiTheta₄_one_div (one_div_pos.mpr hx)
  rw [one_div_one_div] at h
  have hsqrt_ne : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  have hsqrt_inv : Real.sqrt (1 / x) = (Real.sqrt x)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [hsqrt_inv] at h
  calc
    theta₂ (1 / x) = Real.sqrt x * ((Real.sqrt x)⁻¹ * theta₂ (1 / x)) := by
      field_simp
    _ = Real.sqrt x * jacobiTheta₄ x := by rw [← h]

/-- Strict ordering $\vartheta_4(x) < \vartheta_3(x)$ for every $x > 0$. -/
theorem jacobiTheta₄_lt_jacobiTheta₃ {x : ℝ} (hx : 0 < x) : jacobiTheta₄ x < jacobiTheta₃ x := by
  have h4x : 0 < 4 * x := by positivity
  have h3 := jacobiTheta₃_div_four_eq h4x
  have h4 := jacobiTheta₄_div_four_eq h4x
  rw [show 4 * x / 4 = x by ring] at h3 h4
  linarith [theta₂_pos h4x]

/-- Strict ordering $\vartheta_2(x) < \vartheta_3(x)$ for every $x > 0$. -/
theorem theta₂_lt_jacobiTheta₃ {x : ℝ} (hx : 0 < x) : theta₂ x < jacobiTheta₃ x := by
  linarith [jacobiTheta₄_div_four_eq hx, jacobiTheta₄_pos (by positivity : 0 < x / 4)]

/-- Lemniscatic special value $\vartheta_4(1)^2 = \vartheta_3(1)^2 / \sqrt{2}$. -/
theorem jacobiTheta₄_one_sq_eq : jacobiTheta₄ 1 ^ 2 = jacobiTheta₃ 1 ^ 2 / Real.sqrt 2 := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq, mul_div_cancel_left₀ _ hsqrt2_ne]

/-- Fixed-point equality $\vartheta_2(1) = \vartheta_4(1)$. -/
theorem theta₂_one_eq_jacobiTheta₄_one : theta₂ 1 = jacobiTheta₄ 1 := by
  simpa only [div_one, Real.sqrt_one, one_mul] using theta₂_one_div zero_lt_one

/-! ### Dedekind Eta on the Positive Imaginary Axis -/

/-- Explicit real-valued product formula for `ModularForm.eta` on the positive imaginary axis
$\tau = i y$ ($y > 0$):
$\eta(i y) = e^{-\pi y / 12} \prod_{n = 0}^{\infty} (1 - e^{-2\pi y (n + 1)})$. -/
theorem eta_I_mul_eq {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * (y : ℂ)) =
      ((Real.exp (-Real.pi * y / 12) *
        ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * y) ^ (n + 1)) : ℝ) : ℂ) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hq_norm : ‖Real.exp (-2 * Real.pi * y)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hm : Multipliable fun n : ℕ ↦ 1 - Real.exp (-2 * Real.pi * y) ^ (n + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hprod :
      ∏' n : ℕ, (1 - ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n + 1)) =
        ((∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * y) ^ (n + 1)) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealHom_eq_coe, map_sub, map_one, map_pow] using
      (hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm
  have hexp1 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) / 24) =
        ((Real.exp (-Real.pi * y / 12) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi : ℂ) * (y : ℂ) / 12 * Complex.I_sq
  have hexp2 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))) =
        ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I_sq
  rw [hexp1, hexp2, hprod, Complex.ofReal_mul]

/-- Strict positivity of the real part of $\eta(i y)$ for every $y > 0$. -/
theorem eta_I_mul_re_pos {y : ℝ} (hy : 0 < y) :
    0 < (ModularForm.eta (Complex.I * (y : ℂ))).re := by
  rw [eta_I_mul_eq hy, Complex.ofReal_re]
  refine mul_pos (Real.exp_pos _) ?_
  set q : ℝ := Real.exp (-2 * Real.pi * y)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hterm_pos : ∀ n : ℕ, 0 < 1 - q ^ (n + 1) :=
    fun n ↦ sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt n.succ_ne_zero)
  have hsum_neg : Summable fun n : ℕ ↦ -q ^ (n + 1) :=
    ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left q).neg.congr fun n ↦ by ring
  have hsum_log : Summable fun n : ℕ ↦ Real.log (1 - q ^ (n + 1)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum_neg
  rw [← Real.rexp_tsum_eq_tprod hterm_pos hsum_log]
  exact Real.exp_pos _

/-- Vanishing of the imaginary part of $\eta(i y)$ for every $y > 0$. -/
theorem eta_I_mul_im {y : ℝ} (hy : 0 < y) :
    (ModularForm.eta (Complex.I * (y : ℂ))).im = 0 := by
  rw [eta_I_mul_eq hy, Complex.ofReal_im]

/-- Modular inversion of Dedekind's eta function on the positive imaginary axis:
$\eta(i / y) = \sqrt{y}\,\eta(i y)$ for every $y > 0$. -/
theorem eta_I_div_eq_sqrt_mul_eta_I_mul {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I / (y : ℂ)) =
      (Real.sqrt y : ℂ) * ModularForm.eta (Complex.I * (y : ℂ)) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have htau_im : 0 < (Complex.I * (y : ℂ)).im := by
    simpa only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add] using hy
  have hsq := TauCeti.ModularForm.eta_neg_one_div_sq htau_im
  have hneg1 : -1 / (Complex.I * (y : ℂ)) = Complex.I / (y : ℂ) := by
    field_simp
    rw [Complex.I_sq]
  have hnegI : -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) := by
    linear_combination -(y : ℂ) * Complex.I_sq
  rw [hneg1, hnegI] at hsq
  have hdiv : Complex.I / (y : ℂ) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    push_cast
    ring
  have ha_eq : ModularForm.eta (Complex.I / (y : ℂ)) =
      ((ModularForm.eta (Complex.I / (y : ℂ))).re : ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im, hdiv]
    exact eta_I_mul_im (one_div_pos.mpr hy)
  have hb_eq : ModularForm.eta (Complex.I * (y : ℂ)) =
      ((ModularForm.eta (Complex.I * (y : ℂ))).re : ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    exact eta_I_mul_im hy
  have ha_pos : 0 < (ModularForm.eta (Complex.I / (y : ℂ))).re := by
    rw [hdiv]
    exact eta_I_mul_re_pos (one_div_pos.mpr hy)
  have hb_pos : 0 < (ModularForm.eta (Complex.I * (y : ℂ))).re := eta_I_mul_re_pos hy
  have hreal_sq :
      (ModularForm.eta (Complex.I / (y : ℂ))).re ^ 2 =
        (Real.sqrt y * (ModularForm.eta (Complex.I * (y : ℂ))).re) ^ 2 := by
    have hre := congrArg Complex.re hsq
    rw [ha_eq, hb_eq] at hre
    norm_cast at hre
    rw [hre, mul_pow, Real.sq_sqrt hy.le]
  have hreal :
      (ModularForm.eta (Complex.I / (y : ℂ))).re =
        Real.sqrt y * (ModularForm.eta (Complex.I * (y : ℂ))).re :=
    (sq_eq_sq₀ ha_pos.le (mul_nonneg (Real.sqrt_nonneg y) hb_pos.le)).mp hreal_sq
  rw [ha_eq, hb_eq, hreal, Complex.ofReal_mul]

end Real

end
