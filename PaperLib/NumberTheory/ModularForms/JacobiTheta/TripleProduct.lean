module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct

/-!
# The Jacobi Triple Product

This module evaluates the exact Euler-product constant relating Mathlib's two-variable Jacobi theta
function $\theta(z, \tau)$ (`jacobiTheta₂`) to `TauCeti.qTheta`, deduces the infinite product
expansions of `jacobiTheta₂` and `jacobiTheta`, and proves the general complex Jacobi triple product
for $|x| < 1$ and $y \neq 0$.

## Main declarations

- `Complex.jacobiTheta₂_add_right_one`, `Complex.jacobiTheta₂_eq_mul_qTheta`,
  `Complex.jacobiTheta₂_eq_tprod`, `Complex.jacobiTheta_eq_tprod`: shift relation, exact
  `TauCeti.qTheta` evaluation, and infinite product expansions of `jacobiTheta₂` and `jacobiTheta`.
- `Complex.summable_jacobi_triple_product`, `Complex.multipliable_jacobi_triple_product`,
  `Complex.jacobi_triple_product`, `Complex.jacobi_triple_product_half_one`: convergence, general
  complex Jacobi triple product, and concrete witness.

## References

* Senping Luo, Juncheng Wei, *On minima of difference of theta functions and application to
  hexagonal crystallization*, arXiv:2203.00264 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex
open scoped Real

/-! ### Part 1: Exact Constant in `jacobiTheta₂` and Complex Jacobi Triple Product -/

/-- Shifting $\tau$ by $1$ in `jacobiTheta₂` shifts the elliptic argument $z$ by $1 / 2$:
$\theta(z, \tau + 1) = \theta(z + 1 / 2, \tau)$. -/
theorem Complex.jacobiTheta₂_add_right_one (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  rw [jacobiTheta₂, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = 2 * (m : ℂ) := by
    have hcast : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
    push_cast at hcast; linear_combination hcast
  rw [jacobiTheta₂_term, jacobiTheta₂_term,
    show 2 * (π : ℂ) * I * n * z + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + (m : ℂ) * (2 * π * I) by
      linear_combination (π * I) * hm',
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_two_pi_I_lt_one' {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp,
    show (2 * (π : ℂ) * I * τ).re = -(2 * Real.pi) * τ.im by simp [mul_assoc, Complex.mul_re],
    Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.two_pi_pos) hτ

/-- Exact proportionality of shifted `jacobiTheta₂` to `TauCeti.qTheta`: for $\mathrm{Im}\,\tau > 0$
and $z \in \mathbb{C}$, $\theta(z - (1 + \tau)/2, \tau) = \bigl(\prod_{n = 1}^{\infty}
(1 - q^n)\bigr)\theta_q(e^{2\pi i z})$ where $q = e^{2\pi i \tau}$. -/
theorem Complex.jacobiTheta₂_eq_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  have hsum := TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow
    (norm_exp_two_pi_I_lt_one' hτ) (Complex.exp_ne_zero (2 * π * I * z))
  rw [mul_comm, ← hsum.tsum_eq, jacobiTheta₂]
  refine tsum_congr fun k ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self k
  have hdiv : k * (k - 1) / 2 = m := by omega
  have hm' : (m : ℂ) * 2 = (k : ℂ) * ((k : ℂ) - 1) := by
    have hcast : ((k * (k - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
    push_cast at hcast; linear_combination -hcast
  rw [jacobiTheta₂_term, hdiv, ← Complex.exp_neg_pi_mul_I, ← exp_intCast_mul, ← exp_intCast_mul,
    ← exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination -(π * I * τ) * hm'

/-- Infinite product expansion of `jacobiTheta₂` on the upper half-plane: for
$\mathrm{Im}\,\tau > 0$ and $z \in \mathbb{C}$, $\theta(z, \tau) = \prod_{m = 0}^{\infty}
(1 - q^{m + 1})(1 + s^{2m + 1} w)(1 + s^{2m + 1} w^{-1})$ with $q = e^{2\pi i \tau}$,
$s = e^{\pi i \tau}$, and $w = e^{2\pi i z}$. -/
theorem Complex.jacobiTheta₂_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ =
      ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1) * cexp (2 * π * I * z)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1) * (cexp (2 * π * I * z))⁻¹) := by
  set q : ℂ := cexp (2 * π * I * τ)
  set s : ℂ := cexp (π * I * τ)
  set w : ℂ := cexp (2 * π * I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one' hτ
  have hs₀ : s ≠ 0 := Complex.exp_ne_zero _
  have hsq : q = s ^ 2 := by simp only [q, s, ← exp_natCast_mul]; congr 1; push_cast; ring
  have hshift := Complex.jacobiTheta₂_eq_mul_qTheta hτ (z + (1 + τ) / 2)
  rw [add_sub_cancel_right] at hshift
  have hexp : cexp (2 * π * I * (z + (1 + τ) / 2)) = -s * w := by
    simp only [s, w]
    rw [show 2 * (π : ℂ) * I * (z + (1 + τ) / 2) = π * I + π * I * τ + 2 * π * I * z by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hshift, hexp, mul_comm, ← (TauCeti.hasProd_qTheta_mul_tprod_one_sub_pow hq (-s * w)).tprod_eq]
  refine tprod_congr fun m ↦ ?_
  rw [hsq, mul_inv]
  field_simp [hs₀]
  ring

/-- Infinite product expansion of the one-variable Jacobi theta function: for
$\mathrm{Im}\,\tau > 0$, $\theta(\tau) = \prod_{m = 0}^{\infty} (1 - e^{2\pi i (m + 1) \tau})
(1 + e^{(2m + 1)\pi i \tau})^2$. -/
theorem Complex.jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1)) ^ 2 := by
  rw [jacobiTheta_eq_jacobiTheta₂, Complex.jacobiTheta₂_eq_tprod hτ 0]
  exact tprod_congr fun m ↦ by simp [sq, mul_assoc]

namespace Complex

private lemma log_div_pi_I_im_pos {x : ℂ} (hx₀ : x ≠ 0) (hx : ‖x‖ < 1) :
    0 < (Complex.log x / (π * I)).im := by
  have hdiv : Complex.log x / (π * I) = -I * Complex.log x / π := by
    field_simp [Real.pi_ne_zero]; linear_combination Complex.log x * I_sq
  rw [hdiv, Complex.div_ofReal_im, neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re]
  exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx₀) hx)) Real.pi_pos

private lemma jacobiTheta₂_term_log_eq {x y : ℂ} (hx₀ : x ≠ 0) (hy : y ≠ 0) (n : ℤ) :
    jacobiTheta₂_term n (Complex.log y / (π * I)) (Complex.log x / (π * I)) =
      x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hnsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have harg : 2 * π * I * (n : ℂ) * (Complex.log y / (π * I)) +
      π * I * (n : ℂ) ^ 2 * (Complex.log x / (π * I)) =
      ((n.natAbs ^ 2 : ℕ) : ℂ) * Complex.log x + ((2 * n : ℤ) : ℂ) * Complex.log y := by
    rw [hnsq]; field_simp [hpiI]; push_cast; ring
  rw [jacobiTheta₂_term, harg, Complex.exp_add, exp_natCast_mul, exp_intCast_mul,
    Complex.exp_log hx₀, Complex.exp_log hy]

/-- For $\|x\| < 1$ and $y \neq 0$, the bilateral Jacobi triple product series
$\sum_{n \in \mathbb{Z}} x^{n^2} y^{2n}$ converges absolutely. -/
theorem summable_jacobi_triple_product {x y : ℂ} (hx : ‖x‖ < 1) (hy : y ≠ 0) :
    Summable fun n : ℤ ↦ x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    rw [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), zero_mul]
  · exact ((summable_jacobiTheta₂_term_iff _ _).mpr (log_div_pi_I_im_pos hx₀ hx)).congr
      (jacobiTheta₂_term_log_eq hx₀ hy)

/-- For $\|x\| < 1$ and $y \in \mathbb{C}$, the infinite product
$\prod_{m = 0}^{\infty} (1 - x^{2(m + 1)})(1 + x^{2m + 1} y^2)(1 + x^{2m + 1} / y^2)$ is
multipliable. -/
theorem multipliable_jacobi_triple_product {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    Multipliable fun m : ℕ ↦
      (1 - x ^ (2 * (m + 1))) * (1 + x ^ (2 * m + 1) * y ^ 2) *
        (1 + x ^ (2 * m + 1) / y ^ 2) := by
  have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have hm₀ : Multipliable fun m : ℕ ↦ 1 - x ^ (2 * (m + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hx2 1).congr fun _ ↦ by rw [mul_one, ← pow_mul]
  have hgeom : ∀ c : ℂ, Multipliable fun m : ℕ ↦ 1 + x ^ (2 * m + 1) * c := fun c ↦
    multipliable_one_add_of_summable (((summable_geometric_of_lt_one (norm_nonneg (x ^ 2))
      hx2).mul_right (‖x‖ * ‖c‖)).congr fun _ ↦ by rw [norm_mul, norm_pow, norm_pow]; ring)
  exact (hm₀.mul (hgeom (y ^ 2))).mul (by simpa only [div_eq_mul_inv] using hgeom (y ^ 2)⁻¹)

/-- **Jacobi's triple product identity**: for all $x, y \in \mathbb{C}$ with $\|x\| < 1$ and
$y \neq 0$,
$\prod_{m = 0}^{\infty} (1 - x^{2(m + 1)})(1 + x^{2m + 1} y^2)(1 + x^{2m + 1} / y^2) =
\sum_{n \in \mathbb{Z}} x^{n^2} y^{2n}$. -/
theorem jacobi_triple_product {x y : ℂ} (hx : ‖x‖ < 1) (hy : y ≠ 0) :
    (∏' m : ℕ, (1 - x ^ (2 * (m + 1))) * (1 + x ^ (2 * m + 1) * y ^ 2) *
        (1 + x ^ (2 * m + 1) / y ^ 2)) =
      ∑' n : ℤ, x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · have hlhs : (∏' m : ℕ, (1 - (0 : ℂ) ^ (2 * (m + 1))) *
        (1 + (0 : ℂ) ^ (2 * m + 1) * y ^ 2) * (1 + (0 : ℂ) ^ (2 * m + 1) / y ^ 2)) = 1 := by
      have h1 : ∀ m : ℕ, (1 - (0 : ℂ) ^ (2 * (m + 1))) *
          (1 + (0 : ℂ) ^ (2 * m + 1) * y ^ 2) * (1 + (0 : ℂ) ^ (2 * m + 1) / y ^ 2) = 1 :=
        fun _ ↦ by rw [zero_pow (by omega), zero_pow (by omega)]; ring
      simp_rw [h1, tprod_one]
    have hrhs : (∑' n : ℤ, (0 : ℂ) ^ (n.natAbs ^ 2) * y ^ (2 * n)) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn; rw [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), zero_mul]
    rw [hlhs, hrhs]
  · set τ : ℂ := Complex.log x / (π * I)
    set z : ℂ := Complex.log y / (π * I)
    have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
    have hs : cexp (π * I * τ) = x := by
      rw [show π * I * τ = Complex.log x by simp only [τ]; field_simp [hpiI], Complex.exp_log hx₀]
    have hq : cexp (2 * π * I * τ) = x ^ 2 := by
      rw [show 2 * π * I * τ = ((2 : ℕ) : ℂ) * (π * I * τ) by push_cast; ring,
        exp_natCast_mul, hs]
    have hw : cexp (2 * π * I * z) = y ^ 2 := by
      rw [show 2 * π * I * z = ((2 : ℕ) : ℂ) * Complex.log y by
        simp only [z]; field_simp [hpiI]; push_cast; ring, exp_natCast_mul, Complex.exp_log hy]
    have hprod := (jacobiTheta₂_eq_tprod (log_div_pi_I_im_pos hx₀ hx) z).symm
    rw [hs, hq, hw] at hprod
    refine (tprod_congr fun _ ↦ by rw [pow_mul, div_eq_mul_inv]).trans (hprod.trans ?_)
    rw [jacobiTheta₂]
    exact tsum_congr (jacobiTheta₂_term_log_eq hx₀ hy)

end Complex


/-- Concrete non-vacuity witness for `Complex.jacobi_triple_product` at $x = 1 / 2$ and $y = 1$. -/
theorem Complex.jacobi_triple_product_half_one :
    (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (m + 1))) * (1 + (1 / 2 : ℂ) ^ (2 * m + 1)) *
        (1 + (1 / 2 : ℂ) ^ (2 * m + 1))) =
      ∑' n : ℤ, (1 / 2 : ℂ) ^ (n.natAbs ^ 2) := by
  simpa using Complex.jacobi_triple_product (x := (1 / 2 : ℂ)) (y := 1) (by norm_num) one_ne_zero

end
