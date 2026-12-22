module

public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Multiplicative Theta Product Identities of Jacobi, Schröter, Weierstrass, and Warnaar

This module develops algebraic and analytic identities for the multiplicative Jacobi theta product
`TauCeti.qTheta` ($\theta_q(w) = (w; q)_\infty (q w^{-1}; q)_\infty$) and its multivariable list
product `TauCeti.qThetaProd` over normed fields:

1. **Multivariable product and quasi-periodicity**: `TauCeti.qThetaProd` over `List 𝕜`, argument
   inversion and reflection symmetries, and iterated $\mathbb{Z}$-power quasi-periodicity
   $\theta_q(q^k w) = (-1)^k q^{-k(k-1)/2} w^{-k} \theta_q(w)$.
2. **Jacobi triple product and base-splitting**: bilateral Laurent expansions of
   $(q; q)_\infty \theta_q(\pm z)$ and $(q^2; q^2)_\infty \theta_{q^2}(\pm q X)$, even--odd base
   splitting $\theta_q(w) = \theta_{q^2}(w) \theta_{q^2}(q w)$, argument-squaring
   $\theta_{q^2}(w^2) = \theta_q(w) \theta_q(-w)$, duplication ratios, and special values at
   $w = -1$ and $w = q$.
3. **Bilateral parity-splitting identities (Schröter / Blecksmith--Brillhart--Gerst)**: the
   symmetric parity sum in base $q^2$, the general two-variable Schröter parity-splitting identity,
   and the cubic parity-splitting identity together with its quotient corollary.
4. **Weierstrass's fundamental three-term theta identity**: the $2 \times 2$ determinantal
   representation of $y \theta_q(s x y) \theta_q(x / y)$ and both the scaled and standard forms of
   Weierstrass's three-term identity via Plücker's identity.
5. **Warnaar's four-parameter theta identity (2005)** and concrete non-vacuity witnesses on
   $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

* `TauCeti.qThetaProd`: multivariable theta product $\theta_q(a_1, \dots, a_m)$.
* `TauCeti.qTheta_inv_right`, `TauCeti.qTheta_div_self`, `TauCeti.qTheta_zpow_mul`:
  inversion, reflection, and $\mathbb{Z}$-shift quasi-periodicity of `TauCeti.qTheta`.
* `TauCeti.qPochhammerInf_mul_qTheta_eq_tsum`, `TauCeti.qPochhammerInf_sq_mul_qTheta_mul`:
  bilateral Jacobi triple product expansions in `TauCeti.qTheta` form.
* `TauCeti.qTheta_eq_qTheta_sq_mul`, `TauCeti.qTheta_sq_sq_eq_mul_neg`,
  `TauCeti.qTheta_sq_arg_eq_mul`, `TauCeti.qTheta_sq_div_qTheta`: base-splitting and duplication
  identities.
* `TauCeti.qTheta_sq_parity_add`, `TauCeti.qTheta_neg_mul_qTheta_neg`,
  `TauCeti.qTheta_sq_neg_mul_pow_three`, `TauCeti.qTheta_sq_pow_three_div`: bilateral
  parity-splitting identities.
* `TauCeti.mul_qTheta_mul_qTheta_div`, `TauCeti.qTheta_weierstrass_scaled`,
  `TauCeti.qTheta_weierstrass`, `TauCeti.qThetaProd_weierstrass`: Weierstrass's three-term theta
  identity.
* `TauCeti.qTheta_warnaar`, `TauCeti.qThetaProd_warnaar`, `TauCeti.qTheta_warnaar_of_mul_eq`:
  Warnaar's four-parameter theta identity.
* `TauCeti.qTheta_weierstrass_witness`, `TauCeti.qTheta_warnaar_witness`,
  `TauCeti.qTheta_warnaar_complex_witness`: concrete non-vacuity and nonvanishing witnesses.

## References

* Dazhao Tang, *An elementary approach to Sun Kim's general theta function identities*,
  arXiv:2609.09751 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

/-! ### Multivariable theta product and elementary symmetries over normed fields -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Multivariable multiplicative Jacobi theta product
$\theta_q(a_1, \dots, a_m) = \prod_{i=1}^m \theta_q(a_i)$ over a normed field `𝕜`. -/
noncomputable def qThetaProd (q : 𝕜) (as : List 𝕜) : 𝕜 :=
  (as.map (qTheta q)).prod

/-- Explicit list-product expansion of `TauCeti.qThetaProd`. -/
theorem qThetaProd_def (q : 𝕜) (as : List 𝕜) :
    qThetaProd q as = (as.map (qTheta q)).prod :=
  rfl

@[simp, grind =]
theorem qThetaProd_nil (q : 𝕜) : qThetaProd q [] = 1 := by
  simp [qThetaProd_def]

@[simp, grind =]
theorem qThetaProd_cons (q a : 𝕜) (as : List 𝕜) :
    qThetaProd q (a :: as) = qTheta q a * qThetaProd q as := by
  simp [qThetaProd_def]

@[simp, grind =]
theorem qThetaProd_append (q : 𝕜) (as bs : List 𝕜) :
    qThetaProd q (as ++ bs) = qThetaProd q as * qThetaProd q bs := by
  simp [qThetaProd_def]

/-- At nome $q = 0$, the multiplicative theta product evaluates to $\theta_0(w) = 1 - w$. -/
theorem qTheta_zero_left (w : 𝕜) : qTheta 0 w = 1 - w := by
  simp [qTheta_def]

/-- Multiplicative argument-inversion symmetry $\theta_q(w^{-1}) = -w^{-1} \theta_q(w)$ for
$w \ne 0$ in any normed field `𝕜`. -/
theorem qTheta_inv_right (q : 𝕜) {w : 𝕜} (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun _ ↦ mul_comm _ _
  have hfac : 1 - w⁻¹ = -w⁻¹ * (1 - w) := by
    field_simp [hw]
    ring
  rw [hprod, hfac, mul_assoc]

/-- Multiplicative reciprocal symmetry $\theta_q(1 / w) = -w^{-1} \theta_q(w)$ for $w \ne 0$ in any
normed field `𝕜`. -/
theorem qTheta_one_div (q : 𝕜) {w : 𝕜} (hw : w ≠ 0) :
    qTheta q (1 / w) = -w⁻¹ * qTheta q w := by
  rw [one_div, qTheta_inv_right q hw]

end NormedField

/-! ### Quasi-periodicity, Jacobi triple product, and base-splitting -/

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

/-- Reflection symmetry $\theta_q(q w^{-1}) = \theta_q(w)$ for $0 < \lVert q \rVert < 1$ and
$w \ne 0$ in a complete normed field `𝕜`. -/
theorem qTheta_mul_inv_self {q w : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    qTheta q (q * w⁻¹) = qTheta q w := by
  rw [qTheta_mul_left hq hq0 (inv_ne_zero hw), inv_inv, qTheta_inv_right q hw]
  field_simp [hw]

/-- Quotient reflection symmetry $\theta_q(q / w) = \theta_q(w)$ for $0 < \lVert q \rVert < 1$ and
$w \ne 0$ in a complete normed field `𝕜`. -/
theorem qTheta_div_self {q w : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    qTheta q (q / w) = qTheta q w := by
  rw [div_eq_mul_inv, qTheta_mul_inv_self hq hq0 hw]

private lemma int_add_one_mul_div_two (k : ℤ) :
    (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
  have h1 : k * (k - 1) / 2 = m := by omega
  have h2 : (k + 1) * k = 2 * (m + k) := by linear_combination hm
  rw [h1, h2, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma qTheta_zpow_mul_succ {q w : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) (k : ℤ) :
    qTheta q (q ^ (k + 1) * w) = -w⁻¹ * q ^ (-k) * qTheta q (q ^ k * w) := by
  have hqw : q ^ k * w ≠ 0 := mul_ne_zero (zpow_ne_zero k hq0) hw
  rw [zpow_add_one₀ hq0, show q ^ k * q * w = q * (q ^ k * w) by ring,
    qTheta_mul_left hq hq0 hqw, mul_inv, zpow_neg]
  ring

/-- Iterated $\mathbb{Z}$-power quasi-periodicity of the multiplicative theta product: for
$0 < \lVert q \rVert < 1$, $w \ne 0$, and $k \in \mathbb{Z}$,
$\theta_q(q^k w) = (-1)^k q^{-k(k-1)/2} w^{-k} \theta_q(w)$. -/
theorem qTheta_zpow_mul {q w : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) (k : ℤ) :
    qTheta q (q ^ k * w) =
      (-1 : 𝕜) ^ k * q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * qTheta q w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [qTheta_zpow_mul_succ hq hq0 hw n, ih]
    have hexp : -(((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) / 2) =
        -((n : ℤ) * ((n : ℤ) - 1) / 2) + -(n : ℤ) := by
      rw [add_sub_cancel_right, int_add_one_mul_div_two]
      ring
    rw [zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0), hexp, zpow_add₀ hq0,
      show -((n : ℤ) + 1) = -(n : ℤ) + -1 by ring, zpow_add₀ hw, zpow_neg_one]
    ring
  | pred n ih =>
    set k : ℤ := -(n : ℤ) - 1
    have hk1 : k + 1 = -(n : ℤ) := by omega
    have hstep := qTheta_zpow_mul_succ hq hq0 hw k
    rw [hk1, ih] at hstep
    have hne : -w⁻¹ * q ^ (-k) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw)) (zpow_ne_zero _ hq0)
    refine mul_left_cancel₀ hne (hstep.symm.trans ?_)
    have hexp : -((k + 1) * k / 2) = -(k * (k - 1) / 2) + -k := by
      rw [int_add_one_mul_div_two]
      ring
    rw [← hk1, zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0), hexp, zpow_add₀ hq0,
      show -(k + 1) = -k + -1 by ring, zpow_add₀ hw, zpow_neg_one]
    ring

/-- Jacobi triple product identity in `TauCeti.qTheta` form: for $\lVert q \rVert < 1$ and
$z \ne 0$, $(q; q)_\infty \theta_q(z) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n(n-1)/2} z^n$. -/
theorem qPochhammerInf_mul_qTheta_eq_tsum {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    qPochhammerInf q q * qTheta q z =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n := by
  rw [QCalculus.tsum_jacobi_triple_product hq hz, qTheta_eq_qPochhammerInf_mul hq z,
    div_eq_mul_inv, mul_assoc]

/-- Positive-sign Jacobi triple product identity in `TauCeti.qTheta` form: for
$\lVert q \rVert < 1$ and $z \ne 0$,
$(q; q)_\infty \theta_q(-z) = \sum_{n \in \mathbb{Z}} q^{n(n-1)/2} z^n$. -/
theorem qPochhammerInf_mul_qTheta_neg_eq_tsum {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    qPochhammerInf q q * qTheta q (-z) =
      ∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n := by
  rw [QCalculus.tsum_jacobi_triple_product_pos hq hz, qTheta_eq_qPochhammerInf_mul hq (-z),
    show q * (-z)⁻¹ = -q / z by rw [inv_neg, mul_neg, ← div_eq_mul_inv, neg_div], mul_assoc]

private lemma two_mul_pred_div_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_mul_self (n : ℤ) : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two, neg_mul_neg,
    one_mul, one_zpow]

/-- Squared-base Jacobi triple product expansion: for $\lVert q \rVert < 1$ and $X \ne 0$,
$(q^2; q^2)_\infty \theta_{q^2}(q X) = \sum_{n \in \mathbb{Z}} (-1)^n X^n q^{n^2}$. -/
theorem qPochhammerInf_sq_mul_qTheta_mul {q X : 𝕜} (hq : ‖q‖ < 1) (hX : X ≠ 0) :
    qPochhammerInf (q ^ 2) (q ^ 2) * qTheta (q ^ 2) (q * X) =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * X ^ n * q ^ (n ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow two_ne_zero, zero_mul, qPochhammerInf_zero_left, qTheta_zero_left, sub_zero,
      mul_one, tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      rw [zero_zpow _ (pow_ne_zero 2 hn), mul_zero]
  · rw [qPochhammerInf_mul_qTheta_eq_tsum (norm_pow_lt_one_of_pos hq two_ne_zero)
      (mul_ne_zero hq0 hX)]
    refine tsum_congr fun n ↦ ?_
    rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, two_mul_pred_div_two, mul_zpow,
      show (-1 : 𝕜) ^ n * q ^ (n * (n - 1)) * (q ^ n * X ^ n) =
        (-1 : 𝕜) ^ n * X ^ n * (q ^ (n * (n - 1)) * q ^ n) by ring,
      ← zpow_add₀ hq0, show n * (n - 1) + n = n ^ 2 by ring]

/-- Positive-sign squared-base Jacobi triple product expansion: for $\lVert q \rVert < 1$ and
$X \ne 0$, $(q^2; q^2)_\infty \theta_{q^2}(-q X) = \sum_{n \in \mathbb{Z}} X^n q^{n^2}$. -/
theorem qPochhammerInf_sq_mul_qTheta_neg_mul {q X : 𝕜} (hq : ‖q‖ < 1) (hX : X ≠ 0) :
    qPochhammerInf (q ^ 2) (q ^ 2) * qTheta (q ^ 2) (-(q * X)) =
      ∑' n : ℤ, X ^ n * q ^ (n ^ 2) := by
  rw [show -(q * X) = q * (-X) by ring,
    qPochhammerInf_sq_mul_qTheta_mul hq (neg_ne_zero.mpr hX)]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul X, mul_zpow, ← mul_assoc, neg_one_zpow_mul_self, one_mul]

/-- Even--odd base-splitting identity $\theta_q(w) = \theta_{q^2}(w) \theta_{q^2}(q w)$ for
$\lVert q \rVert < 1$ and arbitrary $w \in \mathbb{k}$. -/
theorem qTheta_eq_qTheta_sq_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    qTheta q w = qTheta (q ^ 2) w * qTheta (q ^ 2) (q * w) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [qTheta_zero_left]
  · have hq2 := norm_pow_lt_one_of_pos hq two_ne_zero
    have hinv : q ^ 2 * (q * w)⁻¹ = q * w⁻¹ := by
      rw [mul_inv, sq, mul_assoc, ← mul_assoc q q⁻¹, mul_inv_cancel₀ hq0, one_mul]
    rw [qTheta_eq_qPochhammerInf_mul hq w, qTheta_eq_qPochhammerInf_mul hq2 w,
      qTheta_eq_qPochhammerInf_mul hq2 (q * w), QCalculus.qPochhammerInf_eq_mul_even_odd w hq,
      QCalculus.qPochhammerInf_eq_mul_even_odd (q * w⁻¹) hq, hinv,
      show w * q = q * w by ring, show q * w⁻¹ * q = q ^ 2 * w⁻¹ by ring]
    ring

/-- Argument-squaring identity $\theta_{q^2}(w^2) = \theta_q(w) \theta_q(-w)$ for
$\lVert q \rVert < 1$ and arbitrary $w \in \mathbb{k}$. -/
theorem qTheta_sq_sq_eq_mul_neg {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    qTheta (q ^ 2) (w ^ 2) = qTheta q w * qTheta q (-w) := by
  have hq2 := norm_pow_lt_one_of_pos hq two_ne_zero
  rw [qTheta_eq_qPochhammerInf_mul hq2 (w ^ 2), qTheta_eq_qPochhammerInf_mul hq w,
    qTheta_eq_qPochhammerInf_mul hq (-w), QCalculus.qPochhammerInf_sq_eq_mul_neg w hq,
    show q ^ 2 * (w ^ 2)⁻¹ = (q * w⁻¹) ^ 2 by rw [← inv_pow, mul_pow],
    QCalculus.qPochhammerInf_sq_eq_mul_neg (q * w⁻¹) hq,
    show -(q * w⁻¹) = q * (-w)⁻¹ by rw [inv_neg, mul_neg]]
  ring

/-- Division-free duplication identity
$\theta_{q^2}(w^2) = \theta_{q^2}(w) \theta_q(-w) \theta_{q^2}(q w)$ for $\lVert q \rVert < 1$ and
arbitrary $w \in \mathbb{k}$. -/
theorem qTheta_sq_arg_eq_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    qTheta (q ^ 2) (w ^ 2) = qTheta (q ^ 2) w * qTheta q (-w) * qTheta (q ^ 2) (q * w) := by
  rw [qTheta_sq_sq_eq_mul_neg hq w, qTheta_eq_qTheta_sq_mul hq w]
  ring

/-- Quotient duplication identity
$\theta_{q^2}(w^2) / \theta_{q^2}(w) = \theta_q(-w) \theta_{q^2}(q w)$ for $\lVert q \rVert < 1$
whenever $\theta_{q^2}(w) \ne 0$. -/
theorem qTheta_sq_div_qTheta {q w : 𝕜} (hq : ‖q‖ < 1) (hne : qTheta (q ^ 2) w ≠ 0) :
    qTheta (q ^ 2) (w ^ 2) / qTheta (q ^ 2) w = qTheta q (-w) * qTheta (q ^ 2) (q * w) := by
  rw [qTheta_sq_arg_eq_mul hq w, mul_assoc, mul_div_cancel_left₀ _ hne]

/-- Special value $\theta_q(-1) = 2 (-q; q)_\infty^2$ for $\lVert q \rVert < 1$. -/
theorem qTheta_neg_one_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    qTheta q (-1) = 2 * qPochhammerInf (-q) q ^ 2 := by
  rw [qTheta_eq_qPochhammerInf_mul hq (-1), qPochhammerInf_eq_mul_shift hq (-1), inv_neg, inv_one,
    mul_neg_one, neg_one_mul, sub_neg_eq_add, one_add_one_eq_two, sq, mul_assoc]

/-- Special value $\theta_{q^2}(q) = (q; q^2)_\infty^2$ for $\lVert q \rVert < 1$. -/
theorem qTheta_sq_self_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    qTheta (q ^ 2) q = qPochhammerInf q (q ^ 2) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [qTheta_zero_left]
  · rw [qTheta_eq_qPochhammerInf_mul (norm_pow_lt_one_of_pos hq two_ne_zero) q,
      show q ^ 2 * q⁻¹ = q by rw [sq, mul_inv_cancel_right₀ hq0]]
    ring

/-- Product evaluation $\theta_q(-1) \theta_{q^2}(q) = 2$ for $\lVert q \rVert < 1$, combining the
special values at $-1$ and $q$ with Euler's partition identity. -/
theorem qTheta_neg_one_mul_qTheta_sq_self {q : 𝕜} (hq : ‖q‖ < 1) :
    qTheta q (-1) * qTheta (q ^ 2) q = 2 := by
  rw [qTheta_neg_one hq, qTheta_sq_self hq, mul_assoc, ← mul_pow,
    tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq, one_pow, mul_one]

/-! ### Bilateral parity-splitting identities (Schröter / Blecksmith--Brillhart--Gerst) -/

private def paritySplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl p => (p.1 - p.2, p.1 + p.2)
    | Sum.inr p => (p.1 - p.2 + 1, p.1 + p.2)
  invFun mn :=
    let u := (mn.1 + mn.2) / 2
    if (mn.1 + mn.2) % 2 = 0 then Sum.inl (u, mn.2 - u) else Sum.inr (u, mn.2 - u)
  left_inv x := by
    rcases x with ⟨u, v⟩ | ⟨u, v⟩ <;> dsimp only
    · split_ifs with hmod
      · congr 1
        ext <;> omega
      · exfalso
        omega
    · split_ifs with hmod
      · exfalso
        omega
      · congr 1
        ext <;> omega
  right_inv := fun ⟨m, n⟩ ↦ by
    dsimp only
    split_ifs with hmod <;> dsimp only <;> ext <;> omega

private lemma tsum_parity_split {F : ℤ × ℤ → 𝕜} (hF : Summable F) :
    (∑' p : ℤ × ℤ, F p) =
      (∑' p : ℤ × ℤ, F (p.1 - p.2, p.1 + p.2)) +
        ∑' p : ℤ × ℤ, F (p.1 - p.2 + 1, p.1 + p.2) := by
  have hFe : Summable (F ∘ paritySplitEquiv) := paritySplitEquiv.summable_iff.mpr hF
  have hinl : Summable fun p : ℤ × ℤ ↦ F (p.1 - p.2, p.1 + p.2) :=
    hFe.comp_injective Sum.inl_injective
  have hinr : Summable fun p : ℤ × ℤ ↦ F (p.1 - p.2 + 1, p.1 + p.2) :=
    hFe.comp_injective Sum.inr_injective
  rw [← paritySplitEquiv.tsum_eq F]
  exact (hinl.hasSum.sum hinr.hasSum).tsum_eq

private lemma summable_norm_jtp_pos {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖q ^ (n * (n - 1) / 2) * z ^ n‖ :=
  (QCalculus.summable_norm_jacobi_triple_product hq hz).congr fun n ↦ by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, ← norm_mul]

private lemma summable_norm_sq_jtp {q X : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hX : X ≠ 0) :
    Summable fun n : ℤ ↦ ‖(-1 : 𝕜) ^ n * X ^ n * q ^ (n ^ 2)‖ := by
  refine (QCalculus.summable_norm_jacobi_triple_product
    (norm_pow_lt_one_of_pos hq two_ne_zero) (mul_ne_zero hq0 hX)).congr fun n ↦ ?_
  congr 1
  rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, two_mul_pred_div_two, mul_zpow,
    show (-1 : 𝕜) ^ n * q ^ (n * (n - 1)) * (q ^ n * X ^ n) =
      (-1 : 𝕜) ^ n * X ^ n * (q ^ (n * (n - 1)) * q ^ n) by ring,
    ← zpow_add₀ hq0, show n * (n - 1) + n = n ^ 2 by ring]

private lemma summable_norm_sq_jtp_pos {q X : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hX : X ≠ 0) :
    Summable fun n : ℤ ↦ ‖X ^ n * q ^ (n ^ 2)‖ :=
  (summable_norm_sq_jtp hq hq0 hX).congr fun n ↦ by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, ← norm_mul]

/-- Symmetric parity-splitting theta identity in base $q^2$: for $\lVert q \rVert < 1$, $X \ne 0$,
and $Y \ne 0$,
$\theta_{q^2}(q X) \theta_{q^2}(-q Y) + \theta_{q^2}(-q X) \theta_{q^2}(q Y) =
2 (-q^2; q^2)_\infty^2 \theta_{q^4}(q^2 X Y) \theta_{q^4}(q^2 X / Y)$. -/
theorem qTheta_sq_parity_add {q X Y : 𝕜} (hq : ‖q‖ < 1) (hX : X ≠ 0) (hY : Y ≠ 0) :
    qTheta (q ^ 2) (q * X) * qTheta (q ^ 2) (-(q * Y)) +
        qTheta (q ^ 2) (-(q * X)) * qTheta (q ^ 2) (q * Y) =
      2 * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        qTheta (q ^ 4) (q ^ 2 * X * Y) * qTheta (q ^ 4) (q ^ 2 * (X / Y)) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      qTheta_zero_left, sub_zero, mul_one, qPochhammerInf_zero_right]
    ring
  · have hq2 := norm_pow_lt_one_of_pos hq two_ne_zero
    set E₂ := qPochhammerInf (q ^ 2) (q ^ 2)
    set E₄ := qPochhammerInf (q ^ 4) (q ^ 4)
    have hE₂ : E₂ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hE₄_eq : E₄ = E₂ * qPochhammerInf (-q ^ 2) (q ^ 2) := by
      have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
      exact hsq
    have hsX := summable_norm_sq_jtp hq hq0 hX
    have hsXp := summable_norm_sq_jtp_pos hq hq0 hX
    have hsY := summable_norm_sq_jtp hq hq0 hY
    have hsYp := summable_norm_sq_jtp_pos hq hq0 hY
    have hs1 : Summable fun p : ℤ × ℤ ↦
        ((-1 : 𝕜) ^ p.1 * X ^ p.1 * q ^ (p.1 ^ 2)) * (Y ^ p.2 * q ^ (p.2 ^ 2)) :=
      (hsX.mul_norm hsYp).of_norm
    have hs2 : Summable fun p : ℤ × ℤ ↦
        (X ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : 𝕜) ^ p.2 * Y ^ p.2 * q ^ (p.2 ^ 2)) :=
      (hsXp.mul_norm hsY).of_norm
    refine mul_left_cancel₀ (pow_ne_zero 2 hE₂) ?_
    have hLHS : E₂ ^ 2 * (qTheta (q ^ 2) (q * X) * qTheta (q ^ 2) (-(q * Y)) +
          qTheta (q ^ 2) (-(q * X)) * qTheta (q ^ 2) (q * Y)) =
        ∑' p : ℤ × ℤ,
          ((-1 : 𝕜) ^ p.1 + (-1 : 𝕜) ^ p.2) * X ^ p.1 * Y ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2) := by
      calc E₂ ^ 2 * (qTheta (q ^ 2) (q * X) * qTheta (q ^ 2) (-(q * Y)) +
              qTheta (q ^ 2) (-(q * X)) * qTheta (q ^ 2) (q * Y))
          = (E₂ * qTheta (q ^ 2) (q * X)) * (E₂ * qTheta (q ^ 2) (-(q * Y))) +
              (E₂ * qTheta (q ^ 2) (-(q * X))) * (E₂ * qTheta (q ^ 2) (q * Y)) := by ring
        _ = (∑' p : ℤ × ℤ,
              ((-1 : 𝕜) ^ p.1 * X ^ p.1 * q ^ (p.1 ^ 2)) * (Y ^ p.2 * q ^ (p.2 ^ 2))) +
            ∑' p : ℤ × ℤ,
              (X ^ p.1 * q ^ (p.1 ^ 2)) * ((-1 : 𝕜) ^ p.2 * Y ^ p.2 * q ^ (p.2 ^ 2)) := by
              rw [qPochhammerInf_sq_mul_qTheta_mul hq hX,
                qPochhammerInf_sq_mul_qTheta_neg_mul hq hY,
                qPochhammerInf_sq_mul_qTheta_neg_mul hq hX,
                qPochhammerInf_sq_mul_qTheta_mul hq hY]
              rw [tsum_mul_tsum_of_summable_norm hsX hsYp,
                tsum_mul_tsum_of_summable_norm hsXp hsY]
        _ = _ := by
              rw [← hs1.tsum_add hs2]
              refine tsum_congr fun p ↦ ?_
              rw [zpow_add₀ hq0]
              ring
    have hsum_F : Summable fun p : ℤ × ℤ ↦
        ((-1 : 𝕜) ^ p.1 + (-1 : 𝕜) ^ p.2) * X ^ p.1 * Y ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2) :=
      (hs1.add hs2).congr fun p ↦ by rw [zpow_add₀ hq0]; ring
    rw [hLHS, tsum_parity_split hsum_F]
    have hodd : (∑' p : ℤ × ℤ,
        ((-1 : 𝕜) ^ (p.1 - p.2 + 1) + (-1 : 𝕜) ^ (p.1 + p.2)) *
          X ^ (p.1 - p.2 + 1) * Y ^ (p.1 + p.2) *
          q ^ ((p.1 - p.2 + 1) ^ 2 + (p.1 + p.2) ^ 2)) = 0 := by
      have hterm : ∀ p : ℤ × ℤ,
          ((-1 : 𝕜) ^ (p.1 - p.2 + 1) + (-1 : 𝕜) ^ (p.1 + p.2)) *
            X ^ (p.1 - p.2 + 1) * Y ^ (p.1 + p.2) *
            q ^ ((p.1 - p.2 + 1) ^ 2 + (p.1 + p.2) ^ 2) = 0 := fun p ↦ by
        have hsign : (-1 : 𝕜) ^ (p.1 - p.2 + 1) + (-1 : 𝕜) ^ (p.1 + p.2) = 0 := by
          rw [show p.1 - p.2 + 1 = (p.1 + p.2) + 2 * (-p.2) + 1 by ring,
            zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0),
            zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one]
          ring
        rw [hsign, zero_mul, zero_mul, zero_mul]
      rw [tsum_congr hterm, tsum_zero]
    rw [hodd, add_zero]
    have heven : (∑' p : ℤ × ℤ,
        ((-1 : 𝕜) ^ (p.1 - p.2) + (-1 : 𝕜) ^ (p.1 + p.2)) *
          X ^ (p.1 - p.2) * Y ^ (p.1 + p.2) *
          q ^ ((p.1 - p.2) ^ 2 + (p.1 + p.2) ^ 2)) =
        2 * ((∑' u : ℤ, (-1 : 𝕜) ^ u * (X * Y) ^ u * (q ^ 2) ^ (u ^ 2)) *
          ∑' w : ℤ, (-1 : 𝕜) ^ w * (X / Y) ^ w * (q ^ 2) ^ (w ^ 2)) := by
      have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
      have hsXY := summable_norm_sq_jtp hq2 hq20 (mul_ne_zero hX hY)
      have hsXdY := summable_norm_sq_jtp hq2 hq20 (div_ne_zero hX hY)
      rw [tsum_mul_tsum_of_summable_norm hsXY hsXdY, ← tsum_mul_left,
        ← ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)).tsum_eq]
      refine tsum_congr fun ⟨u, w⟩ ↦ ?_
      change ((-1 : 𝕜) ^ (u - -w) + (-1 : 𝕜) ^ (u + -w)) * X ^ (u - -w) * Y ^ (u + -w) *
          q ^ ((u - -w) ^ 2 + (u + -w) ^ 2) =
        2 * ((-1 : 𝕜) ^ u * (X * Y) ^ u * (q ^ 2) ^ (u ^ 2) *
          ((-1 : 𝕜) ^ w * (X / Y) ^ w * (q ^ 2) ^ (w ^ 2)))
      have hsign : (-1 : 𝕜) ^ (u - -w) + (-1 : 𝕜) ^ (u + -w) =
          2 * ((-1 : 𝕜) ^ u * (-1 : 𝕜) ^ w) := by
        rw [sub_neg_eq_add, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0),
          zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_neg, inv_eq_of_mul_eq_one_right
          (neg_one_zpow_mul_self w)]
        ring
      have hXY : X ^ (u - -w) * Y ^ (u + -w) = (X * Y) ^ u * (X / Y) ^ w := by
        rw [sub_neg_eq_add, ← sub_eq_add_neg, zpow_add₀ hX, zpow_sub₀ hY, mul_zpow, div_zpow]
        field_simp [zpow_ne_zero w hY]
      have hqexp : q ^ ((u - -w) ^ 2 + (u + -w) ^ 2) =
          (q ^ 2) ^ (u ^ 2) * (q ^ 2) ^ (w ^ 2) := by
        rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat]
        congr 1
        ring
      rw [hsign]
      calc 2 * ((-1 : 𝕜) ^ u * (-1 : 𝕜) ^ w) * X ^ (u - -w) * Y ^ (u + -w) *
              q ^ ((u - -w) ^ 2 + (u + -w) ^ 2)
          = 2 * ((-1 : 𝕜) ^ u * (-1 : 𝕜) ^ w) * (X ^ (u - -w) * Y ^ (u + -w)) *
              q ^ ((u - -w) ^ 2 + (u + -w) ^ 2) := by ring
        _ = 2 * ((-1 : 𝕜) ^ u * (-1 : 𝕜) ^ w) * ((X * Y) ^ u * (X / Y) ^ w) *
              ((q ^ 2) ^ (u ^ 2) * (q ^ 2) ^ (w ^ 2)) := by rw [hXY, hqexp]
        _ = _ := by ring
    rw [heven, ← qPochhammerInf_sq_mul_qTheta_mul hq2 (mul_ne_zero hX hY),
      ← qPochhammerInf_sq_mul_qTheta_mul hq2 (div_ne_zero hX hY),
      show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * (X * Y) = q ^ 2 * X * Y by ring]
    change 2 * ((E₄ * qTheta (q ^ 4) (q ^ 2 * X * Y)) *
      (E₄ * qTheta (q ^ 4) (q ^ 2 * (X / Y)))) = _
    rw [hE₄_eq]
    ring

private lemma qPochhammerInf_sq_mul_qTheta_neg_eq_tsum {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    qPochhammerInf (q ^ 2) (q ^ 2) * qTheta (q ^ 2) (-z) =
      ∑' k : ℤ, q ^ (k * (k - 1)) * z ^ k := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow two_ne_zero, qPochhammerInf_zero_left, qTheta_zero_left, sub_neg_eq_add,
      one_mul, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne : k * (k - 1) ≠ 0 := mul_ne_zero hk.1 (sub_ne_zero.mpr hk.2)
      rw [zero_zpow _ hne, zero_mul]
  · rw [qPochhammerInf_mul_qTheta_neg_eq_tsum (norm_pow_lt_one_of_pos hq two_ne_zero) hz]
    refine tsum_congr fun k ↦ ?_
    rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, two_mul_pred_div_two]

private lemma summable_norm_sq_base_jtp_pos {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun k : ℤ ↦ ‖q ^ (k * (k - 1)) * z ^ k‖ := by
  refine (summable_norm_jtp_pos (norm_pow_lt_one_of_pos hq two_ne_zero) hz).congr fun k ↦ ?_
  congr 1
  rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, two_mul_pred_div_two]

/-- Schröter's two-variable bilateral parity-splitting identity: for $\lVert q \rVert < 1$,
$r \ne 0$, and $y \ne 0$,
$\theta_q(-r) \theta_q(-y) = (-q; q)_\infty^2 \bigl(\theta_{q^2}(-q y / r) \theta_{q^2}(-y r) +
r \theta_{q^2}(-y / r) \theta_{q^2}(-q y r)\bigr)$. -/
theorem qTheta_neg_mul_qTheta_neg {q r y : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0) (hy : y ≠ 0) :
    qTheta q (-r) * qTheta q (-y) =
      qPochhammerInf (-q) q ^ 2 *
        (qTheta (q ^ 2) (-(q * y / r)) * qTheta (q ^ 2) (-(y * r)) +
          r * qTheta (q ^ 2) (-(y / r)) * qTheta (q ^ 2) (-(q * y * r))) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
      zero_div, qTheta_zero_left, sub_zero, mul_one, qPochhammerInf_zero_right, one_pow,
      sub_neg_eq_add]
    field_simp [hr]
    ring
  · set E₁ := qPochhammerInf q q
    set E₂ := qPochhammerInf (q ^ 2) (q ^ 2)
    have hE₁ : E₁ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hE₂_eq : E₂ = E₁ * qPochhammerInf (-q) q :=
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
    have hsr := summable_norm_jtp_pos hq hr
    have hsy := summable_norm_jtp_pos hq hy
    have hprod_sum : Summable fun p : ℤ × ℤ ↦
        (q ^ (p.1 * (p.1 - 1) / 2) * r ^ p.1) * (q ^ (p.2 * (p.2 - 1) / 2) * y ^ p.2) :=
      (hsr.mul_norm hsy).of_norm
    refine mul_left_cancel₀ (pow_ne_zero 2 hE₁) ?_
    have hLHS : E₁ ^ 2 * (qTheta q (-r) * qTheta q (-y)) =
        ∑' p : ℤ × ℤ,
          q ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * r ^ p.1 * y ^ p.2 := by
      calc E₁ ^ 2 * (qTheta q (-r) * qTheta q (-y))
          = (E₁ * qTheta q (-r)) * (E₁ * qTheta q (-y)) := by ring
        _ = ∑' p : ℤ × ℤ,
              (q ^ (p.1 * (p.1 - 1) / 2) * r ^ p.1) * (q ^ (p.2 * (p.2 - 1) / 2) * y ^ p.2) := by
              rw [qPochhammerInf_mul_qTheta_neg_eq_tsum hq hr,
                qPochhammerInf_mul_qTheta_neg_eq_tsum hq hy]
              exact tsum_mul_tsum_of_summable_norm hsr hsy
        _ = _ := tsum_congr fun p ↦ by rw [zpow_add₀ hq0]; ring
    have hF : Summable fun p : ℤ × ℤ ↦
        q ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * r ^ p.1 * y ^ p.2 :=
      hprod_sum.congr fun p ↦ by rw [zpow_add₀ hq0]; ring
    rw [hLHS, tsum_parity_split hF]
    have heven : (∑' p : ℤ × ℤ,
        q ^ ((p.1 - p.2) * (p.1 - p.2 - 1) / 2 + (p.1 + p.2) * (p.1 + p.2 - 1) / 2) *
          r ^ (p.1 - p.2) * y ^ (p.1 + p.2)) =
        (E₂ * qTheta (q ^ 2) (-(q * y / r))) * (E₂ * qTheta (q ^ 2) (-(y * r))) := by
      have hs1 := summable_norm_sq_base_jtp_pos hq (div_ne_zero (mul_ne_zero hq0 hy) hr)
      have hs2 := summable_norm_sq_base_jtp_pos hq (mul_ne_zero hy hr)
      rw [qPochhammerInf_sq_mul_qTheta_neg_eq_tsum hq (div_ne_zero (mul_ne_zero hq0 hy) hr),
        qPochhammerInf_sq_mul_qTheta_neg_eq_tsum hq (mul_ne_zero hy hr),
        mul_comm (∑' k : ℤ, q ^ (k * (k - 1)) * (q * y / r) ^ k),
        tsum_mul_tsum_of_summable_norm hs2 hs1]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      have hexp : (u - v) * (u - v - 1) / 2 + (u + v) * (u + v - 1) / 2 =
          u * (u - 1) + (v * (v - 1) + v) := by
        obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (u - v)).two_dvd
        obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (u + v)).two_dvd
        have hsum : 2 * (a + b) = 2 * (u * (u - 1) + (v * (v - 1) + v)) := by
          linear_combination -ha - hb
        omega
      rw [hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_sub₀ hr, zpow_add₀ hy, div_zpow, mul_zpow,
        mul_zpow]
      field_simp [zpow_ne_zero v hr]
    have hodd : (∑' p : ℤ × ℤ,
        q ^ ((p.1 - p.2 + 1) * (p.1 - p.2 + 1 - 1) / 2 + (p.1 + p.2) * (p.1 + p.2 - 1) / 2) *
          r ^ (p.1 - p.2 + 1) * y ^ (p.1 + p.2)) =
        r * ((E₂ * qTheta (q ^ 2) (-(y / r))) * (E₂ * qTheta (q ^ 2) (-(q * y * r)))) := by
      have hs1 := summable_norm_sq_base_jtp_pos hq (div_ne_zero hy hr)
      have hs2 := summable_norm_sq_base_jtp_pos hq (mul_ne_zero (mul_ne_zero hq0 hy) hr)
      rw [qPochhammerInf_sq_mul_qTheta_neg_eq_tsum hq (div_ne_zero hy hr),
        qPochhammerInf_sq_mul_qTheta_neg_eq_tsum hq (mul_ne_zero (mul_ne_zero hq0 hy) hr),
        mul_comm (∑' k : ℤ, q ^ (k * (k - 1)) * (y / r) ^ k),
        tsum_mul_tsum_of_summable_norm hs2 hs1, ← tsum_mul_left]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      have hexp : (u - v + 1) * (u - v + 1 - 1) / 2 + (u + v) * (u + v - 1) / 2 =
          (u * (u - 1) + u) + v * (v - 1) := by
        obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (u - v + 1)).two_dvd
        obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (u + v)).two_dvd
        have hsum : 2 * (a + b) = 2 * ((u * (u - 1) + u) + v * (v - 1)) := by
          linear_combination -ha - hb
        omega
      rw [hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add_one₀ hr, zpow_sub₀ hr, zpow_add₀ hy,
        div_zpow, mul_zpow, mul_zpow]
      field_simp [zpow_ne_zero v hr]
    rw [heven, hodd, hE₂_eq]
    ring

/-- Cubic parity-splitting theta identity: for $\lVert q \rVert < 1$ and $r \ne 0$,
$\theta_{q^2}(-r) \theta_{q^2}(r^3) = (-q^2; q^2)_\infty^2 \bigl(\theta_{q^4}(q^2 r^2)
\theta_{q^4}(r^4) + r \theta_{q^4}(r^2) \theta_{q^4}(q^2 r^4)\bigr)$. -/
theorem qTheta_sq_neg_mul_pow_three {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0) :
    qTheta (q ^ 2) (-r) * qTheta (q ^ 2) (r ^ 3) =
      qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        (qTheta (q ^ 4) (q ^ 2 * r ^ 2) * qTheta (q ^ 4) (r ^ 4) +
          r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (q ^ 2 * r ^ 4)) := by
  have h := qTheta_neg_mul_qTheta_neg (norm_pow_lt_one_of_pos hq two_ne_zero) hr
    (neg_ne_zero.mpr (pow_ne_zero 3 hr))
  rw [neg_neg, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show -(q ^ 2 * -(r ^ 3) / r) = q ^ 2 * r ^ 2 by field_simp [hr],
    show -(-(r ^ 3) * r) = r ^ 4 by ring,
    show -(-(r ^ 3) / r) = r ^ 2 by field_simp [hr],
    show -(q ^ 2 * -(r ^ 3) * r) = q ^ 2 * r ^ 4 by ring] at h
  exact h

/-- Quotient form of the cubic parity-splitting theta identity: for $\lVert q \rVert < 1$,
$r \ne 0$, $\theta_{q^2}(r) \ne 0$, and $\theta_{q^2}(-r) \ne 0$,
$(-q^2; q^2)_\infty^2 \bigl(\theta_{q^4}(r^2 q^2) \frac{\theta_{q^4}(r^4)}{\theta_{q^4}(r^2)} +
r \theta_{q^4}(r^4 q^2)\bigr) = \frac{\theta_{q^2}(r^3)}{\theta_{q^2}(r)}$. -/
theorem qTheta_sq_pow_three_div {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    (hr1 : qTheta (q ^ 2) r ≠ 0) (hr2 : qTheta (q ^ 2) (-r) ≠ 0) :
    qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        (qTheta (q ^ 4) (r ^ 2 * q ^ 2) * (qTheta (q ^ 4) (r ^ 4) / qTheta (q ^ 4) (r ^ 2)) +
          r * qTheta (q ^ 4) (r ^ 4 * q ^ 2)) =
      qTheta (q ^ 2) (r ^ 3) / qTheta (q ^ 2) r := by
  have hsq : qTheta (q ^ 4) (r ^ 2) = qTheta (q ^ 2) r * qTheta (q ^ 2) (-r) := by
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
      qTheta_sq_sq_eq_mul_neg (norm_pow_lt_one_of_pos hq two_ne_zero) r
  have hsq_ne : qTheta (q ^ 4) (r ^ 2) ≠ 0 := hsq ▸ mul_ne_zero hr1 hr2
  have hcub := qTheta_sq_neg_mul_pow_three hq hr
  rw [mul_comm (r ^ 2) (q ^ 2), mul_comm (r ^ 4) (q ^ 2)]
  refine mul_right_cancel₀ hsq_ne ?_
  calc qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
          (qTheta (q ^ 4) (q ^ 2 * r ^ 2) * (qTheta (q ^ 4) (r ^ 4) / qTheta (q ^ 4) (r ^ 2)) +
            r * qTheta (q ^ 4) (q ^ 2 * r ^ 4)) * qTheta (q ^ 4) (r ^ 2)
      = qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
          (qTheta (q ^ 4) (q ^ 2 * r ^ 2) * qTheta (q ^ 4) (r ^ 4) +
            r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (q ^ 2 * r ^ 4)) := by
          field_simp [hsq_ne]
    _ = qTheta (q ^ 2) (-r) * qTheta (q ^ 2) (r ^ 3) := hcub.symm
    _ = qTheta (q ^ 2) (r ^ 3) / qTheta (q ^ 2) r * qTheta (q ^ 4) (r ^ 2) := by
          rw [hsq]
          field_simp [hr1]

/-! ### Weierstrass's fundamental three-term theta identity (scaled and standard) -/

/-- Determinantal $2 \times 2$ decomposition of shifted theta pairs: for $\lVert q \rVert < 1$ and
$s, x, y \ne 0$,
$y \theta_q(s x y) \theta_q(x / y) = (-q; q)_\infty^2 \bigl(\theta_{q^2}(-s x^2)
(y \theta_{q^2}(-q s y^2)) - (x \theta_{q^2}(-q s x^2)) \theta_{q^2}(-s y^2)\bigr)$. -/
theorem mul_qTheta_mul_qTheta_div {q s x y : 𝕜} (hq : ‖q‖ < 1) (hs : s ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    y * qTheta q (s * x * y) * qTheta q (x / y) =
      qPochhammerInf (-q) q ^ 2 *
        (qTheta (q ^ 2) (-(s * x ^ 2)) * (y * qTheta (q ^ 2) (-(q * s * y ^ 2))) -
          (x * qTheta (q ^ 2) (-(q * s * x ^ 2))) * qTheta (q ^ 2) (-(s * y ^ 2))) := by
  have h := qTheta_neg_mul_qTheta_neg hq (neg_ne_zero.mpr (div_ne_zero hx hy))
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs hx) hy))
  rw [neg_neg, neg_neg,
    show -(q * -(s * x * y) / -(x / y)) = -(q * s * y ^ 2) by field_simp [hx, hy],
    show -(-(s * x * y) * -(x / y)) = -(s * x ^ 2) by field_simp [hy],
    show -(-(s * x * y) / -(x / y)) = -(s * y ^ 2) by field_simp [hx, hy],
    show -(q * -(s * x * y) * -(x / y)) = -(q * s * x ^ 2) by field_simp [hy]] at h
  calc y * qTheta q (s * x * y) * qTheta q (x / y)
      = y * (qTheta q (x / y) * qTheta q (s * x * y)) := by ring
    _ = y * (qPochhammerInf (-q) q ^ 2 *
          (qTheta (q ^ 2) (-(q * s * y ^ 2)) * qTheta (q ^ 2) (-(s * x ^ 2)) +
            -(x / y) * qTheta (q ^ 2) (-(s * y ^ 2)) * qTheta (q ^ 2) (-(q * s * x ^ 2)))) := by
          rw [h]
    _ = _ := by field_simp [hy]; ring

/-- Scaled Weierstrass three-term theta identity: for $\lVert q \rVert < 1$ and
$s, x, y, u, v \ne 0$,
$\theta_q(s x y) \theta_q(x / y) \theta_q(s u v) \theta_q(u / v) -
\theta_q(s x v) \theta_q(x / v) \theta_q(s u y) \theta_q(u / y) =
(u / y) \theta_q(s x u) \theta_q(x / u) \theta_q(s y v) \theta_q(y / v)$. -/
theorem qTheta_weierstrass_scaled {q s x y u v : 𝕜} (hq : ‖q‖ < 1) (hs : s ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    qTheta q (s * x * y) * qTheta q (x / y) * qTheta q (s * u * v) * qTheta q (u / v) -
        qTheta q (s * x * v) * qTheta q (x / v) * qTheta q (s * u * y) * qTheta q (u / y) =
      (u / y) *
        (qTheta q (s * x * u) * qTheta q (x / u) * qTheta q (s * y * v) * qTheta q (y / v)) := by
  have hxy := mul_qTheta_mul_qTheta_div hq hs hx hy
  have huv := mul_qTheta_mul_qTheta_div hq hs hu hv
  have hxv := mul_qTheta_mul_qTheta_div hq hs hx hv
  have huy := mul_qTheta_mul_qTheta_div hq hs hu hy
  have hxu := mul_qTheta_mul_qTheta_div hq hs hx hu
  have hyv := mul_qTheta_mul_qTheta_div hq hs hy hv
  have hplucker :
      (y * qTheta q (s * x * y) * qTheta q (x / y)) *
          (v * qTheta q (s * u * v) * qTheta q (u / v)) -
        (v * qTheta q (s * x * v) * qTheta q (x / v)) *
          (y * qTheta q (s * u * y) * qTheta q (u / y)) =
      (u * qTheta q (s * x * u) * qTheta q (x / u)) *
        (v * qTheta q (s * y * v) * qTheta q (y / v)) := by
    rw [hxy, huv, hxv, huy, hxu, hyv]
    ring
  refine mul_left_cancel₀ (mul_ne_zero hy hv) ?_
  calc y * v * (qTheta q (s * x * y) * qTheta q (x / y) * qTheta q (s * u * v) * qTheta q (u / v) -
          qTheta q (s * x * v) * qTheta q (x / v) * qTheta q (s * u * y) * qTheta q (u / y))
      = (y * qTheta q (s * x * y) * qTheta q (x / y)) *
            (v * qTheta q (s * u * v) * qTheta q (u / v)) -
          (v * qTheta q (s * x * v) * qTheta q (x / v)) *
            (y * qTheta q (s * u * y) * qTheta q (u / y)) := by ring
    _ = (u * qTheta q (s * x * u) * qTheta q (x / u)) *
          (v * qTheta q (s * y * v) * qTheta q (y / v)) := hplucker
    _ = y * v * ((u / y) * (qTheta q (s * x * u) * qTheta q (x / u) * qTheta q (s * y * v) *
          qTheta q (y / v))) := by field_simp [hy]

/-- Multivariable `TauCeti.qThetaProd` form of the scaled Weierstrass three-term identity. -/
theorem qThetaProd_weierstrass_scaled {q s x y u v : 𝕜} (hq : ‖q‖ < 1) (hs : s ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    qThetaProd q [s * x * y, x / y, s * u * v, u / v] -
        qThetaProd q [s * x * v, x / v, s * u * y, u / y] =
      (u / y) * qThetaProd q [s * x * u, x / u, s * y * v, y / v] := by
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  simpa only [← mul_assoc] using qTheta_weierstrass_scaled hq hs hx hy hu hv

/-- Weierstrass's fundamental three-term theta identity: for $\lVert q \rVert < 1$ and
$x, y, u, v \ne 0$,
$\theta_q(x y) \theta_q(x / y) \theta_q(u v) \theta_q(u / v) -
\theta_q(x v) \theta_q(x / v) \theta_q(u y) \theta_q(u / y) =
(u / y) \theta_q(x u) \theta_q(x / u) \theta_q(y v) \theta_q(y / v)$. -/
theorem qTheta_weierstrass {q x y u v : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    qTheta q (x * y) * qTheta q (x / y) * qTheta q (u * v) * qTheta q (u / v) -
        qTheta q (x * v) * qTheta q (x / v) * qTheta q (u * y) * qTheta q (u / y) =
      (u / y) * (qTheta q (x * u) * qTheta q (x / u) * qTheta q (y * v) * qTheta q (y / v)) := by
  simpa only [one_mul] using qTheta_weierstrass_scaled hq one_ne_zero hx hy hu hv

/-- Multivariable `TauCeti.qThetaProd` form of Weierstrass's fundamental three-term theta
identity. -/
theorem qThetaProd_weierstrass {q x y u v : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    qThetaProd q [x * y, x / y, u * v, u / v] -
        qThetaProd q [x * v, x / v, u * y, u / y] =
      (u / y) * qThetaProd q [x * u, x / u, y * v, y / v] := by
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  simpa only [← mul_assoc] using qTheta_weierstrass hq hx hy hu hv

/-! ### Warnaar's four-parameter theta identity (2005) -/

/-- Warnaar's four-parameter theta identity (2005): for $\lVert q \rVert < 1$ and $a, b, c \ne 0$,
$\theta_q(-c) \theta_q(-a c) \theta_q(-b c) \theta_q(-a b c) -
\theta_q(c) \theta_q(a c) \theta_q(b c) \theta_q(a b c) =
c \theta_q(-1) \theta_q(-a) \theta_q(-b) \theta_q(-a b c^2)$. -/
theorem qTheta_warnaar {q a b c : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    qTheta q (-c) * qTheta q (-(a * c)) * qTheta q (-(b * c)) * qTheta q (-(a * b * c)) -
        qTheta q c * qTheta q (a * c) * qTheta q (b * c) * qTheta q (a * b * c) =
      c * (qTheta q (-1) * qTheta q (-a) * qTheta q (-b) * qTheta q (-(a * b * c ^ 2))) := by
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hac : a * c ≠ 0 := mul_ne_zero ha hc
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  have h1 := qTheta_neg_mul_qTheta_neg hq hc habc
  have h1' := qTheta_neg_mul_qTheta_neg hq (neg_ne_zero.mpr hc) (neg_ne_zero.mpr habc)
  have h2 := qTheta_neg_mul_qTheta_neg hq hac hbc
  have h2' := qTheta_neg_mul_qTheta_neg hq (neg_ne_zero.mpr hac) (neg_ne_zero.mpr hbc)
  have hab := qTheta_neg_mul_qTheta_neg hq ha hb
  rw [show -(q * (a * b * c) / c) = -(q * a * b) by field_simp [hc],
    show -(a * b * c * c) = -(a * b * c ^ 2) by ring,
    show -(a * b * c / c) = -(a * b) by field_simp [hc],
    show -(q * (a * b * c) * c) = -(q * a * b * c ^ 2) by ring] at h1
  rw [neg_neg, neg_neg,
    show -(q * -(a * b * c) / -c) = -(q * a * b) by field_simp [hc],
    show -(-(a * b * c) * -c) = -(a * b * c ^ 2) by ring,
    show -(-(a * b * c) / -c) = -(a * b) by field_simp [hc],
    show -(q * -(a * b * c) * -c) = -(q * a * b * c ^ 2) by ring] at h1'
  rw [show -(q * (b * c) / (a * c)) = -(q * b / a) by field_simp [ha, hc],
    show -(b * c * (a * c)) = -(a * b * c ^ 2) by ring,
    show -(b * c / (a * c)) = -(b / a) by field_simp [ha, hc],
    show -(q * (b * c) * (a * c)) = -(q * a * b * c ^ 2) by ring] at h2
  rw [neg_neg, neg_neg,
    show -(q * -(b * c) / -(a * c)) = -(q * b / a) by field_simp [ha, hc],
    show -(-(b * c) * -(a * c)) = -(a * b * c ^ 2) by ring,
    show -(-(b * c) / -(a * c)) = -(b / a) by field_simp [ha, hc],
    show -(q * -(b * c) * -(a * c)) = -(q * a * b * c ^ 2) by ring] at h2'
  have hsplit := qTheta_eq_qTheta_sq_mul hq (-(a * b * c ^ 2))
  rw [show q * -(a * b * c ^ 2) = -(q * a * b * c ^ 2) by ring] at hsplit
  rw [show b * a = a * b by ring, show q * b * a = q * a * b by ring] at hab
  calc qTheta q (-c) * qTheta q (-(a * c)) * qTheta q (-(b * c)) * qTheta q (-(a * b * c)) -
          qTheta q c * qTheta q (a * c) * qTheta q (b * c) * qTheta q (a * b * c)
      = (qTheta q (-c) * qTheta q (-(a * b * c))) * (qTheta q (-(a * c)) * qTheta q (-(b * c))) -
          (qTheta q c * qTheta q (a * b * c)) * (qTheta q (a * c) * qTheta q (b * c)) := by ring
    _ = c * (2 * qPochhammerInf (-q) q ^ 2) *
          (qPochhammerInf (-q) q ^ 2 *
            (qTheta (q ^ 2) (-(q * b / a)) * qTheta (q ^ 2) (-(a * b)) +
              a * qTheta (q ^ 2) (-(b / a)) * qTheta (q ^ 2) (-(q * a * b)))) *
          (qTheta (q ^ 2) (-(a * b * c ^ 2)) * qTheta (q ^ 2) (-(q * a * b * c ^ 2))) := by
          rw [h1, h2, h1', h2']
          ring
    _ = c * (qTheta q (-1) * qTheta q (-a) * qTheta q (-b) * qTheta q (-(a * b * c ^ 2))) := by
          rw [← qTheta_neg_one_eq_qPochhammerInf hq, ← hab, ← hsplit]
          ring

/-- Multivariable `TauCeti.qThetaProd` form of Warnaar's four-parameter theta identity. -/
theorem qThetaProd_warnaar {q a b c : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    qThetaProd q [-c, -(a * c), -(b * c), -(a * b * c)] -
        qThetaProd q [c, a * c, b * c, a * b * c] =
      c * qThetaProd q [-1, -a, -b, -(a * b * c ^ 2)] := by
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  simpa only [← mul_assoc] using qTheta_warnaar hq ha hb hc

/-- Balanced quadruple form of Warnaar's theta identity: for $\lVert q \rVert < 1$ and nonzero
$x, y, z, w$ satisfying $x w = y z$,
$\theta_q(-x) \theta_q(-y) \theta_q(-z) \theta_q(-w) - \theta_q(x) \theta_q(y) \theta_q(z)
\theta_q(w) = x \theta_q(-1) \theta_q(-y / x) \theta_q(-z / x) \theta_q(-x w)$. -/
theorem qTheta_warnaar_of_mul_eq {q x y z w : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxw : x * w = y * z) :
    qTheta q (-x) * qTheta q (-y) * qTheta q (-z) * qTheta q (-w) -
        qTheta q x * qTheta q y * qTheta q z * qTheta q w =
      x * (qTheta q (-1) * qTheta q (-(y / x)) * qTheta q (-(z / x)) * qTheta q (-(x * w))) := by
  have h := qTheta_warnaar hq (div_ne_zero hy hx) (div_ne_zero hz hx) hx
  have hw_eq : y / x * (z / x) * x = w := by
    rw [div_mul_div_comm, ← hxw]
    field_simp [hx]
  have h2 : y / x * (z / x) * x ^ 2 = x * w := by
    calc y / x * (z / x) * x ^ 2 = y * z := by field_simp [hx]
      _ = x * w := hxw.symm
  rw [div_mul_cancel₀ y hx, div_mul_cancel₀ z hx, hw_eq, h2] at h
  exact h

end CompleteNormedField

/-! ### Domain-authentic non-vacuity and nonvanishing witnesses -/

section Witnesses

private lemma real_qTheta_ne_zero_of_neg {q w : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hw : w < 0) :
    qTheta q w ≠ 0 := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le]
    exact hq1
  exact qTheta_ne_zero hq fun k hk ↦ by linarith [zpow_pos hq0 k]

private lemma real_qTheta_ne_zero_of_zpow_lt {q w : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℤ)
    (hlo : q ^ (m + 1) < w) (hhi : w < q ^ m) : qTheta q w ≠ 0 := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le]
    exact hq1
  refine qTheta_ne_zero hq fun k hk ↦ ?_
  by_cases hkm : k ≤ m
  · linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hkm]
  · have hmk : m + 1 ≤ k := by omega
    linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hmk]

/-- Concrete domain-authentic witness on $\mathbb{R}$ for Weierstrass's fundamental three-term
theta identity at $(q, x, y, u, v) = (1/4, 1/2, 1/3, 1/5, 1/7)$, establishing both the three-term
identity and strict nonvanishing of its right-hand side. -/
theorem qTheta_weierstrass_witness :
    qTheta (1 / 4 : ℝ) ((1 / 2) * (1 / 3)) * qTheta (1 / 4) ((1 / 2) / (1 / 3)) *
          qTheta (1 / 4) ((1 / 5) * (1 / 7)) * qTheta (1 / 4) ((1 / 5) / (1 / 7)) -
        qTheta (1 / 4) ((1 / 2) * (1 / 7)) * qTheta (1 / 4) ((1 / 2) / (1 / 7)) *
          qTheta (1 / 4) ((1 / 5) * (1 / 3)) * qTheta (1 / 4) ((1 / 5) / (1 / 3)) =
      ((1 / 5) / (1 / 3)) *
        (qTheta (1 / 4) ((1 / 2) * (1 / 5)) * qTheta (1 / 4) ((1 / 2) / (1 / 5)) *
          qTheta (1 / 4) ((1 / 3) * (1 / 7)) * qTheta (1 / 4) ((1 / 3) / (1 / 7))) ∧
      ((1 / 5 : ℝ) / (1 / 3)) *
        (qTheta (1 / 4) ((1 / 2) * (1 / 5)) * qTheta (1 / 4) ((1 / 2) / (1 / 5)) *
          qTheta (1 / 4) ((1 / 3) * (1 / 7)) * qTheta (1 / 4) ((1 / 3) / (1 / 7))) ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  refine ⟨qTheta_weierstrass hq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)⟩
  · exact real_qTheta_ne_zero_of_zpow_lt hq0 hq1 1 (by norm_num) (by norm_num)
  · exact real_qTheta_ne_zero_of_zpow_lt hq0 hq1 (-1) (by norm_num) (by norm_num)
  · exact real_qTheta_ne_zero_of_zpow_lt hq0 hq1 2 (by norm_num) (by norm_num)
  · exact real_qTheta_ne_zero_of_zpow_lt hq0 hq1 (-1) (by norm_num) (by norm_num)

/-- Concrete domain-authentic witness on $\mathbb{R}$ for Warnaar's four-parameter theta identity at
$(q, a, b, c) = (1/4, 1/2, 1/3, 1/5)$, establishing both the identity and strict nonvanishing of its
right-hand side. -/
theorem qTheta_warnaar_witness :
    qTheta (1 / 4 : ℝ) (-(1 / 5)) * qTheta (1 / 4) (-((1 / 2) * (1 / 5))) *
          qTheta (1 / 4) (-((1 / 3) * (1 / 5))) *
          qTheta (1 / 4) (-((1 / 2) * (1 / 3) * (1 / 5))) -
        qTheta (1 / 4) (1 / 5) * qTheta (1 / 4) ((1 / 2) * (1 / 5)) *
          qTheta (1 / 4) ((1 / 3) * (1 / 5)) * qTheta (1 / 4) ((1 / 2) * (1 / 3) * (1 / 5)) =
      (1 / 5) * (qTheta (1 / 4) (-1) * qTheta (1 / 4) (-(1 / 2)) * qTheta (1 / 4) (-(1 / 3)) *
        qTheta (1 / 4) (-((1 / 2) * (1 / 3) * (1 / 5) ^ 2))) ∧
      (1 / 5 : ℝ) * (qTheta (1 / 4) (-1) * qTheta (1 / 4) (-(1 / 2)) * qTheta (1 / 4) (-(1 / 3)) *
        qTheta (1 / 4) (-((1 / 2) * (1 / 3) * (1 / 5) ^ 2))) ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  refine ⟨qTheta_warnaar hq (by norm_num) (by norm_num) (by norm_num),
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)⟩
  · exact real_qTheta_ne_zero_of_neg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg hq0 hq1 (by norm_num)

/-- Concrete non-real complex witness on $\mathbb{C}$ for Warnaar's four-parameter theta identity at
$(q, a, b, c) = (1/4, i/2, 1/3, 1/5)$, establishing both the identity and nonvanishing of its
right-hand side. -/
theorem qTheta_warnaar_complex_witness :
    qTheta (1 / 4 : ℂ) (-(1 / 5)) * qTheta (1 / 4) (-((Complex.I / 2) * (1 / 5))) *
          qTheta (1 / 4) (-((1 / 3) * (1 / 5))) *
          qTheta (1 / 4) (-((Complex.I / 2) * (1 / 3) * (1 / 5))) -
        qTheta (1 / 4) (1 / 5) * qTheta (1 / 4) ((Complex.I / 2) * (1 / 5)) *
          qTheta (1 / 4) ((1 / 3) * (1 / 5)) *
          qTheta (1 / 4) ((Complex.I / 2) * (1 / 3) * (1 / 5)) =
      (1 / 5) * (qTheta (1 / 4) (-1) * qTheta (1 / 4) (-(Complex.I / 2)) *
        qTheta (1 / 4) (-(1 / 3)) *
        qTheta (1 / 4) (-((Complex.I / 2) * (1 / 3) * (1 / 5) ^ 2))) ∧
      (1 / 5 : ℂ) * (qTheta (1 / 4) (-1) * qTheta (1 / 4) (-(Complex.I / 2)) *
        qTheta (1 / 4) (-(1 / 3)) *
        qTheta (1 / 4) (-((Complex.I / 2) * (1 / 3) * (1 / 5) ^ 2))) ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hqR0 : (0 : ℝ) < 1 / 4 := by norm_num
  have ha : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have hreal_pow (k : ℤ) : (0 : ℝ) < ((1 / 4 : ℂ) ^ k).re ∧ ((1 / 4 : ℂ) ^ k).im = 0 := by
    have hcast : ((1 / 4 : ℂ) ^ k) = (((1 / 4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨zpow_pos hqR0 k, rfl⟩
  refine ⟨qTheta_warnaar hq ha (by norm_num) (by norm_num),
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)⟩
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have hre := congrArg Complex.re hk
    linarith [(hreal_pow k).1, show (-1 : ℂ).re = -1 by norm_num]
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have him := congrArg Complex.im hk
    rw [(hreal_pow k).2] at him
    norm_num at him
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have hre := congrArg Complex.re hk
    linarith [(hreal_pow k).1, show (-(1 / 3 : ℂ)).re = -(1 / 3) by norm_num]
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have him := congrArg Complex.im hk
    rw [(hreal_pow k).2] at him
    norm_num at him

end Witnesses

end TauCeti
