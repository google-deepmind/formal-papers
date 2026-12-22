module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Complex Gamma-Binomial Coefficients, Parameter Derivatives, and Half-Integer Identities

This module develops generalized complex binomial coefficients `Complex.gammaChoose` via Euler's
Gamma function, establishes their algebraic and real-compatibility properties, proves parameter
differentiation (`HasDerivAt`) formulas with respect to upper and lower arguments in terms of
`Complex.digamma`, derives complex half-integer Gamma and Gould binomial identities, and provides
concrete evaluations (including non-real complex arguments) and pole-sharpness witnesses.

The generalized complex binomial coefficient extends `Nat.choose` and `Real.gammaChoose` to all
$r, s \in \mathbb{C}$ by
$$\binom{r}{s}_{\Gamma} := \frac{\Gamma(r + 1)}{\Gamma(s + 1)\,\Gamma(r - s + 1)}.$$
Under Mathlib's totalized conventions (`Gamma (-m) = 0` and division by zero returning `0`),
`Complex.gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ)` holds unconditionally for all
$n, k \in \mathbb{N}$ (including $n < k$). Away from the Gamma poles `-ℕ`, parameter derivatives
follow from `Complex.hasDerivAt_Gamma` and `Complex.hasDerivAt_inv_Gamma`, while half-integer
identities reuse `Real.Gamma_nat_add_half_eq_factorial` and Legendre's duplication formula
`Complex.Gamma_mul_Gamma_add_half`.

## Main declarations

* `Complex.gammaChoose`, `Complex.gammaChoose_def`, `Complex.gammaChoose_sub`,
  `Complex.gammaChoose_eq_zero_iff`, `Complex.gammaChoose_ne_zero_iff`,
  `Complex.gammaChoose_ne_zero`, `Complex.gammaChoose_zero_right`, `Complex.gammaChoose_self`,
  `Complex.gammaChoose_one_right`, `Complex.gammaChoose_neg_succ_right`,
  `Complex.gammaChoose_ofReal`, `Complex.gammaChoose_natCast`, `Complex.gammaChoose_conj`:
  definition, symmetry, vanishing/nonvanishing characterizations, boundary/integer evaluations,
  real compatibility, and Schwarz reflection.
* `Complex.gammaChoose_add_one_left`, `Complex.gammaChoose_add_one_right`,
  `Complex.gammaChoose_add_one_add_one`, `Complex.gammaChoose_add_one_eq_add`,
  `Complex.gammaChoose_add_left_eq`, `Complex.gammaChoose_add_right_eq`,
  `Complex.gammaChoose_add_right_comm`: shift recurrences, Pascal's identity, and additive forms.
* `Complex.analyticOnNhd_Gamma`, `Complex.hasDerivAt_Gamma`, `Complex.hasDerivAt_inv_Gamma`,
  `Complex.analyticOnNhd_gammaChoose_left`, `Complex.analyticAt_gammaChoose_left`,
  `Complex.hasDerivAt_gammaChoose_left`, `Complex.hasDerivAt_inv_gammaChoose_left`,
  `Complex.hasDerivAt_inv_gammaChoose_right`, `Complex.hasDerivAt_gammaChoose_right`:
  analyticity and parameter differentiation with respect to upper and lower indices away from poles.
* `Complex.Gamma_nat_add_half_eq_factorial`, `Complex.gammaChoose_one_half`,
  `Complex.gammaChoose_neg_one_half`, `Complex.gammaChoose_nat_add_half`,
  `Complex.gammaChoose_nat_sub_half`, `Complex.gammaChoose_nat_one_half`,
  `Complex.gammaChoose_nat_neg_one_half`, `Complex.gammaChoose_nat_sub_half_succ`:
  half-integer Gamma factorial formula, complex duplication forms, and Gould identities.
* `Complex.gammaChoose_zero_zero`, `Complex.gammaChoose_four_two`, `Complex.gammaChoose_I_zero`,
  `Complex.gammaChoose_I_one`, `Complex.gammaChoose_zero_one_half`,
  `Complex.gammaChoose_one_neg_one_half`, `Complex.gammaChoose_neg_half_one`,
  `Complex.gammaChoose_one_neg_one`, `Complex.gammaChoose_neg_one_zero`,
  `Complex.gammaChoose_neg_one_one`, `Complex.gammaChoose_neg_half_neg_one_half`,
  `Complex.not_hasDerivAt_Gamma_zero`, `Complex.not_hasDerivAt_inv_Gamma_zero`:
  concrete complex evaluations and pole-sharpness witnesses.

## References

* Kunle Adegoke, Robert Frontczak, *Some notes on an identity of Frisch*, arXiv:2405.10978
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Complex

/-! ### Definition, basic identities, and real compatibility -/

/-- The generalized complex binomial coefficient defined via Euler's Gamma function:
`gammaChoose r s = Γ(r + 1) / (Γ(s + 1) * Γ(r - s + 1))`. -/
@[expose] noncomputable def gammaChoose (r s : ℂ) : ℂ :=
  Gamma (r + 1) / (Gamma (s + 1) * Gamma (r - s + 1))

/-- Definitional expansion of `Complex.gammaChoose`. -/
theorem gammaChoose_def (r s : ℂ) :
    gammaChoose r s = Gamma (r + 1) / (Gamma (s + 1) * Gamma (r - s + 1)) :=
  rfl

/-- Symmetry of `Complex.gammaChoose`: $\binom{r}{r - s}_\Gamma = \binom{r}{s}_\Gamma$ for all
$r, s \in \mathbb{C}$. -/
theorem gammaChoose_sub (r s : ℂ) : gammaChoose r (r - s) = gammaChoose r s := by
  rw [gammaChoose_def, gammaChoose_def, sub_sub_cancel, mul_comm (Gamma (r - s + 1))]

/-- Under Mathlib's totalized division in $\mathbb{C}$, $\binom{r}{s}_\Gamma = 0$ iff at least one
of the three Gamma factors vanishes. -/
theorem gammaChoose_eq_zero_iff (r s : ℂ) :
    gammaChoose r s = 0 ↔
      Gamma (r + 1) = 0 ∨ Gamma (s + 1) = 0 ∨ Gamma (r - s + 1) = 0 := by
  rw [gammaChoose_def, div_eq_zero_iff, mul_eq_zero]

/-- Characterization of nonvanishing of `Complex.gammaChoose`. -/
theorem gammaChoose_ne_zero_iff (r s : ℂ) :
    gammaChoose r s ≠ 0 ↔
      Gamma (r + 1) ≠ 0 ∧ Gamma (s + 1) ≠ 0 ∧ Gamma (r - s + 1) ≠ 0 := by
  rw [ne_eq, gammaChoose_eq_zero_iff]
  push Not
  rfl

/-- Nonvanishing of `Complex.gammaChoose r s` when $r + 1$, $s + 1$, and $r - s + 1$ avoid the
nonpositive integers. -/
theorem gammaChoose_ne_zero {r s : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s + 1 ≠ -(m : ℂ)) (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    gammaChoose r s ≠ 0 := by
  rw [gammaChoose_ne_zero_iff]
  exact ⟨Gamma_ne_zero hr, Gamma_ne_zero hs, Gamma_ne_zero hrs⟩

/-- Right zero identity: $\binom{r}{0}_\Gamma = 1$ whenever $\Gamma(r + 1) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_zero_right {r : ℂ} (hr : Gamma (r + 1) ≠ 0) : gammaChoose r 0 = 1 := by
  rw [gammaChoose_def, zero_add, sub_zero, Gamma_one, one_mul, div_self hr]

/-- Diagonal identity: $\binom{r}{r}_\Gamma = 1$ whenever $\Gamma(r + 1) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_self {r : ℂ} (hr : Gamma (r + 1) ≠ 0) : gammaChoose r r = 1 := by
  rw [← gammaChoose_sub, sub_self, gammaChoose_zero_right hr]

/-- Evaluation at $s = 1$: $\binom{r}{1}_\Gamma = r$ whenever $\Gamma(r) \ne 0$. -/
@[simp, grind =]
theorem gammaChoose_one_right {r : ℂ} (hr : Gamma r ≠ 0) : gammaChoose r 1 = r := by
  have hr0 : r ≠ 0 := fun h ↦ hr (h ▸ Gamma_zero)
  rw [gammaChoose_def, show (1 : ℂ) + 1 = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, one_mul, sub_add_cancel, Gamma_add_one r hr0,
    mul_div_cancel_right₀ r hr]

/-- At any negative integer $s = -n - 1$, $\binom{r}{-n - 1}_\Gamma = 0$. -/
@[simp, grind =]
theorem gammaChoose_neg_succ_right (r : ℂ) (n : ℕ) : gammaChoose r (-(n : ℂ) - 1) = 0 := by
  rw [gammaChoose_def, show -(n : ℂ) - 1 + 1 = -(n : ℂ) by ring,
    Gamma_neg_nat_eq_zero, zero_mul, div_zero]

/-- Compatibility with `Real.gammaChoose`: on real parameters $a, b \in \mathbb{R}$,
`gammaChoose (a : ℂ) (b : ℂ) = (Real.gammaChoose a b : ℂ)`. -/
@[simp, grind =]
theorem gammaChoose_ofReal (a b : ℝ) :
    gammaChoose (a : ℂ) (b : ℂ) = (Real.gammaChoose a b : ℂ) := by
  rw [gammaChoose_def, Real.gammaChoose_def]
  simp only [ofReal_div, ofReal_mul, ← Gamma_ofReal, ofReal_add, ofReal_sub, ofReal_one]

/-- Compatibility with `Nat.choose`: for all $n, k \in \mathbb{N}$ (without requiring $k \le n$),
`gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ)`. -/
@[simp, grind =]
theorem gammaChoose_natCast (n k : ℕ) :
    gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ) := by
  rw [← ofReal_natCast n, ← ofReal_natCast k, gammaChoose_ofReal, Real.gammaChoose_natCast,
    ofReal_natCast]

/-- Schwarz reflection for `Complex.gammaChoose`:
$\binom{\overline{r}}{\overline{s}}_\Gamma = \overline{\binom{r}{s}_\Gamma}$. -/
theorem gammaChoose_conj (r s : ℂ) :
    gammaChoose (starRingEnd ℂ r) (starRingEnd ℂ s) = starRingEnd ℂ (gammaChoose r s) := by
  rw [gammaChoose_def, gammaChoose_def, map_div₀, map_mul]
  rw [show starRingEnd ℂ r + 1 = starRingEnd ℂ (r + 1) by simp]
  rw [show starRingEnd ℂ s + 1 = starRingEnd ℂ (s + 1) by simp]
  rw [show starRingEnd ℂ r - starRingEnd ℂ s + 1 = starRingEnd ℂ (r - s + 1) by simp]
  rw [Gamma_conj, Gamma_conj, Gamma_conj]

/-! ### Algebraic shift and Pascal identities -/

/-- Upper shift identity:
$\binom{r + 1}{s}_\Gamma = \frac{r + 1}{r - s + 1} \binom{r}{s}_\Gamma$ whenever $r + 1 \ne 0$
and $r - s + 1 \ne 0$. -/
theorem gammaChoose_add_one_left {r s : ℂ} (hr : r + 1 ≠ 0) (hrs : r - s + 1 ≠ 0) :
    gammaChoose (r + 1) s = (r + 1) / (r - s + 1) * gammaChoose r s := by
  rw [gammaChoose_def, gammaChoose_def, show r + 1 + 1 = (r + 1) + 1 by ring,
    show r + 1 - s + 1 = (r - s + 1) + 1 by ring, Gamma_add_one (r + 1) hr,
    Gamma_add_one (r - s + 1) hrs]
  by_cases h1 : Gamma (s + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (r - s + 1) = 0; · simp [h2]
  field_simp [hrs, h1, h2]

/-- Lower shift identity:
$\binom{r}{s + 1}_\Gamma = \frac{r - s}{s + 1} \binom{r}{s}_\Gamma$ whenever $s + 1 \ne 0$
and $r - s \ne 0$. -/
theorem gammaChoose_add_one_right {r s : ℂ} (hs : s + 1 ≠ 0) (hrs : r - s ≠ 0) :
    gammaChoose r (s + 1) = (r - s) / (s + 1) * gammaChoose r s := by
  rw [gammaChoose_def, gammaChoose_def, show s + 1 + 1 = (s + 1) + 1 by ring,
    show r - (s + 1) + 1 = r - s by ring, Gamma_add_one (s + 1) hs, Gamma_add_one (r - s) hrs]
  by_cases h1 : Gamma (s + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (r - s) = 0; · simp [h2]
  field_simp [hs, hrs, h1, h2]

/-- Absorption identity:
$\binom{r + 1}{s + 1}_\Gamma = \frac{r + 1}{s + 1} \binom{r}{s}_\Gamma$ whenever $r + 1 \ne 0$
and $s + 1 \ne 0$. -/
theorem gammaChoose_add_one_add_one {r s : ℂ} (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0) :
    gammaChoose (r + 1) (s + 1) = (r + 1) / (s + 1) * gammaChoose r s := by
  rw [gammaChoose_def, gammaChoose_def, show r + 1 + 1 = (r + 1) + 1 by ring,
    show s + 1 + 1 = (s + 1) + 1 by ring, show r + 1 - (s + 1) + 1 = r - s + 1 by ring,
    Gamma_add_one (r + 1) hr, Gamma_add_one (s + 1) hs]
  by_cases h1 : Gamma (s + 1) = 0; · simp [h1]
  by_cases h2 : Gamma (r - s + 1) = 0; · simp [h2]
  field_simp [hs, h1, h2]

/-- Pascal's identity:
$\binom{r + 1}{s + 1}_\Gamma = \binom{r}{s}_\Gamma + \binom{r}{s + 1}_\Gamma$ whenever
$r + 1 \ne 0$, $s + 1 \ne 0$, and $r - s \ne 0$. -/
theorem gammaChoose_add_one_eq_add {r s : ℂ} (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hrs : r - s ≠ 0) :
    gammaChoose (r + 1) (s + 1) = gammaChoose r s + gammaChoose r (s + 1) := by
  rw [gammaChoose_add_one_add_one hr hs, gammaChoose_add_one_right hs hrs]
  field_simp [hs]
  ring

/-- Explicit Gamma-quotient formula for `gammaChoose (r + p) r`. -/
theorem gammaChoose_add_left_eq (r p : ℂ) :
    gammaChoose (r + p) r = Gamma (r + p + 1) / (Gamma (r + 1) * Gamma (p + 1)) := by
  rw [gammaChoose_def, add_sub_cancel_left]

/-- Explicit Gamma-quotient formula for `gammaChoose (p + r) r`. -/
theorem gammaChoose_add_right_eq (p r : ℂ) :
    gammaChoose (p + r) r = Gamma (p + r + 1) / (Gamma (r + 1) * Gamma (p + 1)) := by
  rw [gammaChoose_def, add_sub_cancel_right]

/-- Commutativity of the lower index:
$\binom{p + r}{r}_\Gamma = \binom{p + r}{p}_\Gamma$. -/
theorem gammaChoose_add_right_comm (p r : ℂ) :
    gammaChoose (p + r) r = gammaChoose (p + r) p := by
  rw [← gammaChoose_sub (p + r) r, add_sub_cancel_right]

/-! ### Analyticity and parameter differentiation -/

/-- `Complex.Gamma` is complex analytic on `{z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)}`. -/
theorem analyticOnNhd_Gamma : AnalyticOnNhd ℂ Gamma {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
  have heq : {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} = {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
    ext z
    simp [add_eq_zero_iff_eq_neg]
  rw [heq]
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_forall_add_natCast_ne_zero
  exact (differentiableAt_Gamma z fun m hm ↦ hz m (by linear_combination hm)).differentiableWithinAt

/-- Complex derivative of `Gamma`: `HasDerivAt Gamma (Gamma z * digamma z) z` away from the
nonpositive integer poles `∀ m : ℕ, z ≠ -(m : ℂ)`. -/
theorem hasDerivAt_Gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasDerivAt Gamma (Gamma z * digamma z) z := by
  refine (differentiableAt_Gamma z hz).hasDerivAt.congr_deriv ?_
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero hz)]

/-- Complex derivative of `w ↦ (Gamma w)⁻¹`:
`HasDerivAt (fun w ↦ (Gamma w)⁻¹) (-(Gamma z)⁻¹ * digamma z) z` away from the nonpositive
integer poles `∀ m : ℕ, z ≠ -(m : ℂ)`. -/
theorem hasDerivAt_inv_Gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (Gamma w)⁻¹) (-(Gamma z)⁻¹ * digamma z) z := by
  have hΓ : Gamma z ≠ 0 := Gamma_ne_zero hz
  refine ((hasDerivAt_Gamma hz).inv hΓ).congr_deriv ?_
  field_simp [hΓ]

/-- For every fixed `s : ℂ`, the map `w ↦ gammaChoose w s` is complex analytic on the open set
`{w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)}`. -/
theorem analyticOnNhd_gammaChoose_left (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ gammaChoose w s) {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} := by
  have hopen : IsOpen {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} := by
    have heq : {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} =
        (fun w : ℂ ↦ w + 1) ⁻¹' {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
      ext w
      simp [add_eq_zero_iff_eq_neg]
    rw [heq]
    exact isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)
  have heq_fn : (fun w ↦ gammaChoose w s) =
      fun w ↦ Gamma (w + 1) * ((Gamma (s + 1))⁻¹ * (Gamma (w - s + 1))⁻¹) := by
    ext w
    rw [gammaChoose_def, div_eq_mul_inv, mul_inv]
  rw [heq_fn]
  refine (analyticOnNhd_Gamma.comp (analyticOnNhd_id.add analyticOnNhd_const)
    (fun _ hw ↦ hw)).mul ?_
  refine analyticOnNhd_const.mul ?_
  have hinv : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Gamma z)⁻¹) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_one_div_Gamma
  exact hinv.comp ((analyticOnNhd_id.sub analyticOnNhd_const).add analyticOnNhd_const)
    (fun _ _ ↦ Set.mem_univ _)

/-- For fixed `s : ℂ`, `w ↦ gammaChoose w s` is complex analytic at `r` whenever
`∀ m : ℕ, r + 1 ≠ -(m : ℂ)`. -/
theorem analyticAt_gammaChoose_left {r : ℂ} (s : ℂ) (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ)) :
    AnalyticAt ℂ (fun w ↦ gammaChoose w s) r :=
  analyticOnNhd_gammaChoose_left s r hr

/-- Differentiation of `gammaChoose` with respect to its upper parameter away from poles:
`HasDerivAt (fun w ↦ gammaChoose w s)` with derivative
`gammaChoose r s * (digamma (r + 1) - digamma (r - s + 1))` at `r`. -/
theorem hasDerivAt_gammaChoose_left {r s : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s + 1 ≠ -(m : ℂ)) (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ gammaChoose w s)
      (gammaChoose r s * (digamma (r + 1) - digamma (r - s + 1))) r := by
  have heq : (fun w ↦ gammaChoose w s) =
      fun w ↦ Gamma (w + 1) / (Gamma (s + 1) * Gamma (w - s + 1)) :=
    funext fun w ↦ gammaChoose_def w s
  rw [heq]
  have hnum : HasDerivAt (fun w ↦ Gamma (w + 1)) (Gamma (r + 1) * digamma (r + 1)) r := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hr).comp r ((hasDerivAt_id' r).add_const 1)
  have hden_var : HasDerivAt (fun w ↦ Gamma (w - s + 1))
      (Gamma (r - s + 1) * digamma (r - s + 1)) r := by
    simpa [Function.comp_def] using
      (hasDerivAt_Gamma hrs).comp r (((hasDerivAt_id' r).sub_const s).add_const 1)
  have hden : HasDerivAt (fun w ↦ Gamma (s + 1) * Gamma (w - s + 1))
      (Gamma (s + 1) * (Gamma (r - s + 1) * digamma (r - s + 1))) r :=
    hden_var.const_mul (Gamma (s + 1))
  have hs_ne : Gamma (s + 1) ≠ 0 := Gamma_ne_zero hs
  have hrs_ne : Gamma (r - s + 1) ≠ 0 := Gamma_ne_zero hrs
  refine (hnum.div hden (mul_ne_zero hs_ne hrs_ne)).congr_deriv ?_
  rw [gammaChoose_def]
  field_simp [hs_ne, hrs_ne]

/-- Differentiation of `(gammaChoose · s)⁻¹` with respect to the upper parameter away from poles:
`HasDerivAt (fun w ↦ (gammaChoose w s)⁻¹)` with derivative
`(gammaChoose r s)⁻¹ * (digamma (r - s + 1) - digamma (r + 1))` at `r`. -/
theorem hasDerivAt_inv_gammaChoose_left {r s : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s + 1 ≠ -(m : ℂ)) (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (gammaChoose w s)⁻¹)
      ((gammaChoose r s)⁻¹ * (digamma (r - s + 1) - digamma (r + 1))) r := by
  have hne : gammaChoose r s ≠ 0 := gammaChoose_ne_zero hr hs hrs
  refine ((hasDerivAt_gammaChoose_left hr hs hrs).inv hne).congr_deriv ?_
  field_simp [hne]
  ring

/-- Differentiation of `(gammaChoose r ·)⁻¹` with respect to the lower parameter away from poles:
`HasDerivAt (fun w ↦ (gammaChoose r w)⁻¹)` with derivative
`(gammaChoose r s)⁻¹ * (digamma (s + 1) - digamma (r - s + 1))` at `s`. -/
theorem hasDerivAt_inv_gammaChoose_right {r s : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s + 1 ≠ -(m : ℂ)) (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (gammaChoose r w)⁻¹)
      ((gammaChoose r s)⁻¹ * (digamma (s + 1) - digamma (r - s + 1))) s := by
  have heq : (fun w ↦ (gammaChoose r w)⁻¹) =
      fun w ↦ (Gamma (w + 1) * Gamma (r - w + 1)) / Gamma (r + 1) := by
    ext w
    rw [gammaChoose_def, inv_div]
  rw [heq]
  have h1 : HasDerivAt (fun w ↦ Gamma (w + 1)) (Gamma (s + 1) * digamma (s + 1)) s := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hs).comp s ((hasDerivAt_id' s).add_const 1)
  have h2 : HasDerivAt (fun w ↦ Gamma (r - w + 1))
      (-(Gamma (r - s + 1) * digamma (r - s + 1))) s := by
    have hsub : HasDerivAt (fun w : ℂ ↦ r - w + 1) (-1) s := by
      simpa using ((hasDerivAt_id' s).const_sub r).add_const 1
    simpa [Function.comp_def, mul_neg_one] using (hasDerivAt_Gamma hrs).comp s hsub
  have hr_ne : Gamma (r + 1) ≠ 0 := Gamma_ne_zero hr
  refine ((h1.mul h2).div (hasDerivAt_const s (Gamma (r + 1))) hr_ne).congr_deriv ?_
  rw [gammaChoose_def, inv_div]
  field_simp [hr_ne]
  ring

/-- Differentiation of `gammaChoose` with respect to its lower parameter away from poles:
`HasDerivAt (fun w ↦ gammaChoose r w)` with derivative
`gammaChoose r s * (digamma (r - s + 1) - digamma (s + 1))` at `s`. -/
theorem hasDerivAt_gammaChoose_right {r s : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hs : ∀ m : ℕ, s + 1 ≠ -(m : ℂ)) (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ gammaChoose r w)
      (gammaChoose r s * (digamma (r - s + 1) - digamma (s + 1))) s := by
  have heq : (fun w ↦ gammaChoose r w) = fun w ↦ ((gammaChoose r w)⁻¹)⁻¹ :=
    funext fun w ↦ (inv_inv _).symm
  rw [heq]
  have hne : (gammaChoose r s)⁻¹ ≠ 0 := inv_ne_zero (gammaChoose_ne_zero hr hs hrs)
  refine ((hasDerivAt_inv_gammaChoose_right hr hs hrs).inv hne).congr_deriv ?_
  field_simp [gammaChoose_ne_zero hr hs hrs]
  ring

/-! ### Half-integer Gamma evaluations and Gould identities -/

/-- Half-integer complex Gamma value in factorial form:
$\Gamma(r + 1 / 2) = (2 r)! \sqrt{\pi} / (4^r r!)$ for every $r \in \mathbb{N}$. -/
theorem Gamma_nat_add_half_eq_factorial (r : ℕ) :
    Gamma ((r : ℂ) + 1 / 2) =
      ((2 * r)! : ℂ) * Real.sqrt Real.pi / (4 ^ r * (r ! : ℂ)) := by
  have hreal := Real.Gamma_nat_add_half_eq_factorial r
  have hc := congrArg Complex.ofReal hreal
  rw [← Gamma_ofReal] at hc
  push_cast at hc
  exact hc

/-- Complex duplication formula for `gammaChoose r (1 / 2)`:
$\binom{r}{1 / 2}_\Gamma = \frac{2^{2 r + 1}}{\pi \binom{2 r}{r}_\Gamma}$ for all
$r \in \mathbb{C}$. -/
theorem gammaChoose_one_half (r : ℂ) :
    gammaChoose r (1 / 2) =
      (2 : ℂ) ^ (2 * r + 1) / ((Real.pi : ℂ) * gammaChoose (2 * r) r) := by
  by_cases hr1 : Gamma (r + 1) = 0
  · simp [gammaChoose_def, hr1]
  by_cases hr_half : Gamma (r + 1 / 2) = 0
  · obtain ⟨m, hm⟩ := (Gamma_eq_zero_iff _).mp hr_half
    have h2r : 2 * r + 1 = -((2 * m : ℕ) : ℂ) := by
      push_cast
      linear_combination 2 * hm
    rw [gammaChoose_def, gammaChoose_def, show r - 1 / 2 + 1 = r + 1 / 2 by ring,
      show 2 * r - r + 1 = r + 1 by ring, hr_half, h2r, Gamma_neg_nat_eq_zero]
    simp
  by_cases h2r1 : Gamma (2 * r + 1) = 0
  · obtain ⟨m, hm⟩ := (Gamma_eq_zero_iff _).mp h2r1
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : r + 1 / 2 = -(k : ℂ) := by
        push_cast at hm
        linear_combination (1 / 2 : ℂ) * hm
      exact False.elim (hr_half (hk ▸ Gamma_neg_nat_eq_zero k))
    · have hk : r + 1 = -(k : ℂ) := by
        push_cast at hm
        linear_combination (1 / 2 : ℂ) * hm
      exact False.elim (hr1 (hk ▸ Gamma_neg_nat_eq_zero k))
  have hdup := Gamma_mul_Gamma_add_half (r + 1 / 2)
  have hr_add : r + 1 / 2 + 1 / 2 = r + 1 := by ring
  have hr_two : 2 * (r + 1 / 2) = 2 * r + 1 := by ring
  rw [hr_add, hr_two] at hdup
  have hr_exp : 1 - (2 * r + 1) = -(2 * r) := by ring
  rw [hr_exp] at hdup
  have h32 : Gamma ((1 / 2 : ℂ) + 1) = (Real.sqrt Real.pi : ℂ) / 2 := by
    rw [Gamma_add_one (1 / 2) (by norm_num)]
    have hhalf := Gamma_nat_add_half_eq_factorial 0
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one] at hhalf
    rw [hhalf]
    ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hpow : (2 : ℂ) ^ (2 * r + 1) * (2 : ℂ) ^ (-(2 * r)) = 2 := by
    rw [← cpow_add _ _ two_ne_zero]
    simp
  rw [gammaChoose_def, gammaChoose_def,
    show r - 1 / 2 + 1 = r + 1 / 2 by ring, show 2 * r - r + 1 = r + 1 by ring, h32]
  rw [div_eq_div_iff (mul_ne_zero (by simp [hsqrt_ne]) hr_half)
    (mul_ne_zero hpi_ne (div_ne_zero h2r1 (mul_ne_zero hr1 hr1)))]
  have hdup' : Gamma (r + 1 / 2) * Gamma (r + 1) =
      Gamma (2 * r + 1) * (2 : ℂ) ^ (-(2 * r)) * (Real.sqrt Real.pi : ℂ) := hdup
  calc Gamma (r + 1) * ((Real.pi : ℂ) * (Gamma (2 * r + 1) / (Gamma (r + 1) * Gamma (r + 1))))
      = (Real.pi : ℂ) * Gamma (2 * r + 1) / Gamma (r + 1) := by
          field_simp [hr1]
    _ = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          Gamma (2 * r + 1) / Gamma (r + 1) := by
          rw [hsqrt_sq]
    _ = ((2 : ℂ) ^ (2 * r + 1) * (2 : ℂ) ^ (-(2 * r))) / 2 *
          ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          Gamma (2 * r + 1) / Gamma (r + 1) := by
          rw [hpow]; ring
    _ = (2 : ℂ) ^ (2 * r + 1) * ((Real.sqrt Real.pi : ℂ) / 2 *
          (Gamma (2 * r + 1) * (2 : ℂ) ^ (-(2 * r)) * (Real.sqrt Real.pi : ℂ))) /
          Gamma (r + 1) := by
          ring
    _ = (2 : ℂ) ^ (2 * r + 1) * ((Real.sqrt Real.pi : ℂ) / 2 *
          (Gamma (r + 1 / 2) * Gamma (r + 1))) / Gamma (r + 1) := by
          rw [hdup']
    _ = (2 : ℂ) ^ (2 * r + 1) * ((Real.sqrt Real.pi : ℂ) / 2 * Gamma (r + 1 / 2)) := by
          field_simp [hr1]

/-- Complex duplication formula for `gammaChoose r (-1 / 2)`: whenever $2 r + 1 \ne 0$,
$\binom{r}{-1 / 2}_\Gamma = \frac{2^{2 r + 1}}{\pi (2 r + 1) \binom{2 r}{r}_\Gamma}$. -/
theorem gammaChoose_neg_one_half {r : ℂ} (hr : 2 * r + 1 ≠ 0) :
    gammaChoose r (-1 / 2) =
      (2 : ℂ) ^ (2 * r + 1) / ((Real.pi : ℂ) * (2 * r + 1) * gammaChoose (2 * r) r) := by
  have hshift := gammaChoose_add_one_right (r := r) (s := -(1 / 2 : ℂ)) (by norm_num)
    (fun h ↦ hr (by linear_combination 2 * h))
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring,
    show (r - -(1 / 2 : ℂ)) / (1 / 2 : ℂ) = 2 * r + 1 by ring, gammaChoose_one_half] at hshift
  rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring]
  have heq : gammaChoose r (-(1 / 2 : ℂ)) =
      ((2 : ℂ) ^ (2 * r + 1) / ((Real.pi : ℂ) * gammaChoose (2 * r) r)) / (2 * r + 1) :=
    (eq_div_iff hr).mpr (by rw [mul_comm, ← hshift])
  rw [heq, div_div, mul_right_comm]

/-- Gould's half-integer identity Z.45: for all $r, s \in \mathbb{N}$ with $s \le r$,
$\binom{r + 1 / 2}{s}_\Gamma = \frac{\binom{2 r + 1}{2 s}}{\binom{r}{s} 2^{2 s}} \binom{2 s}{s}$.
-/
theorem gammaChoose_nat_add_half {r s : ℕ} (hsr : s ≤ r) :
    gammaChoose ((r : ℂ) + 1 / 2) (s : ℂ) =
      ((2 * r + 1).choose (2 * s) : ℂ) / (r.choose s : ℂ) / 2 ^ (2 * s) *
        ((2 * s).choose s : ℂ) := by
  have h1 : ((2 * r + 1).choose (2 * s) : ℂ) * ((2 * s)! : ℂ) *
      ((2 * (r - s) + 1)! : ℂ) = ((2 * r + 1)! : ℂ) := by
    have hn : 2 * r + 1 - 2 * s = 2 * (r - s) + 1 := by omega
    have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * s ≤ 2 * r + 1 by omega)
    rw [hn] at hc
    exact_mod_cast hc
  have h2 : (r.choose s : ℂ) * (s ! : ℂ) * ((r - s)! : ℂ) = (r ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsr
  have h3 : ((2 * s).choose s : ℂ) * (s ! : ℂ) * (s ! : ℂ) = ((2 * s)! : ℂ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)
    rw [show 2 * s - s = s by omega] at hc
    exact_mod_cast hc
  rw [gammaChoose_def,
    show (r : ℂ) + 1 / 2 + 1 = ((r + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    show (s : ℂ) + 1 = ((s : ℕ) : ℂ) + 1 by rfl,
    show (r : ℂ) + 1 / 2 - (s : ℂ) + 1 = ((r - s + 1 : ℕ) : ℂ) + 1 / 2 by
      rw [Nat.cast_add, Nat.cast_sub hsr]; push_cast; ring,
    Gamma_nat_add_half_eq_factorial (r + 1), Gamma_nat_eq_factorial s,
    Gamma_nat_add_half_eq_factorial (r - s + 1)]
  have hfac_2r : ((2 * (r + 1))! : ℂ) =
      2 * ((r : ℂ) + 1) * ((2 * r + 1)! : ℂ) := by
    have hnat : (2 * (r + 1))! = (2 * r + 2) * (2 * r + 1)! := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ]
    have hc := congrArg (Nat.cast (R := ℂ)) hnat
    push_cast at hc ⊢
    linear_combination hc
  have hfac_r : ((r + 1)! : ℂ) = ((r : ℂ) + 1) * (r ! : ℂ) := by
    have hc := congrArg (Nat.cast (R := ℂ)) (Nat.factorial_succ r)
    push_cast at hc ⊢
    linear_combination hc
  have hfac_2rs : ((2 * (r - s + 1))! : ℂ) =
      2 * (((r - s : ℕ) : ℂ) + 1) * ((2 * (r - s) + 1)! : ℂ) := by
    have hnat : (2 * (r - s + 1))! = (2 * (r - s) + 2) * (2 * (r - s) + 1)! := by
      rw [show 2 * (r - s + 1) = (2 * (r - s) + 1) + 1 by omega, Nat.factorial_succ]
    have hc := congrArg (Nat.cast (R := ℂ)) hnat
    push_cast at hc ⊢
    linear_combination hc
  have hfac_rs : ((r - s + 1)! : ℂ) = (((r - s : ℕ) : ℂ) + 1) * ((r - s)! : ℂ) := by
    have hc := congrArg (Nat.cast (R := ℂ)) (Nat.factorial_succ (r - s))
    push_cast at hc ⊢
    linear_combination hc
  rw [hfac_2r, hfac_r, hfac_2rs, hfac_rs]
  have h4pow : (4 : ℂ) ^ (r + 1) = (4 : ℂ) ^ s * (4 : ℂ) ^ (r - s + 1) := by
    rw [← pow_add, show s + (r - s + 1) = r + 1 by omega]
  have h2pow : (2 : ℂ) ^ (2 * s) = (4 : ℂ) ^ s := by
    rw [pow_mul]
    norm_num
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hchs_ne : (r.choose s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsr).ne'
  have hr1_ne : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hrs1_ne : ((r - s : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r - s)
  have h2rs1_ne : ((2 * (r - s) + 1)! : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs_ne : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hrs_ne : ((r - s)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - s))
  have hr_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2s_ne : ((2 * s)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * s))
  rw [h4pow, h2pow]
  field_simp [hsqrt_ne, hchs_ne, hr1_ne, hrs1_ne, h2rs1_ne, hs_ne, hrs_ne, hr_ne, h2s_ne]
  rw [← h1, ← h2, ← h3]
  ring

/-- Gould's half-integer identity Z.51: for all $r, s \in \mathbb{N}$ with $s \le r$,
$\binom{r - 1 / 2}{s}_\Gamma = \frac{\binom{r}{s}}{\binom{2 r - 2 s}{r - s} 2^{2 s}}
  \binom{2 r}{r}$. -/
theorem gammaChoose_nat_sub_half {r s : ℕ} (hsr : s ≤ r) :
    gammaChoose ((r : ℂ) - 1 / 2) (s : ℂ) =
      (r.choose s : ℂ) / ((2 * r - 2 * s).choose (r - s) : ℂ) / 2 ^ (2 * s) *
        ((2 * r).choose r : ℂ) := by
  have h1 : (r.choose s : ℂ) * (s ! : ℂ) * ((r - s)! : ℂ) = (r ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsr
  have h2 : ((2 * r - 2 * s).choose (r - s) : ℂ) * ((r - s)! : ℂ) * ((r - s)! : ℂ) =
      ((2 * (r - s))! : ℂ) := by
    have hmul : 2 * r - 2 * s = 2 * (r - s) := by omega
    have hsub : 2 * (r - s) - (r - s) = r - s := by omega
    have hc := Nat.choose_mul_factorial_mul_factorial (show r - s ≤ 2 * (r - s) by omega)
    rw [hsub] at hc
    rw [hmul]
    exact_mod_cast hc
  have h3 : ((2 * r).choose r : ℂ) * (r ! : ℂ) * (r ! : ℂ) = ((2 * r)! : ℂ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    rw [show 2 * r - r = r by omega] at hc
    exact_mod_cast hc
  rw [gammaChoose_def,
    show (r : ℂ) - 1 / 2 + 1 = (r : ℂ) + 1 / 2 by ring,
    show (s : ℂ) + 1 = ((s : ℕ) : ℂ) + 1 by rfl,
    show (r : ℂ) - 1 / 2 - (s : ℂ) + 1 = ((r - s : ℕ) : ℂ) + 1 / 2 by
      rw [Nat.cast_sub hsr]; ring,
    Gamma_nat_add_half_eq_factorial r, Gamma_nat_eq_factorial s,
    Gamma_nat_add_half_eq_factorial (r - s)]
  have h4pow : (4 : ℂ) ^ r = (4 : ℂ) ^ s * (4 : ℂ) ^ (r - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsr]
  have h2pow : (2 : ℂ) ^ (2 * s) = (4 : ℂ) ^ s := by
    rw [pow_mul]
    norm_num
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hch_ne : ((2 * r - 2 * s).choose (r - s) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hs_ne : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hrs_ne : ((r - s)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - s))
  have hr_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2rs_ne : ((2 * (r - s))! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h4pow, h2pow]
  field_simp [hsqrt_ne, hch_ne, hs_ne, hrs_ne, hr_ne, h2rs_ne]
  rw [← h3, ← h2, ← h1]
  ring

/-- Gould's half-integer identity Z.48: for every $r \in \mathbb{N}$,
$\binom{r}{1 / 2}_\Gamma = \frac{2^{2 r + 1}}{\pi \binom{2 r}{r}}$. -/
theorem gammaChoose_nat_one_half (r : ℕ) :
    gammaChoose (r : ℂ) (1 / 2) =
      2 ^ (2 * r + 1) / ((Real.pi : ℂ) * ((2 * r).choose r : ℂ)) := by
  rw [gammaChoose_one_half (r : ℂ)]
  rw [show (2 : ℂ) * (r : ℂ) + 1 = ((2 * r + 1 : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
  rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℕ) : ℂ) by push_cast; rfl, gammaChoose_natCast]

/-- Negative one-half specialization for natural numbers: for every $r \in \mathbb{N}$,
$\binom{r}{-1 / 2}_\Gamma = \frac{2^{2 r + 1}}{\pi (2 r + 1) \binom{2 r}{r}}$. -/
theorem gammaChoose_nat_neg_one_half (r : ℕ) :
    gammaChoose (r : ℂ) (-1 / 2) =
      2 ^ (2 * r + 1) / ((Real.pi : ℂ) * (2 * (r : ℂ) + 1) * ((2 * r).choose r : ℂ)) := by
  have hr : 2 * (r : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * r + 1 ≠ 0 by omega)
  rw [gammaChoose_neg_one_half hr]
  rw [show (2 : ℂ) * (r : ℂ) + 1 = ((2 * r + 1 : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
  rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℕ) : ℂ) by push_cast; rfl, gammaChoose_natCast]

/-- Successor negative half-integer specialization for natural numbers ($r \in \mathbb{N}$):
$\binom{r - 1 / 2}{r + 1}_\Gamma = -\frac{1}{r + 1} \frac{\binom{2 r}{r}}{2^{2 r + 1}}$. -/
theorem gammaChoose_nat_sub_half_succ (r : ℕ) :
    gammaChoose ((r : ℂ) - 1 / 2) ((r : ℂ) + 1) =
      -(1 / ((r : ℂ) + 1)) * ((2 * r).choose r : ℂ) / 2 ^ (2 * r + 1) := by
  have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hrs : ((r : ℂ) - 1 / 2) - (r : ℂ) ≠ 0 := by
    rw [show (r : ℂ) - 1 / 2 - (r : ℂ) = -(1 / 2 : ℂ) by ring]
    norm_num
  rw [gammaChoose_add_one_right hr1 hrs, gammaChoose_nat_sub_half (le_refl r)]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, div_one]
  rw [pow_succ]
  ring

/-! ### Concrete evaluations and pole-sharpness witnesses -/

/-- Explicit boundary evaluation $\binom{0}{0}_\Gamma = 1$. -/
theorem gammaChoose_zero_zero : gammaChoose 0 0 = 1 :=
  gammaChoose_zero_right (by simp)

/-- Explicit integer evaluation $\binom{4}{2}_\Gamma = 6$. -/
theorem gammaChoose_four_two : gammaChoose 4 2 = 6 := by
  have h := gammaChoose_natCast 4 2
  norm_num [Nat.choose] at h
  exact h

/-- Concrete non-real complex evaluation $\binom{i}{0}_\Gamma = 1$. -/
theorem gammaChoose_I_zero : gammaChoose I 0 = 1 := by
  refine gammaChoose_zero_right (Gamma_ne_zero fun m h ↦ ?_)
  have him := congrArg Complex.im h
  simp at him

/-- Concrete non-real complex evaluation $\binom{i}{1}_\Gamma = i$. -/
theorem gammaChoose_I_one : gammaChoose I 1 = I := by
  refine gammaChoose_one_right (Gamma_ne_zero fun m h ↦ ?_)
  have him := congrArg Complex.im h
  simp at him

/-- Explicit half-integer evaluation $\binom{0}{1 / 2}_\Gamma = 2 / \pi$. -/
theorem gammaChoose_zero_one_half : gammaChoose 0 (1 / 2) = 2 / (Real.pi : ℂ) := by
  simpa using gammaChoose_nat_one_half 0

/-- Explicit negative half-integer evaluation $\binom{1}{-1 / 2}_\Gamma = 4 / (3 \pi)$. -/
theorem gammaChoose_one_neg_one_half :
    gammaChoose 1 (-1 / 2) = 4 / (3 * (Real.pi : ℂ)) := by
  have h := gammaChoose_nat_neg_one_half 1
  norm_num at h ⊢
  rw [h]
  ring

/-- Explicit evaluation $\binom{-1 / 2}{1}_\Gamma = -1 / 2$. -/
theorem gammaChoose_neg_half_one : gammaChoose (-1 / 2) 1 = -(1 / 2) := by
  have h := gammaChoose_nat_sub_half_succ 0
  norm_num at h ⊢
  exact h

/-- Explicit negative-integer evaluation $\binom{1}{-1}_\Gamma = 0$. -/
theorem gammaChoose_one_neg_one : gammaChoose 1 (-1) = 0 := by
  simpa only [Nat.cast_zero, neg_zero, zero_sub] using gammaChoose_neg_succ_right 1 0

/-- Sharpness witness for `Complex.gammaChoose_zero_right`: at $r = -1$, $\Gamma(r + 1) = 0$,
so $\binom{-1}{0}_\Gamma = 0 \ne 1$. -/
theorem gammaChoose_neg_one_zero : gammaChoose (-1) 0 = 0 := by
  rw [gammaChoose_def]
  norm_num [Gamma_zero]

/-- Sharpness witness for `Complex.gammaChoose_one_right`: at $r = -1$, $\Gamma(r) = 0$,
so $\binom{-1}{1}_\Gamma = 0 \ne -1$. -/
theorem gammaChoose_neg_one_one : gammaChoose (-1) 1 = 0 := by
  rw [gammaChoose_def]
  norm_num [Gamma_zero]

/-- Sharpness witness for `Complex.gammaChoose_neg_one_half`: at $r = -1 / 2$, $2 r + 1 = 0$ and
$\binom{-1 / 2}{-1 / 2}_\Gamma = 1 \ne 0$. -/
theorem gammaChoose_neg_half_neg_one_half : gammaChoose (-1 / 2) (-1 / 2) = 1 := by
  refine gammaChoose_self (Gamma_ne_zero fun m h ↦ ?_)
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Sharpness witness for `Complex.hasDerivAt_Gamma`: at the pole $z = 0$, $\Gamma$ fails to be
complex differentiable. -/
theorem not_hasDerivAt_Gamma_zero : ¬ HasDerivAt Gamma (Gamma 0 * digamma 0) 0 :=
  fun h ↦ not_differentiableAt_Gamma_zero h.differentiableAt

/-- Sharpness witness for `Complex.hasDerivAt_inv_Gamma`: at $z = 0$, the derivative of
$w \mapsto \Gamma(w)^{-1}$ is $1$, whereas $-\Gamma(0)^{-1}\psi(0) = 0$. -/
theorem not_hasDerivAt_inv_Gamma_zero :
    ¬ HasDerivAt (fun w ↦ (Gamma w)⁻¹) (-(Gamma 0)⁻¹ * digamma 0) 0 := by
  have heq : (fun w ↦ (Gamma w)⁻¹) = fun w ↦ w * (Gamma (w + 1))⁻¹ :=
    funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  have hcomp : HasDerivAt (fun w ↦ (Gamma (w + 1))⁻¹)
      (deriv (fun w ↦ (Gamma (w + 1))⁻¹) 0) 0 :=
    ((differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (1 : ℂ))) 0).hasDerivAt
  have hd : HasDerivAt (fun w ↦ (Gamma w)⁻¹) 1 0 := by
    rw [heq]
    have hmul := (hasDerivAt_id' (0 : ℂ)).mul hcomp
    simpa [Pi.mul_def, Gamma_one] using hmul
  intro h0
  have hval := hd.unique h0
  simp [Gamma_zero] at hval

end Complex
