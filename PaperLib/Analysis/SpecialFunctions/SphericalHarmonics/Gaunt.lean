module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Wigner3j

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Neumann–Adams Formula, Parity-Zero $3j$ Symbols, and Gaunt's Theorem

Proves the Neumann–Adams triple Legendre integral formula
`SphericalHarmonic.integral_three_legendre` via Bonnet's three-term recurrence, establishes the
polar $\mathfrak{su}(2)$ ladder and Rodrigues differential reduction at the highest-weight
corner $(\ell_1, \ell_3 - \ell_1, -\ell_3)$ to obtain Racah's closed form
`SphericalHarmonic.wigner3j_zero_closed_form` and sharp odd-sum vanishing criterion
`SphericalHarmonic.wigner3j_zero_eq_zero_iff`, defines Gaunt coefficients
`SphericalHarmonic.gauntCoeff` with full $S_3$ and sign-reversal invariance and stretched
nonvanishing `SphericalHarmonic.gauntCoeff_ne_zero_of_stretched`, and proves Gaunt's triple
spherical harmonic integral formula
`SphericalHarmonic.integral_three_sphericalHarmonic_eq_gauntCoeff` together with its
$L^2(\mathbb{S}^2)$ inner-product corollary
`SphericalHarmonic.sphericalInner_mul_sphericalHarmonic_eq_gauntCoeff`.

## Main declarations

* `SphericalHarmonic.neumannAdamsClosed`, `SphericalHarmonic.integral_three_legendre`.
* `SphericalHarmonic.wigner3j_zero_closed_form`,
  `SphericalHarmonic.wigner3j_zero_ne_zero_of_even`,
  `SphericalHarmonic.wigner3j_zero_eq_zero_iff`.
* `SphericalHarmonic.gauntCoeff`, `SphericalHarmonic.gauntCoeff_def`,
  `SphericalHarmonic.gauntCoeff_rotate`, `SphericalHarmonic.gauntCoeff_swap12`,
  `SphericalHarmonic.gauntCoeff_swap13`, `SphericalHarmonic.gauntCoeff_swap23`,
  `SphericalHarmonic.gauntCoeff_neg`, `SphericalHarmonic.gauntCoeff_ne_zero_of_stretched`.
* `SphericalHarmonic.integral_three_sphericalHarmonic_eq_gauntCoeff`,
  `SphericalHarmonic.sphericalInner_mul_sphericalHarmonic_eq_gauntCoeff`.

## References

* Henrik Garde, Markus Hirvensalo, *Linearised Calderón problem: Reconstruction of unbounded
  perturbations in 3D*, arXiv:2403.16588 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Real

namespace SphericalHarmonic

-- ## Section 1: Neumann–Adams triple Legendre integral

private def centralBinomReal (b : ℤ) : ℝ :=
  if b < 0 then 0 else ((2 * b.toNat).factorial : ℝ) / ((b.toNat.factorial : ℝ) ^ 2)

private lemma centralBinomReal_zero : centralBinomReal 0 = 1 := by
  simp [centralBinomReal]

private lemma centralBinomReal_of_neg {b : ℤ} (hb : b < 0) : centralBinomReal b = 0 := by
  simp [centralBinomReal, hb]

private lemma centralBinomReal_natCast (k : ℕ) :
    centralBinomReal (k : ℤ) = ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
  simp [centralBinomReal]

private lemma centralBinomReal_step (b : ℤ) :
    (b : ℝ) * centralBinomReal b = 2 * (2 * (b : ℝ) - 1) * centralBinomReal (b - 1) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [centralBinomReal_of_neg hb, centralBinomReal_of_neg (by omega), mul_zero, mul_zero]
  · simp [centralBinomReal_of_neg]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, b = (k : ℤ) + 1 := ⟨b.toNat - 1, by omega⟩
    subst hk
    rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring,
      show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      centralBinomReal_natCast, centralBinomReal_natCast,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ (k)]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hfk, hk1]; ring

/-- Closed form for the Neumann–Adams triple Legendre integral
$\int_{-1}^1 P_{\ell_1}(x) P_{\ell_2}(x) P_{\ell_3}(x)\,dx$. -/
def neumannAdamsClosed (ℓ₁ ℓ₂ ℓ₃ : ℕ) : ℝ :=
  if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) then
    let g := (ℓ₁ + ℓ₂ + ℓ₃) / 2
    2 * ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
        (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
      ((g.factorial : ℝ) / (((g - ℓ₁).factorial * (g - ℓ₂).factorial *
        (g - ℓ₃).factorial : ℕ) : ℝ)) ^ 2
  else 0

lemma neumannAdamsClosed_def (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ =
      if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) then
        let g := (ℓ₁ + ℓ₂ + ℓ₃) / 2
        2 * ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
            (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
          ((g.factorial : ℝ) / (((g - ℓ₁).factorial * (g - ℓ₂).factorial *
            (g - ℓ₃).factorial : ℕ) : ℝ)) ^ 2
      else 0 := rfl

@[simp, grind =] theorem neumannAdamsClosed_eq_zero_of_not_isTriangleTriple {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (h : ¬ IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) : neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ = 0 := by
  simp [neumannAdamsClosed_def, h]

@[simp, grind =] theorem neumannAdamsClosed_eq_zero_of_odd {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (hodd : Odd (ℓ₁ + ℓ₂ + ℓ₃)) : neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ = 0 := by
  simp [neumannAdamsClosed_def, Nat.not_even_iff_odd.mpr hodd]

private lemma neumannAdamsClosed_eq_centralBinom {ℓ₁ ℓ₂ ℓ₃ g : ℕ} (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ =
      (2 * (g.factorial : ℝ) ^ 2 / ((2 * g + 1).factorial : ℝ)) *
        (centralBinomReal ((g : ℤ) - ℓ₁) * centralBinomReal ((g : ℤ) - ℓ₂) *
          centralBinomReal ((g : ℤ) - ℓ₃)) := by
  have heven : Even (ℓ₁ + ℓ₂ + ℓ₃) := ⟨g, by omega⟩
  by_cases hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃
  · have htri := isTriangleTriple_iff_le_add.mp hΔ
    have hg_div : (ℓ₁ + ℓ₂ + ℓ₃) / 2 = g := by omega
    have hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) := ⟨hΔ, heven⟩
    rw [neumannAdamsClosed, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
    dsimp only; rw [hg_div]
    have h1 : (g : ℤ) - (ℓ₁ : ℤ) = ((g - ℓ₁ : ℕ) : ℤ) := by omega
    have h2 : (g : ℤ) - (ℓ₂ : ℤ) = ((g - ℓ₂ : ℕ) : ℤ) := by omega
    have h3 : (g : ℤ) - (ℓ₃ : ℤ) = ((g - ℓ₃ : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, centralBinomReal_natCast, centralBinomReal_natCast, centralBinomReal_natCast,
      show 2 * (g - ℓ₁) = 2 * g - 2 * ℓ₁ by omega,
      show 2 * (g - ℓ₂) = 2 * g - 2 * ℓ₂ by omega,
      show 2 * (g - ℓ₃) = 2 * g - 2 * ℓ₃ by omega]
    have hf1 : ((g - ℓ₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((g - ℓ₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((g - ℓ₃).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfg : ((2 * g + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hf1, hf2, hf3, hfg]
  · rw [neumannAdamsClosed, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hΔ]
    have hlt : g < ℓ₁ ∨ g < ℓ₂ ∨ g < ℓ₃ := by
      rw [isTriangleTriple_iff_le_add] at hΔ; omega
    rcases hlt with h1 | h2 | h3
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₁ < 0 by omega)]; ring
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₂ < 0 by omega)]; ring
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₃ < 0 by omega)]; ring

private lemma legendre_bonnet_eval (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * (Polynomial.legendre (n + 1)).eval x +
        (n : ℝ) * (Polynomial.legendre (n - 1)).eval x =
      (2 * (n : ℝ) + 1) * x * (Polynomial.legendre n).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    have h := congr_arg (Polynomial.eval x) (Polynomial.legendre_three_term_recurrence m)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero] at h
    push_cast; linear_combination h

private lemma centralBinom_bonnet_step (a₁ a₂ a₃ : ℤ) :
    let g : ℝ := (a₁ : ℝ) + a₂ + a₃
    let n : ℝ := (a₂ : ℝ) + a₃ - 1
    let l₃ : ℝ := (a₁ : ℝ) + a₂
    g * ((n + 1) * (2 * l₃ + 1) *
          (centralBinomReal a₁ * centralBinomReal a₂ * centralBinomReal a₃) -
        (l₃ + 1) * (2 * n + 1) *
          (centralBinomReal (a₁ + 1) * centralBinomReal a₂ * centralBinomReal (a₃ - 1))) =
      2 * (2 * g + 1) * (l₃ * (2 * n + 1) *
          (centralBinomReal a₁ * centralBinomReal (a₂ - 1) * centralBinomReal a₃) -
        n * (2 * l₃ + 1) *
          (centralBinomReal (a₁ + 1) * centralBinomReal (a₂ - 1) * centralBinomReal (a₃ - 1))) := by
  intro g n l₃
  have hs1 := centralBinomReal_step (a₁ + 1)
  have hs2 := centralBinomReal_step a₂
  have hs3 := centralBinomReal_step a₃
  rw [show a₁ + 1 - 1 = a₁ by ring, Int.cast_add, Int.cast_one] at hs1
  set K₁ := centralBinomReal a₁; set K₁p := centralBinomReal (a₁ + 1)
  set K₂ := centralBinomReal a₂; set K₂m := centralBinomReal (a₂ - 1)
  set K₃ := centralBinomReal a₃; set K₃m := centralBinomReal (a₃ - 1)
  let q₁ : ℝ := 8 * n * ((a₁ : ℝ) + 1) + 4 * n * (2 * (a₂ : ℝ) - 1) +
    4 * n * (2 * n + 1) - 2 * (2 * n + 1) * (2 * (a₂ : ℝ) - 1)
  let q₃ : ℝ := 2 * (2 * l₃ + 1) * (2 * (a₂ : ℝ) - 1) - 4 * l₃ * (2 * l₃ + 1) -
    4 * l₃ * (2 * (a₂ : ℝ) - 1) - 8 * l₃ * (a₃ : ℝ)
  dsimp only [g, n, l₃, q₁, q₃] at hs1 hs2 hs3 ⊢
  linear_combination
    (-((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₂ : ℝ) + a₃ - 1) + 1) * K₂ * K₃m + q₁ * K₂m * K₃m) * hs1 +
    (((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₁ : ℝ) + a₂) + 1) * K₁ * K₃ -
      ((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₂ : ℝ) + a₃ - 1) + 1) * K₁p * K₃m +
      8 * ((a₁ : ℝ) + a₂ + a₃) * ((a₃ : ℝ) - (a₁ : ℝ) - 1) * K₁ * K₃m) * hs2 +
    (((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₁ : ℝ) + a₂) + 1) * K₁ * K₂ + q₃ * K₁ * K₂m) * hs3

private lemma neumannAdamsClosed_bonnet (n ℓ₂ ℓ₃ : ℕ) :
    ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * neumannAdamsClosed (n + 1) ℓ₂ ℓ₃ +
        (n : ℝ) / (2 * (n : ℝ) + 1) * neumannAdamsClosed (n - 1) ℓ₂ ℓ₃ =
      ((ℓ₃ : ℝ) + 1) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsClosed n ℓ₂ (ℓ₃ + 1) +
        (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsClosed n ℓ₂ (ℓ₃ - 1) := by
  rcases Nat.even_or_odd (n + 1 + ℓ₂ + ℓ₃) with ⟨g, hg⟩ | hodd
  · obtain ⟨g', rfl⟩ : ∃ g' : ℕ, g = g' + 1 := ⟨g - 1, by omega⟩
    have h1 := neumannAdamsClosed_eq_centralBinom (ℓ₁ := n + 1) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)
      (g := g' + 1) (by omega)
    have h3 := neumannAdamsClosed_eq_centralBinom (ℓ₁ := n) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃ + 1)
      (g := g' + 1) (by omega)
    have ht2 : (n : ℝ) * neumannAdamsClosed (n - 1) ℓ₂ ℓ₃ =
        (n : ℝ) * ((2 * (g'.factorial : ℝ) ^ 2 / ((2 * g' + 1).factorial : ℝ)) *
          (centralBinomReal ((g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ)) *
            centralBinomReal ((g' : ℤ) - ℓ₂) * centralBinomReal ((g' : ℤ) - ℓ₃))) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [neumannAdamsClosed_eq_centralBinom (ℓ₁ := n - 1) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)
          (g := g') (by omega)]
        congr 3
        rw [show ((g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ)) = (g' : ℤ) - ((n - 1 : ℕ) : ℤ) by omega]
    have ht4 : (ℓ₃ : ℝ) * neumannAdamsClosed n ℓ₂ (ℓ₃ - 1) =
        (ℓ₃ : ℝ) * ((2 * (g'.factorial : ℝ) ^ 2 / ((2 * g' + 1).factorial : ℝ)) *
          (centralBinomReal ((g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) *
            centralBinomReal ((g' : ℤ) - ℓ₂) *
            centralBinomReal ((g' : ℤ) + 1 - ℓ₃))) := by
      rcases Nat.eq_zero_or_pos ℓ₃ with rfl | hℓ₃
      · simp
      · rw [neumannAdamsClosed_eq_centralBinom (ℓ₁ := n) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃ - 1)
          (g := g') (by omega)]
        congr 2; congr 1
        · congr 1
          rw [show ((g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) = (g' : ℤ) - (n : ℤ) by omega]
        · rw [show ((g' : ℤ) + 1 - ℓ₃) = (g' : ℤ) - ((ℓ₃ - 1 : ℕ) : ℤ) by omega]
    set a₁ : ℤ := ((g' + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)
    set a₂ : ℤ := ((g' + 1 : ℕ) : ℤ) - (ℓ₂ : ℤ)
    set a₃ : ℤ := ((g' + 1 : ℕ) : ℤ) - (ℓ₃ : ℤ)
    have hstep := centralBinom_bonnet_step a₁ a₂ a₃
    have hg_eq : (a₁ : ℝ) + a₂ + a₃ = (g' : ℝ) + 1 := by
      exact_mod_cast (show a₁ + a₂ + a₃ = (g' : ℤ) + 1 by dsimp [a₁, a₂, a₃]; omega)
    have hn_eq : (a₂ : ℝ) + a₃ - 1 = (n : ℝ) := by
      exact_mod_cast (show a₂ + a₃ - 1 = (n : ℤ) by dsimp [a₂, a₃]; omega)
    have hl3_eq : (a₁ : ℝ) + a₂ = (ℓ₃ : ℝ) := by
      exact_mod_cast (show a₁ + a₂ = (ℓ₃ : ℤ) by dsimp [a₁, a₂]; omega)
    dsimp only at hstep
    rw [hg_eq, hn_eq, hl3_eq] at hstep
    set P₀ := 2 * (g'.factorial : ℝ) ^ 2 / ((2 * g' + 1).factorial : ℝ)
    have hpref' : 2 * (2 * ((g' : ℝ) + 1) + 1) *
        (2 * (((g' + 1).factorial : ℝ) ^ 2) / ((2 * (g' + 1) + 1).factorial : ℝ)) =
        ((g' : ℝ) + 1) * P₀ := by
      dsimp only [P₀]
      rw [Nat.factorial_succ, show 2 * (g' + 1) + 1 = (2 * g' + 1) + 2 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      have hf : ((2 * g' + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hg1 : ((g' : ℝ) + 1) ≠ 0 := by positivity
      have hg2 : (2 * ((g' : ℝ) + 1) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hf, hg1, hg2]; ring
    have hn_den : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hl3_den : (2 * (ℓ₃ : ℝ) + 1) ≠ 0 := by positivity
    have h2g_den : 2 * (2 * ((g' : ℝ) + 1) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_div_iff hn_den hl3_den, h1, h3, ht2, ht4]
    have ha1_p : ((g' + 1 : ℕ) : ℤ) - (n : ℤ) = a₁ + 1 := by dsimp [a₁]; omega
    have ha3_m : ((g' + 1 : ℕ) : ℤ) - ((ℓ₃ + 1 : ℕ) : ℤ) = a₃ - 1 := by dsimp [a₃]; omega
    have ha1_p2 : (g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) = a₁ + 1 := by dsimp [a₁]; omega
    have ha2_m : (g' : ℤ) - (ℓ₂ : ℤ) = a₂ - 1 := by dsimp [a₂]; omega
    have ha3_m2 : (g' : ℤ) - (ℓ₃ : ℤ) = a₃ - 1 := by dsimp [a₃]; omega
    have ha1_0 : (g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = a₁ := by dsimp [a₁]
    have ha3_0 : (g' : ℤ) + 1 - (ℓ₃ : ℤ) = a₃ := by dsimp [a₃]
    rw [ha1_p, ha3_m, ha1_p2, ha2_m, ha3_m2, ha1_0, ha3_0]
    exact mul_left_cancel₀ h2g_den (by
      linear_combination
        (((n : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1) *
            (centralBinomReal a₁ * centralBinomReal a₂ * centralBinomReal a₃) -
          ((ℓ₃ : ℝ) + 1) * (2 * (n : ℝ) + 1) *
            (centralBinomReal (a₁ + 1) * centralBinomReal a₂ *
              centralBinomReal (a₃ - 1))) * hpref' +
        P₀ * hstep)
  · have ho1 : ¬ Even (n + 1 + ℓ₂ + ℓ₃) := Nat.not_even_iff_odd.mpr hodd
    have ho3 : ¬ Even (n + ℓ₂ + (ℓ₃ + 1)) :=
      Nat.not_even_iff_odd.mpr (by rwa [show n + ℓ₂ + (ℓ₃ + 1) = n + 1 + ℓ₂ + ℓ₃ by omega])
    have z1 : neumannAdamsClosed (n + 1) ℓ₂ ℓ₃ = 0 := by simp [neumannAdamsClosed, ho1]
    have z3 : neumannAdamsClosed n ℓ₂ (ℓ₃ + 1) = 0 := by simp [neumannAdamsClosed, ho3]
    have z2 : (n : ℝ) / (2 * (n : ℝ) + 1) * neumannAdamsClosed (n - 1) ℓ₂ ℓ₃ = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have ho2 : Odd (n - 1 + ℓ₂ + ℓ₃) := by
          rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        simp [neumannAdamsClosed_eq_zero_of_odd ho2]
    have z4 : (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsClosed n ℓ₂ (ℓ₃ - 1) = 0 := by
      rcases Nat.eq_zero_or_pos ℓ₃ with rfl | hℓ₃
      · simp
      · have ho4 : Odd (n + ℓ₂ + (ℓ₃ - 1)) := by
          rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        simp [neumannAdamsClosed_eq_zero_of_odd ho4]
    rw [z1, z2, z3, z4]; ring

/-- **Neumann–Adams Triple Legendre Integral Theorem**:
$\int_{-1}^1 P_{\ell_1}(x) P_{\ell_2}(x) P_{\ell_3}(x)\,dx$ equals
`neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃`. -/
theorem integral_three_legendre (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre ℓ₁).eval x * (Polynomial.legendre ℓ₂).eval x *
        (Polynomial.legendre ℓ₃).eval x =
      neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ := by
  induction ℓ₁ using Nat.strong_induction_on generalizing ℓ₂ ℓ₃ with
  | ind k ih =>
    rcases k with _ | n
    · simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul]
      rw [show (fun x ↦ (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x) =
          fun x ↦ Real.assocLegendre ℓ₂ 0 x * Real.assocLegendre ℓ₃ 0 x by ext x; simp]
      by_cases h23 : ℓ₂ = ℓ₃
      · subst h23
        rw [integral_assocLegendre_mul_assocLegendre_self (by simp)]
        have hsel : IsTriangleTriple 0 ℓ₂ ℓ₂ ∧ Even (0 + ℓ₂ + ℓ₂) :=
          ⟨by simp, ⟨ℓ₂, by omega⟩⟩
        rw [neumannAdamsClosed, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
        dsimp only
        simp only [zero_add, show (ℓ₂ + ℓ₂) / 2 = ℓ₂ by omega, mul_zero, Nat.sub_zero,
          Nat.sub_self, Nat.factorial_zero, mul_one, add_zero, sub_zero, Int.toNat_natCast]
        have hf : (ℓ₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((2 * ℓ₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2l : (2 * (ℓ₂ : ℝ) + 1) ≠ 0 := by positivity
        rw [show ((2 * ℓ₂ + 1).factorial : ℝ) = (2 * (ℓ₂ : ℝ) + 1) * ((2 * ℓ₂).factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring]
        field_simp [hf, hf2, h2l]
      · rw [integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 h23,
          neumannAdamsClosed, ite_eq_right_iff.mpr fun h ↦ absurd (isTriangleTriple_zero_left ℓ₂
            ℓ₃ |>.mp h.1) h23]
    · have hrec : ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) *
            (∫ x in (-1 : ℝ)..1, (Polynomial.legendre (n + 1)).eval x *
              (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x) +
          (n : ℝ) / (2 * (n : ℝ) + 1) *
            (∫ x in (-1 : ℝ)..1, (Polynomial.legendre (n - 1)).eval x *
              (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x) =
        ((ℓ₃ : ℝ) + 1) / (2 * (ℓ₃ : ℝ) + 1) *
            (∫ x in (-1 : ℝ)..1, (Polynomial.legendre n).eval x *
              (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre (ℓ₃ + 1)).eval x) +
          (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) *
            (∫ x in (-1 : ℝ)..1, (Polynomial.legendre n).eval x *
              (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre (ℓ₃ - 1)).eval x) := by
        have hpe (p : Polynomial ℝ) : Continuous fun x ↦ p.eval x :=
          continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
        have hcont (a b c : ℕ) : IntervalIntegrable
            (fun x : ℝ ↦ (Polynomial.legendre a).eval x * (Polynomial.legendre b).eval x *
              (Polynomial.legendre c).eval x) MeasureTheory.volume (-1) 1 :=
          (((hpe (Polynomial.legendre a)).mul (hpe (Polynomial.legendre b))).mul
            (hpe (Polynomial.legendre c))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hcont _ _ _).const_mul _) ((hcont _ _ _).const_mul _),
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hcont _ _ _).const_mul _) ((hcont _ _ _).const_mul _)]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hb1 := legendre_bonnet_eval n x
        have hb3 := legendre_bonnet_eval ℓ₃ x
        have hn_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        have hl3_ne : (2 * (ℓ₃ : ℝ) + 1) ≠ 0 := by positivity
        have heq1 : ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * (Polynomial.legendre (n + 1)).eval x +
            (n : ℝ) / (2 * (n : ℝ) + 1) * (Polynomial.legendre (n - 1)).eval x =
            x * (Polynomial.legendre n).eval x := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn_ne]; linarith
        have heq3 : ((ℓ₃ : ℝ) + 1) / (2 * (ℓ₃ : ℝ) + 1) * (Polynomial.legendre (ℓ₃ + 1)).eval x +
            (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * (Polynomial.legendre (ℓ₃ - 1)).eval x =
            x * (Polynomial.legendre ℓ₃).eval x := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hl3_ne]; linarith
        linear_combination
          (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x * heq1 -
            (Polynomial.legendre n).eval x * (Polynomial.legendre ℓ₂).eval x * heq3
      rw [ih (n - 1) (by omega) ℓ₂ ℓ₃, ih n (by omega) ℓ₂ (ℓ₃ + 1),
        ih n (by omega) ℓ₂ (ℓ₃ - 1)] at hrec
      have hcf := neumannAdamsClosed_bonnet n ℓ₂ ℓ₃
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by positivity
      exact mul_left_cancel₀ hpos.ne' (by linarith [hrec, hcf])

-- ## Section 2: Polar integral ladder, corner evaluation, and parity-zero 3j closed form

private def polarFactor (n : ℕ) (m : ℤ) (φ : ℝ) : ℝ :=
  normFactor n m * Real.assocLegendre n m (Real.cos φ)

private lemma continuous_polarFactor (n : ℕ) (m : ℤ) : Continuous (polarFactor n m) := by
  have h := continuous_sphericalHarmonic_phi n m 0
  have heq : polarFactor n m = fun φ ↦ (sphericalHarmonic n m 0 φ).re := by
    ext φ; simp [polarFactor, sphericalHarmonic_def]
  rw [heq]; exact Complex.continuous_re.comp h

private lemma polarFactor_neg_order (n : ℕ) (m : ℤ) (φ : ℝ) :
    polarFactor n (-m) φ = (-1 : ℝ) ^ m * polarFactor n m φ := by
  have h := congr_arg Complex.re (star_sphericalHarmonic_neg n m 0 φ)
  have h0 (k : ℤ) : (sphericalHarmonic n k 0 φ).re = polarFactor n k φ := by
    simp [sphericalHarmonic_def, polarFactor]
  have hstar : (star (sphericalHarmonic n (-m) 0 φ)).re = (sphericalHarmonic n (-m) 0 φ).re :=
    Complex.conj_re _
  have hrhs : ((-1 : ℂ) ^ m * sphericalHarmonic n m 0 φ).re =
      (-1 : ℝ) ^ m * (sphericalHarmonic n m 0 φ).re := by
    rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hstar, h0, hrhs, h0] at h; exact h

private lemma hasDerivAt_polarFactor {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (polarFactor n m)
      ((m : ℝ) * (Real.cos φ / Real.sin φ) * polarFactor n m φ +
        ladderRaiseCoeff n m * polarFactor n (m + 1) φ) φ := by
  have h := (hasDerivAt_sphericalHarmonicRe_phi hm 0 hφ)
  have heq : (fun t ↦ sphericalHarmonicRe n m 0 t) = polarFactor n m := by
    ext t; simp [sphericalHarmonicRe_eq, polarFactor]
  rw [heq] at h
  refine h.congr_deriv ?_
  simp only [sphericalHarmonicRe_eq, sphericalHarmonicIm_eq, polarFactor, ladderRaiseCoeff_def,
    mul_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, add_zero]

private def polarTripleIntegral (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  2 * π * ∫ φ in (0 : ℝ)..π,
    polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ

private lemma polarTripleIntegral_eq_zero_of_out (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ)
    (h : (ℓ₁ : ℤ) < |m₁| ∨ (ℓ₂ : ℤ) < |m₂| ∨ (ℓ₃ : ℤ) < |m₃|) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by
  dsimp [polarTripleIntegral, polarFactor]
  rcases h with h1 | h2 | h3
  · have h0 : normFactor ℓ₁ m₁ = 0 := by simp [normFactor_def, not_le.mpr h1]
    simp [h0]
  · have h0 : normFactor ℓ₂ m₂ = 0 := by simp [normFactor_def, not_le.mpr h2]
    simp [h0]
  · have h0 : normFactor ℓ₃ m₃ = 0 := by simp [normFactor_def, not_le.mpr h3]
    simp [h0]

private lemma polarTripleIntegral_neg (ℓ₁ ℓ₂ ℓ₃ : ℕ) {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (-m₁) (-m₂) (-m₃) =
      polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  dsimp only [polarTripleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [polarFactor_neg_order, polarFactor_neg_order, polarFactor_neg_order]
  have hpow : (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂ * (-1 : ℝ) ^ m₃ = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hsum, zpow_zero]
  linear_combination polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ *
    Real.sin φ * hpow

private lemma polarTripleIntegral_eq_zero_of_odd {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hodd : Odd (ℓ₁ + ℓ₂ + ℓ₃))
    {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by
  dsimp only [polarTripleIntegral]
  set f : ℝ → ℝ := fun φ ↦
    polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ
  have hsub := intervalIntegral.integral_comp_sub_left f π (a := (0 : ℝ)) (b := π)
  rw [sub_self, sub_zero] at hsub
  have hparity (φ : ℝ) : f (π - φ) = -f φ := by
    dsimp only [f, polarFactor]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.assocLegendre_neg, Real.assocLegendre_neg,
      Real.assocLegendre_neg]
    have heven_m : Even (m₁.natAbs + m₂.natAbs + m₃.natAbs) := by
      have hmod : ((m₁.natAbs + m₂.natAbs + m₃.natAbs : ℕ) : ℤ) - (m₁ + m₂ + m₃) =
          ((m₁.natAbs : ℤ) - m₁) + ((m₂.natAbs : ℤ) - m₂) + ((m₃.natAbs : ℤ) - m₃) := by
        push_cast; ring
      have hev (m : ℤ) : ∃ k : ℤ, (m.natAbs : ℤ) - m = 2 * k := by
        rcases le_or_gt 0 m with hm | hm
        · exact ⟨0, by rw [Int.natAbs_of_nonneg hm, sub_self, mul_zero]⟩
        · refine ⟨-m, ?_⟩
          have : (m.natAbs : ℤ) = -m := by omega
          linarith
      obtain ⟨k₁, hk₁⟩ := hev m₁; obtain ⟨k₂, hk₂⟩ := hev m₂; obtain ⟨k₃, hk₃⟩ := hev m₃
      rw [hsum, sub_zero, hk₁, hk₂, hk₃] at hmod
      obtain ⟨q, hq⟩ : ∃ q : ℕ, m₁.natAbs + m₂.natAbs + m₃.natAbs = 2 * q := by
        refine ⟨(k₁ + k₂ + k₃).toNat, ?_⟩
        omega
      exact ⟨q, by omega⟩
    have hpow : (-1 : ℝ) ^ (ℓ₁ + m₁.natAbs) * (-1 : ℝ) ^ (ℓ₂ + m₂.natAbs) *
        (-1 : ℝ) ^ (ℓ₃ + m₃.natAbs) = -1 := by
      rw [← pow_add, ← pow_add,
        show (ℓ₁ + m₁.natAbs) + (ℓ₂ + m₂.natAbs) + (ℓ₃ + m₃.natAbs) =
          (ℓ₁ + ℓ₂ + ℓ₃) + (m₁.natAbs + m₂.natAbs + m₃.natAbs) by omega,
        pow_add, hodd.neg_one_pow, heven_m.neg_one_pow, mul_one]
    linear_combination (normFactor ℓ₁ m₁ * Real.assocLegendre ℓ₁ m₁ (Real.cos φ)) *
      (normFactor ℓ₂ m₂ * Real.assocLegendre ℓ₂ m₂ (Real.cos φ)) *
      (normFactor ℓ₃ m₃ * Real.assocLegendre ℓ₃ m₃ (Real.cos φ)) * Real.sin φ * hpow
  simp_rw [hparity, intervalIntegral.integral_neg] at hsub
  have hint0 : ∫ x in (0 : ℝ)..π, f x = 0 := by linarith
  rw [hint0, mul_zero]

private lemma polarTripleIntegral_raising {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = -1) :
    ladderRaiseCoeff ℓ₁ m₁ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (m₁ + 1) m₂ m₃ +
      ladderRaiseCoeff ℓ₂ m₂ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ + 1) m₃ +
      ladderRaiseCoeff ℓ₃ m₃ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ + 1) = 0 := by
  let G : ℝ → ℝ := fun φ ↦
    Real.sin φ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ
  let G' : ℝ → ℝ := fun φ ↦
    (ladderRaiseCoeff ℓ₁ m₁ * polarFactor ℓ₁ (m₁ + 1) φ * polarFactor ℓ₂ m₂ φ *
        polarFactor ℓ₃ m₃ φ +
      ladderRaiseCoeff ℓ₂ m₂ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ (m₂ + 1) φ *
        polarFactor ℓ₃ m₃ φ +
      ladderRaiseCoeff ℓ₃ m₃ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ *
        polarFactor ℓ₃ (m₃ + 1) φ) * Real.sin φ
  have hG_cont : Continuous G :=
    (((Real.continuous_sin.mul (continuous_polarFactor ℓ₁ m₁)).mul
      (continuous_polarFactor ℓ₂ m₂)).mul (continuous_polarFactor ℓ₃ m₃))
  have hG'_cont : Continuous G' :=
    ((((((continuous_const.mul (continuous_polarFactor ℓ₁ (m₁ + 1))).mul
        (continuous_polarFactor ℓ₂ m₂)).mul (continuous_polarFactor ℓ₃ m₃)).add
      (((continuous_const.mul (continuous_polarFactor ℓ₁ m₁)).mul
        (continuous_polarFactor ℓ₂ (m₂ + 1))).mul (continuous_polarFactor ℓ₃ m₃))).add
      (((continuous_const.mul (continuous_polarFactor ℓ₁ m₁)).mul
        (continuous_polarFactor ℓ₂ m₂)).mul (continuous_polarFactor ℓ₃ (m₃ + 1)))).mul
      Real.continuous_sin)
  have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) π, HasDerivAt G (G' φ) φ := by
    intro φ hφ
    have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_mem_Ioo hφ).ne'
    have hd1 := hasDerivAt_polarFactor (abs_le.mp hm₁).1 hφ
    have hd2 := hasDerivAt_polarFactor (abs_le.mp hm₂).1 hφ
    have hd3 := hasDerivAt_polarFactor (abs_le.mp hm₃).1 hφ
    refine (((((Real.hasDerivAt_sin φ).mul hd1).mul hd2).mul hd3)).congr_deriv ?_
    dsimp only [G', Pi.mul_apply]
    have hsumR : (1 : ℝ) + (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) = 0 := by
      have := congr_arg (Int.cast : ℤ → ℝ) hsum; push_cast at this; linarith
    field_simp [hsin_ne]
    linear_combination Real.cos φ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ *
      polarFactor ℓ₃ m₃ φ * hsumR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    hG_cont.continuousOn hderiv (hG'_cont.intervalIntegrable 0 π)
  rw [show G π = 0 by simp [G], show G 0 = 0 by simp [G], sub_self] at hftc
  have hc (a b c : ℤ) (r : ℝ) : Continuous (fun φ ↦
      r * (polarFactor ℓ₁ a φ * polarFactor ℓ₂ b φ * polarFactor ℓ₃ c φ * Real.sin φ)) :=
    continuous_const.mul ((((continuous_polarFactor ℓ₁ a).mul
      (continuous_polarFactor ℓ₂ b)).mul (continuous_polarFactor ℓ₃ c)).mul Real.continuous_sin)
  have hsplit : ∫ φ in (0 : ℝ)..π, G' φ =
      ladderRaiseCoeff ℓ₁ m₁ * (∫ φ in (0 : ℝ)..π,
          polarFactor ℓ₁ (m₁ + 1) φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ) +
        ladderRaiseCoeff ℓ₂ m₂ * (∫ φ in (0 : ℝ)..π,
          polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ (m₂ + 1) φ * polarFactor ℓ₃ m₃ φ * Real.sin φ) +
        ladderRaiseCoeff ℓ₃ m₃ * (∫ φ in (0 : ℝ)..π,
          polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ (m₃ + 1) φ * Real.sin φ) := by
    have h12 : IntervalIntegrable (fun φ ↦
        ladderRaiseCoeff ℓ₁ m₁ *
          (polarFactor ℓ₁ (m₁ + 1) φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ) +
        ladderRaiseCoeff ℓ₂ m₂ *
          (polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ (m₂ + 1) φ * polarFactor ℓ₃ m₃ φ * Real.sin φ))
        MeasureTheory.volume 0 π :=
      ((hc _ _ _ _).add (hc _ _ _ _)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hc _ _ _ _).intervalIntegrable _ _)
        ((hc _ _ _ _).intervalIntegrable _ _),
      ← intervalIntegral.integral_add h12 ((hc _ _ _ _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp [G']; ring
  rw [hsplit] at hftc
  dsimp only [polarTripleIntegral]
  linear_combination 2 * π * hftc

private lemma polarTripleIntegral_lowering {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 1) :
    ladderLowerCoeff ℓ₁ m₁ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (m₁ - 1) m₂ m₃ +
      ladderLowerCoeff ℓ₂ m₂ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ - 1) m₃ +
      ladderLowerCoeff ℓ₃ m₃ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ - 1) = 0 := by
  have hr := polarTripleIntegral_raising (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)
    (m₁ := -m₁) (m₂ := -m₂) (m₃ := -m₃)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rw [ladderRaiseCoeff_neg, ladderRaiseCoeff_neg, ladderRaiseCoeff_neg,
    show -m₁ + 1 = -(m₁ - 1) by ring, show -m₂ + 1 = -(m₂ - 1) by ring,
    show -m₃ + 1 = -(m₃ - 1) by ring,
    polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith),
    polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith),
    polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith)] at hr
  exact hr

private lemma polarTripleIntegral_swap13 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = polarTripleIntegral ℓ₃ ℓ₂ ℓ₁ m₃ m₂ m₁ := by
  dsimp only [polarTripleIntegral]; congr 1
  exact intervalIntegral.integral_congr fun φ _ ↦ by ring

private lemma polarTripleIntegral_swap23 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = polarTripleIntegral ℓ₁ ℓ₃ ℓ₂ m₁ m₃ m₂ := by
  dsimp only [polarTripleIntegral]; congr 1
  exact intervalIntegral.integral_congr fun φ _ ↦ by ring

private lemma polarTripleIntegral_eq_zero_of_not_isTriangleTriple {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (hnot : ¬ IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by
  have hgt : ∀ a b c : ℕ, a + b < c → ∀ u v w : ℤ, u + v + w = 0 →
      polarTripleIntegral a b c u v w = 0 := by
    intro a b c habc u v w huvw
    refine eq_zero_of_ladder_and_corner (polarTripleIntegral_eq_zero_of_out a b c)
      (fun x y z hx hy hz hs ↦ polarTripleIntegral_raising hx hy hz hs)
      (fun x y z hx hy hz hs ↦ polarTripleIntegral_lowering hx hy hz hs)
      (polarTripleIntegral_eq_zero_of_out a b c _ _ _ (Or.inr (Or.inl (by rw [lt_abs]; omega))))
      u v w huvw
  rw [isTriangleTriple_iff_le_add] at hnot
  push Not at hnot
  by_cases h1 : ℓ₂ + ℓ₃ < ℓ₁
  · rw [polarTripleIntegral_swap13]; exact hgt ℓ₃ ℓ₂ ℓ₁ (by omega) m₃ m₂ m₁ (by linarith)
  · by_cases h2 : ℓ₁ + ℓ₃ < ℓ₂
    · rw [polarTripleIntegral_swap23]; exact hgt ℓ₁ ℓ₃ ℓ₂ h2 m₁ m₃ m₂ (by linarith)
    · exact hgt ℓ₁ ℓ₂ ℓ₃ (hnot (not_lt.mp h1) (not_lt.mp h2)) m₁ m₂ m₃ hsum

private def rodriguesMoment (N m k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ N *
    ((Polynomial.derivative^[k]) (Polynomial.legendre m)).eval x

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous fun x ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma hasDerivAt_one_sub_sq_pow_succ (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (N + 1))
      (((N + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ N * (-2 * x)) x := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  refine ((hasDerivAt_pow (N + 1) (1 - x ^ 2)).comp x hbase).congr_deriv ?_
  simp only [Nat.add_sub_cancel]

private lemma rodriguesMoment_recurrence (N m k : ℕ) :
    ((N : ℝ) - (k : ℝ)) * rodriguesMoment (N + 1) m (k + 2) =
      -((N : ℝ) + 1) * ((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) * rodriguesMoment N m k := by
  let p1 : Polynomial ℝ := (Polynomial.derivative^[k + 1]) (Polynomial.legendre m)
  let p2 : Polynomial ℝ := (Polynomial.derivative^[k + 2]) (Polynomial.legendre m)
  let p0 : Polynomial ℝ := (Polynomial.derivative^[k]) (Polynomial.legendre m)
  let w : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ (N + 1) * p1.eval x
  have hw_deriv (x : ℝ) : HasDerivAt w
      ((1 - x ^ 2) ^ (N + 1) * p2.eval x -
        2 * ((N : ℝ) + 1) * x * (1 - x ^ 2) ^ N * p1.eval x) x := by
    have hp1 : HasDerivAt (fun t ↦ p1.eval t) (p2.eval x) x := by
      simpa [p1, p2, ← Function.iterate_succ_apply' Polynomial.derivative] using p1.hasDerivAt x
    refine ((hasDerivAt_one_sub_sq_pow_succ N x).mul hp1).congr_deriv ?_
    push_cast; ring
  have hc1 : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ (N + 1) * p2.eval x :=
    ((continuous_const.sub (continuous_id.pow 2)).pow (N + 1)).mul (continuous_poly_eval p2)
  have hc2 : Continuous fun x : ℝ ↦ 2 * ((N : ℝ) + 1) * x * (1 - x ^ 2) ^ N * p1.eval x :=
    (((continuous_const.mul continuous_id).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow N)).mul (continuous_poly_eval p1))
  have hc0 : Continuous fun x : ℝ ↦
      ((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) * ((1 - x ^ 2) ^ N * p0.eval x) :=
    continuous_const.mul
      (((continuous_const.sub (continuous_id.pow 2)).pow N).mul (continuous_poly_eval p0))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hw_deriv x) ((hc1.sub hc2).intervalIntegrable _ _)
  rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  have hode_int : ∫ x in (-1 : ℝ)..1,
      (((k : ℝ) + 1) * (2 * ((N : ℝ) + 1) * x * (1 - x ^ 2) ^ N * p1.eval x)) =
      ((N : ℝ) + 1) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (N + 1) * p2.eval x) +
        ((N : ℝ) + 1) * (((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) *
          ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ N * p0.eval x) := by
    rw [← intervalIntegral.integral_const_mul ((N : ℝ) + 1),
      ← intervalIntegral.integral_const_mul (((m : ℝ) - k) * (m + k + 1)),
      ← intervalIntegral.integral_const_mul ((N : ℝ) + 1),
      ← intervalIntegral.integral_add (hc1.const_mul _ |>.intervalIntegrable _ _)
        (hc0.const_mul _ |>.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hode := Polynomial.iterate_derivative_legendre_eval_ode m k x
    dsimp only [p0, p1, p2]
    rw [pow_succ (1 - x ^ 2) N]
    linear_combination -((N : ℝ) + 1) * (1 - x ^ 2) ^ N * hode
  rw [intervalIntegral.integral_const_mul] at hode_int
  dsimp only [rodriguesMoment, p0, p2] at hftc hode_int ⊢
  linear_combination -((k : ℝ) + 1) * hftc - hode_int

private lemma integral_one_sub_sq_pow_eq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n =
      (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial]; norm_num
  | succ n ih =>
    let w : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (n + 1)
    have hw_deriv (x : ℝ) : HasDerivAt w
        ((2 * (n : ℝ) + 3) * (1 - x ^ 2) ^ (n + 1) -
          2 * ((n : ℝ) + 1) * (1 - x ^ 2) ^ n) x := by
      refine ((hasDerivAt_id x).mul (hasDerivAt_one_sub_sq_pow_succ n x)).congr_deriv ?_
      dsimp only [id_eq]; rw [pow_succ (1 - x ^ 2) n]; push_cast; ring
    have hc1 : Continuous fun x : ℝ ↦ (2 * (n : ℝ) + 3) * (1 - x ^ 2) ^ (n + 1) :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow (n + 1))
    have hc2 : Continuous fun x : ℝ ↦ 2 * ((n : ℝ) + 1) * (1 - x ^ 2) ^ n :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow n)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (fun x _ ↦ hw_deriv x) ((hc1.sub hc2).intervalIntegrable _ _)
    rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at hftc
    have hden1 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have hden2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hden3 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (n + 1) = (2 * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 3) *
        ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ)) by
        rw [div_mul_eq_mul_div, eq_div_iff hden1]; linarith,
      show ((2 * (n + 1) + 1).factorial : ℝ) = (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) *
        ((2 * n + 1).factorial : ℝ) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring,
      show ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      show (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * (2 : ℝ) ^ (2 * n + 1) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; norm_num; ring]
    field_simp [hden1, hden2, hden3]; ring

private lemma iterate_derivative_legendre_top (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.legendre n) =
      Polynomial.C (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) := by
  have hdeg : ((Polynomial.derivative^[n]) (Polynomial.legendre n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre n) n
      rwa [Polynomial.natDegree_legendre, Nat.sub_self] at h)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add]
  have hmap_deg : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
      Polynomial.natDegree_shiftedLegendre]
  have hlin : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
      Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Polynomial.C_neg]; ring
  have hq_deg : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
    rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hq_lc : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).leadingCoeff = -1 / 2 := by
    rw [Polynomial.leadingCoeff, hq_deg, hlin, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]; norm_num
  have hlc : (Polynomial.legendre n).coeff n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
    rw [show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
      Polynomial.legendre_def,
      Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact Nat.one_ne_zero),
      hmap_deg, hq_lc, Polynomial.leadingCoeff, hmap_deg, Polynomial.coeff_map,
      Polynomial.coeff_shiftedLegendre]
    simp only [Nat.choose_self, show n + n = 2 * n by omega, Nat.cast_one, mul_one, map_mul,
      map_pow, map_neg, map_one, map_natCast]
    rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      show (-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n by rw [← mul_pow]; congr 1; ring,
      one_div, inv_pow, div_eq_mul_inv]
  rw [hlc, Nat.descFactorial_self, nsmul_eq_mul]
  have hch := congr_arg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  rw [show 2 * n - n = n by omega] at hch
  push_cast at hch
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  congr 1; rw [← hch]; field_simp [hfn, h2n]

private lemma rodriguesMoment_corner_closed_form (m a₂ r : ℕ) (hr : 2 * r ≤ m) :
    rodriguesMoment (m - r + a₂) m (m - 2 * r) =
      (-1 : ℝ) ^ r * (2 : ℝ) ^ (m + 2 * a₂ + 1) *
        (((m - r + a₂).factorial * (a₂ + r).factorial * (m + a₂).factorial *
          (2 * m - 2 * r).factorial : ℕ) : ℝ) /
        (((m - r).factorial * a₂.factorial * r.factorial *
          (2 * (m + a₂) + 1).factorial : ℕ) : ℝ) := by
  induction r with
  | zero =>
    simp only [mul_zero, Nat.sub_zero, add_zero, pow_zero, one_mul, Nat.factorial_zero]
    rw [rodriguesMoment, iterate_derivative_legendre_top m]
    simp only [Polynomial.eval_C, mul_comm _ (((2 * m).factorial : ℝ) / _),
      intervalIntegral.integral_const_mul, integral_one_sub_sq_pow_eq (m + a₂)]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfa2 : (a₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfg : ((2 * (m + a₂) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [show 2 * (m + a₂) + 1 = m + (m + 2 * a₂ + 1) by omega, pow_add (2 : ℝ) m]
    push_cast; field_simp [hfm, hfa2, hfg, h2m]
  | succ s ih =>
    have ihs := ih (by omega)
    set N' := m - (s + 1) + a₂
    set k' := m - 2 * (s + 1)
    have hN' : N' + 1 = m - s + a₂ := by dsimp [N']; omega
    have hk' : k' + 2 = m - 2 * s := by dsimp [k']; omega
    have hrec := rodriguesMoment_recurrence N' m k'
    rw [hN', hk', ihs] at hrec
    have hc1 : (N' : ℝ) - (k' : ℝ) = ((a₂ + s + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (N' : ℤ) - (k' : ℤ) = (a₂ + s + 1 : ℕ) by dsimp [N', k']; omega)
    have hc2 : (N' : ℝ) + 1 = ((m - s + a₂ : ℕ) : ℝ) := by
      exact_mod_cast (show (N' : ℤ) + 1 = (m - s + a₂ : ℕ) by dsimp [N']; omega)
    have hc3 : (m : ℝ) - (k' : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m : ℤ) - (k' : ℤ) = 2 * ((s + 1 : ℕ) : ℤ) by dsimp [k']; omega)
    have hc4 : (m : ℝ) + (k' : ℝ) + 1 = ((2 * m - 2 * s - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m : ℤ) + (k' : ℤ) + 1 = (2 * m - 2 * s - 1 : ℕ) by
        dsimp [k']; omega)
    rw [hc1, hc2, hc3, hc4] at hrec
    have hf_step1 : ((m - s + a₂).factorial : ℝ) =
        ((m - s + a₂ : ℕ) : ℝ) * ((m - (s + 1) + a₂).factorial : ℝ) := by
      rw [show m - s + a₂ = (m - (s + 1) + a₂) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf_step2 : ((a₂ + (s + 1)).factorial : ℝ) =
        ((a₂ + s + 1 : ℕ) : ℝ) * ((a₂ + s).factorial : ℝ) := by
      rw [show a₂ + (s + 1) = (a₂ + s) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf_step3 : ((m - s).factorial : ℝ) =
        ((m - s : ℕ) : ℝ) * ((m - (s + 1)).factorial : ℝ) := by
      rw [show m - s = (m - (s + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf_step4 : ((2 * m - 2 * s).factorial : ℝ) =
        2 * ((m - s : ℕ) : ℝ) * ((2 * m - 2 * s - 1 : ℕ) : ℝ) *
          ((2 * m - 2 * (s + 1)).factorial : ℝ) := by
      have hnat : (2 * m - 2 * s).factorial =
          2 * (m - s) * (2 * m - 2 * s - 1) * (2 * m - 2 * (s + 1)).factorial := by
        set u := 2 * m - 2 * (s + 1)
        have h1 : 2 * m - 2 * s = (u + 1) + 1 := by dsimp [u]; omega
        have h2 : (2 * m - 2 * s - 1) + 1 = 2 * (m - s) := by omega
        have h3 : u + 1 = 2 * m - 2 * s - 1 := by dsimp [u]; omega
        conv_lhs => rw [h1, Nat.factorial_succ (u + 1), Nat.factorial_succ u, h3, h2]
        ring
      exact_mod_cast hnat
    have hf_step5 : ((s + 1).factorial : ℝ) = ((s + 1 : ℕ) : ℝ) * (s.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hnz1 : ((m - s + a₂ : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show m - s + a₂ ≠ 0 by omega)
    have hnz2 : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnz3 : ((2 * m - 2 * s - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show 2 * m - 2 * s - 1 ≠ 0 by omega)
    have hnz4 : ((m - s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - s ≠ 0 by omega)
    have hden_s : (((m - s).factorial * a₂.factorial * s.factorial *
        (2 * (m + a₂) + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hden_s1 : (((m - (s + 1)).factorial * a₂.factorial * (s + 1).factorial *
        (2 * (m + a₂) + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hmul_ne : -((m - s + a₂ : ℕ) : ℝ) * (2 * ((s + 1 : ℕ) : ℝ)) *
        ((2 * m - 2 * s - 1 : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hnz1) (mul_ne_zero two_ne_zero hnz2)) hnz3
    apply mul_left_cancel₀ hmul_ne
    rw [← hrec, pow_succ (-1 : ℝ) s]
    push_cast at hden_s hden_s1 ⊢
    rw [hf_step1, hf_step2, hf_step3, hf_step4, hf_step5,
      show N' = m - (s + 1) + a₂ from rfl]
    have hms_eq : ((m - s + a₂ : ℕ) : ℝ) = ((m - s : ℕ) : ℝ) + (a₂ : ℝ) := by push_cast; ring
    have has_eq : ((a₂ + s + 1 : ℕ) : ℝ) = (a₂ : ℝ) + (s : ℝ) + 1 := by push_cast; ring
    have hs1_eq : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hms_eq] at hnz1 ⊢
    rw [hs1_eq] at hnz2 ⊢
    rw [has_eq]
    field_simp [hnz1, hnz2, hnz3, hnz4, hden_s, hden_s1]

private def wignerZeroFormula (ℓ₁ ℓ₂ ℓ₃ g : ℕ) : ℝ :=
  (-1 : ℝ) ^ g *
    Real.sqrt ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
      (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
    ((g.factorial : ℝ) /
      (((g - ℓ₁).factorial * (g - ℓ₂).factorial * (g - ℓ₃).factorial : ℕ) : ℝ))

private lemma wignerZeroFormula_ne_zero {ℓ₁ ℓ₂ ℓ₃ g : ℕ} :
    wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g ≠ 0 := by
  dsimp [wignerZeroFormula]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sqrt_pos.mpr ?_).ne')
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (by positivity)))
  exact div_pos (Nat.cast_pos.mpr (by positivity)) (Nat.cast_pos.mpr (by positivity))

private lemma wignerZeroFormula_sq {ℓ₁ ℓ₂ ℓ₃ g : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    2 * wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g ^ 2 = neumannAdamsClosed ℓ₁ ℓ₂ ℓ₃ := by
  have hsel : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) := ⟨hΔ, ⟨g, by omega⟩⟩
  rw [neumannAdamsClosed, ite_eq_left_iff.mpr fun h ↦ absurd hsel h]
  dsimp only [wignerZeroFormula]
  rw [show (ℓ₁ + ℓ₂ + ℓ₃) / 2 = g by omega]
  have hsq1 : ((-1 : ℝ) ^ g) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
  have hsq2 : (Real.sqrt ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
      (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ))) ^ 2 =
      (((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
        (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow, hsq1, hsq2, one_mul]
  ring

private lemma polarTripleIntegral_corner_eq {ℓ₁ ℓ₂ ℓ₃ g : ℕ}
    (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (hle : ℓ₁ ≤ ℓ₃) (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) =
      Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
        wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g *
        wigner3j ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) := by
  have htri := isTriangleTriple_iff_le_add.mp hΔ
  set k : ℕ := ℓ₃ - ℓ₁
  have hkZ : ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) = (k : ℤ) := by dsimp [k]; omega
  rw [hkZ]
  set a₁ : ℕ := g - ℓ₁; set a₂ : ℕ := g - ℓ₂; set a₃ : ℕ := g - ℓ₃
  let g_int : ℝ → ℝ := fun x ↦
    ((-1 : ℝ) ^ (ℓ₁ + k) * (((2 * ℓ₁).factorial : ℝ) / ((2 : ℝ) ^ (ℓ₁ + ℓ₃) *
      (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ)))) *
      ((1 - x ^ 2) ^ ℓ₃ * ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ₂)).eval x)
  have hg_cont : Continuous g_int :=
    continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).pow ℓ₃).mul
      (continuous_poly_eval ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ₂))))
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun φ ↦ -Real.sin φ) (g := g_int)
    (fun φ _ ↦ Real.hasDerivAt_cos φ) Real.continuous_sin.neg.continuousOn
    hg_cont.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hcongr_polar : ∫ φ in (0 : ℝ)..π,
      polarFactor ℓ₁ (ℓ₁ : ℤ) φ * polarFactor ℓ₂ (k : ℤ) φ *
        polarFactor ℓ₃ (-(ℓ₃ : ℤ)) φ * Real.sin φ =
      normFactor ℓ₁ (ℓ₁ : ℤ) * normFactor ℓ₂ (k : ℤ) * normFactor ℓ₃ (-(ℓ₃ : ℤ)) *
        ∫ x in (-1 : ℝ)..1, g_int x := by
    have hpt (φ : ℝ) (hφ : φ ∈ Set.uIcc (0 : ℝ) π) :
        polarFactor ℓ₁ (ℓ₁ : ℤ) φ * polarFactor ℓ₂ (k : ℤ) φ *
          polarFactor ℓ₃ (-(ℓ₃ : ℤ)) φ * Real.sin φ =
        normFactor ℓ₁ (ℓ₁ : ℤ) * normFactor ℓ₂ (k : ℤ) * normFactor ℓ₃ (-(ℓ₃ : ℤ)) *
          (g_int (Real.cos φ) * Real.sin φ) := by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
      dsimp only [polarFactor, g_int]
      rw [Real.assocLegendre_cos ℓ₁ (ℓ₁ : ℤ) hφ, Real.assocLegendre_cos ℓ₂ (k : ℤ) hφ,
        Real.assocLegendre_cos ℓ₃ (-(ℓ₃ : ℤ)) hφ]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg]
      rcases Nat.eq_zero_or_pos ℓ₃ with hℓ30 | hℓ3pos
      · obtain rfl : ℓ₃ = 0 := hℓ30
        have hℓ10 : ℓ₁ = 0 := by omega
        subst hℓ10
        have hk0 : k = 0 := by dsimp [k]
        rw [hk0]; simp; ring
      · simp only [show ¬(0 : ℤ) ≤ -(ℓ₃ : ℤ) by omega, ↓reduceIte, Nat.sub_self,
          Nat.factorial_zero, Nat.cast_one, show ℓ₃ + ℓ₃ = 2 * ℓ₃ by omega]
        rw [iterate_derivative_legendre_top ℓ₁, iterate_derivative_legendre_top ℓ₃]
        simp only [Polynomial.eval_C]
        have hsin_sq : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq φ]
        have hsin_pow : Real.sin φ ^ ℓ₁ * Real.sin φ ^ k * Real.sin φ ^ ℓ₃ =
            (1 - Real.cos φ ^ 2) ^ ℓ₃ := by
          rw [hsin_sq, ← pow_mul, ← pow_add, ← pow_add,
            show ℓ₁ + k + ℓ₃ = 2 * ℓ₃ by dsimp [k]; omega]
        have hf2l3 : ((2 * ℓ₃).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2l1 : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
        have h2l3 : (2 : ℝ) ^ ℓ₃ ≠ 0 := by positivity
        have hfl1 : (ℓ₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfl3 : (ℓ₃.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [pow_add (-1 : ℝ) ℓ₁ k, pow_add (2 : ℝ) ℓ₁ ℓ₃]
        have h13 : (1 / ((2 * ℓ₃).factorial : ℝ)) *
            (((2 * ℓ₃).factorial : ℝ) / ((2 : ℝ) ^ ℓ₃ * (ℓ₃.factorial : ℝ))) =
            1 / ((2 : ℝ) ^ ℓ₃ * (ℓ₃.factorial : ℝ)) := by field_simp [hf2l3]
        calc _ = normFactor ℓ₁ (ℓ₁ : ℤ) * normFactor ℓ₂ (k : ℤ) * normFactor ℓ₃ (-(ℓ₃ : ℤ)) *
              ((-1 : ℝ) ^ ℓ₁ * (-1 : ℝ) ^ k *
                (((2 * ℓ₁).factorial : ℝ) / ((2 : ℝ) ^ ℓ₁ * (ℓ₁.factorial : ℝ))) *
                ((1 / ((2 * ℓ₃).factorial : ℝ)) *
                  (((2 * ℓ₃).factorial : ℝ) / ((2 : ℝ) ^ ℓ₃ * (ℓ₃.factorial : ℝ)))) *
                (Real.sin φ ^ ℓ₁ * Real.sin φ ^ k * Real.sin φ ^ ℓ₃) *
                ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ₂)).eval (Real.cos φ) *
                Real.sin φ) := by ring
          _ = _ := by rw [h13, hsin_pow]; field_simp [h2l1, h2l3, hfl1, hfl3]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    congr 1
    have hneg_int : ∫ φ in (0 : ℝ)..π, (g_int ∘ Real.cos) φ * -Real.sin φ =
        -(∫ φ in (0 : ℝ)..π, g_int (Real.cos φ) * Real.sin φ) := by
      simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg]
    linarith [hsub, hneg_int]
  have hg_int_eval : ∫ x in (-1 : ℝ)..1, g_int x =
      ((-1 : ℝ) ^ (ℓ₁ + k) * (((2 * ℓ₁).factorial : ℝ) / ((2 : ℝ) ^ (ℓ₁ + ℓ₃) *
        (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ)))) * rodriguesMoment ℓ₃ ℓ₂ k := by
    dsimp only [g_int, rodriguesMoment]
    exact intervalIntegral.integral_const_mul _ _
  have hrm : rodriguesMoment ℓ₃ ℓ₂ k =
      (-1 : ℝ) ^ a₃ * (2 : ℝ) ^ (ℓ₁ + ℓ₃ + 1) *
        (((ℓ₃.factorial * ℓ₁.factorial * g.factorial * (2 * a₁).factorial : ℕ) : ℝ)) /
        (((a₁.factorial * a₂.factorial * a₃.factorial * (2 * g + 1).factorial : ℕ) : ℝ)) := by
    have h1 : ℓ₂ - a₃ + a₂ = ℓ₃ := by dsimp [a₂, a₃]; omega
    have h2 : ℓ₂ - 2 * a₃ = k := by dsimp [k, a₃]; omega
    have h3 : 2 * a₃ ≤ ℓ₂ := by dsimp [a₃]; omega
    have hcf := rodriguesMoment_corner_closed_form ℓ₂ a₂ a₃ h3
    rw [h1, h2, show a₂ + a₃ = ℓ₁ by dsimp [a₂, a₃]; omega,
      show ℓ₂ + a₂ = g by dsimp [a₂]; omega,
      show 2 * ℓ₂ - 2 * a₃ = 2 * a₁ by dsimp [a₁, a₃]; omega,
      show ℓ₂ - a₃ = a₁ by dsimp [a₁, a₃]; omega,
      show ℓ₂ + 2 * a₂ + 1 = ℓ₁ + ℓ₃ + 1 by dsimp [a₂]; omega] at hcf
    exact hcf
  rw [polarTripleIntegral, hcongr_polar, hg_int_eval, hrm, ← hkZ, wigner3j_corner hΔ, hkZ]
  rw [normFactor_of_abs_le (by simp), normFactor_of_abs_le (by rw [abs_le]; dsimp [k]; omega),
    normFactor_of_abs_le (by simp)]
  dsimp only [wignerZeroFormula]
  have hsignL : (-1 : ℝ) ^ (ℓ₁ + k) * (-1 : ℝ) ^ a₃ = (-1 : ℝ) ^ g := by
    rw [← pow_add, show ℓ₁ + k + a₃ = g by dsimp [k, a₃]; omega]
  have hsignR : (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ)) = 1 := by
    have heq : (ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ) = 2 * (a₂ : ℤ) := by dsimp [a₂]; omega
    rw [heq, zpow_mul]; norm_num
  rw [hsignR, one_mul]
  have ht1 : ((ℓ₁ : ℤ) - (ℓ₁ : ℤ)).toNat = 0 := by omega
  have ht2 : ((ℓ₁ : ℤ) + (ℓ₁ : ℤ)).toNat = 2 * ℓ₁ := by omega
  have ht3 : ((ℓ₂ : ℤ) - (k : ℤ)).toNat = 2 * a₃ := by dsimp [k, a₃]; omega
  have ht4 : ((ℓ₂ : ℤ) + (k : ℤ)).toNat = 2 * a₁ := by dsimp [k, a₁]; omega
  have ht5 : ((ℓ₃ : ℤ) - -(ℓ₃ : ℤ)).toNat = 2 * ℓ₃ := by omega
  have ht6 : ((ℓ₃ : ℤ) + -(ℓ₃ : ℤ)).toNat = 0 := by omega
  have ht7 : ℓ₁ + ℓ₃ - ℓ₂ = 2 * a₂ := by dsimp [a₂]; omega
  have ht8 : ℓ₁ + ℓ₂ + ℓ₃ + 1 = 2 * g + 1 := by omega
  have ht9 : 2 * g - 2 * ℓ₁ = 2 * a₁ := by dsimp [a₁]; omega
  have ht10 : 2 * g - 2 * ℓ₂ = 2 * a₂ := by dsimp [a₂]; omega
  have ht11 : 2 * g - 2 * ℓ₃ = 2 * a₃ := by dsimp [a₃]; omega
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  set S3 := Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π))
  have hpi_pos : (0 : ℝ) < 4 * π := by positivity
  have hnf_prod : Real.sqrt ((2 * (ℓ₁ : ℝ) + 1) / (4 * π * ((2 * ℓ₁).factorial : ℝ))) *
      Real.sqrt (((2 * (ℓ₂ : ℝ) + 1) * ((2 * a₃).factorial : ℝ)) /
        (4 * π * ((2 * a₁).factorial : ℝ))) *
      Real.sqrt (((2 * (ℓ₃ : ℝ) + 1) * ((2 * ℓ₃).factorial : ℝ)) / (4 * π)) =
      S3 / (4 * π) * Real.sqrt ((((2 * a₃).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
        (((2 * ℓ₁).factorial * (2 * a₁).factorial : ℕ) : ℝ)) := by
    have h4pi_sq : S3 / (4 * π) = S3 * Real.sqrt (1 / (4 * π) ^ 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpi_pos.le, mul_one_div]
    rw [h4pi_sq, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      mul_assoc S3, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    have hf2l1 : ((2 * ℓ₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2a1 : ((2 * a₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hpi_pos.ne', hf2l1, hf2a1]
  have hrhs_sqrt : Real.sqrt ((((2 * a₁).factorial * (2 * a₂).factorial *
        (2 * a₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
      Real.sqrt ((((2 * ℓ₁).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
        (((2 * g + 1).factorial * (2 * a₂).factorial : ℕ) : ℝ)) =
      Real.sqrt ((((2 * a₃).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
        (((2 * ℓ₁).factorial * (2 * a₁).factorial : ℕ) : ℝ)) *
      ((((2 * a₁).factorial : ℝ) * ((2 * ℓ₁).factorial : ℝ)) /
        ((2 * g + 1).factorial : ℝ)) := by
    have hf2a1_nn : 0 ≤ ((2 * a₁).factorial : ℝ) := by positivity
    have hf2l1_nn : 0 ≤ ((2 * ℓ₁).factorial : ℝ) := by positivity
    have hfg_nn : 0 ≤ ((2 * g + 1).factorial : ℝ) := by positivity
    have h2 : (((2 * a₁).factorial : ℝ) * ((2 * ℓ₁).factorial : ℝ)) /
          ((2 * g + 1).factorial : ℝ) =
        Real.sqrt ((((2 * a₁).factorial : ℝ) ^ 2 * ((2 * ℓ₁).factorial : ℝ) ^ 2) /
          ((2 * g + 1).factorial : ℝ) ^ 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hf2a1_nn, Real.sqrt_sq hf2l1_nn, Real.sqrt_sq hfg_nn]
    rw [h2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    have hf2l1 : ((2 * ℓ₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2a1 : ((2 * a₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2a2 : ((2 * a₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfg : ((2 * g + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hf2l1, hf2a1, hf2a2, hfg]
  rw [hnf_prod, pow_succ (2 : ℝ) (ℓ₁ + ℓ₃)]
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h2pow : (2 : ℝ) ^ (ℓ₁ + ℓ₃) ≠ 0 := by positivity
  have hfl1 : (ℓ₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfl3 : (ℓ₃.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_a : (((a₁.factorial * a₂.factorial * a₃.factorial : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hfg : ((2 * g + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  set R := Real.sqrt ((((2 * a₃).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
    (((2 * ℓ₁).factorial * (2 * a₁).factorial : ℕ) : ℝ))
  calc 2 * π * (S3 / (4 * π) * R *
        ((-1 : ℝ) ^ (ℓ₁ + k) * (((2 * ℓ₁).factorial : ℝ) /
          ((2 : ℝ) ^ (ℓ₁ + ℓ₃) * (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ))) *
          ((-1 : ℝ) ^ a₃ * ((2 : ℝ) ^ (ℓ₁ + ℓ₃) * 2) *
            (((ℓ₃.factorial * ℓ₁.factorial * g.factorial * (2 * a₁).factorial : ℕ) : ℝ)) /
            (((a₁.factorial * a₂.factorial * a₃.factorial * (2 * g + 1).factorial : ℕ) : ℝ)))))
      = S3 * ((-1 : ℝ) ^ (ℓ₁ + k) * (-1 : ℝ) ^ a₃) *
          (R * ((((2 * a₁).factorial : ℝ) * ((2 * ℓ₁).factorial : ℝ)) /
            ((2 * g + 1).factorial : ℝ))) *
          ((g.factorial : ℝ) / (((a₁.factorial * a₂.factorial * a₃.factorial : ℕ) : ℝ))) := by
        push_cast at hden_a ⊢
        field_simp [hpi_ne, h2pow, hfl1, hfl3, hden_a, hfg]; ring
    _ = _ := by
        rw [hsignL, ← hrhs_sqrt]; dsimp [a₁, a₂, a₃]; ring

private lemma polarTripleIntegral_eq_wignerZeroFormula {ℓ₁ ℓ₂ ℓ₃ g : ℕ}
    (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (hle : ℓ₁ ≤ ℓ₃) (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g)
    {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
        wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  set c := Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) *
    (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) * wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g
  let diff : ℤ → ℤ → ℤ → ℝ := fun u v w ↦
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ u v w - c * wigner3j ℓ₁ ℓ₂ ℓ₃ u v w
  have hd0 : diff m₁ m₂ m₃ = 0 := by
    refine eq_zero_of_ladder_and_corner (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) ?_ ?_ ?_ ?_
      m₁ m₂ m₃ hsum
    · intro u v w hout
      dsimp only [diff]
      rw [polarTripleIntegral_eq_zero_of_out ℓ₁ ℓ₂ ℓ₃ u v w hout]
      rcases hout with h1 | h2 | h3
      · simp [wigner3j_eq_zero_of_abs_gt_first h1]
      · simp [wigner3j_eq_zero_of_abs_gt_second u h2]
      · simp [wigner3j_eq_zero_of_abs_gt_third u v h3]
    · intro u v w hu hv hw hs
      dsimp only [diff]
      linear_combination polarTripleIntegral_raising hu hv hw hs -
        c * wigner3j_raising hu hv hw hs
    · intro u v w hu hv hw hs
      dsimp only [diff]
      linear_combination polarTripleIntegral_lowering hu hv hw hs -
        c * wigner3j_lowering hu hv hw hs
    · dsimp only [diff, c]
      rw [polarTripleIntegral_corner_eq hΔ hle hg, sub_self]
  dsimp only [diff] at hd0
  linarith

/-- Racah's closed-form formula for the parity-zero Wigner $3j$ symbol
`wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0` when `IsTriangleTriple ℓ₁ ℓ₂ ℓ₃` and `ℓ₁ + ℓ₂ + ℓ₃ = 2 * g`
(NIST DLMF 34.3.5). -/
theorem wigner3j_zero_closed_form {ℓ₁ ℓ₂ ℓ₃ g : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 =
      (-1 : ℝ) ^ g *
        Real.sqrt ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
          (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
        ((g.factorial : ℝ) /
          (((g - ℓ₁).factorial * (g - ℓ₂).factorial * (g - ℓ₃).factorial : ℕ) : ℝ)) := by
  suffices haux : ∀ a b c : ℕ, IsTriangleTriple a b c → a ≤ c → a + b + c = 2 * g →
      wigner3j a b c 0 0 0 = wignerZeroFormula a b c g by
    rcases le_total ℓ₁ ℓ₃ with hle | hge
    · exact haux ℓ₁ ℓ₂ ℓ₃ hΔ hle hg
    · rw [wigner3j_swap13, hg, show (-1 : ℝ) ^ (2 * g) = 1 by rw [pow_mul]; norm_num, one_mul,
        haux ℓ₃ ℓ₂ ℓ₁ hΔ.swap13 hge (by omega)]
      dsimp only [wignerZeroFormula]
      congr 2
      · congr 2; push_cast; ring
      · congr 1; ring
  intro a b c hΔ' hle hg'
  have hrel := polarTripleIntegral_eq_wignerZeroFormula hΔ' hle hg' (m₁ := 0) (m₂ := 0) (m₃ := 0)
    (by ring)
  set S3 := Real.sqrt (((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1)) / (4 * π))
  have hS3_pos : 0 < S3 := Real.sqrt_pos.mpr (by positivity)
  have hpolar0 : polarTripleIntegral a b c 0 0 0 =
      S3 * wignerZeroFormula a b c g ^ 2 := by
    let P3 : ℝ → ℝ := fun x ↦
      (Polynomial.legendre a).eval x * (Polynomial.legendre b).eval x *
        (Polynomial.legendre c).eval x
    have hP3_cont : Continuous P3 :=
      (((continuous_poly_eval (Polynomial.legendre a)).mul
        (continuous_poly_eval (Polynomial.legendre b))).mul
        (continuous_poly_eval (Polynomial.legendre c)))
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
      (f := Real.cos) (f' := fun φ ↦ -Real.sin φ) (g := P3)
      (fun φ _ ↦ Real.hasDerivAt_cos φ) Real.continuous_sin.neg.continuousOn
      hP3_cont.continuousOn
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
    have hneg_int : ∫ φ in (0 : ℝ)..π, (P3 ∘ Real.cos) φ * -Real.sin φ =
        -(∫ φ in (0 : ℝ)..π, P3 (Real.cos φ) * Real.sin φ) := by
      simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg]
    have hcos_eq : ∫ φ in (0 : ℝ)..π, P3 (Real.cos φ) * Real.sin φ =
        ∫ x in (-1 : ℝ)..1, P3 x := by linarith [hsub, hneg_int]
    have hpt (φ : ℝ) : polarFactor a 0 φ * polarFactor b 0 φ * polarFactor c 0 φ * Real.sin φ =
        (normFactor a 0 * normFactor b 0 * normFactor c 0) * (P3 (Real.cos φ) * Real.sin φ) := by
      dsimp [polarFactor, P3]; simp; ring
    have hnf0 : normFactor a 0 * normFactor b 0 * normFactor c 0 = S3 / (4 * π) := by
      rw [normFactor_zero_right, normFactor_zero_right, normFactor_zero_right]
      have h4pi : (0 : ℝ) < 4 * π := by positivity
      have h4pi_sq : S3 / (4 * π) = S3 * Real.sqrt (1 / (4 * π) ^ 2) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h4pi.le, mul_one_div]
      rw [h4pi_sq, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [h4pi.ne']
    rw [polarTripleIntegral]
    simp_rw [hpt, intervalIntegral.integral_const_mul, hcos_eq, hnf0]
    dsimp only [P3]
    rw [integral_three_legendre, ← wignerZeroFormula_sq hΔ' hg']
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [hpolar0] at hrel
  have hcancel : (S3 * wignerZeroFormula a b c g) * wigner3j a b c 0 0 0 =
      (S3 * wignerZeroFormula a b c g) * wignerZeroFormula a b c g := by linarith
  exact mul_left_cancel₀ (mul_ne_zero hS3_pos.ne' wignerZeroFormula_ne_zero) hcancel

/-- Nonvanishing of `wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0` under `IsTriangleTriple ℓ₁ ℓ₂ ℓ₃` and even
`ℓ₁ + ℓ₂ + ℓ₃`. -/
theorem wigner3j_zero_ne_zero_of_even {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    (heven : Even (ℓ₁ + ℓ₂ + ℓ₃)) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 ≠ 0 := by
  rcases heven with ⟨g, hg⟩
  rw [wigner3j_zero_closed_form (g := g) hΔ (by omega)]
  exact wignerZeroFormula_ne_zero

/-- Sharp vanishing characterization for parity-zero Wigner $3j$ symbols under
`IsTriangleTriple ℓ₁ ℓ₂ ℓ₃`: `wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 = 0 ↔ Odd (ℓ₁ + ℓ₂ + ℓ₃)`. -/
theorem wigner3j_zero_eq_zero_iff {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) :
    wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 = 0 ↔ Odd (ℓ₁ + ℓ₂ + ℓ₃) := by
  constructor
  · intro h0
    rcases Nat.even_or_odd (ℓ₁ + ℓ₂ + ℓ₃) with heven | hodd
    · exact absurd h0 (wigner3j_zero_ne_zero_of_even hΔ heven)
    · exact hodd
  · exact wigner3j_zero_of_odd

-- ## Section 3: Gaunt coefficients and Gaunt's spherical harmonic integral formula

/-- Gaunt coefficient
$G(\ell_1, \ell_2, \ell_3; m_1, m_2, m_3) =
\sqrt{\frac{(2\ell_1 + 1)(2\ell_2 + 1)(2\ell_3 + 1)}{4\pi}}
\begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ 0 & 0 & 0 \end{pmatrix}
\begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ m_1 & m_2 & m_3 \end{pmatrix}$
(NIST DLMF 34.3.22). -/
def gauntCoeff (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
    wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃

lemma gauntCoeff_def (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
        wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := rfl

@[simp, grind =] theorem gauntCoeff_eq_zero_of_not_isTriangleTriple {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (h : ¬ IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [gauntCoeff_def, h]

@[simp, grind =] theorem gauntCoeff_eq_zero_of_odd {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (hodd : Odd (ℓ₁ + ℓ₂ + ℓ₃)) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by
  simp [gauntCoeff_def, wigner3j_zero_of_odd hodd]

@[simp, grind =] theorem gauntCoeff_eq_zero_of_add_ne_zero (ℓ₁ ℓ₂ ℓ₃ : ℕ) {m₁ m₂ m₃ : ℤ}
    (h : m₁ + m₂ + m₃ ≠ 0) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [gauntCoeff_def, h]

@[simp, grind =] theorem gauntCoeff_eq_zero_of_abs_gt_first {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ : ℤ}
    (h : (ℓ₁ : ℤ) < |m₁|) (m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [gauntCoeff_def, h]

@[simp, grind =] theorem gauntCoeff_eq_zero_of_abs_gt_second {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ : ℤ) {m₂ : ℤ}
    (h : (ℓ₂ : ℤ) < |m₂|) (m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [gauntCoeff_def, h]

@[simp, grind =] theorem gauntCoeff_eq_zero_of_abs_gt_third {ℓ₁ ℓ₂ ℓ₃ : ℕ} (m₁ m₂ : ℤ) {m₃ : ℤ}
    (h : (ℓ₃ : ℤ) < |m₃|) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by simp [gauntCoeff_def, h]

/-- Full cyclic permutation invariance of `gauntCoeff`. -/
theorem gauntCoeff_rotate (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = gauntCoeff ℓ₂ ℓ₃ ℓ₁ m₂ m₃ m₁ := by
  rw [gauntCoeff_def, gauntCoeff_def, wigner3j_rotate ℓ₁ ℓ₂ ℓ₃ 0 0 0,
    wigner3j_rotate ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃]
  have hmul : (2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1) =
      (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1) * (2 * (ℓ₁ : ℝ) + 1) := by ring
  rw [hmul]

/-- Sign-free transposition symmetry of `gauntCoeff` in columns $1$ and $2$. -/
theorem gauntCoeff_swap12 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = gauntCoeff ℓ₂ ℓ₁ ℓ₃ m₂ m₁ m₃ := by
  rw [gauntCoeff_def, gauntCoeff_def, wigner3j_swap12 ℓ₁ ℓ₂ ℓ₃ 0 0 0,
    wigner3j_swap12 ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃]
  have hsq : (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) * (-1 : ℝ) ^ (ℓ₁ + ℓ₂ + ℓ₃) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1) =
      (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1) := by ring
  rw [hmul]
  linear_combination Real.sqrt (((2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₁ : ℝ) + 1) *
    (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) * wigner3j ℓ₂ ℓ₁ ℓ₃ 0 0 0 * wigner3j ℓ₂ ℓ₁ ℓ₃ m₂ m₁ m₃ * hsq

/-- Sign-free transposition symmetry of `gauntCoeff` in columns $1$ and $3$. -/
theorem gauntCoeff_swap13 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = gauntCoeff ℓ₃ ℓ₂ ℓ₁ m₃ m₂ m₁ := by
  rw [gauntCoeff_rotate, gauntCoeff_rotate, gauntCoeff_swap12, gauntCoeff_rotate]

/-- Sign-free transposition symmetry of `gauntCoeff` in columns $2$ and $3$. -/
theorem gauntCoeff_swap23 (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = gauntCoeff ℓ₁ ℓ₃ ℓ₂ m₁ m₃ m₂ := by
  rw [gauntCoeff_rotate, gauntCoeff_swap12, gauntCoeff_rotate, gauntCoeff_rotate]

/-- Sign-free magnetic negation invariance of `gauntCoeff`. -/
theorem gauntCoeff_neg (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    gauntCoeff ℓ₁ ℓ₂ ℓ₃ (-m₁) (-m₂) (-m₃) = gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  rcases Nat.even_or_odd (ℓ₁ + ℓ₂ + ℓ₃) with heven | hodd
  · rw [gauntCoeff_def, gauntCoeff_def, wigner3j_neg, heven.neg_one_pow, one_mul]
  · rw [gauntCoeff_eq_zero_of_odd hodd, gauntCoeff_eq_zero_of_odd hodd]

/-- Stretched nonvanishing family for Gaunt coefficients: for all `k ℓ : ℕ` and `m : ℤ` with
`|m| ≤ ℓ`, `gauntCoeff (k + 1) (ℓ + k + 1) ℓ 0 (-m) m ≠ 0`. -/
theorem gauntCoeff_ne_zero_of_stretched (k ℓ : ℕ) {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) :
    gauntCoeff (k + 1) (ℓ + k + 1) ℓ 0 (-m) m ≠ 0 := by
  rw [gauntCoeff_swap23, show ℓ + k + 1 = (k + 1) + ℓ by omega, gauntCoeff_def]
  have hΔ : IsTriangleTriple (k + 1) ℓ ((k + 1) + ℓ) := isTriangleTriple_add_right (k + 1) ℓ
  have heven : Even ((k + 1) + ℓ + ((k + 1) + ℓ)) := ⟨(k + 1) + ℓ, by omega⟩
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    (wigner3j_zero_ne_zero_of_even hΔ heven)) ?_
  have h0 : |(0 : ℤ)| ≤ ((k + 1 : ℕ) : ℤ) := by rw [abs_zero]; omega
  simpa using wigner3j_stretched_ne_zero (ℓ₁ := k + 1) (ℓ₂ := ℓ) (m₁ := 0) (m₂ := m) h0 hm

private lemma integral_exp_I_int_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv (θ : ℝ) : HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa [mul_one] using
          ((hasDerivAt_id θ).ofReal_comp).const_mul (Complex.I * (k : ℂ))
      refine (h1.cexp.div_const (Complex.I * (k : ℂ))).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc_ne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
      (fun θ _ ↦ hderiv θ) ((by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable _ _)
    rw [hftc]
    dsimp only [F]
    have hper : Complex.exp (Complex.I * (k : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * π : ℝ) : ℂ) =
          (k : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- **Gaunt's Spherical Harmonic Integral Theorem** (NIST DLMF 34.3.22): the surface integral over
$\mathbb{S}^2$ of the product of three complex spherical harmonics equals `gauntCoeff`. -/
theorem integral_three_sphericalHarmonic_eq_gauntCoeff (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    ∫ φ in (0 : ℝ)..π,
        (∫ θ in (0 : ℝ)..(2 * π),
          sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ *
            sphericalHarmonic ℓ₃ m₃ θ φ) * (Real.sin φ : ℂ) =
      (gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ : ℂ) := by
  have hinner (φ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * π),
          sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ *
            sphericalHarmonic ℓ₃ m₃ θ φ) * (Real.sin φ : ℂ) =
        (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * ((m₁ + m₂ + m₃ : ℤ) : ℂ) * (θ : ℂ))) *
          ((polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ *
            Real.sin φ : ℝ) : ℂ) := by
    have hpt (θ : ℝ) :
        sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ *
          sphericalHarmonic ℓ₃ m₃ θ φ =
        Complex.exp (Complex.I * ((m₁ + m₂ + m₃ : ℤ) : ℂ) * (θ : ℂ)) *
          ((polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ : ℝ) : ℂ) := by
      rw [sphericalHarmonic_def, sphericalHarmonic_def, sphericalHarmonic_def]
      dsimp only [polarFactor]
      have hexp : Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (m₃ : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((m₁ + m₂ + m₃ : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      push_cast at hexp ⊢
      linear_combination
        (normFactor ℓ₁ m₁ : ℂ) * (Real.assocLegendre ℓ₁ m₁ (Real.cos φ) : ℂ) *
          (normFactor ℓ₂ m₂ : ℂ) * (Real.assocLegendre ℓ₂ m₂ (Real.cos φ) : ℂ) *
          (normFactor ℓ₃ m₃ : ℂ) * (Real.assocLegendre ℓ₃ m₃ (Real.cos φ) : ℂ) * hexp
    simp_rw [hpt, intervalIntegral.integral_mul_const]
    push_cast; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_exp_I_int_two_pi,
    intervalIntegral.integral_ofReal]
  by_cases hsum : m₁ + m₂ + m₃ = 0
  · simp only [hsum, ↓reduceIte]
    rw [show (2 * (π : ℂ)) * ((∫ φ in (0 : ℝ)..π,
          polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ : ℝ) : ℂ) =
        (polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ : ℂ) by
      dsimp [polarTripleIntegral]; push_cast; ring]
    congr 1
    by_cases hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃
    · rcases Nat.even_or_odd (ℓ₁ + ℓ₂ + ℓ₃) with ⟨g, hg⟩ | hodd
      · have hg2 : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g := by omega
        rcases le_total ℓ₁ ℓ₃ with hle | hge
        · rw [polarTripleIntegral_eq_wignerZeroFormula hΔ hle hg2 hsum, gauntCoeff_def,
            wigner3j_zero_closed_form hΔ hg2]
          rfl
        · have hg2' : ℓ₃ + ℓ₂ + ℓ₁ = 2 * g := by omega
          rw [polarTripleIntegral_swap13, gauntCoeff_swap13,
            polarTripleIntegral_eq_wignerZeroFormula hΔ.swap13 hge hg2' (by linarith),
            gauntCoeff_def, wigner3j_zero_closed_form hΔ.swap13 hg2']
          rfl
      · rw [polarTripleIntegral_eq_zero_of_odd hodd hsum, gauntCoeff_eq_zero_of_odd hodd]
    · rw [polarTripleIntegral_eq_zero_of_not_isTriangleTriple hΔ hsum,
        gauntCoeff_eq_zero_of_not_isTriangleTriple hΔ]
  · simp [hsum]

/-- Corollary of Gaunt's theorem for the complex $L^2(\mathbb{S}^2)$ inner product:
$\langle Y_{\ell_1}^{m_1} Y_{\ell_2}^{m_2}, Y_{\ell_3}^{m_3} \rangle_{\mathbb{S}^2} =
(-1)^{m_3} G(\ell_1, \ell_2, \ell_3; m_1, m_2, -m_3)$. -/
theorem sphericalInner_mul_sphericalHarmonic_eq_gauntCoeff
    (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    sphericalInner (fun θ φ ↦ sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ)
        (sphericalHarmonic ℓ₃ m₃) =
      (-1 : ℂ) ^ m₃ * (gauntCoeff ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (-m₃) : ℂ) := by
  rw [sphericalInner_def]
  have hpt (φ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * π),
          sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ *
            star (sphericalHarmonic ℓ₃ m₃ θ φ)) * (Real.sin φ : ℂ) =
        (-1 : ℂ) ^ m₃ * ((∫ θ in (0 : ℝ)..(2 * π),
          sphericalHarmonic ℓ₁ m₁ θ φ * sphericalHarmonic ℓ₂ m₂ θ φ *
            sphericalHarmonic ℓ₃ (-m₃) θ φ) * (Real.sin φ : ℂ)) := by
    have hconj (θ : ℝ) : star (sphericalHarmonic ℓ₃ m₃ θ φ) =
        (-1 : ℂ) ^ m₃ * sphericalHarmonic ℓ₃ (-m₃) θ φ := by
      have h := star_sphericalHarmonic_neg ℓ₃ (-m₃) θ φ
      rw [neg_neg, zpow_neg, show ((-1 : ℂ) ^ m₃)⁻¹ = (-1 : ℂ) ^ m₃ by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← mul_zpow]; norm_num] at h
      exact h
    simp_rw [hconj, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) by intros; ring,
      intervalIntegral.integral_const_mul, mul_assoc]
  simp_rw [hpt, intervalIntegral.integral_const_mul,
    integral_three_sphericalHarmonic_eq_gauntCoeff]

end SphericalHarmonic
