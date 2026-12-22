/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Conrey--Snaith Uniform Two-Over-Two Zeta-Ratios Conjecture

Defines the analytic continuation `invRiemannZetaCont` of `1 / ζ(s)` across the simple pole at
`s = 1`, the two-over-two ratios Euler product `ratioEulerProduct` (`𝒜(α, β; γ, δ)`), the
explicit main factor `ratioMainFactor` (`𝒴(α, β; γ, δ)`), and the restricted uniform
two-over-two zeta-ratios open conjecture `RiemannZeta.ZetaRatiosConjecture ϑ ν` of Conrey and
Snaith (`Conjecture 2.1`).

## References

- J. B. Conrey and N. C. Snaith (2007), *Applications of the L-functions ratios conjectures*,
  Proc. London Math. Soc. (3) 94 (2007), 594--632, Conjecture 2.1.
* SeungJu Lee, *The Hardy-Littlewood asymptotic for prime pairs of fixed even difference from a
  uniform zeta-ratios conjecture*, arXiv:2610.32672 (2026) (source licensed under CC BY 4.0).

## Main declarations

- `RiemannZeta.invRiemannZetaCont`: analytic continuation `(s - 1) / riemannZeta₁ s` of `1 / ζ(s)`.
- `RiemannZeta.ratioEulerFactor`, `RiemannZeta.ratioEulerProduct`: local Euler factors and global
  Euler product `𝒜(α, β; γ, δ)`.
- `RiemannZeta.ratioEulerFactor_diag_eq_one`, `RiemannZeta.ratioEulerProduct_diag_eq_one`: diagonal
  cancellation `𝒜(α, b; a, b) = 1` when `Re(1 + α + b) > 0` and `Re(1 + a + b) > 0`.
- `RiemannZeta.ratioMainFactor`: explicit ratios main factor `𝒴(α, β; γ, δ)`.
- `RiemannZeta.zetaRatioIntegrand`: integrand
  `ζ(1/2 + α + i t) ζ(1/2 + β - i t) / (ζ(1/2 + γ + i t) ζ(1/2 + δ - i t))`.
- `RiemannZeta.ZetaRatiosConjecture`: open conjecture formulating the uniform two-over-two ratios
  asymptotic on shifts `3/64 ≤ Re α, Re β, Re γ, Re δ ≤ 5/64` and
  `|Im α|, |Im β|, |Im γ|, |Im δ| ≤ U^ν` with error `O_ε(U^{ϑ + ε})`.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory
open scoped BigOperators

namespace RiemannZeta

/-- Analytic continuation of `1 / ζ(s)` across the simple pole `s = 1`, defined via
`riemannZeta₁ s = (s - 1) * riemannZeta s` as `(s - 1) / riemannZeta₁ s` (taking value `0` at
`s = 1` and `(riemannZeta s)⁻¹` everywhere else). -/
noncomputable def invRiemannZetaCont (s : ℂ) : ℂ :=
  (s - 1) / riemannZeta₁ s

/-- Definitional unfolding of `invRiemannZetaCont`. -/
theorem invRiemannZetaCont_def (s : ℂ) :
    invRiemannZetaCont s = (s - 1) / riemannZeta₁ s := rfl

/-- Value of `invRiemannZetaCont` at `s = 1`. -/
@[simp]
theorem invRiemannZetaCont_one : invRiemannZetaCont 1 = 0 := by
  simp [invRiemannZetaCont_def]

/-- Away from `s = 1`, `invRiemannZetaCont s` equals `(riemannZeta s)⁻¹`. -/
theorem invRiemannZetaCont_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    invRiemannZetaCont s = (riemannZeta s)⁻¹ := by
  rw [invRiemannZetaCont_def, riemannZeta_eq_inv_sub_mul hs]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hsub]

/-- Local Euler factor at prime `p` of the two-over-two zeta-ratios Euler product
`𝒜(α, β; γ, δ)`. -/
noncomputable def ratioEulerFactor (α β γ δ : ℂ) (p : Nat.Primes) : ℂ :=
  let P : ℂ := (p : ℕ)
  ((1 - P ^ (-1 - γ - δ)) *
      (1 - P ^ (-1 - β - γ) - P ^ (-1 - α - δ) + P ^ (-1 - γ - δ))) /
    ((1 - P ^ (-1 - β - γ)) * (1 - P ^ (-1 - α - δ)))

/-- Definitional unfolding of `ratioEulerFactor`. -/
theorem ratioEulerFactor_def (α β γ δ : ℂ) (p : Nat.Primes) :
    ratioEulerFactor α β γ δ p =
      let P : ℂ := (p : ℕ)
      ((1 - P ^ (-1 - γ - δ)) *
          (1 - P ^ (-1 - β - γ) - P ^ (-1 - α - δ) + P ^ (-1 - γ - δ))) /
        ((1 - P ^ (-1 - β - γ)) * (1 - P ^ (-1 - α - δ))) := rfl

/-- The two-over-two zeta-ratios Euler product `𝒜(α, β; γ, δ)`. -/
noncomputable def ratioEulerProduct (α β γ δ : ℂ) : ℂ :=
  ∏' p : Nat.Primes, ratioEulerFactor α β γ δ p

/-- Definitional unfolding of `ratioEulerProduct`. -/
theorem ratioEulerProduct_def (α β γ δ : ℂ) :
    ratioEulerProduct α β γ δ = ∏' p : Nat.Primes, ratioEulerFactor α β γ δ p := rfl

private lemma one_sub_prime_cpow_ne_zero (p : Nat.Primes) {z : ℂ} (hz : z.re < 0) :
    1 - ((p : ℕ) : ℂ) ^ z ≠ 0 := by
  have hp_gt1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  have hnorm : ‖((p : ℕ) : ℂ) ^ z‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 hz
  intro h0
  have heq : ((p : ℕ) : ℂ) ^ z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- On the diagonal `(α, b; a, b)` with `Re(1 + α + b) > 0` and `Re(1 + a + b) > 0`, every local
Euler factor `ratioEulerFactor α b a b p` equals `1`. -/
theorem ratioEulerFactor_diag_eq_one {α a b : ℂ}
    (hαb : 0 < (1 + α + b).re) (hab : 0 < (1 + a + b).re) (p : Nat.Primes) :
    ratioEulerFactor α b a b p = 1 := by
  rw [ratioEulerFactor_def]
  dsimp only
  have hre1 : (-1 - b - a : ℂ).re < 0 := by
    simp only [sub_re, neg_re, one_re] at hαb hab ⊢
    simp only [add_re, one_re] at hab
    linarith
  have hre2 : (-1 - α - b : ℂ).re < 0 := by
    simp only [sub_re, neg_re, one_re]
    simp only [add_re, one_re] at hαb
    linarith
  have h1u : 1 - ((p : ℕ) : ℂ) ^ (-1 - b - a) ≠ 0 := one_sub_prime_cpow_ne_zero p hre1
  have h1v : 1 - ((p : ℕ) : ℂ) ^ (-1 - α - b) ≠ 0 := one_sub_prime_cpow_ne_zero p hre2
  rw [show (-1 - a - b : ℂ) = -1 - b - a by ring]
  field_simp [h1u, h1v]
  ring

/-- On the diagonal `(α, b; a, b)` with `Re(1 + α + b) > 0` and `Re(1 + a + b) > 0`, the ratios
Euler product `ratioEulerProduct α b a b` equals `1`. -/
theorem ratioEulerProduct_diag_eq_one {α a b : ℂ}
    (hαb : 0 < (1 + α + b).re) (hab : 0 < (1 + a + b).re) :
    ratioEulerProduct α b a b = 1 := by
  rw [ratioEulerProduct_def]
  simp [ratioEulerFactor_diag_eq_one hαb hab]

/-- The explicit main factor `𝒴(α, β; γ, δ)` in the two-over-two zeta-ratios conjecture, with
removable singularities at `1 + α + δ = 1` or `1 + β + γ = 1` filled by `invRiemannZetaCont`. -/
noncomputable def ratioMainFactor (α β γ δ : ℂ) : ℂ :=
  riemannZeta (1 + α + β) * riemannZeta (1 + γ + δ) *
    invRiemannZetaCont (1 + α + δ) * invRiemannZetaCont (1 + β + γ) *
    ratioEulerProduct α β γ δ

/-- Definitional unfolding of `ratioMainFactor`. -/
theorem ratioMainFactor_def (α β γ δ : ℂ) :
    ratioMainFactor α β γ δ =
      riemannZeta (1 + α + β) * riemannZeta (1 + γ + δ) *
        invRiemannZetaCont (1 + α + δ) * invRiemannZetaCont (1 + β + γ) *
        ratioEulerProduct α β γ δ := rfl

/-- The integrand `(ζ(1/2 + α + i t) ζ(1/2 + β - i t)) / (ζ(1/2 + γ + i t) ζ(1/2 + δ - i t))`
of the two-over-two zeta-ratios mean. -/
noncomputable def zetaRatioIntegrand (α β γ δ : ℂ) (t : ℝ) : ℂ :=
  (riemannZeta (1 / 2 + α + (t : ℂ) * Complex.I) *
      riemannZeta (1 / 2 + β - (t : ℂ) * Complex.I)) /
    (riemannZeta (1 / 2 + γ + (t : ℂ) * Complex.I) *
      riemannZeta (1 / 2 + δ - (t : ℂ) * Complex.I))

/-- **Restricted Uniform Two-Over-Two Zeta-Ratios Conjecture** (open conjecture of Conrey and
Snaith, 2007, *Applications of the L-functions ratios conjectures*, Conjecture 2.1): for every
`ε > 0`, as `U → ∞`, the finite integral `∫_0^U zetaRatioIntegrand α β γ δ t dt` equals
`U * 𝒴(α, β; γ, δ) + ∫_0^U (t / (2π))^{-α - β} 𝒴(-β, -α; γ, δ) dt + O_ε(U^{ϑ + ε})`
uniformly for `3/64 ≤ Re α, Re β, Re γ, Re δ ≤ 5/64` and `|Im α|, |Im β|, |Im γ|, |Im δ| ≤ U^ν`. -/
def ZetaRatiosConjecture (ϑ ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U →
        ∀ α β γ δ : ℂ,
          (3 / 64 : ℝ) ≤ α.re → α.re ≤ 5 / 64 →
          (3 / 64 : ℝ) ≤ β.re → β.re ≤ 5 / 64 →
          (3 / 64 : ℝ) ≤ γ.re → γ.re ≤ 5 / 64 →
          (3 / 64 : ℝ) ≤ δ.re → δ.re ≤ 5 / 64 →
          |α.im| ≤ U ^ ν → |β.im| ≤ U ^ ν → |γ.im| ≤ U ^ ν → |δ.im| ≤ U ^ ν →
          IntervalIntegrable (zetaRatioIntegrand α β γ δ) volume 0 U ∧
          ‖(∫ t in (0 : ℝ)..U, zetaRatioIntegrand α β γ δ t) -
            ((U : ℂ) * ratioMainFactor α β γ δ +
              ∫ t in (0 : ℝ)..U,
                (((t : ℂ) / (2 * (Real.pi : ℂ))) ^ (-α - β)) *
                  ratioMainFactor (-β) (-α) γ δ)‖ ≤
            C * U ^ (ϑ + ε)

/-- Unfolding characterization of `ZetaRatiosConjecture`. -/
theorem zetaRatiosConjecture_def (ϑ ν : ℝ) :
    ZetaRatiosConjecture ϑ ν =
      ∀ ε : ℝ, 0 < ε →
        ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
          ∀ U : ℝ, U₀ ≤ U →
            ∀ α β γ δ : ℂ,
              (3 / 64 : ℝ) ≤ α.re → α.re ≤ 5 / 64 →
              (3 / 64 : ℝ) ≤ β.re → β.re ≤ 5 / 64 →
              (3 / 64 : ℝ) ≤ γ.re → γ.re ≤ 5 / 64 →
              (3 / 64 : ℝ) ≤ δ.re → δ.re ≤ 5 / 64 →
              |α.im| ≤ U ^ ν → |β.im| ≤ U ^ ν → |γ.im| ≤ U ^ ν → |δ.im| ≤ U ^ ν →
              IntervalIntegrable (zetaRatioIntegrand α β γ δ) volume 0 U ∧
              ‖(∫ t in (0 : ℝ)..U, zetaRatioIntegrand α β γ δ t) -
                ((U : ℂ) * ratioMainFactor α β γ δ +
                  ∫ t in (0 : ℝ)..U,
                    (((t : ℂ) / (2 * (Real.pi : ℂ))) ^ (-α - β)) *
                      ratioMainFactor (-β) (-α) γ δ)‖ ≤
                C * U ^ (ϑ + ε) :=
  rfl

end RiemannZeta
