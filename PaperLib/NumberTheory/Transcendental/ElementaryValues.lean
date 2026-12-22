module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.Analysis.Complex.IsIntegral
import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import TauCeti.NumberTheory.Transcendental.Lindemann.Corollaries

/-!
# Transcendental Values of Logarithms, Trigonometric, Hyperbolic, and Inverse Circular Functions

This module formalizes unconditional transcendence and irrationality theorems over `ℚ` for values
of complex and real exponentials, logarithms, hyperbolic functions (`sinh`, `cosh`, `tanh`),
circular trigonometric functions (`sin`, `cos`, `tan`), and real inverse circular functions
(`arcsin`, `arccos`, `arctan`) at algebraic arguments, derived from the
Hermite–Lindemann–Weierstrass theorem (`TauCeti.linearIndependent_exp`) and the `ℚ`-subspace
`TauCeti.algebraicLogs` of logarithms of algebraic numbers. Explicit domain guards are enforced on
branch cuts, poles, and clamped intervals, paired with boundary sharpness witnesses.

## Main declarations

- `isAlgebraic_int_iff_isAlgebraic_rat`, `transcendental_int_iff_transcendental_rat`: equivalence
  between algebraicity / transcendence over `ℤ` and over `ℚ` in any `ℚ`-algebra.
- `Complex.transcendental_rat_exp_ratCast`, `Real.transcendental_rat_exp_ratCast`,
  `Real.irrational_exp_of_isAlgebraic`, `Real.irrational_exp_one`, `Real.irrational_exp_ratCast`,
  `Complex.intCast_mul_exp_add_intCast_ne_zero_of_isAlgebraic`,
  `Complex.exp_add_one_ne_zero_of_isAlgebraic`, `Complex.transcendental_rat_I_mul_pi`:
  Hermite–Lindemann exponential transcendence and irrationality corollaries at nonzero rational and
  algebraic arguments, non-vanishing of integer linear forms $a\exp(\alpha) + b$ and
  $\exp(\alpha) + 1$, and transcendence of $i\pi$ over `ℚ`.
- `TauCeti.transcendental_rat_of_mem_algebraicLogs`,
  `Complex.transcendental_rat_log_of_isAlgebraic`,
  `Real.transcendental_rat_log_of_isAlgebraic`,
  `Real.irrational_log_of_isAlgebraic`,
  `Real.transcendental_rat_log_ratCast`,
  `Real.transcendental_rat_log_natCast`,
  `Real.transcendental_rat_log_two`: transcendence and irrationality over `ℚ` of nonzero elements
  of `TauCeti.algebraicLogs` and of principal complex and positive real logarithms of algebraic,
  rational, and integer arguments different from `1`.
- `Complex.transcendental_rat_sinh_of_isAlgebraic`,
  `Complex.transcendental_rat_cosh_of_isAlgebraic`,
  `Complex.transcendental_rat_tanh_of_isAlgebraic`,
  `Complex.transcendental_rat_sin_of_isAlgebraic`,
  `Complex.transcendental_rat_cos_of_isAlgebraic`,
  `Complex.transcendental_rat_tan_of_isAlgebraic`: transcendence over `ℚ` of complex hyperbolic
  and circular functions at nonzero algebraic arguments (with explicit non-vanishing denominator
  guards `Complex.cosh α ≠ 0` and `Complex.cos α ≠ 0` for `tanh` and `tan`).
- `Real.transcendental_rat_sinh_of_isAlgebraic`, `Real.irrational_sinh_of_isAlgebraic`,
  `Real.transcendental_rat_cosh_of_isAlgebraic`, `Real.irrational_cosh_of_isAlgebraic`,
  `Real.transcendental_rat_tanh_of_isAlgebraic`, `Real.irrational_tanh_of_isAlgebraic`,
  `Real.transcendental_rat_sin_of_isAlgebraic`, `Real.irrational_sin_of_isAlgebraic`,
  `Real.sin_ne_zero_of_isAlgebraic`,
  `Real.transcendental_rat_cos_of_isAlgebraic`, `Real.irrational_cos_of_isAlgebraic`,
  `Real.cos_ne_zero_of_isAlgebraic`,
  `Real.transcendental_rat_tan_of_isAlgebraic`, `Real.irrational_tan_of_isAlgebraic`,
  `Real.transcendental_rat_sinh_one`, `Real.transcendental_rat_cosh_one`,
  `Real.transcendental_rat_tanh_one`, `Real.transcendental_rat_sin_one`,
  `Real.transcendental_rat_cos_one`, `Real.transcendental_rat_tan_one`: unconditional transcendence,
  irrationality, and non-vanishing of real hyperbolic and circular functions at nonzero algebraic
  real arguments and at `1 : ℝ`.
- `Real.transcendental_rat_arcsin_of_isAlgebraic`, `Real.irrational_arcsin_of_isAlgebraic`,
  `Real.transcendental_rat_arccos_of_isAlgebraic`, `Real.irrational_arccos_of_isAlgebraic`,
  `Real.transcendental_rat_arctan_of_isAlgebraic`, `Real.irrational_arctan_of_isAlgebraic`:
  transcendence and irrationality of real inverse circular functions at algebraic arguments with
  explicit `Set.Icc (-1 : ℝ) 1` domain guards on `Real.arcsin` and `Real.arccos`.
- `Real.isAlgebraic_rat_log_one`, `Real.isAlgebraic_rat_arcsin_zero`,
  `Real.isAlgebraic_rat_arccos_one`, `Real.isAlgebraic_rat_arctan_zero`,
  `Real.isAlgebraic_rat_arccos_two`: boundary algebraicity and clamping sharpness witnesses.

## References

* Labib Haddad, *Des crit\`eres de transcendance inspir\'es par un texte de Kolberg dat\'e de
  1962*, arXiv:2103.13307 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PrivateBridges

open Polynomial

private lemma isAlgebraic_of_quadratic_root {w b c : ℂ}
    (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c)
    (heq : w ^ 2 + b * w + c = 0) : IsAlgebraic ℚ w := by
  let B : integralClosure ℚ ℂ := ⟨b, hb.isIntegral⟩
  let C₀ : integralClosure ℚ ℂ := ⟨c, hc.isIntegral⟩
  have hw_int : IsIntegral (integralClosure ℚ ℂ) w := by
    refine ⟨X ^ 2 + C B * X + C C₀, ?_, ?_⟩
    · monicity!
    · simpa [B, C₀] using heq
  exact hw_int.trans_isAlgebraic ℚ

end PrivateBridges

section LogarithmValues

namespace TauCeti

/-- Every nonzero element `l` of the `ℚ`-subspace `TauCeti.algebraicLogs` of complex logarithms of
algebraic numbers is transcendental over `ℚ`. -/
theorem transcendental_rat_of_mem_algebraicLogs {l : ℂ} (hl0 : l ≠ 0) (hl : l ∈ algebraicLogs) :
    Transcendental ℚ l :=
  transcendental_of_mem_algebraicLogs hl hl0

end TauCeti

namespace Complex

/-- For every complex number `α` algebraic over `ℚ` with `α ≠ 0` and `α ≠ 1`, the principal
complex logarithm `Complex.log α` is transcendental over `ℚ`. -/
theorem transcendental_rat_log_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hα : IsAlgebraic ℚ α) : Transcendental ℚ (Complex.log α) := by
  refine TauCeti.transcendental_of_mem_algebraicLogs (TauCeti.log_mem_algebraicLogs_iff.mpr hα) ?_
  intro hlog0
  apply hα1
  rw [← Complex.exp_log hα0, hlog0, Complex.exp_zero]

end Complex

namespace Real

/-- For every positive real number `x > 0` algebraic over `ℚ` with `x ≠ 1`, the real natural
logarithm `Real.log x` is transcendental over `ℚ`. -/
theorem transcendental_rat_log_of_isAlgebraic {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    (hx : IsAlgebraic ℚ x) : Transcendental ℚ (Real.log x) := by
  intro hlog
  have hlogC : IsAlgebraic ℚ (Complex.log (x : ℂ)) := by
    rw [← Complex.ofReal_log hx0.le]
    exact hlog.algebraMap (A := ℂ)
  have hxC0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hxC1 : (x : ℂ) ≠ 1 := by
    intro h1
    exact hx1 (Complex.ofReal_injective (by simpa using h1))
  exact Complex.transcendental_rat_log_of_isAlgebraic hxC0 hxC1 (hx.algebraMap (A := ℂ)) hlogC

/-- For every positive real number `x > 0` algebraic over `ℚ` with `x ≠ 1`, the real natural
logarithm `Real.log x` is irrational. -/
theorem irrational_log_of_isAlgebraic {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    (hx : IsAlgebraic ℚ x) : Irrational (Real.log x) :=
  (transcendental_rat_log_of_isAlgebraic hx0 hx1 hx).irrational

/-- For every positive rational number `q > 0` with `q ≠ 1`, the real natural logarithm
`Real.log q` is transcendental over `ℚ`. -/
theorem transcendental_rat_log_ratCast {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Transcendental ℚ (Real.log q) :=
  transcendental_rat_log_of_isAlgebraic (Rat.cast_pos.mpr hq0) (by exact_mod_cast hq1)
    (isAlgebraic_ratCast ℚ q)

/-- For every natural number `n ≥ 2`, the real natural logarithm `Real.log n` is transcendental
over `ℚ`. -/
theorem transcendental_rat_log_natCast {n : ℕ} (hn : 2 ≤ n) :
    Transcendental ℚ (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hn1 : (n : ℝ) ≠ 1 := by
    have h1 : (1 : ℕ) < n := lt_of_lt_of_le (by decide) hn
    exact_mod_cast h1.ne'
  exact transcendental_rat_log_of_isAlgebraic hn0 hn1 (isAlgebraic_natCast n)

/-- The real natural logarithm `Real.log 2` is transcendental over `ℚ`. -/
theorem transcendental_rat_log_two : Transcendental ℚ (Real.log 2) := by
  simpa using transcendental_rat_log_natCast (le_refl 2)

end Real

end LogarithmValues

section CircularHyperbolic

namespace Complex

/-- For every nonzero complex number `α` algebraic over `ℚ`, the hyperbolic sine `Complex.sinh α`
is transcendental over `ℚ`. -/
theorem transcendental_rat_sinh_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.sinh α) := by
  intro hsinh
  have hw_ne : Complex.exp α ≠ 0 := Complex.exp_ne_zero α
  have hquad : Complex.exp α ^ 2 + (-2 * Complex.sinh α) * Complex.exp α + (-1) = 0 := by
    have h2 : 2 * Complex.sinh α = Complex.exp α - (Complex.exp α)⁻¹ := by
      rw [Complex.two_sinh, Complex.exp_neg]
    calc
      Complex.exp α ^ 2 + (-2 * Complex.sinh α) * Complex.exp α + (-1)
          = Complex.exp α ^ 2 - (2 * Complex.sinh α) * Complex.exp α - 1 := by ring
      _ = Complex.exp α ^ 2 - (Complex.exp α - (Complex.exp α)⁻¹) * Complex.exp α - 1 := by rw [h2]
      _ = 0 := by
          rw [sub_mul, inv_mul_cancel₀ hw_ne]
          ring
  have hneg2 : IsAlgebraic ℚ (-2 : ℂ) := (isAlgebraic_natCast 2).neg
  have hb : IsAlgebraic ℚ (-2 * Complex.sinh α) := hneg2.mul hsinh
  exact Complex.transcendental_rat_exp_of_isAlgebraic hα0 hα
    (isAlgebraic_of_quadratic_root hb isAlgebraic_one.neg hquad)

/-- For every nonzero complex number `α` algebraic over `ℚ`, the hyperbolic cosine
`Complex.cosh α` is transcendental over `ℚ`. -/
theorem transcendental_rat_cosh_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.cosh α) := by
  intro hcosh
  have hw_ne : Complex.exp α ≠ 0 := Complex.exp_ne_zero α
  have hquad : Complex.exp α ^ 2 + (-2 * Complex.cosh α) * Complex.exp α + 1 = 0 := by
    have h2 : 2 * Complex.cosh α = Complex.exp α + (Complex.exp α)⁻¹ := by
      rw [Complex.two_cosh, Complex.exp_neg]
    calc
      Complex.exp α ^ 2 + (-2 * Complex.cosh α) * Complex.exp α + 1
          = Complex.exp α ^ 2 - (2 * Complex.cosh α) * Complex.exp α + 1 := by ring
      _ = Complex.exp α ^ 2 - (Complex.exp α + (Complex.exp α)⁻¹) * Complex.exp α + 1 := by rw [h2]
      _ = 0 := by
          rw [add_mul, inv_mul_cancel₀ hw_ne]
          ring
  have hneg2 : IsAlgebraic ℚ (-2 : ℂ) := (isAlgebraic_natCast 2).neg
  have hb : IsAlgebraic ℚ (-2 * Complex.cosh α) := hneg2.mul hcosh
  exact Complex.transcendental_rat_exp_of_isAlgebraic hα0 hα
    (isAlgebraic_of_quadratic_root hb isAlgebraic_one hquad)

/-- For every nonzero complex number `α` algebraic over `ℚ` with `Complex.cosh α ≠ 0`, the
hyperbolic tangent `Complex.tanh α` is transcendental over `ℚ`. -/
theorem transcendental_rat_tanh_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α)
    (hcosh : Complex.cosh α ≠ 0) : Transcendental ℚ (Complex.tanh α) := by
  intro htanh
  have hw_ne : Complex.exp α ≠ 0 := Complex.exp_ne_zero α
  have hrel : Complex.tanh α * Complex.cosh α = Complex.sinh α := by
    rw [Complex.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hcosh]
  have hlin : (1 - Complex.tanh α) * Complex.exp α ^ 2 = 1 + Complex.tanh α := by
    have hmul : 2 * Complex.exp α * (Complex.sinh α - Complex.tanh α * Complex.cosh α) = 0 := by
      rw [hrel, sub_self, mul_zero]
    have hsinh_eq : 2 * Complex.exp α * Complex.sinh α = Complex.exp α ^ 2 - 1 := by
      calc
        2 * Complex.exp α * Complex.sinh α
            = Complex.exp α * (2 * Complex.sinh α) := by ring
        _ = Complex.exp α * (Complex.exp α - (Complex.exp α)⁻¹) := by
            rw [Complex.two_sinh, Complex.exp_neg]
        _ = Complex.exp α ^ 2 - 1 := by
            rw [mul_sub, mul_inv_cancel₀ hw_ne]
            ring
    have hcosh_eq : 2 * Complex.exp α * Complex.cosh α = Complex.exp α ^ 2 + 1 := by
      calc
        2 * Complex.exp α * Complex.cosh α
            = Complex.exp α * (2 * Complex.cosh α) := by ring
        _ = Complex.exp α * (Complex.exp α + (Complex.exp α)⁻¹) := by
            rw [Complex.two_cosh, Complex.exp_neg]
        _ = Complex.exp α ^ 2 + 1 := by
            rw [mul_add, mul_inv_cancel₀ hw_ne]
            ring
    have hexpand :
        2 * Complex.exp α * (Complex.sinh α - Complex.tanh α * Complex.cosh α) =
          (1 - Complex.tanh α) * Complex.exp α ^ 2 - (1 + Complex.tanh α) := by
      calc
        2 * Complex.exp α * (Complex.sinh α - Complex.tanh α * Complex.cosh α)
            = 2 * Complex.exp α * Complex.sinh α -
                Complex.tanh α * (2 * Complex.exp α * Complex.cosh α) := by ring
        _ = (Complex.exp α ^ 2 - 1) - Complex.tanh α * (Complex.exp α ^ 2 + 1) := by
            rw [hsinh_eq, hcosh_eq]
        _ = (1 - Complex.tanh α) * Complex.exp α ^ 2 - (1 + Complex.tanh α) := by ring
    rw [hexpand] at hmul
    exact sub_eq_zero.mp hmul
  have h1sub_ne : 1 - Complex.tanh α ≠ 0 := by
    intro h0
    have ht1 : Complex.tanh α = 1 := (sub_eq_zero.mp h0).symm
    rw [ht1] at hlin
    norm_num at hlin
  have hw2_eq : Complex.exp α ^ 2 = (1 + Complex.tanh α) * (1 - Complex.tanh α)⁻¹ := by
    calc
      Complex.exp α ^ 2 = (1 - Complex.tanh α) * Complex.exp α ^ 2 *
          (1 - Complex.tanh α)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ h1sub_ne, one_mul]
      _ = (1 + Complex.tanh α) * (1 - Complex.tanh α)⁻¹ := by rw [hlin]
  have hw2_alg : IsAlgebraic ℚ (Complex.exp α ^ 2) := by
    rw [hw2_eq]
    exact (isAlgebraic_one.add htanh).mul (isAlgebraic_one.sub htanh).inv
  exact Complex.transcendental_rat_exp_of_isAlgebraic hα0 hα (IsAlgebraic.of_pow two_pos hw2_alg)

/-- For every nonzero complex number `α` algebraic over `ℚ`, the circular sine `Complex.sin α` is
transcendental over `ℚ`. -/
theorem transcendental_rat_sin_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.sin α) := by
  intro hsin
  have hαI0 : α * Complex.I ≠ 0 := mul_ne_zero hα0 Complex.I_ne_zero
  have hαI : IsAlgebraic ℚ (α * Complex.I) := hα.mul (Complex.isIntegral_I ℚ).isAlgebraic
  have hsinh : IsAlgebraic ℚ (Complex.sinh (α * Complex.I)) := by
    rw [Complex.sinh_mul_I]
    exact hsin.mul (Complex.isIntegral_I ℚ).isAlgebraic
  exact transcendental_rat_sinh_of_isAlgebraic hαI0 hαI hsinh

/-- For every nonzero complex number `α` algebraic over `ℚ`, the circular cosine `Complex.cos α` is
transcendental over `ℚ`. -/
theorem transcendental_rat_cos_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.cos α) := by
  have hαI0 : α * Complex.I ≠ 0 := mul_ne_zero hα0 Complex.I_ne_zero
  have hαI : IsAlgebraic ℚ (α * Complex.I) := hα.mul (Complex.isIntegral_I ℚ).isAlgebraic
  rw [← Complex.cosh_mul_I]
  exact transcendental_rat_cosh_of_isAlgebraic hαI0 hαI

/-- For every nonzero complex number `α` algebraic over `ℚ` with `Complex.cos α ≠ 0`, the circular
tangent `Complex.tan α` is transcendental over `ℚ`. -/
theorem transcendental_rat_tan_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α)
    (hcos : Complex.cos α ≠ 0) : Transcendental ℚ (Complex.tan α) := by
  intro htan
  have hαI0 : α * Complex.I ≠ 0 := mul_ne_zero hα0 Complex.I_ne_zero
  have hαI : IsAlgebraic ℚ (α * Complex.I) := hα.mul (Complex.isIntegral_I ℚ).isAlgebraic
  have hcosh : Complex.cosh (α * Complex.I) ≠ 0 := by
    rwa [Complex.cosh_mul_I]
  have htanh : IsAlgebraic ℚ (Complex.tanh (α * Complex.I)) := by
    rw [Complex.tanh_mul_I]
    exact htan.mul (Complex.isIntegral_I ℚ).isAlgebraic
  exact transcendental_rat_tanh_of_isAlgebraic hαI0 hαI hcosh htanh

end Complex

namespace Real

/-- For every nonzero real number `x` algebraic over `ℚ`, the hyperbolic sine `Real.sinh x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_sinh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.sinh x) := by
  intro h
  have hC : IsAlgebraic ℚ (Complex.sinh (x : ℂ)) := by
    rw [← Complex.ofReal_sinh]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_sinh_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.sinh x` is irrational. -/
theorem irrational_sinh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.sinh x) :=
  (transcendental_rat_sinh_of_isAlgebraic hx0 hx).irrational

/-- For every nonzero real number `x` algebraic over `ℚ`, the hyperbolic cosine `Real.cosh x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_cosh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.cosh x) := by
  intro h
  have hC : IsAlgebraic ℚ (Complex.cosh (x : ℂ)) := by
    rw [← Complex.ofReal_cosh]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_cosh_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.cosh x` is irrational. -/
theorem irrational_cosh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.cosh x) :=
  (transcendental_rat_cosh_of_isAlgebraic hx0 hx).irrational

/-- For every nonzero real number `x` algebraic over `ℚ`, the hyperbolic tangent `Real.tanh x` is
transcendental over `ℚ` (with no auxiliary non-vanishing hypothesis needed since
`Real.cosh x > 0`). -/
theorem transcendental_rat_tanh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.tanh x) := by
  intro h
  have hcoshC : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have hC : IsAlgebraic ℚ (Complex.tanh (x : ℂ)) := by
    rw [← Complex.ofReal_tanh]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_tanh_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hcoshC hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.tanh x` is irrational. -/
theorem irrational_tanh_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.tanh x) :=
  (transcendental_rat_tanh_of_isAlgebraic hx0 hx).irrational

/-- For every nonzero real number `x` algebraic over `ℚ`, the circular sine `Real.sin x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_sin_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.sin x) := by
  intro h
  have hC : IsAlgebraic ℚ (Complex.sin (x : ℂ)) := by
    rw [← Complex.ofReal_sin]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_sin_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.sin x` is irrational. -/
theorem irrational_sin_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.sin x) :=
  (transcendental_rat_sin_of_isAlgebraic hx0 hx).irrational

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.sin x ≠ 0`. -/
theorem sin_ne_zero_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Real.sin x ≠ 0 :=
  (transcendental_rat_sin_of_isAlgebraic hx0 hx).ne_zero

/-- For every nonzero real number `x` algebraic over `ℚ`, the circular cosine `Real.cos x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_cos_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.cos x) := by
  intro h
  have hC : IsAlgebraic ℚ (Complex.cos (x : ℂ)) := by
    rw [← Complex.ofReal_cos]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_cos_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.cos x` is irrational. -/
theorem irrational_cos_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.cos x) :=
  (transcendental_rat_cos_of_isAlgebraic hx0 hx).irrational

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.cos x ≠ 0`. -/
theorem cos_ne_zero_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Real.cos x ≠ 0 :=
  (transcendental_rat_cos_of_isAlgebraic hx0 hx).ne_zero

/-- For every nonzero real number `x` algebraic over `ℚ`, the circular tangent `Real.tan x` is
transcendental over `ℚ` (with no auxiliary non-vanishing hypothesis needed on `Real.cos x`). -/
theorem transcendental_rat_tan_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.tan x) := by
  intro h
  have hcosC : Complex.cos (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (cos_ne_zero_of_isAlgebraic hx0 hx)
  have hC : IsAlgebraic ℚ (Complex.tan (x : ℂ)) := by
    rw [← Complex.ofReal_tan]
    exact h.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_tan_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hcosC hC

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.tan x` is irrational. -/
theorem irrational_tan_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.tan x) :=
  (transcendental_rat_tan_of_isAlgebraic hx0 hx).irrational

/-- The hyperbolic sine `Real.sinh 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_sinh_one : Transcendental ℚ (Real.sinh 1) :=
  transcendental_rat_sinh_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The hyperbolic cosine `Real.cosh 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_cosh_one : Transcendental ℚ (Real.cosh 1) :=
  transcendental_rat_cosh_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The hyperbolic tangent `Real.tanh 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_tanh_one : Transcendental ℚ (Real.tanh 1) :=
  transcendental_rat_tanh_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The circular sine `Real.sin 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_sin_one : Transcendental ℚ (Real.sin 1) :=
  transcendental_rat_sin_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The circular cosine `Real.cos 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_cos_one : Transcendental ℚ (Real.cos 1) :=
  transcendental_rat_cos_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The circular tangent `Real.tan 1` is transcendental over `ℚ`. -/
theorem transcendental_rat_tan_one : Transcendental ℚ (Real.tan 1) :=
  transcendental_rat_tan_of_isAlgebraic one_ne_zero isAlgebraic_one

end Real

end CircularHyperbolic

section InverseCircularAndGuards

namespace Real

/-- For every algebraic real number `x ∈ Set.Icc (-1 : ℝ) 1` with `x ≠ 0`, `Real.arcsin x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_arcsin_of_isAlgebraic {x : ℝ} (hx_mem : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) : Transcendental ℚ (Real.arcsin x) := by
  intro harcsin
  have hy0 : Real.arcsin x ≠ 0 := by
    intro h0
    exact hx0 (by rw [← Real.sin_arcsin hx_mem.1 hx_mem.2, h0, Real.sin_zero])
  have hsin : Transcendental ℚ (Real.sin (Real.arcsin x)) :=
    transcendental_rat_sin_of_isAlgebraic hy0 harcsin
  rw [Real.sin_arcsin hx_mem.1 hx_mem.2] at hsin
  exact hsin hx

/-- For every algebraic real number `x ∈ Set.Icc (-1 : ℝ) 1` with `x ≠ 0`, `Real.arcsin x` is
irrational. -/
theorem irrational_arcsin_of_isAlgebraic {x : ℝ} (hx_mem : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) : Irrational (Real.arcsin x) :=
  (transcendental_rat_arcsin_of_isAlgebraic hx_mem hx0 hx).irrational

/-- For every algebraic real number `x ∈ Set.Icc (-1 : ℝ) 1` with `x ≠ 1`, `Real.arccos x` is
transcendental over `ℚ`. -/
theorem transcendental_rat_arccos_of_isAlgebraic {x : ℝ} (hx_mem : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx1 : x ≠ 1) (hx : IsAlgebraic ℚ x) : Transcendental ℚ (Real.arccos x) := by
  intro harccos
  have hy0 : Real.arccos x ≠ 0 := by
    intro h0
    exact hx1 (by rw [← Real.cos_arccos hx_mem.1 hx_mem.2, h0, Real.cos_zero])
  have hcos : Transcendental ℚ (Real.cos (Real.arccos x)) :=
    transcendental_rat_cos_of_isAlgebraic hy0 harccos
  rw [Real.cos_arccos hx_mem.1 hx_mem.2] at hcos
  exact hcos hx

/-- For every algebraic real number `x ∈ Set.Icc (-1 : ℝ) 1` with `x ≠ 1`, `Real.arccos x` is
irrational. -/
theorem irrational_arccos_of_isAlgebraic {x : ℝ} (hx_mem : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx1 : x ≠ 1) (hx : IsAlgebraic ℚ x) : Irrational (Real.arccos x) :=
  (transcendental_rat_arccos_of_isAlgebraic hx_mem hx1 hx).irrational

/-- For every nonzero algebraic real number `x ≠ 0`, `Real.arctan x` is transcendental over `ℚ`. -/
theorem transcendental_rat_arctan_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.arctan x) := by
  intro harctan
  have hy0 : Real.arctan x ≠ 0 := by
    intro h0
    exact hx0 (by rw [← Real.tan_arctan x, h0, Real.tan_zero])
  have htan : Transcendental ℚ (Real.tan (Real.arctan x)) :=
    transcendental_rat_tan_of_isAlgebraic hy0 harctan
  rw [Real.tan_arctan x] at htan
  exact htan hx

/-- For every nonzero algebraic real number `x ≠ 0`, `Real.arctan x` is irrational. -/
theorem irrational_arctan_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.arctan x) :=
  (transcendental_rat_arctan_of_isAlgebraic hx0 hx).irrational

/-- Boundary sharpness witness for `Real.transcendental_rat_log_of_isAlgebraic`: at `x = 1`,
`Real.log 1 = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_log_one : IsAlgebraic ℚ (Real.log 1) := by
  rw [Real.log_one]
  exact isAlgebraic_zero

/-- Boundary sharpness witness for `Real.transcendental_rat_arcsin_of_isAlgebraic`: at `x = 0`,
`Real.arcsin 0 = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_arcsin_zero : IsAlgebraic ℚ (Real.arcsin 0) := by
  rw [Real.arcsin_zero]
  exact isAlgebraic_zero

/-- Boundary sharpness witness for `Real.transcendental_rat_arccos_of_isAlgebraic`: at `x = 1`,
`Real.arccos 1 = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_arccos_one : IsAlgebraic ℚ (Real.arccos 1) := by
  rw [Real.arccos_one]
  exact isAlgebraic_zero

/-- Boundary sharpness witness for `Real.transcendental_rat_arctan_of_isAlgebraic`: at `x = 0`,
`Real.arctan 0 = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_arctan_zero : IsAlgebraic ℚ (Real.arctan 0) := by
  rw [Real.arctan_zero]
  exact isAlgebraic_zero

/-- Domain-guard sharpness witness for `Real.transcendental_rat_arccos_of_isAlgebraic`: outside
`Set.Icc (-1 : ℝ) 1`, Mathlib clamps `Real.arccos` to `0` on `(1, ∞)`, so `Real.arccos 2 = 0` is
algebraic over `ℚ` even though `2 : ℝ` is algebraic and `2 ≠ 1`. -/
theorem isAlgebraic_rat_arccos_two : IsAlgebraic ℚ (Real.arccos 2) := by
  rw [Real.arccos_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact isAlgebraic_zero

end Real

end InverseCircularAndGuards

section ExponentialValues

/-- Over any ring `A` that is a `ℚ`-algebra, an element `x : A` is algebraic over `ℤ` if and only
if it is algebraic over `ℚ`. -/
theorem isAlgebraic_int_iff_isAlgebraic_rat {A : Type*} [Ring A] [Algebra ℚ A] {x : A} :
    IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  rw [← not_iff_not]
  exact Algebra.IsAlgebraic.transcendental_iff ℤ ℚ

/-- Over any ring `A` that is a `ℚ`-algebra, an element `x : A` is transcendental over `ℤ` if and
only if it is transcendental over `ℚ`. -/
theorem transcendental_int_iff_transcendental_rat {A : Type*} [Ring A] [Algebra ℚ A] {x : A} :
    Transcendental ℤ x ↔ Transcendental ℚ x := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact Algebra.IsAlgebraic.transcendental_iff ℤ ℚ

namespace Complex

/-- For every nonzero rational number `q : ℚ`, `Complex.exp (q : ℂ)` is transcendental over `ℚ`. -/
theorem transcendental_rat_exp_ratCast {q : ℚ} (hq : q ≠ 0) :
    Transcendental ℚ (Complex.exp (q : ℂ)) :=
  Complex.transcendental_rat_exp_of_isAlgebraic (Rat.cast_ne_zero.mpr hq) (isAlgebraic_ratCast ℚ q)

/-- For every nonzero complex number `α` algebraic over `ℚ` and integers `a, b : ℤ` not both zero,
`(a : ℂ) * Complex.exp α + b ≠ 0`. -/
theorem intCast_mul_exp_add_intCast_ne_zero_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : ℂ) * Complex.exp α + (b : ℂ) ≠ 0 := by
  intro heq
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    rw [ha, Int.cast_zero, zero_mul, zero_add] at heq
    exact Int.cast_ne_zero.mpr hb heq
  · have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hexp_eq : Complex.exp α = -(b : ℂ) * (a : ℂ)⁻¹ := by
      apply mul_left_cancel₀ haC
      calc (a : ℂ) * Complex.exp α
        _ = -(b : ℂ) := eq_neg_of_add_eq_zero_left heq
        _ = -(b : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹) := by rw [mul_inv_cancel₀ haC, mul_one]
        _ = (a : ℂ) * (-(b : ℂ) * (a : ℂ)⁻¹) := by ring
    have halg : IsAlgebraic ℚ (Complex.exp α) :=
      hexp_eq ▸ (isAlgebraic_intCast b).neg.mul (isAlgebraic_intCast a).inv
    exact Complex.transcendental_rat_exp_of_isAlgebraic hα0 hα halg

/-- For every nonzero complex number `α` algebraic over `ℚ`, `Complex.exp α + 1 ≠ 0`. -/
theorem exp_add_one_ne_zero_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Complex.exp α + 1 ≠ 0 := by
  simpa using intCast_mul_exp_add_intCast_ne_zero_of_isAlgebraic hα0 hα
    (a := 1) (b := 1) (Or.inl one_ne_zero)

/-- Lindemann's theorem for `iπ`: `Complex.I * Real.pi` is transcendental over `ℚ`. -/
theorem transcendental_rat_I_mul_pi : Transcendental ℚ (Complex.I * Real.pi) := by
  intro halg
  have hne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
    rw [mul_comm, Complex.exp_pi_mul_I, neg_add_cancel]
  exact exp_add_one_ne_zero_of_isAlgebraic hne halg hexp

end Complex

namespace Real

/-- For every nonzero rational number `q : ℚ`, `Real.exp (q : ℝ)` is transcendental over `ℚ`. -/
theorem transcendental_rat_exp_ratCast {q : ℚ} (hq : q ≠ 0) :
    Transcendental ℚ (Real.exp (q : ℝ)) :=
  Real.transcendental_rat_exp_of_isAlgebraic (Rat.cast_ne_zero.mpr hq) (isAlgebraic_ratCast ℚ q)

/-- For every nonzero real number `x` algebraic over `ℚ`, `Real.exp x` is irrational. -/
theorem irrational_exp_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Irrational (Real.exp x) :=
  (Real.transcendental_rat_exp_of_isAlgebraic hx0 hx).irrational

/-- Euler's number `Real.exp 1` is irrational. -/
theorem irrational_exp_one : Irrational (Real.exp 1) :=
  Real.transcendental_rat_exp_one.irrational

/-- For every nonzero rational number `q : ℚ`, `Real.exp (q : ℝ)` is irrational. -/
theorem irrational_exp_ratCast {q : ℚ} (hq : q ≠ 0) : Irrational (Real.exp (q : ℝ)) :=
  (Real.transcendental_rat_exp_ratCast hq).irrational

end Real

end ExponentialValues
