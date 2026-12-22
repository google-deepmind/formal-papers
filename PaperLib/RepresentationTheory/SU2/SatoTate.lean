module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.RepresentationTheory.SU2.Weyl.Integration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Second-Kind Chebyshev Orthogonality, the Sato–Tate Law, and Catalan Moments on `SU(2)`

Under the trace map `g ↦ tr(g) ∈ [-2, 2]` (and half-trace `g ↦ tr(g) / 2 ∈ [-1, 1]`), the Weyl
integration density `(2π)⁻¹ · 4 sin² θ dθ` on the closed Weyl chamber `[0, π]` of `SU(2)`
transforms via `t = 2 cos θ` (`x = cos θ`) into the Wigner–Sato–Tate semicircular density
`(2π)⁻¹ √(4 - t²) dt` on `[-2, 2]` (`(2 / π) √(1 - x²) dx` on `[-1, 1]`).

This module establishes:
1. Semicircular trigonometric changes of variables on `[-1, 1]` and `[-2, 2]` for real-,
   complex-, and Banach-space-valued continuous integrands, together with the `L²`-orthonormality
   of the Chebyshev polynomials `U_n` of the second kind (and rescaled Chebyshev polynomials `S_n`)
   against the semicircular weight (`Polynomial.Chebyshev`).
2. The Sato–Tate semicircular integration formulas on `SU(2)` over `[-2, 2]` and `[-1, 1]` for
   complex- and real-valued continuous functions of the trace, and unit total mass of both
   semicircular densities (`TauCeti.SU2`).
3. Ballot multiplicities `b(n, k)`, strict unimodality of binomial coefficients below the median,
   non-truncating integer subtraction and positivity for `2k ≤ n`, the Catalan diagonal identity
   `b(2m, m) = C_m`, the Schur–Weyl ballot character expansion of `(tr g)^n`, and the Catalan
   number formulas for the Haar trace moments of `SU(2)` and semicircular moments (`TauCeti.SU2`).

## Main declarations

* `Polynomial.Chebyshev.integral_sqrt_one_sub_sq_smul_eq_integral_cos`: Banach-space semicircular
  change of variables on `[-1, 1]`.
* `Polynomial.Chebyshev.integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq`,
  `Polynomial.Chebyshev.integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq_complex`:
  real and complex semicircular changes of variables on `[-1, 1]`.
* `Polynomial.Chebyshev.integral_sqrt_four_sub_sq_smul_eq_integral_two_mul_cos`,
  `Polynomial.Chebyshev.integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos_real`,
  `Polynomial.Chebyshev.integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos`:
  Banach-space, real, and complex scaled semicircular changes of variables on `[-2, 2]`.
* `Polynomial.Chebyshev.two_div_pi_mul_integral_eval_U_real_mul_sqrt_one_sub_sq`,
  `Polynomial.Chebyshev.integral_eval_U_real_mul_sqrt_one_sub_sq`,
  `Polynomial.Chebyshev.integral_eval_U_real_sqrt_one_sub_sq`,
  `Polynomial.Chebyshev.one_div_two_pi_mul_integral_eval_S_real_mul_sqrt_four_sub_sq`:
  orthonormality and mean zero of second-kind Chebyshev polynomials `U_n` on `[-1, 1]` and
  Vieta–Fibonacci polynomials `S_n` on `[-2, 2]`.
* `TauCeti.SU2.sato_tate_integration_formula_two`,
  `TauCeti.SU2.sato_tate_integration_formula_one`,
  `TauCeti.SU2.sato_tate_integration_formula_two_real`,
  `TauCeti.SU2.sato_tate_integration_formula_one_real`:
  Sato–Tate semicircular integration formulas on `SU(2)` over `[-2, 2]` and `[-1, 1]`.
* `TauCeti.SU2.one_div_two_pi_mul_integral_sqrt_four_sub_sq`,
  `TauCeti.SU2.two_div_pi_mul_integral_sqrt_one_sub_sq`,
  `TauCeti.SU2.integral_sqrt_four_sub_sq`:
  unit total mass and unnormalized area of the semicircular densities.
* `TauCeti.SU2.ballotMultiplicity`, `TauCeti.SU2.choose_pred_lt_choose`,
  `TauCeti.SU2.ballotMultiplicity_pos`, `TauCeti.SU2.intCast_ballotMultiplicity`,
  `TauCeti.SU2.ballotMultiplicity_two_mul_self`:
  ballot multiplicities, strict binomial growth for `2k ≤ n`, positivity, exact integer form,
  and Catalan central diagonal.
* `TauCeti.SU2.trace_pow_eq_sum_ballotMultiplicity`:
  expansion of `(tr g)^n` in the symmetric-power characters `χ_{n - 2k}` on `SU(2)`.
* `TauCeti.SU2.integral_trace_pow`, `TauCeti.SU2.integral_trace_pow_two_mul`,
  `TauCeti.SU2.integral_trace_pow_two_mul_add_one`,
  `TauCeti.SU2.one_div_two_pi_mul_integral_pow_two_mul_sqrt_four_sub_sq`,
  `TauCeti.SU2.two_div_pi_mul_integral_pow_two_mul_sqrt_one_sub_sq`:
  Catalan Haar trace moments of `SU(2)` and semicircular moments on `[-2, 2]` and `[-1, 1]`.

## References

* Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling,
  *Solving one-body ensemble N-representability problems with spin*, arXiv:2412.01805 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace Polynomial.Chebyshev

/-! ### Semicircular trigonometric changes of variables -/

/-- **Semicircular trigonometric change of variables on `[-1, 1]`** for a continuous vector-valued
integrand: substituting `x = cos θ` over `[0, π]` transforms the semicircular height
`√(1 - x²) dx` into `sin² θ dθ` without endpoint derivative singularities. -/
theorem integral_sqrt_one_sub_sq_smul_eq_integral_cos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} (hh : Continuous h) :
    (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) • h x) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ ^ 2) • h (Real.cos θ) := by
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (a := Real.pi) (b := 0) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun x ↦ Real.sqrt (1 - x ^ 2) • h x)
    (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (by fun_prop)
    (by fun_prop)
  simp only [Real.cos_pi, Real.cos_zero, Function.comp_apply] at hsub
  rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_nonneg] at hθ
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin]
  rw [hsq, neg_smul, neg_neg, smul_smul, sq]

/-- **Semicircular trigonometric change of variables on `[-1, 1]`** for a continuous real-valued
function `h : ℝ → ℝ`: `∫_{-1}^1 h(x) √(1 - x²) dx = ∫_0^π h(cos θ) sin² θ dθ`. -/
theorem integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ x in (-1 : ℝ)..1, h x * Real.sqrt (1 - x ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ ^ 2 := by
  simpa only [smul_eq_mul, mul_comm] using integral_sqrt_one_sub_sq_smul_eq_integral_cos hh

/-- **Semicircular trigonometric change of variables on `[-1, 1]`** for a continuous complex-valued
function `F : ℝ → ℂ`: `∫_{-1}^1 F(x) √(1 - x²) dx = ∫_0^π F(cos θ) sin² θ dθ`. -/
theorem integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq_complex {F : ℝ → ℂ}
    (hF : Continuous F) :
    (∫ x in (-1 : ℝ)..1, F x * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.real_smul, mul_comm] using integral_sqrt_one_sub_sq_smul_eq_integral_cos hF

/-- **Scaled semicircular trigonometric change of variables on `[-2, 2]`** for a continuous
vector-valued integrand: substituting `t = 2 cos θ` over `[0, π]` transforms `√(4 - t²) dt`
into `4 sin² θ dθ`. -/
theorem integral_sqrt_four_sub_sq_smul_eq_integral_two_mul_cos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hF : Continuous F) :
    (∫ t in (-2 : ℝ)..2, Real.sqrt (4 - t ^ 2) • F t) =
      ∫ θ in (0 : ℝ)..Real.pi, (4 * Real.sin θ ^ 2) • F (2 * Real.cos θ) := by
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (a := Real.pi) (b := 0) (f := fun θ ↦ 2 * Real.cos θ) (f' := fun θ ↦ -(2 * Real.sin θ))
    (g := fun t ↦ Real.sqrt (4 - t ^ 2) • F t)
    (fun θ _ ↦ by simpa only [mul_neg] using (Real.hasDerivAt_cos θ).const_mul 2)
    (by fun_prop)
    (by fun_prop)
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one, Function.comp_apply] at hsub
  rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_nonneg] at hθ
  have hsin : 0 ≤ 2 * Real.sin θ := mul_nonneg zero_le_two (Real.sin_nonneg_of_mem_Icc hθ)
  have hsq : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      linear_combination -4 * Real.sin_sq_add_cos_sq θ
    rw [h4, Real.sqrt_sq hsin]
  have hfour : (2 * Real.sin θ) * (2 * Real.sin θ) = 4 * Real.sin θ ^ 2 := by ring
  rw [hsq, neg_smul, neg_neg, smul_smul, hfour]

/-- **Scaled semicircular trigonometric change of variables on `[-2, 2]`** for a continuous
real-valued function `h : ℝ → ℝ`:
`∫_{-2}^2 h(t) √(4 - t²) dt = ∫_0^π h(2 cos θ) · 4 sin² θ dθ`. -/
theorem integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos_real {h : ℝ → ℝ}
    (hh : Continuous h) :
    (∫ t in (-2 : ℝ)..2, h t * Real.sqrt (4 - t ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * (4 * Real.sin θ ^ 2) := by
  simpa only [smul_eq_mul, mul_comm] using integral_sqrt_four_sub_sq_smul_eq_integral_two_mul_cos hh

/-- **Scaled semicircular trigonometric change of variables on `[-2, 2]`** for a continuous
complex-valued function `F : ℝ → ℂ`:
`∫_{-2}^2 F(t) √(4 - t²) dt = ∫_0^π F(2 cos θ) · 4 sin² θ dθ`. -/
theorem integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ t in (-2 : ℝ)..2, F t * ((Real.sqrt (4 - t ^ 2) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.real_smul, mul_comm] using
    integral_sqrt_four_sub_sq_smul_eq_integral_two_mul_cos hF

/-! ### Orthonormality of second-kind Chebyshev polynomials -/

/-- **Orthonormality of the Chebyshev polynomials `U_n` of the second kind** on `[-1, 1]` against
the normalized semicircular weight `(2 / π) √(1 - x²) dx`:
`(2 / π) ∫_{-1}^1 U_m(x) U_n(x) √(1 - x²) dx = δ_{mn}`. -/
theorem two_div_pi_mul_integral_eval_U_real_mul_sqrt_one_sub_sq (m n : ℕ) :
    (2 / Real.pi) *
        (∫ x in (-1 : ℝ)..1,
          (Polynomial.Chebyshev.U ℝ m).eval x * (Polynomial.Chebyshev.U ℝ n).eval x *
            Real.sqrt (1 - x ^ 2)) =
      if m = n then 1 else 0 := by
  rw [integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq
    (h := fun x ↦ (Polynomial.Chebyshev.U ℝ m).eval x * (Polynomial.Chebyshev.U ℝ n).eval x)
    (by fun_prop)]
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.U ℝ m).eval (Real.cos θ) *
          (Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hm := Polynomial.Chebyshev.U_real_cos θ m
    have hn := Polynomial.Chebyshev.U_real_cos θ n
    push_cast at hm hn
    calc
      (Polynomial.Chebyshev.U ℝ m).eval (Real.cos θ) *
          (Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ ^ 2
        = ((Polynomial.Chebyshev.U ℝ m).eval (Real.cos θ) * Real.sin θ) *
            ((Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ) := by ring
      _ = Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by rw [hm, hn]
  rw [hcongr]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

/-- **Unnormalized semicircular inner product of second-kind Chebyshev polynomials**:
`∫_{-1}^1 U_m(x) U_n(x) √(1 - x²) dx = (π / 2) δ_{mn}`. -/
theorem integral_eval_U_real_mul_sqrt_one_sub_sq (m n : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ m).eval x * (Polynomial.Chebyshev.U ℝ n).eval x *
        Real.sqrt (1 - x ^ 2)) =
      if m = n then Real.pi / 2 else 0 := by
  have h := two_div_pi_mul_integral_eval_U_real_mul_sqrt_one_sub_sq m n
  have hpi : (2 : ℝ) / Real.pi ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
  apply mul_left_cancel₀ hpi
  rw [h]
  split_ifs
  · field_simp [Real.pi_ne_zero]
  · ring

/-- **Semicircular integral of a single second-kind Chebyshev polynomial `U_n`**:
`∫_{-1}^1 U_n(x) √(1 - x²) dx = π / 2` if `n = 0` and `0` otherwise. -/
theorem integral_eval_U_real_sqrt_one_sub_sq (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.U ℝ n).eval x * Real.sqrt (1 - x ^ 2)) =
      if n = 0 then Real.pi / 2 else 0 := by
  have h := integral_eval_U_real_mul_sqrt_one_sub_sq n 0
  simpa only [Nat.cast_zero, U_zero, Polynomial.eval_one, mul_one] using h

/-- **Orthonormality of the rescaled second-kind Chebyshev polynomials `S_n`** on `[-2, 2]` against
the Sato–Tate semicircular density `(2π)⁻¹ √(4 - t²) dt`:
`(2π)⁻¹ ∫_{-2}^2 S_m(t) S_n(t) √(4 - t²) dt = δ_{mn}`. -/
theorem one_div_two_pi_mul_integral_eval_S_real_mul_sqrt_four_sub_sq (m n : ℕ) :
    (1 / (2 * Real.pi)) *
        (∫ t in (-2 : ℝ)..2,
          (Polynomial.Chebyshev.S ℝ m).eval t * (Polynomial.Chebyshev.S ℝ n).eval t *
            Real.sqrt (4 - t ^ 2)) =
      if m = n then 1 else 0 := by
  rw [integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos_real
    (h := fun t ↦ (Polynomial.Chebyshev.S ℝ m).eval t * (Polynomial.Chebyshev.S ℝ n).eval t)
    (by fun_prop)]
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) *
          (Polynomial.Chebyshev.S ℝ n).eval (2 * Real.cos θ) * (4 * Real.sin θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hm := Polynomial.Chebyshev.S_two_mul_real_cos θ m
    have hn := Polynomial.Chebyshev.S_two_mul_real_cos θ n
    push_cast at hm hn
    calc
      (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) *
          (Polynomial.Chebyshev.S ℝ n).eval (2 * Real.cos θ) * (4 * Real.sin θ ^ 2)
        = 4 * (((Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) * Real.sin θ) *
            ((Polynomial.Chebyshev.S ℝ n).eval (2 * Real.cos θ) * Real.sin θ)) := by ring
      _ = 4 * (Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) := by rw [hm, hn]
  have hnorm : ∀ I : ℝ, (1 / (2 * Real.pi)) * (4 * I) = (2 / Real.pi) * I := fun I ↦ by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hcongr, hnorm]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

end Polynomial.Chebyshev

namespace TauCeti

namespace SU2

/-! ### The Sato–Tate semicircular integration formula on `SU(2)` -/

private theorem continuous_trace_re :
    Continuous fun g : SU2 ↦ (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re :=
  Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtypeVal)

private theorem trace_eq_ofReal_re (g : SU2) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re : ℝ) : ℂ) := by
  have h := isSelfAdjoint_trace g
  rw [isSelfAdjoint_iff, Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

private theorem trace_re_conj (u g : SU2) :
    (Matrix.trace ((u * g * u⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)).re =
      (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re :=
  congrArg Complex.re (trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩)).symm

private theorem trace_torusExp_re (θ : ℝ) :
    (Matrix.trace ((torusExp θ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * Real.cos θ := by
  rw [trace_torusExp]
  have hcast : (2 : ℂ) * (Real.cos θ : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- **Sato–Tate semicircular integration formula on `[-2, 2]` for `SU(2)`.** For every continuous
function `F : ℝ → ℂ`, integrating `g ↦ F(Re(tr g))` against the normalized Haar probability
measure on `SU(2)` equals `(2π)⁻¹ ∫_{-2}^2 F(t) √(4 - t²) dt`. -/
theorem sato_tate_integration_formula_two {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ g : SU2, F (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re ∂haarProb SU2) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (-2 : ℝ)..2, F t * ((Real.sqrt (4 - t ^ 2) : ℝ) : ℂ) := by
  rw [weyl_integration_formula (f := fun g ↦ F (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re)
    (hF.comp continuous_trace_re) (fun u g ↦ by rw [trace_re_conj]),
    Polynomial.Chebyshev.integral_mul_sqrt_four_sub_sq_eq_integral_two_mul_cos hF]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [trace_torusExp_re]

/-- **Sato–Tate semicircular integration formula on `[-1, 1]` for `SU(2)`.** For every continuous
function `F : ℝ → ℂ`, integrating `g ↦ F(Re(tr g) / 2)` against the normalized Haar probability
measure on `SU(2)` equals `(2 / π) ∫_{-1}^1 F(x) √(1 - x²) dx`. -/
theorem sato_tate_integration_formula_one {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ g : SU2, F ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ∂haarProb SU2) =
      (2 / Real.pi : ℂ) *
        ∫ x in (-1 : ℝ)..1, F x * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
  rw [weyl_integration_formula
    (f := fun g ↦ F ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2))
    (hF.comp (continuous_trace_re.div_const 2)) (fun u g ↦ by rw [trace_re_conj]),
    Polynomial.Chebyshev.integral_mul_sqrt_one_sub_sq_eq_integral_cos_mul_sin_sq_complex hF]
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi,
        F ((Matrix.trace ((torusExp θ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) *
          ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)) =
      (4 : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        F (Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [trace_torusExp_re, mul_div_cancel_left₀ _ two_ne_zero]
    push_cast
    ring
  rw [hcongr, ← mul_assoc]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- **Real-valued Sato–Tate semicircular integration formula on `[-2, 2]` for `SU(2)`.** For every
continuous function `F : ℝ → ℝ`,
`∫_{SU(2)} F(Re(tr g)) dμ(g) = (2π)⁻¹ ∫_{-2}^2 F(t) √(4 - t²) dt`. -/
theorem sato_tate_integration_formula_two_real {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ g : SU2, F (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re ∂haarProb SU2) =
      (1 / (2 * Real.pi)) * ∫ t in (-2 : ℝ)..2, F t * Real.sqrt (4 - t ^ 2) := by
  have hc := sato_tate_integration_formula_two (F := fun t ↦ ((F t : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hF)
  have hlhs : (∫ g : SU2, ((F (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re : ℝ) : ℂ)
      ∂haarProb SU2) =
      ((∫ g : SU2, F (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re ∂haarProb SU2 : ℝ) : ℂ) :=
    integral_ofReal
  have hrhs : (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (-2 : ℝ)..2, ((F t : ℝ) : ℂ) * ((Real.sqrt (4 - t ^ 2) : ℝ) : ℂ)) =
      (((1 / (2 * Real.pi)) * ∫ t in (-2 : ℝ)..2, F t * Real.sqrt (4 - t ^ 2) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal]
    push_cast
    ring
  rw [hlhs, hrhs] at hc
  exact Complex.ofReal_injective hc

/-- **Real-valued Sato–Tate semicircular integration formula on `[-1, 1]` for `SU(2)`.** For every
continuous function `F : ℝ → ℝ`,
`∫_{SU(2)} F(Re(tr g) / 2) dμ(g) = (2 / π) ∫_{-1}^1 F(x) √(1 - x²) dx`. -/
theorem sato_tate_integration_formula_one_real {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ g : SU2, F ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ∂haarProb SU2) =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, F x * Real.sqrt (1 - x ^ 2) := by
  have hc := sato_tate_integration_formula_one (F := fun x ↦ ((F x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hF)
  have hlhs : (∫ g : SU2, ((F ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) : ℝ) : ℂ)
      ∂haarProb SU2) =
      ((∫ g : SU2, F ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)
        ∂haarProb SU2 : ℝ) : ℂ) :=
    integral_ofReal
  have hrhs : (2 / Real.pi : ℂ) *
      (∫ x in (-1 : ℝ)..1, ((F x : ℝ) : ℂ) * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) =
      (((2 / Real.pi) * ∫ x in (-1 : ℝ)..1, F x * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal]
    push_cast
    ring
  rw [hlhs, hrhs] at hc
  exact Complex.ofReal_injective hc

/-- **Unit total mass of the Sato–Tate semicircular density on `[-2, 2]`:**
`(2π)⁻¹ ∫_{-2}^2 √(4 - t²) dt = 1`. -/
theorem one_div_two_pi_mul_integral_sqrt_four_sub_sq :
    (1 / (2 * Real.pi)) * (∫ t in (-2 : ℝ)..2, Real.sqrt (4 - t ^ 2)) = 1 := by
  have h := sato_tate_integration_formula_two_real (F := fun _ ↦ (1 : ℝ)) continuous_const
  simpa using h.symm

/-- **Unit total mass of the semicircular density on `[-1, 1]`:**
`(2 / π) ∫_{-1}^1 √(1 - x²) dx = 1`. -/
theorem two_div_pi_mul_integral_sqrt_one_sub_sq :
    (2 / Real.pi) * (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = 1 := by
  have h := sato_tate_integration_formula_one_real (F := fun _ ↦ (1 : ℝ)) continuous_const
  simpa using h.symm

/-- **Unnormalized area of the radius-`2` semicircle:** `∫_{-2}^2 √(4 - t²) dt = 2π`. -/
theorem integral_sqrt_four_sub_sq :
    (∫ t in (-2 : ℝ)..2, Real.sqrt (4 - t ^ 2)) = 2 * Real.pi := by
  have h := one_div_two_pi_mul_integral_sqrt_four_sub_sq
  have hpi : (1 : ℝ) / (2 * Real.pi) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  apply mul_left_cancel₀ hpi
  rw [h]
  field_simp [Real.pi_ne_zero]

/-! ### Ballot multiplicities and Catalan diagonal -/

/-- **Ballot multiplicity** `b(n, k)`, equal to `1` for `k = 0` and `C(n, k) - C(n, k - 1)` for
`k ≥ 1`. For `2k ≤ n`, `b(n, k)` is the multiplicity of the irreducible representation
`Sym^{n - 2k}(ℂ²)` in `(ℂ²)^{⊗ n}` and counts lattice paths of length `n` with `k` down-steps
satisfying the ballot condition. -/
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)

/-- Definitional unfolding of `TauCeti.SU2.ballotMultiplicity`. -/
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)

/-- At `k = 0`, the ballot multiplicity `b(n, 0)` equals `1`. -/
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)

/-- At positive index `k + 1`, the ballot multiplicity is `C(n, k + 1) - C(n, k)`. -/
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]

/-- For `n ≥ 1`, `b(n, n) = 0` (unless `n = 1` where `C(1, 1) - C(1, 0) = 0` as well). -/
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega

/-- Above `n`, the ballot multiplicity vanishes (`b(n, k) = 0` for `n < k`). -/
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]

/-- **Strict unimodality of binomial coefficients below the median:** for `1 ≤ k` and `2k ≤ n`,
`C(n, k - 1) < C(n, k)`. -/
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Positivity of ballot multiplicities in the Schur–Weyl range `2k ≤ n`:** `0 < b(n, k)`. -/
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, ite_eq_right hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)

/-- **Non-truncating integer formula for ballot multiplicities:** when `2k ≤ n`, natural-number
subtraction in `b(n, k)` coincides with exact subtraction in `ℤ`. -/
theorem intCast_ballotMultiplicity {n k : ℕ} (hkn : 2 * k ≤ n) :
    (ballotMultiplicity n k : ℤ) =
      if k = 0 then 1 else (n.choose k : ℤ) - (n.choose (k - 1) : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, ite_eq_right hk, ite_eq_right hk,
      Nat.cast_sub (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn).le]

/-- **Catalan diagonal identity:** at `n = 2m` and `k = m`, the ballot multiplicity `b(2m, m)`
equals the `m`-th Catalan number `C_m`. -/
@[simp, grind =]
theorem ballotMultiplicity_two_mul_self (m : ℕ) :
    ballotMultiplicity (2 * m) m = catalan m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hm)
    rw [ballotMultiplicity_succ]
    have habs := (Nat.choose_succ_right_eq (2 * (r + 1)) r).symm
    have hsub : 2 * (r + 1) - r = r + 2 := by omega
    rw [hsub] at habs
    have hle : (2 * (r + 1)).choose r ≤ (2 * (r + 1)).choose (r + 1) :=
      (choose_pred_lt_choose (n := 2 * (r + 1)) (k := r + 1) (by omega) (le_refl _)).le
    have hcat := succ_mul_catalan_eq_centralBinom (r + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hcat
    apply Nat.mul_left_cancel (Nat.succ_pos (r + 1))
    zify [hle] at habs hcat ⊢
    linarith

/-- Pascal step recurrence for ballot multiplicities across `2k ≤ n + 1`, accounting for the
reflecting boundary when `n = 2k - 1`. -/
private theorem ballotMultiplicity_succ_left {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1) :
    ballotMultiplicity (n + 1) k =
      (if 2 * k ≤ n then ballotMultiplicity n k else 0) + ballotMultiplicity n (k - 1) := by
  rcases k with _ | r
  · omega
  · simp only [Nat.add_sub_cancel, ballotMultiplicity_succ]
    rcases r with _ | q
    · simp only [ballotMultiplicity_zero]
      rw [Nat.choose_one_right, Nat.choose_zero_right]
      by_cases hn : 2 * 1 ≤ n
      · rw [ite_eq_left hn, Nat.choose_one_right, Nat.choose_zero_right]
        omega
      · rw [ite_eq_right hn]
        omega
    · rw [ballotMultiplicity_succ]
      have hle1 : n.choose q ≤ n.choose (q + 1) :=
        (choose_pred_lt_choose (n := n) (k := q + 1) (by omega) (by omega)).le
      have hp1 : (n + 1).choose (q + 1 + 1) = n.choose (q + 1) + n.choose (q + 1 + 1) :=
        Nat.choose_succ_succ n (q + 1)
      have hp2 : (n + 1).choose (q + 1) = n.choose q + n.choose (q + 1) :=
        Nat.choose_succ_succ n q
      rw [hp1, hp2]
      by_cases hn : 2 * (q + 1 + 1) ≤ n
      · rw [ite_eq_left hn]
        have hle2 : n.choose (q + 1) ≤ n.choose (q + 1 + 1) :=
          (choose_pred_lt_choose (n := n) (k := q + 1 + 1) (by omega) hn).le
        omega
      · rw [ite_eq_right hn]
        have hsymm : n = 2 * q + 3 := by omega
        subst hsymm
        have heq : (2 * q + 3).choose (q + 1 + 1) = (2 * q + 3).choose (q + 1) := by
          rw [← Nat.choose_symm (by omega : q + 1 ≤ 2 * q + 3)]
          congr 1
          omega
        omega

/-! ### Ballot tensor-power character expansion and Catalan trace moments -/

/-- **Schur–Weyl ballot expansion of `(tr g)^n` on `SU(2)`.** For every `n : ℕ` and `g : SU(2)`,
`(tr g)^n = ∑_{k=0}^{⌊n/2⌋} b(n, k) χ_{n - 2k}(g)`, expressing the character of `(ℂ²)^{⊗ n}` in
the irreducible symmetric-power character basis. -/
theorem trace_pow_eq_sum_ballotMultiplicity (n : ℕ) (g : SU2) :
    (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (ballotMultiplicity n k : ℂ) * (symPower (n - 2 * k)).character g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hdiv1 : (2 * m) / 2 = m := by omega
      have hdiv2 : (2 * m + 1) / 2 = m := by omega
      rw [hdiv1, hdiv2]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [character_symPower_zero, character_symPower_one_eq_trace]
      · rw [Finset.sum_range_succ]
        have htop : 2 * m - 2 * m = 0 := by omega
        rw [htop, character_symPower_zero, mul_one]
        have hrec : ∀ k ∈ Finset.range m,
            Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) *
              ((ballotMultiplicity (2 * m) k : ℂ) * (symPower (2 * m - 2 * k)).character g) =
            (ballotMultiplicity (2 * m) k : ℂ) *
              (symPower (2 * m + 1 - 2 * k)).character g +
            (ballotMultiplicity (2 * m) k : ℂ) *
              (symPower (2 * m + 1 - 2 * (k + 1))).character g := by
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          obtain ⟨d, hd⟩ : ∃ d, 2 * m - 2 * k = d + 1 := ⟨2 * m - 2 * k - 1, by omega⟩
          have hd1 : 2 * m + 1 - 2 * k = d + 2 := by omega
          have hd2 : 2 * m + 1 - 2 * (k + 1) = d := by omega
          rw [hd, hd1, hd2, ← mul_assoc, mul_comm _ (ballotMultiplicity _ _ : ℂ), mul_assoc,
            trace_mul_character_symPower, mul_add]
        rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
        have hlast : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) *
              (ballotMultiplicity (2 * m) m : ℂ) =
            (ballotMultiplicity (2 * m) m : ℂ) * (symPower (2 * m + 1 - 2 * m)).character g := by
          have hsub1 : 2 * m + 1 - 2 * m = 1 := by omega
          rw [hsub1, character_symPower_one_eq_trace, mul_comm]
        rw [hlast, add_right_comm, ← Finset.sum_range_succ
          (fun k ↦ (ballotMultiplicity (2 * m) k : ℂ) *
            (symPower (2 * m + 1 - 2 * k)).character g) m]
        rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m]
        simp only [Nat.mul_zero, Nat.sub_zero, ballotMultiplicity_zero, Nat.cast_one, one_mul]
        have hcomb : ∀ k ∈ Finset.range m,
            (ballotMultiplicity (2 * m) (k + 1) : ℂ) *
                (symPower (2 * m + 1 - 2 * (k + 1))).character g +
              (ballotMultiplicity (2 * m) k : ℂ) *
                (symPower (2 * m + 1 - 2 * (k + 1))).character g =
            (ballotMultiplicity (2 * m + 1) (k + 1) : ℂ) *
              (symPower (2 * m + 1 - 2 * (k + 1))).character g := by
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          have hb := ballotMultiplicity_succ_left (n := 2 * m) (k := k + 1) (by omega) (by omega)
          rw [ite_eq_left (by omega : 2 * (k + 1) ≤ 2 * m), Nat.add_sub_cancel] at hb
          rw [hb]
          push_cast
          ring
        have hsum := Finset.sum_congr rfl hcomb
        rw [Finset.sum_add_distrib] at hsum
        linear_combination hsum
    · have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hdiv1, hdiv2]
      have hrec : ∀ k ∈ Finset.range (m + 1),
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) *
            ((ballotMultiplicity (2 * m + 1) k : ℂ) * (symPower (2 * m + 1 - 2 * k)).character g) =
          (ballotMultiplicity (2 * m + 1) k : ℂ) *
            (symPower (2 * m + 2 - 2 * k)).character g +
          (ballotMultiplicity (2 * m + 1) k : ℂ) *
            (symPower (2 * m + 2 - 2 * (k + 1))).character g := by
        intro k hk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        obtain ⟨d, hd⟩ : ∃ d, 2 * m + 1 - 2 * k = d + 1 := ⟨2 * m - 2 * k, by omega⟩
        have hd1 : 2 * m + 2 - 2 * k = d + 2 := by omega
        have hd2 : 2 * m + 2 - 2 * (k + 1) = d := by omega
        rw [hd, hd1, hd2, ← mul_assoc, mul_comm _ (ballotMultiplicity _ _ : ℂ), mul_assoc,
          trace_mul_character_symPower, mul_add]
      rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.mul_zero, Nat.sub_zero, ballotMultiplicity_zero, Nat.cast_one, one_mul]
      rw [Finset.sum_range_succ _ m, Finset.sum_range_succ _ m]
      have htop : ballotMultiplicity (2 * m + 2) (m + 1) = ballotMultiplicity (2 * m + 1) m := by
        have hb := ballotMultiplicity_succ_left (n := 2 * m + 1) (k := m + 1) (by omega) (by omega)
        rw [ite_eq_right (by omega : ¬ 2 * (m + 1) ≤ 2 * m + 1), zero_add, Nat.add_sub_cancel] at hb
        exact hb
      have hcomb : ∀ k ∈ Finset.range m,
          (ballotMultiplicity (2 * m + 1) (k + 1) : ℂ) *
              (symPower (2 * m + 2 - 2 * (k + 1))).character g +
            (ballotMultiplicity (2 * m + 1) k : ℂ) *
              (symPower (2 * m + 2 - 2 * (k + 1))).character g =
          (ballotMultiplicity (2 * m + 2) (k + 1) : ℂ) *
            (symPower (2 * m + 2 - 2 * (k + 1))).character g := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have hb := ballotMultiplicity_succ_left (n := 2 * m + 1) (k := k + 1) (by omega) (by omega)
        rw [ite_eq_left (by omega : 2 * (k + 1) ≤ 2 * m + 1), Nat.add_sub_cancel] at hb
        rw [hb]
        push_cast
        ring
      have hsum := Finset.sum_congr rfl hcomb
      rw [Finset.sum_add_distrib] at hsum
      have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
      simp only [h2m2]
      rw [htop]
      linear_combination hsum

/-- **Catalan Haar trace moments of `SU(2)`.** Integrating `(tr g)^n` against the normalized Haar
probability measure on `SU(2)` yields the Catalan number `C_{n / 2}` when `n` is even and `0`
when `n` is odd. -/
theorem integral_trace_pow (n : ℕ) :
    (∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n ∂haarProb SU2) =
      if Even n then (catalan (n / 2) : ℂ) else 0 := by
  simp_rw [trace_pow_eq_sum_ballotMultiplicity]
  rw [MeasureTheory.integral_finsetSum (Finset.range (n / 2 + 1))
    (f := fun k g ↦ (ballotMultiplicity n k : ℂ) * (symPower (n - 2 * k)).character g)
    fun k _ ↦
      (continuous_const.mul (continuous_character_symPower _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  simp_rw [MeasureTheory.integral_const_mul, integral_character_symPower]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have heven : Even (2 * m) := ⟨m, by ring⟩
    have hdiv : (2 * m) / 2 = m := by omega
    rw [ite_eq_left heven, hdiv, Finset.sum_eq_single m]
    · simp [ballotMultiplicity_two_mul_self]
    · intro k hk hkm
      have hlt : k < m + 1 := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega : ¬ 2 * m - 2 * k = 0), mul_zero]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  · have hodd : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩
      omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [ite_eq_right hodd, hdiv]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < m + 1 := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega : ¬ 2 * m + 1 - 2 * k = 0), mul_zero]

/-- **Even Haar trace moments of `SU(2)`:** `∫_{SU(2)} (tr g)^{2m} dμ(g) = C_m`, the dimension of
the `SU(2)`-invariant subspace of `(ℂ²)^{⊗ 2m}`. -/
@[simp]
theorem integral_trace_pow_two_mul (m : ℕ) :
    (∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ (2 * m) ∂haarProb SU2) =
      (catalan m : ℂ) := by
  have heven : Even (2 * m) := ⟨m, by ring⟩
  have hdiv : (2 * m) / 2 = m := by omega
  rw [integral_trace_pow, ite_eq_left heven, hdiv]

/-- **Odd Haar trace moments of `SU(2)` vanish:** `∫_{SU(2)} (tr g)^{2m + 1} dμ(g) = 0`. -/
@[simp]
theorem integral_trace_pow_two_mul_add_one (m : ℕ) :
    (∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ (2 * m + 1) ∂haarProb SU2) =
      0 := by
  have hodd : ¬ Even (2 * m + 1) := by
    rintro ⟨r, hr⟩
    omega
  rw [integral_trace_pow, ite_eq_right hodd]

private theorem integral_trace_pow_eq_ofReal_integral_re_pow (n : ℕ) :
    (∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n ∂haarProb SU2) =
      ((∫ g : SU2, ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re) ^ n
        ∂haarProb SU2 : ℝ) : ℂ) := by
  calc
    (∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n ∂haarProb SU2)
      = ∫ g : SU2, (((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re ^ n : ℝ) : ℂ)
          ∂haarProb SU2 := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          dsimp only
          rw [Complex.ofReal_pow, ← trace_eq_ofReal_re]
    _ = ((∫ g : SU2, ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re) ^ n
          ∂haarProb SU2 : ℝ) : ℂ) := integral_ofReal

/-- **Even moments of the Sato–Tate semicircular density on `[-2, 2]` are Catalan numbers:**
`(2π)⁻¹ ∫_{-2}^2 t^{2m} √(4 - t²) dt = C_m`. -/
theorem one_div_two_pi_mul_integral_pow_two_mul_sqrt_four_sub_sq (m : ℕ) :
    (1 / (2 * Real.pi)) * (∫ t in (-2 : ℝ)..2, t ^ (2 * m) * Real.sqrt (4 - t ^ 2)) =
      (catalan m : ℝ) := by
  rw [← sato_tate_integration_formula_two_real (F := fun t : ℝ ↦ t ^ (2 * m)) (by fun_prop)]
  have hc := integral_trace_pow_two_mul m
  rw [integral_trace_pow_eq_ofReal_integral_re_pow] at hc
  exact Complex.ofReal_injective hc

/-- **Odd moments of the Sato–Tate semicircular density on `[-2, 2]` vanish:**
`(2π)⁻¹ ∫_{-2}^2 t^{2m + 1} √(4 - t²) dt = 0`. -/
theorem one_div_two_pi_mul_integral_pow_odd_mul_sqrt_four_sub_sq (m : ℕ) :
    (1 / (2 * Real.pi)) * (∫ t in (-2 : ℝ)..2, t ^ (2 * m + 1) * Real.sqrt (4 - t ^ 2)) = 0 := by
  rw [← sato_tate_integration_formula_two_real (F := fun t : ℝ ↦ t ^ (2 * m + 1)) (by fun_prop)]
  have hc := integral_trace_pow_two_mul_add_one m
  rw [integral_trace_pow_eq_ofReal_integral_re_pow] at hc
  exact Complex.ofReal_injective (hc.trans Complex.ofReal_zero.symm)

/-- **Even moments of the normalized semicircular density on `[-1, 1]`:**
`(2 / π) ∫_{-1}^1 x^{2m} √(1 - x²) dx = C_m / 4^m`. -/
theorem two_div_pi_mul_integral_pow_two_mul_sqrt_one_sub_sq (m : ℕ) :
    (2 / Real.pi) * (∫ x in (-1 : ℝ)..1, x ^ (2 * m) * Real.sqrt (1 - x ^ 2)) =
      (catalan m : ℝ) / 4 ^ m := by
  have hst := sato_tate_integration_formula_one_real (F := fun x : ℝ ↦ x ^ (2 * m)) (by fun_prop)
  rw [← hst]
  have hst2 := sato_tate_integration_formula_two_real (F := fun t : ℝ ↦ t ^ (2 * m)) (by fun_prop)
  have hfour := one_div_two_pi_mul_integral_pow_two_mul_sqrt_four_sub_sq m
  rw [← hst2] at hfour
  have hscale :
      (∫ g : SU2, ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ (2 * m)
        ∂haarProb SU2) =
      (1 / 4 ^ m : ℝ) *
        ∫ g : SU2, ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re) ^ (2 * m)
          ∂haarProb SU2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [div_pow, pow_mul (2 : ℝ)]
    norm_num
    ring
  rw [hscale, hfour]
  ring

end SU2

end TauCeti
