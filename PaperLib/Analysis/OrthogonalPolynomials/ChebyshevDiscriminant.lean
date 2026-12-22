module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Chebyshev Discriminants, Hyperbolic Evaluations, and Trigonometric Beta Integrals

This module develops three reusable families of identities and bounds in real analysis and
orthogonal polynomial theory:

1. **Real Gamma residue, trigonometric Beta integrals, strict Beta lower bound, and
   Chebyshev's integral inequality**:
   - The real Gamma residue `x * Γ(x) → 1` as `x → 0`, `x ≠ 0`
     (`Real.tendsto_self_mul_Gamma_nhds_zero`), and the special Beta values `B(1/2, 1/2) = π` and
     `B(1, 1/2) = 2` (`ProbabilityTheory.beta_half_half`, `ProbabilityTheory.beta_one_half`).
   - Interval integrability and Euler's trigonometric Beta evaluation
     `2 ∫_{0}^{π/2} sin(θ)^{2x - 1} cos(θ)^{2y - 1} dθ = B(x, y)` for `x, y > 0`
     (`Real.intervalIntegrable_sin_rpow_mul_cos_rpow`,
     `Real.two_mul_integral_sin_rpow_mul_cos_rpow`), together with the pure sine and cosine power
     corollaries (`Real.two_mul_integral_sin_rpow`, `Real.two_mul_integral_cos_rpow`,
     `Real.two_mul_integral_sin_rpow_one_add`).
   - The strict lower bound `π < 2^{-α} B((1 - α)/2, 1/2)` for `0 < α < 1`
     (`ProbabilityTheory.pi_lt_two_rpow_neg_mul_beta`), deduced from Legendre's duplication
     formula and the strict log-convexity inequality `Γ((1 - α)/2 + 1/2)^2 < Γ(1 - α)` proved via
     the positive variance integral `∫_{0}^{∞} (t^{-α/2} - Γ(1 - α/2))^2 e^{-t} dt`.
   - Chebyshev's integral inequality on `(a, b)` for comonotonic (both `MonotoneOn` or both
     `AntitoneOn`) integrable functions (`Real.integral_mul_ge_of_monotoneOn`,
     `Real.integral_mul_ge_of_antitoneOn`).
2. **Exact discriminants of Chebyshev polynomials `T_n` and `U_n`**:
   - Over `ℝ` and `ℤ`, `discr (T_n) = 2^{(n - 1)^2} * n^n` for `n ≥ 1`
     (`Polynomial.Chebyshev.discr_T_real`, `Polynomial.Chebyshev.discr_T_int`) and
     `discr (U_n) = 2^{n^2} * (n + 1)^{n - 2}` for `n ≥ 2`
     (`Polynomial.Chebyshev.discr_U_real`, `Polynomial.Chebyshev.discr_U_int`), proved via
     resultant reductions against the Chebyshev derivative identities and base change `ℤ → ℝ`,
     together with concrete witnesses `discr (T_3) = 432` and `discr (U_3) = 2048`.
3. **Hyperbolic `cosh` sum identity and sharp exponential bounds for `T_n` and `U_n`**:
   - `exp(n t) / 2 < T_n(cosh t) < exp(n t)` for `n ≥ 1` and `t > 0`
     (`Polynomial.Chebyshev.T_real_cosh_bounds`).
   - `U_n(cosh t) = ∑_{k=0}^{n} exp((n - 2k) t)` for all `n : ℕ` and `t : ℝ`
     (`Polynomial.Chebyshev.U_real_cosh_eq_sum_exp`), yielding
     `exp(n t) < U_n(cosh t) < (n + 1) exp(n t)` for `n ≥ 1` and `t > 0`
     (`Polynomial.Chebyshev.U_real_cosh_bounds`).

## Main declarations

* Real Gamma residue and Beta special values: `Real.tendsto_self_mul_Gamma_nhds_zero`,
  `ProbabilityTheory.beta_half_half`, `ProbabilityTheory.beta_one_half`.
* Trigonometric Beta integrals and strict lower bound:
  `Real.intervalIntegrable_sin_rpow_mul_cos_rpow`, `Real.two_mul_integral_sin_rpow_mul_cos_rpow`,
  `Real.two_mul_integral_sin_rpow`, `Real.two_mul_integral_cos_rpow`,
  `Real.two_mul_integral_sin_rpow_one_add`, `ProbabilityTheory.pi_lt_two_rpow_neg_mul_beta`.
* Chebyshev's integral inequality: `Real.integral_mul_ge_of_monotoneOn`,
  `Real.integral_mul_ge_of_antitoneOn`.
* Exact discriminants of Chebyshev polynomials: `Polynomial.Chebyshev.discr_T_real`,
  `Polynomial.Chebyshev.discr_T_int`, `Polynomial.Chebyshev.discr_U_real`,
  `Polynomial.Chebyshev.discr_U_int`, `Polynomial.Chebyshev.discr_T_three`,
  `Polynomial.Chebyshev.discr_U_three`.
* Hyperbolic `cosh` identity and bounds: `Polynomial.Chebyshev.T_real_cosh_bounds`,
  `Polynomial.Chebyshev.U_real_cosh_eq_sum_exp`, `Polynomial.Chebyshev.U_real_cosh_bounds`.

## References

* Anton Mosunov, *On the Area of the Fundamental Region of a Binary Form Associated with
  Algebraic Trigonometric Quantities*, arXiv:2012.13274 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

/-! ### Section 1: Real Gamma Residue, Trigonometric Beta Integrals, and Chebyshev's Inequality -/

namespace Real

/-- At `x = 0`, the real Gamma function has a simple pole with residue `1`:
`x * Γ(x) → 1` as `x → 0`, `x ≠ 0`. -/
theorem tendsto_self_mul_Gamma_nhds_zero :
    Tendsto (fun x : ℝ ↦ x * Gamma x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hcont : ContinuousAt Gamma 1 :=
    (differentiableAt_Gamma (s := 1) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h1 : Tendsto (fun x : ℝ ↦ Gamma (x + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hcomp : ContinuousAt (Gamma ∘ fun x : ℝ ↦ x + 1) 0 :=
      ContinuousAt.comp (f := fun x : ℝ ↦ x + 1) (g := Gamma) (by simpa using hcont)
        (continuous_add_const (1 : ℝ)).continuousAt
    simpa [Function.comp_def, Gamma_one] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Gamma_add_one hx

end Real

namespace ProbabilityTheory

/-- Euler's Beta function evaluated at `(1 / 2, 1 / 2)` equals `π`. -/
theorem beta_half_half : beta (1 / 2) (1 / 2) = Real.pi := by
  rw [beta, Real.Gamma_one_half_eq]
  norm_num
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Euler's Beta function evaluated at `(1, 1 / 2)` equals `2`. -/
theorem beta_one_half : beta 1 (1 / 2) = 2 := by
  rw [beta_one_left (by norm_num)]
  norm_num

end ProbabilityTheory

namespace Real

private lemma sin_sq_hasDerivWithinAt (θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ sin t ^ 2) (2 * sin θ * cos θ) (Ioo 0 (π / 2)) θ := by
  have h := ((hasDerivAt_sin θ).pow 2).hasDerivWithinAt (s := Ioo 0 (π / 2))
  convert h using 1
  ring

private lemma injOn_sin_sq_Ioo : InjOn (fun θ : ℝ ↦ sin θ ^ 2) (Ioo 0 (π / 2)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hsin₁ : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [h₁.2, pi_pos])
  have hsin₂ : 0 < sin θ₂ := sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [h₂.2, pi_pos])
  have hsin : sin θ₁ = sin θ₂ := by
    nlinarith [sq_nonneg (sin θ₁ - sin θ₂)]
  exact injOn_sin ⟨by linarith [h₁.1, pi_pos], h₁.2.le⟩
    ⟨by linarith [h₂.1, pi_pos], h₂.2.le⟩ hsin

private lemma image_sin_sq_Ioo :
    (fun θ : ℝ ↦ sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo (0 : ℝ) 1 := by
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
    refine ⟨sq_pos_of_pos hsin, ?_⟩
    nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
  · rintro ⟨hy0, hy1⟩
    refine ⟨arcsin √y, ⟨?_, ?_⟩, ?_⟩
    · exact arcsin_pos.mpr (sqrt_pos.mpr hy0)
    · rw [arcsin_lt_pi_div_two]
      exact Real.sqrt_lt' one_pos |>.mpr (by simpa using hy1)
    · rw [sin_arcsin (by linarith [sqrt_nonneg y]) (sqrt_le_one.mpr hy1.le),
        sq_sqrt hy0.le]

private lemma sin_sq_subst_pointwise {x y θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    |2 * sin θ * cos θ| • ((sin θ ^ 2) ^ (x - 1) * (1 - sin θ ^ 2) ^ (y - 1)) =
      2 * (sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1)) := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have h1s : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [smul_eq_mul, abs_of_pos (by positivity), h1s,
    ← rpow_natCast (sin θ) 2, ← rpow_natCast (cos θ) 2,
    ← rpow_mul hsin.le, ← rpow_mul hcos.le]
  have hs : sin θ * sin θ ^ ((2 : ℕ) * (x - 1)) = sin θ ^ (2 * x - 1) := by
    calc
      sin θ * sin θ ^ ((2 : ℕ) * (x - 1))
          = sin θ ^ (1 : ℝ) * sin θ ^ ((2 : ℕ) * (x - 1)) := by rw [rpow_one]
      _ = sin θ ^ (1 + (2 : ℕ) * (x - 1)) := (rpow_add hsin _ _).symm
      _ = sin θ ^ (2 * x - 1) := by congr 1; push_cast; ring
  have hc : cos θ * cos θ ^ ((2 : ℕ) * (y - 1)) = cos θ ^ (2 * y - 1) := by
    calc
      cos θ * cos θ ^ ((2 : ℕ) * (y - 1))
          = cos θ ^ (1 : ℝ) * cos θ ^ ((2 : ℕ) * (y - 1)) := by rw [rpow_one]
      _ = cos θ ^ (1 + (2 : ℕ) * (y - 1)) := (rpow_add hcos _ _).symm
      _ = cos θ ^ (2 * y - 1) := by congr 1; push_cast; ring
  calc
    2 * sin θ * cos θ * (sin θ ^ ((2 : ℕ) * (x - 1)) * cos θ ^ ((2 : ℕ) * (y - 1)))
        = 2 * ((sin θ * sin θ ^ ((2 : ℕ) * (x - 1))) *
            (cos θ * cos θ ^ ((2 : ℕ) * (y - 1)))) := by ring
    _ = 2 * (sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1)) := by rw [hs, hc]

/-- The trigonometric Beta integrand `(sin θ) ^ (2 * x - 1) * (cos θ) ^ (2 * y - 1)` is interval
integrable on `[0, π / 2]` for positive parameters `x, y > 0`. -/
theorem intervalIntegrable_sin_rpow_mul_cos_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun θ : ℝ ↦ sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1))
      volume 0 (π / 2) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ sin_sq_hasDerivWithinAt θ) injOn_sin_sq_Ioo
    (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1))).1 (by
      rw [image_sin_sq_Ioo]
      exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨hx, hy⟩)
  have h2 : IntegrableOn (fun θ : ℝ ↦ 2 * (sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1)))
      (Ioo 0 (π / 2)) :=
    h.congr_fun (fun _ hθ ↦ sin_sq_subst_pointwise hθ) measurableSet_Ioo
  have h1 : IntegrableOn (fun θ : ℝ ↦ sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1))
      (Ioo 0 (π / 2)) := by
    have h2' : IntegrableOn
        (fun θ : ℝ ↦ (2 : ℝ)⁻¹ * (2 * (sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1))))
        (Ioo 0 (π / 2)) := h2.const_mul (2 : ℝ)⁻¹
    refine h2'.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    ring
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).2 h1

/-- Euler's trigonometric Beta integral: for `x, y > 0`,
`2 * ∫ θ in 0..(π / 2), (sin θ) ^ (2 * x - 1) * (cos θ) ^ (2 * y - 1) = B(x, y)`. -/
theorem two_mul_integral_sin_rpow_mul_cos_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (2 * x - 1) * cos θ ^ (2 * y - 1) =
      ProbabilityTheory.beta x y := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ sin_sq_hasDerivWithinAt θ) injOn_sin_sq_Ioo
    (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1))
  rw [image_sin_sq_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ sin_sq_subst_pointwise hθ),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    TauCeti.integral_rpow_mul_one_sub_rpow hx hy] at h
  exact h.symm

/-- For `α < 1`, `2 * ∫ θ in 0..(π / 2), (sin θ) ^ (-α) = B((1 - α) / 2, 1 / 2)`. -/
theorem two_mul_integral_sin_rpow {α : ℝ} (hα : α < 1) :
    2 * ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (-α) =
      ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) := by
  have h := two_mul_integral_sin_rpow_mul_cos_rpow (x := (1 - α) / 2) (y := 1 / 2)
    (by linarith) (by norm_num)
  have hexp1 : 2 * ((1 - α) / 2) - 1 = -α := by ring
  have hexp2 : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
  simpa [hexp1, hexp2] using h

/-- For `α < 1`, `2 * ∫ θ in 0..(π / 2), (cos θ) ^ (-α) = B((1 - α) / 2, 1 / 2)`. -/
theorem two_mul_integral_cos_rpow {α : ℝ} (hα : α < 1) :
    2 * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (-α) =
      ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) := by
  have h := two_mul_integral_sin_rpow_mul_cos_rpow (x := 1 / 2) (y := (1 - α) / 2)
    (by norm_num) (by linarith)
  have hexp1 : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
  have hexp2 : 2 * ((1 - α) / 2) - 1 = -α := by ring
  rw [ProbabilityTheory.beta_comm] at h
  simpa [hexp1, hexp2] using h

/-- For `-2 < α`, `2 * ∫ θ in 0..(π / 2), (sin θ) ^ (1 + α) = B((2 + α) / 2, 1 / 2)`. -/
theorem two_mul_integral_sin_rpow_one_add {α : ℝ} (hα : -2 < α) :
    2 * ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (1 + α) =
      ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) := by
  have h := two_mul_integral_sin_rpow_mul_cos_rpow (x := (2 + α) / 2) (y := 1 / 2)
    (by linarith) (by norm_num)
  have hexp1 : 2 * ((2 + α) / 2) - 1 = 1 + α := by ring
  have hexp2 : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
  simpa [hexp1, hexp2] using h

end Real

namespace ProbabilityTheory

/-- Strict lower bound for the Beta function via Legendre's duplication formula and log-convexity
of `Γ`: for `0 < α < 1`, `π < 2 ^ (-α) * B((1 - α) / 2, 1 / 2)`. -/
theorem pi_lt_two_rpow_neg_mul_beta {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.pi < (2 : ℝ) ^ (-α) * beta ((1 - α) / 2) (1 / 2) := by
  set s : ℝ := (1 - α) / 2
  have hs0 : 0 < s := by simp [s]; linarith
  have hs1 : s < 1 / 2 := by simp [s]; linarith
  have h2s0 : 0 < 2 * s := by linarith
  have h2s1 : 2 * s < 1 := by linarith
  have hΓs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  have hΓs_half : 0 < Real.Gamma (s + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdup := Real.Gamma_mul_Gamma_add_half s
  have hpow : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (1 - 2 * s) = 1 := by
    rw [← Real.rpow_add two_pos]
    have : -α + (1 - 2 * s) = 0 := by simp [s]; ring
    rw [this, Real.rpow_zero]
  have hbeta_eq : (2 : ℝ) ^ (-α) * beta s (1 / 2) =
      Real.pi * Real.Gamma (2 * s) / Real.Gamma (s + 1 / 2) ^ 2 := by
    rw [beta, Real.Gamma_one_half_eq]
    have hsqrt_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    rw [eq_div_iff (pow_ne_zero 2 hΓs_half.ne')]
    have h1 : (2 : ℝ) ^ (-α) * (Real.Gamma s * √Real.pi / Real.Gamma (s + 1 / 2)) *
        Real.Gamma (s + 1 / 2) ^ 2 =
        (2 : ℝ) ^ (-α) * (Real.Gamma s * Real.Gamma (s + 1 / 2)) * √Real.pi := by
      field_simp [hΓs_half.ne']
    rw [h1, hdup]
    calc
      (2 : ℝ) ^ (-α) * (Real.Gamma (2 * s) * (2 : ℝ) ^ (1 - 2 * s) * √Real.pi) * √Real.pi
          = ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ (1 - 2 * s)) * Real.Gamma (2 * s) *
              (√Real.pi * √Real.pi) := by ring
      _ = Real.pi * Real.Gamma (2 * s) := by rw [hpow, hsqrt_sq]; ring
  rw [hbeta_eq, lt_div_iff₀ (sq_pos_of_pos hΓs_half)]
  suffices hstrict : Real.Gamma (s + 1 / 2) ^ 2 < Real.Gamma (2 * s) by
    nlinarith [Real.pi_pos]
  set c : ℝ := Real.Gamma (s + 1 / 2)
  let g : ℝ → ℝ := fun t ↦ (t ^ (s - 1 / 2) - c) ^ 2 * Real.exp (-t)
  have h_int1 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * s - 1) * Real.exp (-t)) (Ioi 0) := by
    simpa only [mul_comm] using Real.GammaIntegral_convergent h2s0
  have h_int2 : IntegrableOn (fun t : ℝ ↦ t ^ (s + 1 / 2 - 1) * Real.exp (-t)) (Ioi 0) := by
    simpa only [mul_comm] using Real.GammaIntegral_convergent (by linarith : 0 < s + 1 / 2)
  have h_int3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent zero_lt_one
  have hg_eq : EqOn g (fun t ↦ t ^ (2 * s - 1) * Real.exp (-t) -
      2 * c * (t ^ (s + 1 / 2 - 1) * Real.exp (-t)) + c ^ 2 * Real.exp (-t)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsq : (t ^ (s - 1 / 2)) ^ 2 = t ^ (2 * s - 1) := by
      rw [← Real.rpow_natCast (t ^ (s - 1 / 2)) 2, ← Real.rpow_mul ht0.le]
      congr 1; push_cast; ring
    have hexp : s + 1 / 2 - 1 = s - 1 / 2 := by ring
    dsimp only [g]
    rw [hexp]
    linear_combination Real.exp (-t) * hsq
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((h_int1.sub (h_int2.const_mul (2 * c))).add (h_int3.const_mul (c ^ 2))).congr_fun
      hg_eq.symm measurableSet_Ioi
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = Real.Gamma (2 * s) - c ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_eq]
    have hadd : ∫ t in Ioi (0 : ℝ),
        (t ^ (2 * s - 1) * Real.exp (-t) - 2 * c * (t ^ (s + 1 / 2 - 1) * Real.exp (-t)) +
          c ^ 2 * Real.exp (-t)) =
        (∫ t in Ioi (0 : ℝ),
          (t ^ (2 * s - 1) * Real.exp (-t) - 2 * c * (t ^ (s + 1 / 2 - 1) * Real.exp (-t)))) +
        ∫ t in Ioi (0 : ℝ), c ^ 2 * Real.exp (-t) :=
      integral_add (h_int1.sub (h_int2.const_mul (2 * c))) (h_int3.const_mul (c ^ 2))
    have hsub : ∫ t in Ioi (0 : ℝ),
        (t ^ (2 * s - 1) * Real.exp (-t) - 2 * c * (t ^ (s + 1 / 2 - 1) * Real.exp (-t))) =
        (∫ t in Ioi (0 : ℝ), t ^ (2 * s - 1) * Real.exp (-t)) -
        ∫ t in Ioi (0 : ℝ), 2 * c * (t ^ (s + 1 / 2 - 1) * Real.exp (-t)) :=
      integral_sub h_int1 (h_int2.const_mul (2 * c))
    rw [hadd, hsub, integral_const_mul, integral_const_mul]
    have hG1 : ∫ t in Ioi (0 : ℝ), t ^ (2 * s - 1) * Real.exp (-t) = Real.Gamma (2 * s) := by
      rw [Real.Gamma_eq_integral h2s0]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    have hG2 : ∫ t in Ioi (0 : ℝ), t ^ (s + 1 / 2 - 1) * Real.exp (-t) = c := by
      dsimp only [c]
      rw [Real.Gamma_eq_integral (by linarith : 0 < s + 1 / 2)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    have hG3 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
      have := Real.Gamma_eq_integral zero_lt_one
      rw [Real.Gamma_one] at this
      simpa using this.symm
    rw [hG1, hG2, hG3]
    ring
  have hg_pos : 0 < ∫ t in Ioi (0 : ℝ), g t := by
    have hcont : ContinuousOn g (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.pow ?_ 2) (by fun_prop)
      refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').sub
        continuousOn_const
    have hne : ∃ t₀ ∈ Ioi (0 : ℝ), 0 < g t₀ := by
      by_cases hc1 : c = 1
      · refine ⟨2, by norm_num, mul_pos (sq_pos_of_ne_zero ?_) (Real.exp_pos _)⟩
        rw [hc1, sub_ne_zero]
        have hlt : (2 : ℝ) ^ (s - 1 / 2) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
        rw [Real.rpow_zero] at hlt
        exact hlt.ne
      · refine ⟨1, by norm_num, mul_pos (sq_pos_of_ne_zero ?_) (Real.exp_pos _)⟩
        rw [Real.one_rpow, sub_ne_zero]
        exact Ne.symm hc1
    obtain ⟨t₀, ht₀, hg₀⟩ := hne
    have hsub_open : Ioi (0 : ℝ) ∩ g ⁻¹' Ioi 0 ⊆ Function.support g ∩ Ioi 0 := by
      intro t ⟨ht1, ht2⟩
      exact ⟨ne_of_gt ht2, ht1⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ g ⁻¹' Ioi 0) :=
      hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hg_int).2 <|
      lt_of_lt_of_le (hopen.measure_pos volume ⟨t₀, ht₀, hg₀⟩) (measure_mono hsub_open)
  linarith

end ProbabilityTheory

namespace Real

/-- **Chebyshev's integral inequality (increasing case)**: if `f` and `g` are both monotone
increasing on `(a, b)` and `f`, `g`, `f * g` are integrable on `(a, b)`, then
`(∫_{a}^{b} f) * (∫_{a}^{b} g) ≤ (b - a) * ∫_{a}^{b} (f * g)`. -/
theorem integral_mul_ge_of_monotoneOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Ioo a b)) (hg : MonotoneOn g (Ioo a b))
    (hfi : IntegrableOn f (Ioo a b)) (hgi : IntegrableOn g (Ioo a b))
    (hfgi : IntegrableOn (fun x ↦ f x * g x) (Ioo a b)) :
    (∫ x in Ioo a b, f x) * (∫ x in Ioo a b, g x) ≤
      (b - a) * ∫ x in Ioo a b, f x * g x := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioo]
  have hμ_univ : μ.real Set.univ = b - a := by
    simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hfi' : Integrable f μ := hfi
  have hgi' : Integrable g μ := hgi
  have hfgi' : Integrable (fun x ↦ f x * g x) μ := hfgi
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
  -- The symmetric product integrand `(f x - f y) * (g x - g y)` is nonnegative on `(a, b)²`.
  let H : ℝ × ℝ → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2)
  have hH_eq : H = fun p ↦ (f p.1 * g p.1) * 1 + 1 * (f p.2 * g p.2) -
      f p.1 * g p.2 - g p.1 * f p.2 := by
    ext ⟨x, y⟩; simp only [H]; ring
  have hH_int : Integrable H (μ.prod μ) := by
    rw [hH_eq]
    exact (((hfgi'.mul_prod hconst).add (hconst.mul_prod hfgi')).sub
      (hfi'.mul_prod hgi')).sub (hgi'.mul_prod hfi')
  have hH_nonneg : 0 ≤ᵐ[μ.prod μ] H := by
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioo a b ×ˢ Ioo a b := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf hx hy hxy)) (sub_nonpos.mpr (hg hx hy hxy))
    · exact mul_nonneg
        (sub_nonneg.mpr (hf hy hx hyx)) (sub_nonneg.mpr (hg hy hx hyx))
  have h0 : 0 ≤ ∫ p, H p ∂(μ.prod μ) := integral_nonneg_of_ae hH_nonneg
  have hval : ∫ p, H p ∂(μ.prod μ) =
      2 * ((b - a) * (∫ x in Ioo a b, f x * g x) -
        (∫ x in Ioo a b, f x) * (∫ x in Ioo a b, g x)) := by
    have h12 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2)) (μ.prod μ) :=
      (hfgi'.mul_prod hconst).add (hconst.mul_prod hfgi')
    have h123 : Integrable (fun p : ℝ × ℝ ↦
        f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2) - f p.1 * g p.2) (μ.prod μ) :=
      h12.sub (hfi'.mul_prod hgi')
    have hstep1 : ∫ p : ℝ × ℝ, H p ∂(μ.prod μ) =
        (∫ p : ℝ × ℝ, (f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2) - f p.1 * g p.2) ∂(μ.prod μ)) -
        ∫ p : ℝ × ℝ, g p.1 * f p.2 ∂(μ.prod μ) := by
      rw [hH_eq]
      exact integral_sub h123 (hgi'.mul_prod hfi')
    have hstep2 : ∫ p : ℝ × ℝ,
        (f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2) - f p.1 * g p.2) ∂(μ.prod μ) =
        (∫ p : ℝ × ℝ, (f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2)) ∂(μ.prod μ)) -
        ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(μ.prod μ) :=
      integral_sub h12 (hfi'.mul_prod hgi')
    have hstep3 : ∫ p : ℝ × ℝ, (f p.1 * g p.1 * 1 + 1 * (f p.2 * g p.2)) ∂(μ.prod μ) =
        (∫ p : ℝ × ℝ, f p.1 * g p.1 * 1 ∂(μ.prod μ)) +
        ∫ p : ℝ × ℝ, 1 * (f p.2 * g p.2) ∂(μ.prod μ) :=
      integral_add (hfgi'.mul_prod hconst) (hconst.mul_prod hfgi')
    rw [hstep1, hstep2, hstep3,
      integral_prod_mul (f := fun x ↦ f x * g x) (g := fun _ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ f x * g x),
      integral_prod_mul (f := f) (g := g),
      integral_prod_mul (f := g) (g := f),
      integral_const, smul_eq_mul, mul_one, hμ_univ]
    change (∫ x in Ioo a b, f x * g x) * (b - a) + (b - a) * (∫ x in Ioo a b, f x * g x) -
      (∫ x in Ioo a b, f x) * (∫ x in Ioo a b, g x) -
      (∫ x in Ioo a b, g x) * (∫ x in Ioo a b, f x) = _
    ring
  linarith

/-- **Chebyshev's integral inequality (decreasing case)**: if `f` and `g` are both monotone
decreasing on `(a, b)` and `f`, `g`, `f * g` are integrable on `(a, b)`, then
`(∫_{a}^{b} f) * (∫_{a}^{b} g) ≤ (b - a) * ∫_{a}^{b} (f * g)`. -/
theorem integral_mul_ge_of_antitoneOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : AntitoneOn f (Ioo a b)) (hg : AntitoneOn g (Ioo a b))
    (hfi : IntegrableOn f (Ioo a b)) (hgi : IntegrableOn g (Ioo a b))
    (hfgi : IntegrableOn (fun x ↦ f x * g x) (Ioo a b)) :
    (∫ x in Ioo a b, f x) * (∫ x in Ioo a b, g x) ≤
      (b - a) * ∫ x in Ioo a b, f x * g x := by
  have h := integral_mul_ge_of_monotoneOn hab hf.neg hg.neg hfi.neg hgi.neg
    (by simpa [neg_mul_neg] using hfgi)
  simpa [integral_neg, neg_mul_neg] using h

end Real

/-! ### Section 2: Exact Discriminants of Chebyshev Polynomials `T_n` and `U_n` -/

namespace Polynomial.Chebyshev

open Polynomial

private lemma natDegree_derivative_T_real (n : ℕ) :
    (derivative (T ℝ n)).natDegree = n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [T_derivative_eq_U, show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
      ← C_eq_intCast, natDegree_C_mul (by positivity)]
    exact natDegree_U_natCast ℝ (n - 1)

private lemma natDegree_derivative_U_real (n : ℕ) :
    (derivative (U ℝ n)).natDegree ≤ n - 1 := by
  exact (natDegree_derivative_le (U ℝ n)).trans (by rw [natDegree_U_natCast])

private lemma splits_T_real (n : ℕ) : (T ℝ n).Splits := by
  rw [Polynomial.splits_iff_card_roots, roots_T_real, Finset.card_val,
    Finset.card_image_of_injOn
      ((Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)),
    Finset.card_range, natDegree_T, Int.natAbs_natCast]

private lemma splits_U_real (n : ℕ) : (U ℝ n).Splits := by
  rw [Polynomial.splits_iff_card_roots, roots_U_real, Finset.card_val,
    Finset.card_image_of_injOn
      ((Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)),
    Finset.card_range, natDegree_U_natCast]

private lemma prod_roots_T_real_eq (n : ℕ) (g : ℝ → ℝ) :
    ((T ℝ n).roots.map g).prod =
      ∏ k ∈ Finset.range n, g (Real.cos ((2 * k + 1) * Real.pi / (2 * n))) := by
  rw [roots_T_real, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun x hx y hy hxy ↦
      (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n) hx hy hxy)]

private lemma prod_roots_U_real_eq (n : ℕ) (g : ℝ → ℝ) :
    ((U ℝ n).roots.map g).prod =
      ∏ k ∈ Finset.range n, g (Real.cos ((k + 1) * Real.pi / (n + 1))) := by
  rw [roots_U_real, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun x hx y hy hxy ↦
      (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n) hx hy hxy)]

private lemma prod_one_sub_sq_roots_T_eq (n : ℕ) :
    ((2 : ℝ) ^ (n - 1)) ^ 2 *
      ∏ k ∈ Finset.range n, (1 - Real.cos ((2 * k + 1) * Real.pi / (2 * n)) ^ 2) = 1 := by
  have h1 : (1 - (X : ℝ[X]) ^ 2) =
      Polynomial.C (-1) * ((X - Polynomial.C 1) * (X - Polynomial.C (-1))) := by
    simp only [map_neg, map_one]; ring
  have hdegT : (T ℝ n).natDegree = n := by simp
  have hlcT : (T ℝ n).leadingCoeff = 2 ^ (n - 1) := by simp
  have hdeg12 : (1 - (X : ℝ[X]) ^ 2).natDegree = 2 := by compute_degree!
  have hres_lhs : (T ℝ n).resultant (1 - X ^ 2) n 2 =
      ((2 : ℝ) ^ (n - 1)) ^ 2 *
        ∏ k ∈ Finset.range n, (1 - Real.cos ((2 * k + 1) * Real.pi / (2 * n)) ^ 2) := by
    have h := resultant_eq_prod_eval (T ℝ n) (1 - X ^ 2) 2 (by rw [hdeg12]) (splits_T_real n)
    rw [hdegT, hlcT, prod_roots_T_real_eq] at h
    simpa only [eval_sub, eval_one, eval_pow, eval_X] using h
  have hres_rhs : (T ℝ n).resultant (1 - X ^ 2) n 2 = 1 := by
    rw [h1, resultant_C_mul_right,
      show (2 : ℕ) = (X - Polynomial.C (1 : ℝ)).natDegree +
        (X - Polynomial.C (-1 : ℝ)).natDegree by
        rw [natDegree_X_sub_C, natDegree_X_sub_C],
      resultant_mul_right (T ℝ n) (X - Polynomial.C 1) (X - Polynomial.C (-1)) n (by rw [hdegT]),
      natDegree_X_sub_C, natDegree_X_sub_C,
      resultant_X_sub_C_right (T ℝ n) n 1 (by rw [hdegT]),
      resultant_X_sub_C_right (T ℝ n) n (-1) (by rw [hdegT]),
      T_eval_one, T_eval_neg_one, Int.cast_negOnePow_natCast]
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ n * ((-1) ^ n * 1 * ((-1) ^ n * (-1) ^ n))
          = ((-1 : ℝ) ^ n) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 := by ring
      _ = 1 := by rw [hsq, one_mul]
  rw [← hres_lhs, hres_rhs]

private lemma prod_one_sub_sq_roots_U_eq (n : ℕ) :
    ((2 : ℝ) ^ n) ^ 2 *
      ∏ k ∈ Finset.range n, (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2) =
      ((n : ℝ) + 1) ^ 2 := by
  have h1 : (1 - (X : ℝ[X]) ^ 2) =
      Polynomial.C (-1) * ((X - Polynomial.C 1) * (X - Polynomial.C (-1))) := by
    simp only [map_neg, map_one]; ring
  have hdegU : (U ℝ n).natDegree = n := natDegree_U_natCast ℝ n
  have hlcU : (U ℝ n).leadingCoeff = 2 ^ n := leadingCoeff_U_natCast ℝ n
  have hdeg12 : (1 - (X : ℝ[X]) ^ 2).natDegree = 2 := by compute_degree!
  have hres_lhs : (U ℝ n).resultant (1 - X ^ 2) n 2 =
      ((2 : ℝ) ^ n) ^ 2 *
        ∏ k ∈ Finset.range n, (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2) := by
    have h := resultant_eq_prod_eval (U ℝ n) (1 - X ^ 2) 2 (by rw [hdeg12]) (splits_U_real n)
    rw [hdegU, hlcU, prod_roots_U_real_eq] at h
    simpa only [eval_sub, eval_one, eval_pow, eval_X] using h
  have hres_rhs : (U ℝ n).resultant (1 - X ^ 2) n 2 = ((n : ℝ) + 1) ^ 2 := by
    rw [h1, resultant_C_mul_right,
      show (2 : ℕ) = (X - Polynomial.C (1 : ℝ)).natDegree +
        (X - Polynomial.C (-1 : ℝ)).natDegree by
        rw [natDegree_X_sub_C, natDegree_X_sub_C],
      resultant_mul_right (U ℝ n) (X - Polynomial.C 1) (X - Polynomial.C (-1)) n (by rw [hdegU]),
      natDegree_X_sub_C, natDegree_X_sub_C,
      resultant_X_sub_C_right (U ℝ n) n 1 (by rw [hdegU]),
      resultant_X_sub_C_right (U ℝ n) n (-1) (by rw [hdegU]),
      U_eval_one, U_eval_neg_one, Int.cast_negOnePow_natCast]
    push_cast
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ n * ((-1) ^ n * ((n : ℝ) + 1) * ((-1) ^ n * ((-1) ^ n * ((n : ℝ) + 1))))
          = ((-1 : ℝ) ^ n) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
      _ = ((n : ℝ) + 1) ^ 2 := by rw [hsq, one_mul, one_mul]
  rw [← hres_lhs, hres_rhs]

/-- Exact discriminant of the `n`-th real Chebyshev polynomial of the first kind:
`discr (T ℝ n) = 2 ^ ((n - 1) ^ 2) * n ^ n` for all `n ≥ 1`. -/
theorem discr_T_real {n : ℕ} (hn : 1 ≤ n) :
    (T ℝ n).discr = (2 : ℝ) ^ ((n - 1) ^ 2) * (n : ℝ) ^ n := by
  have hdegT : (T ℝ n).natDegree = n := by simp
  have hlcT : (T ℝ n).leadingCoeff = 2 ^ (n - 1) := by simp
  have hpos : 0 < (T ℝ n).degree := by
    rw [degree_T, Int.natAbs_natCast]
    exact_mod_cast hn
  have hres := Polynomial.resultant_deriv hpos
  rw [hdegT, hlcT] at hres
  have hres_eval : (T ℝ n).resultant (derivative (T ℝ n)) n (n - 1) =
      ((2 : ℝ) ^ (n - 1)) ^ (n - 1) *
        ∏ k ∈ Finset.range n,
          (derivative (T ℝ n)).eval (Real.cos ((2 * k + 1) * Real.pi / (2 * n))) := by
    have h := resultant_eq_prod_eval (T ℝ n) (derivative (T ℝ n)) (n - 1)
      (by rw [natDegree_derivative_T_real]) (splits_T_real n)
    rwa [hdegT, hlcT, prod_roots_T_real_eq] at h
  have hderiv_at : ∀ k ∈ Finset.range n,
      (derivative (T ℝ n)).eval (Real.cos ((2 * k + 1) * Real.pi / (2 * n))) *
        Real.sin ((2 * k + 1) * Real.pi / (2 * n)) = (-1 : ℝ) ^ k * n := by
    intro k hk
    set θ := (2 * (k : ℝ) + 1) * Real.pi / (2 * n)
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast,
      mul_assoc, U_real_cos]
    have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = (k : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp only [θ]
      field_simp [hn0]
      ring
    rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    ring
  have hprod_mul : (∏ k ∈ Finset.range n,
      (derivative (T ℝ n)).eval (Real.cos ((2 * k + 1) * Real.pi / (2 * n)))) *
      (∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n))) =
      (-1 : ℝ) ^ (n * (n - 1) / 2) * (n : ℝ) ^ n := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hderiv_at,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
      Finset.prod_const, Finset.card_range]
  have hsin_pos : ∀ k ∈ Finset.range n, 0 < Real.sin ((2 * k + 1) * Real.pi / (2 * n)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hn0 : (0 : ℝ) < 2 * n := by positivity
    rw [div_lt_iff₀ hn0]
    have hk' : (2 * (k : ℝ) + 1) < 2 * n := by exact_mod_cast (by omega : 2 * k + 1 < 2 * n)
    nlinarith [Real.pi_pos]
  have hprod_sin_pos : 0 < ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n)) :=
    Finset.prod_pos hsin_pos
  have hprod_sin_sq : ((2 : ℝ) ^ (n - 1) *
      ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n))) ^ 2 = 1 := by
    rw [mul_pow, ← Finset.prod_pow]
    have hsq : ∀ k ∈ Finset.range n,
        Real.sin ((2 * k + 1) * Real.pi / (2 * n)) ^ 2 =
          1 - Real.cos ((2 * k + 1) * Real.pi / (2 * n)) ^ 2 := fun k _ ↦ by
      linarith [Real.sin_sq_add_cos_sq ((2 * k + 1) * Real.pi / (2 * n))]
    rw [Finset.prod_congr rfl hsq]
    exact prod_one_sub_sq_roots_T_eq n
  have hprod_sin_eq : (2 : ℝ) ^ (n - 1) *
      ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n)) = 1 := by
    have hpos_lhs : 0 < (2 : ℝ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n)) := by positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ (n - 1) *
      ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n)) - 1)]
  set S := ∏ k ∈ Finset.range n, Real.sin ((2 * k + 1) * Real.pi / (2 * n))
  set P := ∏ k ∈ Finset.range n,
      (derivative (T ℝ n)).eval (Real.cos ((2 * k + 1) * Real.pi / (2 * n)))
  have hP : P = (-1 : ℝ) ^ (n * (n - 1) / 2) * (n : ℝ) ^ n * (2 : ℝ) ^ (n - 1) := by
    have h1 : P * S = (-1 : ℝ) ^ (n * (n - 1) / 2) * (n : ℝ) ^ n := hprod_mul
    have h2 : (2 : ℝ) ^ (n - 1) * S = 1 := hprod_sin_eq
    calc
      P = P * ((2 : ℝ) ^ (n - 1) * S) := by rw [h2, mul_one]
      _ = (P * S) * (2 : ℝ) ^ (n - 1) := by ring
      _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * (n : ℝ) ^ n * (2 : ℝ) ^ (n - 1) := by rw [h1]
  rw [hres_eval, hP] at hres
  have hsign_ne : (-1 : ℝ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero hsign_ne h2_ne)
  rw [← hres, ← pow_mul, sq]
  ring

/-- Exact discriminant of the `n`-th integral Chebyshev polynomial of the first kind:
`discr (T ℤ n) = 2 ^ ((n - 1) ^ 2) * n ^ n` for all `n ≥ 1`. -/
theorem discr_T_int {n : ℕ} (hn : 1 ≤ n) :
    (T ℤ n).discr = 2 ^ ((n - 1) ^ 2) * (n : ℤ) ^ n := by
  apply Int.cast_injective (α := ℝ)
  have hmap : (T ℝ n).discr = ((T ℤ n).discr : ℝ) := by
    simpa [map_T] using Polynomial.discr_map_of_natDegree_eq (f := T ℤ n) (Int.castRingHom ℝ) (by
      rw [map_T, natDegree_T, natDegree_T])
  rw [← hmap, discr_T_real hn]
  push_cast
  rfl

/-- Exact discriminant of the `n`-th real Chebyshev polynomial of the second kind:
`discr (U ℝ n) = 2 ^ (n ^ 2) * (n + 1) ^ (n - 2)` for all `n ≥ 2`. -/
theorem discr_U_real {n : ℕ} (hn : 2 ≤ n) :
    (U ℝ n).discr = (2 : ℝ) ^ (n ^ 2) * ((n : ℝ) + 1) ^ (n - 2) := by
  have hdegU : (U ℝ n).natDegree = n := natDegree_U_natCast ℝ n
  have hlcU : (U ℝ n).leadingCoeff = 2 ^ n := leadingCoeff_U_natCast ℝ n
  have hpos : 0 < (U ℝ n).degree := by
    rw [degree_U_natCast]
    exact_mod_cast (by omega : 0 < n)
  have hres := Polynomial.resultant_deriv hpos
  rw [hdegU, hlcU] at hres
  have hres_eval : (U ℝ n).resultant (derivative (U ℝ n)) n (n - 1) =
      ((2 : ℝ) ^ n) ^ (n - 1) *
        ∏ k ∈ Finset.range n,
          (derivative (U ℝ n)).eval (Real.cos ((k + 1) * Real.pi / (n + 1))) := by
    have h := resultant_eq_prod_eval (U ℝ n) (derivative (U ℝ n)) (n - 1)
      (natDegree_derivative_U_real n) (splits_U_real n)
    rwa [hdegU, hlcU, prod_roots_U_real_eq] at h
  have hderiv_at : ∀ k ∈ Finset.range n,
      (derivative (U ℝ n)).eval (Real.cos ((k + 1) * Real.pi / (n + 1))) *
        (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2) =
        (-1 : ℝ) ^ k * ((n : ℝ) + 1) := by
    intro k hk
    set θ := ((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
    have hrel := congr_arg (eval (Real.cos θ)) (add_one_mul_T_eq_poly_in_U (R := ℝ) (n : ℤ))
    simp only [eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_X, Int.cast_natCast,
      eval_natCast] at hrel
    have harg : ((n : ℝ) + 1) * θ = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [θ]; push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
    have hU0 : (U ℝ n).eval (Real.cos θ) = 0 := by
      have hsin : 0 < Real.sin θ := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [div_lt_iff₀ (by positivity)]
        have hk' : (k : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 < n + 1)
        nlinarith [Real.pi_pos]
      have hUs := U_real_cos θ n
      rw [Int.cast_natCast, harg, Real.sin_nat_mul_pi] at hUs
      exact (mul_eq_zero.mp hUs).resolve_right hsin.ne'
    have hTval : (T ℝ ((n : ℤ) + 1)).eval (Real.cos θ) = (-1 : ℝ) ^ (k + 1) := by
      rw [T_real_cos, Int.cast_add, Int.cast_natCast, Int.cast_one, harg, Real.cos_nat_mul_pi]
    rw [hU0, mul_zero, zero_sub, hTval] at hrel
    calc
      (derivative (U ℝ n)).eval (Real.cos θ) * (1 - Real.cos θ ^ 2)
          = -(-((1 - Real.cos θ ^ 2) * (derivative (U ℝ n)).eval (Real.cos θ))) := by ring
      _ = -(((n : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)) := by rw [← hrel]
      _ = (-1 : ℝ) ^ k * ((n : ℝ) + 1) := by rw [pow_succ]; ring
  have hprod_mul : (∏ k ∈ Finset.range n,
      (derivative (U ℝ n)).eval (Real.cos ((k + 1) * Real.pi / (n + 1)))) *
      (∏ k ∈ Finset.range n, (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2)) =
      (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ n := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hderiv_at,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
      Finset.prod_const, Finset.card_range]
  have hprod_sin2 : ((2 : ℝ) ^ n) ^ 2 *
      ∏ k ∈ Finset.range n, (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2) =
      ((n : ℝ) + 1) ^ 2 := prod_one_sub_sq_roots_U_eq n
  set S2 := ∏ k ∈ Finset.range n, (1 - Real.cos ((k + 1) * Real.pi / (n + 1)) ^ 2)
  set P := ∏ k ∈ Finset.range n,
      (derivative (U ℝ n)).eval (Real.cos ((k + 1) * Real.pi / (n + 1)))
  have hS2_ne : S2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_sin2
    have : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hP : P = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ (n - 2) * ((2 : ℝ) ^ n) ^ 2 := by
    apply mul_right_cancel₀ hS2_ne
    calc
      P * S2 = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ n := hprod_mul
      _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ (n - 2) * ((n : ℝ) + 1) ^ 2 := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ (n - 2) * (((2 : ℝ) ^ n) ^ 2 * S2) := by
            rw [hprod_sin2]
      _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ (n - 2) * ((2 : ℝ) ^ n) ^ 2 * S2 := by
            ring
  rw [hres_eval, hP] at hres
  have hsign_ne : (-1 : ℝ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero hsign_ne h2_ne)
  rw [← hres]
  have hexp : n * (n - 1) + 2 * n = n + n ^ 2 := by
    have : n * (n - 1) + n = n ^ 2 := by
      rw [sq, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  symm
  calc
    (-1 : ℝ) ^ (n * (n - 1) / 2) * (2 : ℝ) ^ n *
        ((2 : ℝ) ^ (n ^ 2) * ((n : ℝ) + 1) ^ (n - 2))
        = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((2 : ℝ) ^ (n + n ^ 2)) *
            ((n : ℝ) + 1) ^ (n - 2) := by rw [pow_add]; ring
    _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((2 : ℝ) ^ (n * (n - 1) + 2 * n)) *
          ((n : ℝ) + 1) ^ (n - 2) := by rw [hexp]
    _ = ((2 : ℝ) ^ n) ^ (n - 1) *
          ((-1 : ℝ) ^ (n * (n - 1) / 2) * ((n : ℝ) + 1) ^ (n - 2) * ((2 : ℝ) ^ n) ^ 2) := by
          rw [pow_add, ← pow_mul, mul_comm 2 n, pow_mul]; ring

/-- Exact discriminant of the `n`-th integral Chebyshev polynomial of the second kind:
`discr (U ℤ n) = 2 ^ (n ^ 2) * (n + 1) ^ (n - 2)` for all `n ≥ 2`. -/
theorem discr_U_int {n : ℕ} (hn : 2 ≤ n) :
    (U ℤ n).discr = 2 ^ (n ^ 2) * ((n : ℤ) + 1) ^ (n - 2) := by
  apply Int.cast_injective (α := ℝ)
  have hmap : (U ℝ n).discr = ((U ℤ n).discr : ℝ) := by
    simpa [map_U] using Polynomial.discr_map_of_natDegree_eq (f := U ℤ n) (Int.castRingHom ℝ) (by
      rw [map_U, natDegree_U_natCast, natDegree_U_natCast])
  rw [← hmap, discr_U_real hn]
  push_cast
  rfl

/-- Concrete witness: the discriminant of `T_3(X) = 4X^3 - 3X` over `ℤ` is `432`. -/
theorem discr_T_three : (T ℤ 3).discr = 432 := by
  have h := discr_T_int (n := 3) (by omega)
  norm_num at h
  exact h

/-- Concrete witness: the discriminant of `U_3(X) = 8X^3 - 4X` over `ℤ` is `2048`. -/
theorem discr_U_three : (U ℤ 3).discr = 2048 := by
  have h := discr_U_int (n := 3) (by omega)
  norm_num at h
  exact h

/-! ### Section 3: Hyperbolic `cosh` Identity and Sharp Exponential Bounds -/

/-- Sharp exponential bounds for `T_n(cosh t)`: for `n ≥ 1` and `t > 0`,
`exp (n * t) / 2 < T_n(cosh t) < exp (n * t)`. -/
theorem T_real_cosh_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.exp ((n : ℝ) * t) / 2 < (T ℝ n).eval (Real.cosh t) ∧
      (T ℝ n).eval (Real.cosh t) < Real.exp ((n : ℝ) * t) := by
  rw [T_real_cosh, Int.cast_natCast, Real.cosh_eq]
  have hnt : 0 < (n : ℝ) * t := mul_pos (by exact_mod_cast hn) ht
  have hexp_pos : 0 < Real.exp (-((n : ℝ) * t)) := Real.exp_pos _
  have hexp_lt : Real.exp (-((n : ℝ) * t)) < Real.exp ((n : ℝ) * t) :=
    Real.exp_lt_exp.mpr (by linarith)
  constructor <;> linarith

/-- Exact exponential sum expansion of `U_n(cosh t)`: for all `n : ℕ` and `t : ℝ`,
`U_n(cosh t) = ∑ k ∈ Finset.range (n + 1), exp ((n - 2 * k) * t)`. -/
theorem U_real_cosh_eq_sum_exp (n : ℕ) (t : ℝ) :
    (U ℝ n).eval (Real.cosh t) =
      ∑ k ∈ Finset.range (n + 1), Real.exp (((n : ℝ) - 2 * (k : ℝ)) * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hsinh : Real.sinh t ≠ 0 := by
      intro h0
      rw [Real.sinh_eq, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have he : Real.exp t = Real.exp (-t) := sub_eq_zero.mp h0
        have : t = -t := Real.exp_injective he
        exact ht (by linarith)
      · norm_num at h0
    apply mul_right_cancel₀ hsinh
    rw [U_real_cosh, Int.cast_natCast, Real.sinh_eq, Real.sinh_eq]
    rw [Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        Real.exp (((n : ℝ) - 2 * (k : ℝ)) * t) * ((Real.exp t - Real.exp (-t)) / 2) =
          (Real.exp (((n : ℝ) + 1 - 2 * (k : ℝ)) * t) -
            Real.exp (((n : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) * t)) / 2 := by
      intro k _
      rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> push_cast <;> ring_nf
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have htele := Finset.sum_range_sub'
      (fun k : ℕ ↦ Real.exp (((n : ℝ) + 1 - 2 * (k : ℝ)) * t)) (n + 1)
    rw [htele]
    push_cast
    congr 2 <;> ring_nf

/-- Sharp exponential bounds for `U_n(cosh t)`: for `n ≥ 1` and `t > 0`,
`exp (n * t) < U_n(cosh t) < (n + 1) * exp (n * t)`. -/
theorem U_real_cosh_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.exp ((n : ℝ) * t) < (U ℝ n).eval (Real.cosh t) ∧
      (U ℝ n).eval (Real.cosh t) < ((n : ℝ) + 1) * Real.exp ((n : ℝ) * t) := by
  rw [U_real_cosh_eq_sum_exp]
  constructor
  · rw [Finset.sum_range_succ']
    have h0 : Real.exp (((n : ℝ) - 2 * (0 : ℕ)) * t) = Real.exp ((n : ℝ) * t) := by
      simp
    rw [h0]
    have hpos : 0 < ∑ k ∈ Finset.range n,
        Real.exp (((n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * t) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos _) (Finset.nonempty_range_iff.mpr (by omega))
    linarith
  · have hle : ∀ k ∈ Finset.range (n + 1),
        Real.exp (((n : ℝ) - 2 * (k : ℝ)) * t) ≤ Real.exp ((n : ℝ) * t) := by
      intro k _
      refine Real.exp_le_exp.mpr ?_
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlt_last : Real.exp (((n : ℝ) - 2 * (n : ℝ)) * t) < Real.exp ((n : ℝ) * t) := by
      refine Real.exp_lt_exp.mpr ?_
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hstrict : ∑ k ∈ Finset.range (n + 1), Real.exp (((n : ℝ) - 2 * (k : ℝ)) * t) <
        ∑ _k ∈ Finset.range (n + 1), Real.exp ((n : ℝ) * t) :=
      Finset.sum_lt_sum hle ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hlt_last⟩
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hstrict

end Polynomial.Chebyshev
