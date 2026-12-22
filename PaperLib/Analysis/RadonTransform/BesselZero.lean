module

public import Mathlib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Real Bessel Functions of the First Kind, Jacobi--Anger Integrals, and Zeros of $J_0$

This module defines the real-variable Bessel function of the first kind `Real.besselJ` of real
order $\nu$ at a real argument $x$, mirroring `TauCeti.Analysis.SpecialFunctions.BesselI`, bridges
natural orders to Mathlib's `Complex.besselJ`, establishes the Jacobi--Anger angular character
integrals and uniform contraction bound $|J_n(x)| \le 1$, and develops the Sturm--Picone oscillation
and ordered positive zero sequence `Real.besselJZero` of $J_0$:
1. **Real Bessel function `Real.besselJ`**: regularized hypergeometric definition, `Real.rpow`
   representation, bridge `Real.ofReal_besselJ_natCast` to `Complex.besselJ`, power series
   `Real.hasSum_besselJ` and `Real.hasSum_besselJ_natCast`, parity (`Real.besselJ_natCast_neg`,
   `Real.even_besselJ_zero`, `Real.odd_besselJ_one`), real analyticity, $C^\infty$ smoothness,
   continuity, and ladder derivatives $J_0' = -J_1$ and $(x^n J_n)' = x^n J_{n-1}$ ($n \ge 1$).
2. **Jacobi--Anger character integrals**: `Real.integral_jacobiAnger_neg_pi_to_pi`, phase-shifted
   and unshifted-character forms `Real.integral_jacobiAnger_sub` and
   `Real.integral_jacobiAnger_phase`, zero-order form `Real.integral_exp_I_mul_cos_sub`, and
   uniform bound `Real.abs_besselJ_natCast_le_one` ($|J_n(x)| \le 1$).
3. **Bessel ODE, Liouville normal form, Sturm--Picone oscillation, and positive zeros of $J_0$**:
   zero-order Bessel ODE `Real.besselJ_zero_ode`, Liouville normal form
   `Real.sqrt_mul_besselJ_zero_liouville_ode`, open- and closed-interval Sturm--Picone zeros,
   unboundedness and infinitude of positive zeros, isolated and simple positive zeros, finiteness on
   $(0, R]$, strictly increasing divergent enumeration `Real.besselJZero`, complete positive-zero
   characterization, and enumeration uniqueness `Real.eq_besselJZero_of_strictMono`.

## Main declarations

- `Real.besselJ`, `Real.besselJ_eq_rpow_mul`, `Real.ofReal_besselJ_natCast`, `Real.besselJ_zero`,
  `Real.besselJ_zero_zero`, `Real.hasSum_besselJ`, `Real.hasSum_besselJ_natCast`,
  `Real.besselJ_natCast_neg`, `Real.even_besselJ_zero`, `Real.odd_besselJ_one`,
  `Real.analyticAt_besselJ_natCast`, `Real.contDiff_besselJ_natCast`,
  `Real.continuous_besselJ_natCast`, `Real.hasDerivAt_besselJ_zero`, `Real.deriv_besselJ_zero`,
  `Real.hasDerivAt_pow_mul_besselJ_natCast`, `Real.deriv_pow_mul_besselJ_natCast`,
  `Real.hasDerivAt_mul_besselJ_one`
- `Real.integral_jacobiAnger_neg_pi_to_pi`, `Real.integral_jacobiAnger_sub`,
  `Real.integral_jacobiAnger_phase`, `Real.integral_exp_I_mul_cos_sub`,
  `Real.abs_besselJ_natCast_le_one`
- `Real.besselJ_zero_ode`, `Real.contDiffOn_sqrt_mul_besselJ_zero`,
  `Real.sqrt_mul_besselJ_zero_liouville_ode`, `Real.exists_besselJ_zero_mem_Ioo`,
  `Real.exists_besselJ_zero_mem_Icc`, `Real.not_bddAbove_posZeros_besselJ_zero`,
  `Real.infinite_posZeros_besselJ_zero`, `Real.eventually_besselJ_zero_ne_zero`,
  `Real.deriv_besselJ_zero_ne_zero_of_eq_zero`
- `Real.besselJZero`, `Real.strictMono_besselJZero`, `Real.besselJZero_pos`,
  `Real.besselJ_besselJZero`, `Real.tendsto_besselJZero_atTop`,
  `Real.besselJ_zero_eq_zero_iff_exists_besselJZero`,
  `Real.finite_posZeros_besselJ_zero_inter_Ioc`, `Real.eq_besselJZero_of_strictMono`

## References

* R. B. Paris, *On some F\'ejer-type trigonometric sums*, arXiv:2012.01423 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open Complex (I)
open scoped Nat Topology Real ContDiff

namespace Real

/-- The Bessel function of the first kind $J_\nu(x)$ of real order $\nu$ at a real argument $x$,
defined as the real part of $(x / 2)^\nu \, {}_0\tilde{F}_1(; \nu + 1; -(x / 2)^2)$. -/
@[pp_nodot]
def besselJ (ν x : ℝ) : ℝ :=
  (((x : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re

/-- Unfolds `Real.besselJ` to its defining real-part formula. -/
lemma besselJ_def (ν x : ℝ) :
    besselJ ν x =
      (((x : ℂ) / 2) ^ (ν : ℂ) *
        Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re := rfl

/-- Real-power representation $J_\nu(x) = (x / 2)^\nu \, \mathrm{Re}\,{}_0\tilde{F}_1(; \nu + 1;
-(x / 2)^2)$. -/
theorem besselJ_eq_rpow_mul (ν x : ℝ) :
    besselJ ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re := by
  have hF := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-((x / 2) ^ 2))
  rw [besselJ_def, rpow_def]
  push_cast at hF ⊢
  rw [Complex.mul_re, hF, mul_zero, sub_zero]

/-- For natural orders $n \in \mathbb{N}$, `Real.besselJ` agrees with `Complex.besselJ` on the real
axis. -/
theorem ofReal_besselJ_natCast (n : ℕ) (x : ℝ) :
    (besselJ (n : ℝ) x : ℂ) = Complex.besselJ (n : ℂ) (x : ℂ) := by
  have hF := Complex.regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) + 1) (-((x / 2) ^ 2))
  have hre : ((Complex.regularizedHGFun 0 {(((n : ℝ) + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re : ℂ) =
      Complex.regularizedHGFun 0 {(((n : ℝ) + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ) := by
    apply Complex.ext
    · simp
    · exact hF.symm
  rw [besselJ_eq_rpow_mul, rpow_natCast, Complex.ofReal_mul, hre, Complex.besselJ_def]
  push_cast
  rw [Complex.cpow_natCast]

/-- Value of $J_\nu(0)$: $1$ when $\nu = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem besselJ_zero (ν : ℝ) : besselJ ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, besselJ_eq_rpow_mul]
  · simp [besselJ_eq_rpow_mul, zero_rpow h]

/-- Value $J_0(0) = 1$ at the origin. -/
@[grind =]
theorem besselJ_zero_zero : besselJ 0 0 = 1 := by simp

/-- Power-series expansion $J_\nu(x) = \sum_{j=0}^\infty \frac{(-1)^j (x / 2)^{2j + \nu}}{j!\,
\Gamma(j + \nu + 1)}$ at every real argument $x$. -/
theorem hasSum_besselJ (ν x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)))
      (besselJ ν x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [besselJ_zero]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℝ) using 1
      ext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · simp [hj.ne']
    · convert hasSum_zero with j
      by_cases h : 2 * (j : ℝ) + ν = 0
      · have hj : (j : ℝ) + ν + 1 = -((j - 1 : ℕ) : ℝ) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd (by simpa using h) hν
          · push_cast [Nat.one_le_iff_ne_zero.mpr hj.ne']
            linarith
        rw [hj, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · rw [zero_div, zero_rpow h, mul_zero, zero_div]
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hcast (j : ℕ) : 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) := by
    push_cast
    ring
  have hadd (j : ℕ) : (j : ℝ) + ν + 1 = ν + 1 + j := by ring
  rw [besselJ_eq_rpow_mul]
  convert (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    (-((x / 2) ^ 2))).mul_left ((x / 2) ^ ν) using 2 with j
  rw [hcast, rpow_add_natCast hx2, neg_pow ((x / 2) ^ 2) j, pow_mul, hadd]
  ring

/-- Power-series expansion $J_n(x) = \sum_{j=0}^\infty \frac{(-1)^j (x / 2)^{2j + n}}{j!\,(j + n)!}$
for natural orders $n \in \mathbb{N}$. -/
theorem hasSum_besselJ_natCast (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) / (j ! * (j + n)!))
      (besselJ (n : ℝ) x) := by
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← Nat.cast_add, rpow_natCast,
    Gamma_nat_eq_factorial] using hasSum_besselJ (n : ℝ) x

/-- Reflection parity $J_n(-x) = (-1)^n J_n(x)$ for natural orders $n \in \mathbb{N}$. -/
theorem besselJ_natCast_neg (n : ℕ) (x : ℝ) :
    besselJ (n : ℝ) (-x) = (-1 : ℝ) ^ n * besselJ (n : ℝ) x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    ofReal_besselJ_natCast, ofReal_besselJ_natCast, Complex.ofReal_neg,
    show (n : ℂ) = ((n : ℤ) : ℂ) by simp, Complex.besselJ_int_neg, zpow_natCast]

/-- Evenness of $J_0$ on $\mathbb{R}$. -/
theorem even_besselJ_zero : Function.Even (besselJ 0) := fun x ↦ by
  simpa using besselJ_natCast_neg 0 x

/-- Oddness of $J_1$ on $\mathbb{R}$. -/
theorem odd_besselJ_one : Function.Odd (besselJ 1) := fun x ↦ by
  simpa using besselJ_natCast_neg 1 x

/-- Real analyticity of $J_n$ on $\mathbb{R}$ for every natural order $n \in \mathbb{N}$. -/
theorem analyticAt_besselJ_natCast (n : ℕ) (x : ℝ) : AnalyticAt ℝ (besselJ (n : ℝ)) x := by
  have heq : besselJ (n : ℝ) = fun y : ℝ ↦ (Complex.besselJ ((n : ℤ) : ℂ) (y : ℂ)).re := by
    ext y
    rw [Int.cast_natCast, ← ofReal_besselJ_natCast, Complex.ofReal_re]
  rw [heq]
  have hC : AnalyticAt ℝ (Complex.besselJ ((n : ℤ) : ℂ)) (x : ℂ) :=
    (Complex.analyticAt_besselJ_int n (x : ℂ)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hC.comp (Complex.ofRealCLM.analyticAt x))

/-- Smoothness ($C^\infty$) of $J_n$ on $\mathbb{R}$ for every natural order $n \in \mathbb{N}$. -/
@[fun_prop]
theorem contDiff_besselJ_natCast (n : ℕ) : ContDiff ℝ ∞ (besselJ (n : ℝ)) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_besselJ_natCast n x

/-- Continuity of $J_n$ on $\mathbb{R}$ for every natural order $n \in \mathbb{N}$. -/
@[fun_prop]
theorem continuous_besselJ_natCast (n : ℕ) : Continuous (besselJ (n : ℝ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_besselJ_natCast n x).continuousAt

/-! ### Jacobi--Anger character integrals and uniform bound -/

private lemma hasSum_integral_cexp_cos_mul_cexp (x : ℝ) (n : ℤ) :
    HasSum (fun k : ℕ ↦ (((I * (x : ℂ)) ^ k / k !) *
        ∫ θ in -π..π, (cos θ : ℂ) ^ k * Complex.exp (n * θ * I)))
      (∫ θ in -π..π, Complex.exp (I * (x : ℂ) * cos θ) * Complex.exp (n * θ * I)) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ |x| ^ k / k !)
    (fun k ↦ by fun_prop) (fun k ↦ MeasureTheory.ae_of_all _ fun θ _ ↦ ?_)
    (MeasureTheory.ae_of_all _ fun _ _ ↦ summable_pow_div_factorial |x|)
    intervalIntegrable_const (MeasureTheory.ae_of_all _ fun θ _ ↦ ?_)
  · have harg : (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    have hexp : ‖Complex.exp (n * θ * I)‖ = 1 := by
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hcos : ‖(cos θ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_cos_le_one θ
    have hIx : ‖I * (x : ℂ)‖ = |x| := by simp
    simpa [hexp, hIx] using
      mul_le_of_le_one_right (by positivity : 0 ≤ |x| ^ k / k !) (pow_le_one₀ (norm_nonneg _) hcos)
  · have hexp := (NormedSpace.expSeries_div_hasSum_exp (I * (x : ℂ) * cos θ)).mul_right
      (Complex.exp (n * θ * I))
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    convert hexp using 2 with k
    ring

/-- **Jacobi--Anger character integral** on $[-\pi, \pi]$:
$\int_{-\pi}^{\pi} e^{i n \theta} e^{i x \cos\theta}\,d\theta = 2\pi i^n J_n(x)$. -/
theorem integral_jacobiAnger_neg_pi_to_pi (n : ℕ) (x : ℝ) :
    ∫ θ in -π..π, Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (x : ℂ) * cos θ) =
      2 * π * I ^ n * (besselJ (n : ℝ) x : ℂ) := by
  have h := hasSum_integral_cexp_cos_mul_cexp x n
  simp only [TauCeti.integral_cos_pow_mul_cexp] at h
  rw [Int.cast_natCast] at h
  have hz : ∀ k ∉ Set.range (fun l : ℕ ↦ 2 * l + n),
      (((I * (x : ℂ)) ^ k / k !) * (∑ m ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * k.choose m *
        if 2 * (m : ℤ) - k + n = 0 then 2 * (π : ℂ) else 0)) = 0 := by
    intro k hk
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    have hne : 2 * (m : ℤ) - k + n ≠ 0 := fun hm ↦ hk ⟨m, by dsimp only; omega⟩
    rw [ite_eq_right hne, mul_zero]
  have hinj : Function.Injective fun l : ℕ ↦ 2 * l + n := fun a b hab ↦ by simpa using hab
  rw [← hinj.hasSum_iff hz] at h
  have hswap : (∫ θ in -π..π,
      Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (x : ℂ) * cos θ)) =
      ∫ θ in -π..π, Complex.exp (I * (x : ℂ) * cos θ) * Complex.exp ((n : ℂ) * θ * I) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [mul_comm]
      congr 2
      ring
  rw [hswap]
  refine h.unique ?_
  convert (Complex.hasSum_ofReal.mpr (hasSum_besselJ_natCast n x)).mul_left
    (2 * (π : ℂ) * I ^ n) using 2 with l
  dsimp only [Function.comp_apply]
  have heq0 : 2 * (l : ℤ) - ↑(2 * l + n) + (n : ℤ) = 0 := by
    push_cast
    ring
  rw [Finset.sum_eq_single l (fun m _ hm ↦ by rw [ite_eq_right (by omega), mul_zero])
    (fun hl ↦ absurd (Finset.mem_range.mpr (by omega)) hl), ite_eq_left heq0]
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ 2 * l + n)
  have hsub : 2 * l + n - l = l + n := by omega
  rw [hsub] at hfac
  have hc : ((2 * l + n).choose l : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hI : I ^ (2 * l + n) = (-1 : ℂ) ^ l * I ^ n := by rw [pow_add, pow_mul, Complex.I_sq]
  rw [mul_pow I (x : ℂ), hI, ← hfac]
  push_cast
  field_simp
  ring

/-- Phase-shifted Jacobi--Anger character integral on $[0, 2\pi]$:
$\int_0^{2\pi} e^{i n (\theta - \phi)} e^{i x \cos(\theta - \phi)}\,d\theta =
2\pi i^n J_n(x)$. -/
theorem integral_jacobiAnger_sub (n : ℕ) (x ϕ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (I * (n : ℂ) * (θ - ϕ)) * Complex.exp (I * (x : ℂ) * cos (θ - ϕ)) =
      2 * π * I ^ n * (besselJ (n : ℝ) x : ℂ) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (I * (n : ℂ) * u) * Complex.exp (I * (x : ℂ) * cos u)
  have hper : Function.Periodic g (2 * π) := fun u ↦ by
    dsimp only [g]
    have hexp : Complex.exp (I * (n : ℂ) * ((u + 2 * π : ℝ) : ℂ)) =
        Complex.exp (I * (n : ℂ) * (u : ℂ)) := by
      have harg : I * (n : ℂ) * ((u + 2 * π : ℝ) : ℂ) =
          I * (n : ℂ) * (u : ℂ) + (n : ℕ) * (2 * π * I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hexp, cos_add_two_pi]
  have hsub : (∫ θ in (0 : ℝ)..(2 * π), g (θ - ϕ)) = ∫ u in (-ϕ)..(2 * π - ϕ), g u := by
    simp [zero_sub, intervalIntegral.integral_comp_sub_right g ϕ]
  have hshift := hper.intervalIntegral_add_eq (-ϕ) (-π)
  rw [show -ϕ + 2 * π = 2 * π - ϕ by ring, show -π + 2 * π = π by ring] at hshift
  have hg : (∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (I * (n : ℂ) * (θ - ϕ)) * Complex.exp (I * (x : ℂ) * cos (θ - ϕ))) =
      ∫ θ in (0 : ℝ)..(2 * π), g (θ - ϕ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [g]
      push_cast
      rfl
  exact hg.trans (hsub.trans (hshift.trans (integral_jacobiAnger_neg_pi_to_pi n x)))

/-- Unshifted-character Jacobi--Anger integral on $[0, 2\pi]$:
$\int_0^{2\pi} e^{i n \theta} e^{i x \cos(\theta - \phi)}\,d\theta =
2\pi i^n e^{i n \phi} J_n(x)$. -/
theorem integral_jacobiAnger_phase (n : ℕ) (x ϕ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (x : ℂ) * cos (θ - ϕ)) =
      2 * π * I ^ n * Complex.exp (I * (n : ℂ) * ϕ) * (besselJ (n : ℝ) x : ℂ) := by
  have hcongr : (∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (x : ℂ) * cos (θ - ϕ))) =
      ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (I * (n : ℂ) * ϕ) *
        (Complex.exp (I * (n : ℂ) * (θ - ϕ)) * Complex.exp (I * (x : ℂ) * cos (θ - ϕ))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hexp : Complex.exp (I * (n : ℂ) * θ) =
          Complex.exp (I * (n : ℂ) * ϕ) * Complex.exp (I * (n : ℂ) * (θ - ϕ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hexp, mul_assoc]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_jacobiAnger_sub]
  ring

/-- Zero-order Jacobi--Anger integral $\int_0^{2\pi} e^{i x \cos(\theta - \phi)}\,d\theta =
2\pi J_0(x)$. -/
theorem integral_exp_I_mul_cos_sub (x ϕ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (I * (x : ℂ) * cos (θ - ϕ)) =
      2 * π * (besselJ 0 x : ℂ) := by
  simpa using integral_jacobiAnger_sub 0 x ϕ

/-- Uniform modulus bound $|J_n(x)| \le 1$ for every $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem abs_besselJ_natCast_le_one (n : ℕ) (x : ℝ) : |besselJ (n : ℝ) x| ≤ 1 := by
  have h := congrArg (‖·‖) (integral_jacobiAnger_neg_pi_to_pi n x)
  have hbound : ‖∫ θ in -π..π,
      Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (x : ℂ) * cos θ)‖ ≤ 1 * |π - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have h1 : I * (n : ℂ) * θ = ((n * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    have h2 : I * (x : ℂ) * cos θ = ((x * cos θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le] at h
  rw [h, sub_neg_eq_add, ← two_mul, abs_of_pos two_pi_pos, one_mul] at hbound
  exact le_of_mul_le_mul_left (by linarith) two_pi_pos

/-! ### Bessel ODE, Sturm--Picone oscillation, and ordered positive zeros of $J_0$ -/

private lemma besselJ_zero_left_eq_hg (x : ℝ) :
    besselJ 0 x = (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re := by
  rw [besselJ_eq_rpow_mul, rpow_zero, one_mul, zero_add]

private lemma besselJ_one_left_eq_hg (x : ℝ) :
    besselJ 1 x =
      (x / 2) * (Complex.regularizedHGFun 0 {((2 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re := by
  rw [besselJ_eq_rpow_mul, rpow_one, show (1 : ℝ) + 1 = 2 by norm_num]

/-- Derivative identity $J_0'(x) = -J_1(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_besselJ_zero (x : ℝ) :
    HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have hquad : HasDerivAt (fun y : ℝ ↦ -((y / 2) ^ 2)) (-x / 2) x := by
    convert (((hasDerivAt_id' x).div_const 2).pow 2).neg using 1
    ring
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1
    (-((x / 2) ^ 2))).comp x hquad
  have h12 : ((1 : ℝ) : ℂ) + 1 = ((2 : ℝ) : ℂ) := by
    push_cast
    ring
  refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply]
    exact besselJ_zero_left_eq_hg y
  · rw [besselJ_one_left_eq_hg, h12]
    ring

/-- Pointwise derivative $J_0'(x) = -J_1(x)$ on $\mathbb{R}$. -/
theorem deriv_besselJ_zero (x : ℝ) : deriv (besselJ 0) x = -besselJ 1 x :=
  (hasDerivAt_besselJ_zero x).deriv

/-- Ladder derivative identity $\frac{d}{dx}\bigl(x^n J_n(x)\bigr) = x^n J_{n - 1}(x)$ for every
natural order $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem hasDerivAt_pow_mul_besselJ_natCast {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ n * besselJ (n : ℝ) y)
      (x ^ n * besselJ ((n - 1 : ℕ) : ℝ) x) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hquad : HasDerivAt (fun y : ℝ ↦ -((y / 2) ^ 2)) (-x / 2) x := by
    convert (((hasDerivAt_id' x).div_const 2).pow 2).neg using 1
    ring
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (m + 2)
    (-((x / 2) ^ 2))).comp x hquad
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * m + 2) / 2 ^ (m + 1))
      ((m + 1 : ℝ) * x ^ (2 * m + 1) / 2 ^ m) x := by
    convert (hasDerivAt_pow (2 * m + 2) x).div_const (2 ^ (m + 1) : ℝ) using 1
    push_cast
    ring
  have heq : (fun y : ℝ ↦ y ^ (m + 1) * besselJ ((m + 1 : ℕ) : ℝ) y) =
      fun y : ℝ ↦ (y ^ (2 * m + 2) / 2 ^ (m + 1)) *
        (Complex.regularizedHGFun 0 {((m + 2 : ℝ) : ℂ)} (-((y / 2) ^ 2) : ℝ)).re := by
    ext y
    rw [besselJ_eq_rpow_mul, rpow_natCast, div_pow y 2 (m + 1),
      show (((m + 1 : ℕ) : ℝ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    ring
  rw [heq]
  refine (hpow.mul hF).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hcontig := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((m + 1 : ℝ) : ℂ)
      ((-((x / 2) ^ 2) : ℝ) : ℂ))
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hcontig
  rw [besselJ_eq_rpow_mul, rpow_natCast, div_pow x 2 m,
    show (((m : ℝ) + 1 : ℝ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((m + 2 : ℝ) : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) + 2 by push_cast; ring,
    show ((m + 2 : ℝ) : ℂ) = ((m + 1 : ℝ) : ℂ) + 1 by push_cast; ring, hcontig]
  ring

/-- Pointwise ladder derivative $\frac{d}{dx}\bigl(x^n J_n(x)\bigr) = x^n J_{n - 1}(x)$ for every
natural order $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem deriv_pow_mul_besselJ_natCast {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (fun y : ℝ ↦ y ^ n * besselJ (n : ℝ) y) x =
      x ^ n * besselJ ((n - 1 : ℕ) : ℝ) x :=
  (hasDerivAt_pow_mul_besselJ_natCast hn x).deriv

/-- Derivative identity $\frac{d}{dx}(x J_1(x)) = x J_0(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_mul_besselJ_one (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * besselJ 1 y) (x * besselJ 0 x) x := by
  simpa using hasDerivAt_pow_mul_besselJ_natCast le_rfl x

/-- Zero-order Bessel differential equation $x J_0''(x) + J_0'(x) + x J_0(x) = 0$ on
$\mathbb{R}$. -/
theorem besselJ_zero_ode (x : ℝ) :
    x * deriv (deriv (besselJ 0)) x + deriv (besselJ 0) x + x * besselJ 0 x = 0 := by
  have hd1 : deriv (besselJ 0) = fun y ↦ -besselJ 1 y := funext deriv_besselJ_zero
  have hd_b1 : DifferentiableAt ℝ (besselJ 1) x := by
    simpa using (analyticAt_besselJ_natCast 1 x).differentiableAt
  have hprod : HasDerivAt (fun y : ℝ ↦ y * besselJ 1 y)
      (1 * besselJ 1 x + x * deriv (besselJ 1) x) x :=
    (hasDerivAt_id' x).mul hd_b1.hasDerivAt
  have heq_d := hprod.unique (hasDerivAt_mul_besselJ_one x)
  rw [hd1, deriv.fun_neg]
  linarith

/-- Smoothness ($C^\infty$) of $x \mapsto \sqrt{x}\,J_0(x)$ on $(0, \infty)$. -/
theorem contDiffOn_sqrt_mul_besselJ_zero :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ √x * besselJ 0 x) (Ioi 0) :=
  (show ContDiffOn ℝ ∞ sqrt (Ioi 0) from fun _ (hx : 0 < _) ↦
    (contDiffAt_sqrt hx.ne').contDiffWithinAt).mul
    (by simpa using (contDiff_besselJ_natCast 0).contDiffOn)

private lemma hasDerivAt_sqrt_mul_besselJ_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ 0 y)
      (1 / (2 * √x) * besselJ 0 x + √x * deriv (besselJ 0) x) x := by
  have hd_J0 : DifferentiableAt ℝ (besselJ 0) x := by
    simpa using (analyticAt_besselJ_natCast 0 x).differentiableAt
  exact (hasDerivAt_sqrt hx.ne').mul hd_J0.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJ_zero_aux {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y)
      (-(1 + 1 / (4 * x ^ 2)) * (√x * besselJ 0 x)) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hsqrt_ne : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hsq : √x ^ 2 = x := sq_sqrt hx.le
  have hd_sqrt : HasDerivAt sqrt (1 / (2 * √x)) x := hasDerivAt_sqrt hx_ne
  have hd_inv_sqrt : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * √y) (2 * (1 / (2 * √x))) x := hd_sqrt.const_mul 2
    refine (h1.inv (mul_ne_zero two_ne_zero hsqrt_ne)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ one_div (2 * √y)) |>.congr_deriv ?_
    field_simp [hx_ne, hsqrt_ne]
    rw [hsq]
    ring
  have hd_J0 : HasDerivAt (besselJ 0) (deriv (besselJ 0) x) x := by
    have h0 : DifferentiableAt ℝ (besselJ 0) x := by
      simpa using (analyticAt_besselJ_natCast 0 x).differentiableAt
    exact h0.hasDerivAt
  have hd_dJ0 : HasDerivAt (deriv (besselJ 0)) (deriv (deriv (besselJ 0)) x) x := by
    have hd_b1 : DifferentiableAt ℝ (besselJ 1) x := by
      simpa using (analyticAt_besselJ_natCast 1 x).differentiableAt
    have hd_d : DifferentiableAt ℝ (deriv (besselJ 0)) x := by
      rw [funext deriv_besselJ_zero]
      exact hd_b1.neg
    exact hd_d.hasDerivAt
  refine ((hd_inv_sqrt.mul hd_J0).add (hd_sqrt.mul hd_dJ0)).congr_deriv ?_
  have ho := besselJ_zero_ode x
  field_simp [hx_ne, hsqrt_ne]
  rw [hsq]
  linear_combination 8 * x ^ 2 * ho

/-- Liouville normal-form differential equation
$u''(x) + \bigl(1 + \frac{1}{4 x^2}\bigr) u(x) = 0$ for $u(x) = \sqrt{x}\,J_0(x)$ on
$(0, \infty)$. -/
theorem sqrt_mul_besselJ_zero_liouville_ode {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (fun y : ℝ ↦ √y * besselJ 0 y) x +
      (1 + 1 / (4 * x ^ 2)) * (√x * besselJ 0 x) = 0 := by
  have h1 : deriv (fun y : ℝ ↦ √y * besselJ 0 y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (hasDerivAt_sqrt_mul_besselJ_zero hy).deriv
  have h2 := ((hasDerivAt_deriv_sqrt_mul_besselJ_zero_aux hx).congr_of_eventuallyEq h1).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
  ring

private lemma hasDerivAt_besselSturmWronskian (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦
        (1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y) * sin (y - a) -
          (√y * besselJ 0 y) * cos (y - a))
      (-(1 / (4 * x ^ 2)) * √x * besselJ 0 x * sin (x - a)) x := by
  have hd_sin : HasDerivAt (fun y : ℝ ↦ sin (y - a)) (cos (x - a)) x := by
    have h := (hasDerivAt_sin (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  have hd_cos : HasDerivAt (fun y : ℝ ↦ cos (y - a)) (-sin (x - a)) x := by
    have h := (hasDerivAt_cos (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  refine (((hasDerivAt_deriv_sqrt_mul_besselJ_zero_aux hx).mul hd_sin).sub
    ((hasDerivAt_sqrt_mul_besselJ_zero hx).mul hd_cos)).congr_deriv ?_
  ring

/-- **Open-interval Sturm--Picone Oscillation for $J_0$**: for every $a > 0$ with
$J_0(a) \neq 0$, the open interval $(a, a + \pi)$ contains at least one zero of $J_0$. -/
theorem exists_besselJ_zero_mem_Ioo {a : ℝ} (ha : 0 < a) (hna : besselJ 0 a ≠ 0) :
    ∃ x ∈ Ioo a (a + π), besselJ 0 x = 0 := by
  by_contra! hne
  have hcont0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hab : a ≤ a + π := by linarith [pi_pos]
  have hne_Ico : ∀ x ∈ Ico a (a + π), besselJ 0 x ≠ 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · exact hna
    · exact hne x ⟨hlt, hx.2⟩
  have hsign : ((∀ x ∈ Icc a (a + π), 0 ≤ besselJ 0 x) ∧ 0 < besselJ 0 a) ∨
      ((∀ x ∈ Icc a (a + π), besselJ 0 x ≤ 0) ∧ besselJ 0 a < 0) := by
    rcases lt_or_gt_of_ne hna with hneg | hpos
    · right
      refine ⟨fun x hx ↦ ?_, hneg⟩
      by_contra! hx_pos
      obtain ⟨c, hc, hc0⟩ :=
        intermediate_value_Icc hx.1 hcont0.continuousOn ⟨hneg.le, hx_pos.le⟩
      have hc_lt : c < a + π := lt_of_le_of_ne (hc.2.trans hx.2) fun heq ↦
        hx_pos.ne' (by rw [le_antisymm hx.2 (heq ▸ hc.2), ← heq, hc0])
      exact hne_Ico c ⟨hc.1, hc_lt⟩ hc0
    · left
      refine ⟨fun x hx ↦ ?_, hpos⟩
      by_contra! hx_neg
      obtain ⟨c, hc, hc0⟩ :=
        intermediate_value_Icc' hx.1 hcont0.continuousOn ⟨hx_neg.le, hpos.le⟩
      have hc_lt : c < a + π := lt_of_le_of_ne (hc.2.trans hx.2) fun heq ↦
        hx_neg.ne (by rw [le_antisymm hx.2 (heq ▸ hc.2), ← heq, hc0])
      exact hne_Ico c ⟨hc.1, hc_lt⟩ hc0
  let W : ℝ → ℝ := fun y ↦
    (1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y) * sin (y - a) -
      (√y * besselJ 0 y) * cos (y - a)
  let W' : ℝ → ℝ := fun y ↦ -(1 / (4 * y ^ 2)) * √y * besselJ 0 y * sin (y - a)
  have hW_deriv : ∀ x ∈ uIcc a (a + π), HasDerivAt W (W' x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ hasDerivAt_besselSturmWronskian a (ha.trans_le hx.1)
  have hW'_cont : ContinuousOn W' (Icc a (a + π)) := by
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_
      continuous_sqrt.continuousOn) hcont0.continuousOn)
      (continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
    exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      fun x (hx : x ∈ Icc a (a + π)) ↦
        mul_ne_zero four_ne_zero (pow_ne_zero 2 (ha.trans_le hx.1).ne')).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hW'_cont.intervalIntegrable_of_Icc hab)
  have hdiff : W (a + π) - W a = √(a + π) * besselJ 0 (a + π) + √a * besselJ 0 a := by
    dsimp only [W]
    rw [add_sub_cancel_left, sub_self, sin_pi, cos_pi, sin_zero, cos_zero]
    ring
  rw [hdiff, intervalIntegral.integral_of_le hab] at hftc
  have hb_mem : a + π ∈ Icc a (a + π) := ⟨hab, le_rfl⟩
  rcases hsign with ⟨hpos, ha_pos⟩ | ⟨hneg, ha_neg⟩
  · have hrhs_pos : 0 < √(a + π) * besselJ 0 (a + π) + √a * besselJ 0 a :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sqrt_nonneg _) (hpos _ hb_mem))
        (mul_pos (sqrt_pos.mpr ha) ha_pos)
    have hlhs_nonpos : ∫ x in Ioc a (a + π), W' x ≤ 0 := by
      refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun x hx ↦ ?_
      dsimp only [W']
      have hsin_nn : 0 ≤ sin (x - a) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
      have hJ_nn : 0 ≤ besselJ 0 x := hpos x ⟨hx.1.le, hx.2⟩
      have hprod_nn : 0 ≤ (1 / (4 * x ^ 2)) * √x * besselJ 0 x * sin (x - a) := by positivity
      linarith
    linarith
  · have hrhs_neg : √(a + π) * besselJ 0 (a + π) + √a * besselJ 0 a < 0 :=
      add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (hneg _ hb_mem))
        (mul_neg_of_pos_of_neg (sqrt_pos.mpr ha) ha_neg)
    have hlhs_nonneg : 0 ≤ ∫ x in Ioc a (a + π), W' x := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
      dsimp only [W']
      have hsin_nn : 0 ≤ sin (x - a) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
      have hnJ_nn : 0 ≤ -besselJ 0 x := neg_nonneg.mpr (hneg x ⟨hx.1.le, hx.2⟩)
      have hprod_nn : 0 ≤ (1 / (4 * x ^ 2)) * √x * (-besselJ 0 x) * sin (x - a) := by positivity
      linarith
    linarith

/-- **Sturm--Picone Oscillation for $J_0$**: every interval $[a, a + \pi]$ with $a > 0$ contains at
least one zero of $J_0$. -/
theorem exists_besselJ_zero_mem_Icc {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ Icc a (a + π), besselJ 0 x = 0 := by
  by_cases h0 : besselJ 0 a = 0
  · exact ⟨a, ⟨le_rfl, by linarith [pi_pos]⟩, h0⟩
  · obtain ⟨x, hx, hx0⟩ := exists_besselJ_zero_mem_Ioo ha h0
    exact ⟨x, Ioo_subset_Icc_self hx, hx0⟩

/-- The set of positive zeros $\{x > 0 : J_0(x) = 0\}$ is unbounded above. -/
theorem not_bddAbove_posZeros_besselJ_zero :
    ¬ BddAbove {x : ℝ | 0 < x ∧ besselJ 0 x = 0} := by
  rintro ⟨M, hM⟩
  obtain ⟨x, hx, hx0⟩ := exists_besselJ_zero_mem_Icc (show 0 < max M 0 + 1 by positivity)
  have hx_gt : M < x := lt_of_le_of_lt (le_max_left M 0) (by linarith [hx.1])
  have hx_pos : 0 < x := lt_of_le_of_lt (le_max_right M 0) (by linarith [hx.1])
  exact hx_gt.not_ge (hM ⟨hx_pos, hx0⟩)

/-- The set of positive zeros $\{x > 0 : J_0(x) = 0\}$ is infinite. -/
theorem infinite_posZeros_besselJ_zero :
    {x : ℝ | 0 < x ∧ besselJ 0 x = 0}.Infinite :=
  fun hfin ↦ not_bddAbove_posZeros_besselJ_zero hfin.bddAbove

/-- Zeros of $J_0$ are isolated at every $a \in \mathbb{R}$. -/
theorem eventually_besselJ_zero_ne_zero (a : ℝ) :
    ∀ᶠ x in 𝓝[≠] a, besselJ 0 x ≠ 0 := by
  have han : AnalyticOnNhd ℝ (besselJ 0) univ := fun z _ ↦ by
    simpa using analyticAt_besselJ_natCast 0 z
  rcases (han a trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
    have h0 : besselJ 0 0 = 0 := heq trivial
    simp at h0
  · exact hne

/-- Every positive zero of $J_0$ is simple: if $x > 0$ and $J_0(x) = 0$, then $J_0'(x) \neq 0$. -/
theorem deriv_besselJ_zero_ne_zero_of_eq_zero {x : ℝ} (hx : 0 < x) (hz : besselJ 0 x = 0) :
    deriv (besselJ 0) x ≠ 0 := by
  intro hdz
  let E : ℝ → ℝ := fun t ↦ besselJ 0 t ^ 2 + deriv (besselJ 0) t ^ 2
  have hE_deriv : ∀ t ∈ Ici x, HasDerivAt E (-2 * deriv (besselJ 0) t ^ 2 / t) t := by
    intro t (ht : x ≤ t)
    have ht_pos : 0 < t := hx.trans_le ht
    have hd0 : HasDerivAt (besselJ 0) (deriv (besselJ 0) t) t := by
      have h0 : DifferentiableAt ℝ (besselJ 0) t := by
        simpa using (analyticAt_besselJ_natCast 0 t).differentiableAt
      exact h0.hasDerivAt
    have hd1 : HasDerivAt (deriv (besselJ 0)) (deriv (deriv (besselJ 0)) t) t := by
      have hb1 : DifferentiableAt ℝ (besselJ 1) t := by
        simpa using (analyticAt_besselJ_natCast 1 t).differentiableAt
      have hd : DifferentiableAt ℝ (deriv (besselJ 0)) t := by
        rw [funext deriv_besselJ_zero]
        exact hb1.neg
      exact hd.hasDerivAt
    refine ((hd0.pow 2).add (hd1.pow 2)).congr_deriv ?_
    have ho := besselJ_zero_ode t
    field_simp [ht_pos.ne']
    linear_combination 2 * deriv (besselJ 0) t * ho
  have hanti : AntitoneOn E (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hE_deriv t (interior_subset ht)).deriv]
    have ht_pos : 0 < t := hx.trans_le (interior_subset ht)
    exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_nonneg (deriv (besselJ 0) t)]) ht_pos.le
  have hzero_Ioi : ∀ t ∈ Ioi x, besselJ 0 t = 0 := fun t (ht : x < t) ↦ by
    have hle : E t ≤ E x := hanti self_mem_Ici ht.le ht.le
    dsimp only [E] at hle
    rw [hz, hdz] at hle
    nlinarith [sq_nonneg (besselJ 0 t), sq_nonneg (deriv (besselJ 0) t)]
  have hev0 : ∀ᶠ t in 𝓝[≠] (x + 1), besselJ 0 t = 0 :=
    nhdsWithin_le_nhds (eventually_of_mem (Ioi_mem_nhds (lt_add_one x)) hzero_Ioi)
  obtain ⟨t, ht⟩ := ((eventually_besselJ_zero_ne_zero (x + 1)).and hev0).exists
  exact ht.1 ht.2

private lemma sInf_besselJ_zero_gt_spec (a : ℝ) :
    a < sInf {x : ℝ | a < x ∧ besselJ 0 x = 0} ∧
      besselJ 0 (sInf {x : ℝ | a < x ∧ besselJ 0 x = 0}) = 0 := by
  let S : Set ℝ := {x : ℝ | a < x ∧ besselJ 0 x = 0}
  have hcont0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := exists_besselJ_zero_mem_Icc (show 0 < max a 0 + 1 by positivity)
    exact ⟨x, lt_of_le_of_lt (le_max_left a 0) (by linarith [hx.1]), hx0⟩
  have hbdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.le⟩
  have hle : a ≤ sInf S := le_csInf hne fun x hx ↦ hx.1.le
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne hbdd
  have hf_zero : besselJ 0 (sInf S) = 0 := by
    have hclosed : IsClosed {x : ℝ | besselJ 0 x = 0} := isClosed_eq hcont0 continuous_const
    have hsub : S ⊆ {x : ℝ | besselJ 0 x = 0} := fun _ hx ↦ hx.2
    exact (hclosed.closure_subset_iff.mpr hsub) hclos
  refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, hf_zero⟩
  rw [← heq, Metric.mem_closure_iff] at hclos
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (eventually_besselJ_zero_ne_zero a))
  obtain ⟨y, hyS, hydist⟩ := hclos ε hε
  rw [dist_comm] at hydist
  exact hball hydist hyS.1.ne' hyS.2

/-- Increasing enumeration $j_{0, k}$ of the positive zeros of $J_0$, anchored by
`besselJZero 0 = 0` and `besselJZero (k + 1) = inf {x > besselJZero k | J_0(x) = 0}`. -/
def besselJZero : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf {x : ℝ | besselJZero k < x ∧ besselJ 0 x = 0}

/-- Unfolding formula for `Real.besselJZero`. -/
lemma besselJZero_def (k : ℕ) :
    besselJZero k =
      match k with
      | 0 => 0
      | m + 1 => sInf {x : ℝ | besselJZero m < x ∧ besselJ 0 x = 0} := by
  cases k <;> rfl

/-- Anchor value `besselJZero 0 = 0`. -/
@[simp, grind =]
theorem besselJZero_zero : besselJZero 0 = 0 := rfl

/-- Step recurrence `besselJZero (k + 1) = sInf {x | besselJZero k < x ∧ besselJ 0 x = 0}`. -/
@[simp, grind =]
theorem besselJZero_succ (k : ℕ) :
    besselJZero (k + 1) = sInf {x : ℝ | besselJZero k < x ∧ besselJ 0 x = 0} := rfl

/-- Strict monotonicity of the zero enumeration `Real.besselJZero`. -/
theorem strictMono_besselJZero : StrictMono besselJZero :=
  strictMono_nat_of_lt_succ fun k ↦ (sInf_besselJ_zero_gt_spec (besselJZero k)).1

/-- Strict positivity $0 < j_{0, k}$ for every $k \ge 1$. -/
theorem besselJZero_pos {k : ℕ} (hk : 1 ≤ k) : 0 < besselJZero k := by
  simpa [besselJZero_zero] using strictMono_besselJZero (Nat.pos_of_ne_zero (by omega))

/-- Every $j_{0, k}$ with $k \ge 1$ is a root of $J_0$. -/
@[simp, grind =]
theorem besselJ_besselJZero {k : ℕ} (hk : 1 ≤ k) : besselJ 0 (besselJZero k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (sInf_besselJ_zero_gt_spec (besselJZero m)).2

/-- Divergence $\lim_{k \to \infty} j_{0, k} = \infty$ of the ordered positive zeros of $J_0$. -/
theorem tendsto_besselJZero_atTop : Tendsto besselJZero atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  have hex : ∃ k : ℕ, B ≤ besselJZero k := by
    by_contra! hlt
    have hbdd : BddAbove (range besselJZero) := ⟨B, forall_mem_range.mpr fun k ↦ (hlt k).le⟩
    have hlim := tendsto_atTop_ciSup strictMono_besselJZero.monotone hbdd
    set L := ⨆ k : ℕ, besselJZero k
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_besselJ_zero_ne_zero L))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    have hltL : besselJZero (N + 1) < L :=
      lt_of_lt_of_le (strictMono_besselJZero (Nat.lt_succ_self (N + 1))) (le_ciSup hbdd (N + 2))
    exact hball (hN (N + 1) (by omega)) hltL.ne (besselJ_besselJZero (by omega))
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, fun n hn ↦ hk.trans (strictMono_besselJZero.monotone hn)⟩

/-- Complete characterization of the positive zeros of $J_0$: for $x > 0$, $J_0(x) = 0$ if and only
if $x = j_{0, k}$ for some $k \ge 1$. -/
theorem besselJ_zero_eq_zero_iff_exists_besselJZero {x : ℝ} (hx : 0 < x) :
    besselJ 0 x = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ x = besselJZero k := by
  refine ⟨fun hfx ↦ ?_, fun ⟨k, hk, hxk⟩ ↦ hxk ▸ besselJ_besselJZero hk⟩
  by_contra! hnot
  have hlt_all : ∀ k : ℕ, besselJZero k < x := by
    intro k
    induction k with
    | zero => simpa [besselJZero_zero] using hx
    | succ k ih =>
      have hmem : x ∈ {y : ℝ | besselJZero k < y ∧ besselJ 0 y = 0} := ⟨ih, hfx⟩
      have hle : besselJZero (k + 1) ≤ x :=
        csInf_le ⟨besselJZero k, fun _ hy ↦ hy.1.le⟩ hmem
      exact lt_of_le_of_ne hle (hnot (k + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp tendsto_besselJZero_atTop) x
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- For every $R \in \mathbb{R}$, $J_0$ has only finitely many positive zeros in $(0, R]$. -/
theorem finite_posZeros_besselJ_zero_inter_Ioc (R : ℝ) :
    ({x : ℝ | 0 < x ∧ besselJ 0 x = 0} ∩ Ioc 0 R).Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp tendsto_besselJZero_atTop) (R + 1)
  refine ((finite_lt_nat N).image besselJZero).subset fun x ⟨hx, _, hxR⟩ ↦ ?_
  obtain ⟨k, _, rfl⟩ := (besselJ_zero_eq_zero_iff_exists_besselJZero hx.1).mp hx.2
  refine ⟨k, show k < N from lt_of_not_ge fun hk ↦ ?_, rfl⟩
  linarith [hN k hk]

/-- Uniqueness of `Real.besselJZero`: any strictly increasing sequence $s : \mathbb{N} \to
\mathbb{R}$ with $s_0 = 0$ whose positive terms exhaust $\{x > 0 : J_0(x) = 0\}$ equals
`Real.besselJZero`. -/
theorem eq_besselJZero_of_strictMono {s : ℕ → ℝ} (hs_mono : StrictMono s) (hs0 : s 0 = 0)
    (hs_exhaust : ∀ x > 0, besselJ 0 x = 0 ↔ ∃ k ≥ 1, x = s k) : s = besselJZero := by
  have hrange : ∀ (f : ℕ → ℝ), StrictMono f → f 0 = 0 →
      (∀ x > 0, besselJ 0 x = 0 ↔ ∃ k ≥ 1, x = f k) →
      range f = insert 0 {x : ℝ | 0 < x ∧ besselJ 0 x = 0} := by
    intro f hf_mono hf0 hf_ex
    ext x
    simp only [mem_range, mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Or.inl hf0
      · have hpos : 0 < f k := hf0 ▸ hf_mono hk
        exact Or.inr ⟨hpos, (hf_ex (f k) hpos).mpr ⟨k, hk, rfl⟩⟩
    · rintro (rfl | ⟨hx, hfx⟩)
      · exact ⟨0, hf0⟩
      · obtain ⟨k, _, rfl⟩ := (hf_ex x hx).mp hfx
        exact ⟨k, rfl⟩
  refine (hs_mono.range_inj_of_wellFoundedLT strictMono_besselJZero).mp ?_
  rw [hrange s hs_mono hs0 hs_exhaust,
    hrange besselJZero strictMono_besselJZero besselJZero_zero
      (fun _ hx ↦ besselJ_zero_eq_zero_iff_exists_besselJZero hx)]

end Real

end
