module

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStabilized

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Topology.Algebra.Polynomial

/-!
# Damped Chebyshev Stability Polynomial Lower Bounds and Derivative Ratio Bounds

Sharp real-analytic lower bounds and logarithmic-derivative ratio estimates for damped Chebyshev
stabilized Runge–Kutta–Chebyshev (RKC) stability polynomials `R_s^ε(z) = T_s(ω₀ + ω₁ z) / T_s(ω₀)`:

* Damped normalization bound `1 + ε ≤ T_s(ω₀(s, ε))` for all `s ≥ 1` and `ε ≥ 0`.
* Left-shift containment `-1 ≤ ω₀(s, ε) - ω₁(s, ε) β(ε) s²` across the entire van der
  Houwen–Sommeijer damped stability interval `[-β(ε) s², 0]`, yielding the universal trough bound
  `-(1 + ε)⁻¹ ≤ R_s^ε(z)` on `[-β(ε) s², 0]`.
* Rational-derivative ratio estimate
  `((m² - 1) / (6 m²) + x⁻¹) (1 - R_m^ε(-x)) ≤ 1` for all `m ≥ 2`, `ε ∈ [0, 1/2]`, and
  `x ∈ (0, ℓ_m^ε]`, obtained via convexity/logarithmic-derivative comparison of `U_{m-1}` above
  its largest root `cos(π / m)` and a fifth-order hyperbolic positivity proof at the origin.

## Main declarations

* `NumericalAnalysis.one_add_le_eval_T_rkcOmegaZero`: quantitative damping growth bound
  `1 + ε ≤ T_s(ω₀(s, ε))`.
* `NumericalAnalysis.neg_one_le_rkcOmegaZero_sub_rkcOmegaOne_mul_rkcBeta`: containment of the
  damped interval endpoint `ω₀ - ω₁ β(ε) s² ≥ -1`.
* `NumericalAnalysis.neg_inv_one_add_le_rkcStabilityPoly`: universal trough bound
  `-(1 + ε)⁻¹ ≤ R_s^ε(z)` for `z ∈ [-β(ε) s², 0]`.
* `NumericalAnalysis.rkcStabilityPoly_ratio_bound_le_one`: sharp ratio inequality
  `((m² - 1) / (6 m²) + x⁻¹) (1 - R_m^ε(-x)) ≤ 1` for `m ≥ 2`, `ε ∈ [0, 1/2]`, `x ∈ (0, ℓ_m^ε]`.
* `NumericalAnalysis.rkcStabilityPoly_trough_sharpness_two`,
  `NumericalAnalysis.rkcStabilityPoly_ratio_sharpness_two`: concrete `m = 2` trough and
  `m = 2, ε = 0` ratio base-case specializations.

## References

* Giacomo Rosilho de Souza, Marcus J. Grote, Simone Pezzuto, Rolf Krause, *Explicit stabilized
  multirate methods for the monodomain model in cardiac electrophysiology*, arXiv:2401.01745
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open MeasureTheory Polynomial Polynomial.Chebyshev

/-! ### Elementary Hyperbolic and Trigonometric Helpers -/

private lemma one_add_sq_div_two_lt_cosh' {u : ℝ} (hu : 0 < u) :
    1 + u ^ 2 / 2 < Real.cosh u := by
  let f : ℝ → ℝ := fun t ↦ Real.cosh t - (1 + t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Real.sinh t - t) t := fun t _ ↦ by
    have h1 := Real.hasDerivAt_cosh t
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / 2) t t := by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        convert hpow.div_const 2 using 1
        ring
      simpa only [zero_add] using (hasDerivAt_const t (1 : ℝ)).fun_add hdiv
    exact h1.fun_sub h2
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_cosh.sub
        (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t ht).deriv, sub_pos]
      exact Real.self_lt_sinh_iff.mpr ht
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [Real.cosh_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at hlt
  linarith

private lemma tanh_lt_self' {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t * Real.sinh t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
    convert h1.fun_sub (Real.hasDerivAt_sinh t) using 1
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t ht).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [zero_mul, Real.sinh_zero, sub_self] at hlt
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos u)]
  linarith

private lemma self_sub_cube_div_three_lt_tanh' {u : ℝ} (hu : 0 < u) :
    u - u ^ 3 / 3 < Real.tanh u := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh t - (t - t ^ 3 / 3)
  have htanh_deriv : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t ↦ by
    have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t)
      (ne_of_gt (Real.cosh_pos t))
    have heq : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
      funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
    rw [heq] at h
    convert h using 1
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      simpa only [sq] using Real.cosh_sq_sub_sinh_sq t
    rw [hnum]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      convert hpow.div_const 3 using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t :=
      (hasDerivAt_id t).fun_sub hdiv
    convert (htanh_deriv t).fun_sub hpoly using 1
    have hcosh : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    linarith
  have hcont : Continuous g := by
    have htanh_cont : Continuous Real.tanh := by
      have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ ne_of_gt (Real.cosh_pos x))
    exact htanh_cont.sub (continuous_id.sub ((continuous_pow 3).div_const 3))
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have ht_lt : Real.tanh t < t := tanh_lt_self' ht
    have ht_pos : 0 < Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
    nlinarith
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [g] at hlt
  simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at hlt
  linarith

private lemma sinh_div_lt_one_add_cosh_div_two {u : ℝ} (hu : 0 < u) :
    Real.sinh u / u < (1 + Real.cosh u) / 2 := by
  let g₁ : ℝ → ℝ := fun t ↦ 1 - Real.cosh t + t * Real.sinh t
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (t * Real.cosh t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.cosh x) (-Real.sinh t) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.sinh x) (1 * Real.sinh t + t * Real.cosh t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t)
    convert h1.fun_add h2 using 1
    ring
  have hg₁_mono : StrictMonoOn g₁ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (((continuous_const.sub Real.continuous_cosh).add
        (continuous_id.mul Real.continuous_sinh))).continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg₁_deriv t).deriv]
    exact mul_pos ht (Real.cosh_pos t)
  let f : ℝ → ℝ := fun t ↦ (1 + Real.cosh t) * t - 2 * Real.sinh t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g₁ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + Real.cosh x) * x)
        (Real.sinh t * t + (1 + Real.cosh t) * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_cosh t)).congr_deriv
        (by rw [zero_add]) |>.fun_mul (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.sinh x) (2 * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul 2
    convert h1.fun_sub h2 using 1
    dsimp [g₁]
    ring
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((((continuous_const.add Real.continuous_cosh).mul continuous_id).sub
        (continuous_const.mul Real.continuous_sinh))).continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    have hlt := hg₁_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt ht) ht
    dsimp [g₁] at hlt
    simp only [Real.cosh_zero, sub_self, zero_mul, add_zero] at hlt
    exact hlt
  have hlt := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [mul_zero, Real.sinh_zero, sub_self] at hlt
  rw [div_lt_div_iff₀ hu two_pos]
  linarith

private lemma div_tanh_lt_one_add_sq_div_three {u : ℝ} (hu : 0 < u) :
    u / Real.tanh u < 1 + u ^ 2 / 3 := by
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2 / 3) * Real.sinh t - t * Real.cosh t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((t / 3) * (t * Real.cosh t - Real.sinh t)) t :=
    fun t ↦ by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / 3) (2 * t / 3) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hpow.div_const 3)).congr_deriv (by ring)
      have h1 := hpoly.fun_mul (Real.hasDerivAt_sinh t)
      have h2 := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)
      exact (h1.fun_sub h2).congr_deriv (by ring)
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((((continuous_const.add ((continuous_pow 2).div_const 3)).mul Real.continuous_sinh).sub
        (continuous_id.mul Real.continuous_cosh))).continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    have hlt := tanh_lt_self' ht
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos t)] at hlt
    exact mul_pos (div_pos ht (by norm_num)) (by linarith)
  have hlt := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [zero_pow two_ne_zero, zero_div, add_zero, Real.sinh_zero, mul_zero] at hlt
  have htanh_pos : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  rw [div_lt_iff₀ htanh_pos, Real.tanh_eq_sinh_div_cosh, mul_div_assoc',
    lt_div_iff₀ (Real.cosh_pos u)]
  linarith

/-! ### Damped Trough Lower Bound -/

/-- Damping growth lower bound: for every `s ≥ 1` and `ε ≥ 0`,
`1 + ε ≤ T_s(ω₀(s, ε))`. -/
theorem one_add_le_eval_T_rkcOmegaZero {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    1 + ε ≤ (T ℝ s).eval (rkcOmegaZero s ε) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp
  · have hω0 : 1 < rkcOmegaZero s ε := one_lt_rkcOmegaZero hs hε_pos
    have hcont : ContinuousOn (fun x ↦ (T ℝ s).eval x) (Set.Icc 1 (rkcOmegaZero s ε)) :=
      (T ℝ s).continuous.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 1 (rkcOmegaZero s ε),
        HasDerivAt (fun y ↦ (T ℝ s).eval y) ((Polynomial.derivative (T ℝ s)).eval x) x :=
      fun x _ ↦ (T ℝ s).hasDerivAt x
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (T ℝ s).eval x)
      (fun x ↦ (Polynomial.derivative (T ℝ s)).eval x) hω0 hcont hderiv
    have hd : (s : ℝ) ^ 2 ≤ (Polynomial.derivative (T ℝ s)).eval ξ :=
      eval_derivative_T_real_ge_sq_of_one_le s hξ.1.le
    have hsub : rkcOmegaZero s ε - 1 = ε / (s : ℝ) ^ 2 := by rw [rkcOmegaZero_def]; ring
    have hs2 : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    have hdiff_pos : 0 < rkcOmegaZero s ε - 1 := sub_pos.mpr hω0
    rw [eq_div_iff hdiff_pos.ne'] at hslope
    have hT1 : (T ℝ s).eval 1 = 1 := T_eval_one ℝ s
    have hmul : (s : ℝ) ^ 2 * (rkcOmegaZero s ε - 1) ≤
        (Polynomial.derivative (T ℝ s)).eval ξ * (rkcOmegaZero s ε - 1) :=
      mul_le_mul_of_nonneg_right hd hdiff_pos.le
    rw [hslope, hT1] at hmul
    rw [hsub, mul_div_cancel₀ _ hs2.ne'] at hmul
    linarith

/-- Endpoint containment for the damped stability interval `[-β(ε) s², 0]`:
for every `s ≥ 1` and `ε ≥ 0`, `-1 ≤ ω₀(s, ε) - ω₁(s, ε) * (β(ε) * s²)`. -/
theorem neg_one_le_rkcOmegaZero_sub_rkcOmegaOne_mul_rkcBeta {s : ℕ} (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 ≤ ε) :
    -1 ≤ rkcOmegaZero s ε - rkcOmegaOne s ε * (rkcBeta ε * (s : ℝ) ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, rkcBeta_zero]
    have hs2 : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hs2]
    norm_num
  · by_cases hbeta : rkcBeta ε ≤ 0
    · have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
      have hω1 : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
      have hmul : rkcOmegaOne s ε * (rkcBeta ε * (s : ℝ) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hω1.le (mul_nonpos_of_nonpos_of_nonneg hbeta (sq_nonneg _))
      linarith
    · push Not at hbeta
      set ω₀ := rkcOmegaZero s ε with hω₀_def
      have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero hs hε_pos
      set θ := Real.arcosh ω₀
      have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
      have hcosh : Real.cosh θ = ω₀ := Real.cosh_arcosh hω₀_gt.le
      have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      set u := (s : ℝ) * θ
      have hu_pos : 0 < u := mul_pos hs_pos hθ_pos
      have htanh_u_pos : 0 < Real.tanh u := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos u)
      have hT : (T ℝ s).eval ω₀ = Real.cosh u := by rw [← hcosh, T_real_cosh, Int.cast_natCast]
      have hU_mul : (U ℝ (s - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh u := by
        have h := U_real_cosh θ ((s - 1 : ℕ) : ℤ)
        rw [hcosh, Int.cast_natCast] at h
        have hadd : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
          have : s - 1 + 1 = s := Nat.sub_add_cancel hs
          exact_mod_cast this
        rwa [hadd] at h
      have hU : (U ℝ (s - 1 : ℕ)).eval ω₀ = Real.sinh u / Real.sinh θ :=
        eq_div_of_mul_eq hsh_pos.ne' hU_mul
      have hω1_sq : rkcOmegaOne s ε * (s : ℝ) ^ 2 =
          (Real.sinh θ / θ) * (u / Real.tanh u) := by
        rw [rkcOmegaOne_eq_div_U hs, ← hω₀_def, hT, hU, Real.tanh_eq_sinh_div_cosh]
        have hsh_u_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu_pos).ne'
        have hch_u_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have hθ_ne : θ ≠ 0 := hθ_pos.ne'
        have hsh_ne : Real.sinh θ ≠ 0 := hsh_pos.ne'
        field_simp [hsh_u_ne, hch_u_ne, hs_ne, hθ_ne, hsh_ne]
        rfl
      have hcosh_lb : 1 + θ ^ 2 / 2 < Real.cosh θ := one_add_sq_div_two_lt_cosh' hθ_pos
      have hε_gt : u ^ 2 / 2 < ε := by
        have hω0_eq : ω₀ = 1 + ε / (s : ℝ) ^ 2 := rkcOmegaZero_def s ε
        have hdiv_gt : θ ^ 2 / 2 < ε / (s : ℝ) ^ 2 := by linarith
        have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos hs_pos 2
        have hmul := (lt_div_iff₀ hs2_pos).mp hdiv_gt
        have hu2 : u ^ 2 / 2 = θ ^ 2 / 2 * (s : ℝ) ^ 2 := by dsimp only [u]; ring
        linarith
      have hbeta_lt : rkcBeta ε < 2 * (1 - u ^ 2 / 3) := by rw [rkcBeta_def]; linarith
      have h1u : 0 < 1 - u ^ 2 / 3 := by linarith
      have hsin_lt : Real.sinh θ / θ < (1 + ω₀) / 2 := by
        simpa only [hcosh] using sinh_div_lt_one_add_cosh_div_two hθ_pos
      have hu_lt : u / Real.tanh u * (1 - u ^ 2 / 3) < 1 := by
        have h := self_sub_cube_div_three_lt_tanh' hu_pos
        rw [div_mul_eq_mul_div, div_lt_one htanh_u_pos]
        linarith
      have hprod : rkcOmegaOne s ε * (rkcBeta ε * (s : ℝ) ^ 2) < 1 + ω₀ := by
        calc rkcOmegaOne s ε * (rkcBeta ε * (s : ℝ) ^ 2)
            = (rkcOmegaOne s ε * (s : ℝ) ^ 2) * rkcBeta ε := by ring
          _ = (Real.sinh θ / θ) * (u / Real.tanh u) * rkcBeta ε := by rw [hω1_sq]
          _ < (Real.sinh θ / θ) * (u / Real.tanh u) * (2 * (1 - u ^ 2 / 3)) :=
              mul_lt_mul_of_pos_left hbeta_lt
                (mul_pos (div_pos hsh_pos hθ_pos) (div_pos hu_pos htanh_u_pos))
          _ = (2 * (Real.sinh θ / θ)) * (u / Real.tanh u * (1 - u ^ 2 / 3)) := by ring
          _ < (1 + ω₀) * 1 := by
              refine mul_lt_mul'' (by linarith) hu_lt (by positivity) (by positivity)
          _ = 1 + ω₀ := mul_one _
      linarith

/-- Universal damped RKC trough lower bound: for every `s ≥ 1`, `ε ≥ 0`, and
`z ∈ [-β(ε) s², 0]`, `-(1 + ε)⁻¹ ≤ R_s^ε(z)`. -/
theorem neg_inv_one_add_le_rkcStabilityPoly {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℝ} (hz : z ∈ Set.Icc (-(rkcBeta ε * (s : ℝ) ^ 2)) 0) :
    -(1 + ε)⁻¹ ≤ rkcStabilityPoly s ε z := by
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hω1 : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
  have hT_lb : 1 + ε ≤ (T ℝ s).eval (rkcOmegaZero s ε) :=
    one_add_le_eval_T_rkcOmegaZero hs hε
  have hT_pos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) := by linarith
  have hx_lo : -1 ≤ rkcOmegaZero s ε + rkcOmegaOne s ε * z := by
    have h1 := neg_one_le_rkcOmegaZero_sub_rkcOmegaOne_mul_rkcBeta hs hε
    have h2 : -(rkcBeta ε * (s : ℝ) ^ 2) * rkcOmegaOne s ε ≤ z * rkcOmegaOne s ε :=
      mul_le_mul_of_nonneg_right hz.1 hω1.le
    linarith
  have hx_hi : rkcOmegaZero s ε + rkcOmegaOne s ε * z ≤ rkcOmegaZero s ε := by
    have h2 : rkcOmegaOne s ε * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hω1.le hz.2
    linarith
  set x := rkcOmegaZero s ε + rkcOmegaOne s ε * z
  have hnum : -1 ≤ (T ℝ s).eval x := by
    rcases le_total x 1 with hx1 | hx1
    · exact (abs_le.mp (abs_eval_T_real_le_one s (abs_le.mpr ⟨hx_lo, hx1⟩))).1
    · exact le_trans (by norm_num) (one_le_eval_T_real s hx1)
  rw [rkcStabilityPoly_def]
  have hdiv1 : -((T ℝ s).eval (rkcOmegaZero s ε))⁻¹ ≤
      (T ℝ s).eval x / (T ℝ s).eval (rkcOmegaZero s ε) := by
    rw [inv_eq_one_div, ← neg_div]
    exact div_le_div_of_nonneg_right hnum hT_pos.le
  have hdiv2 : -((1 + ε)⁻¹) ≤ -((T ℝ s).eval (rkcOmegaZero s ε))⁻¹ := by
    rw [neg_le_neg_iff]
    exact (inv_le_inv₀ hT_pos (by linarith)).mpr hT_lb
  exact hdiv2.trans hdiv1

/-! ### Logarithmic-Derivative Comparison and Damped Chebyshev Ratio Bound -/

private lemma multiset_roots_log_deriv_mono (a : ℝ) (ha : 0 < a) (s : Multiset ℝ)
    {y ω : ℝ} (hyw : y ≤ ω) (hs : ∀ r ∈ s, r < y) :
    let P := C a * (s.map fun r ↦ X - C r).prod
    0 < P.eval y ∧ 0 < P.eval ω ∧
      (Polynomial.derivative P).eval y * P.eval ω ≥
        (Polynomial.derivative P).eval ω * P.eval y := by
  induction s using Multiset.induction with
  | empty =>
    simp [ha]
  | cons r s ih =>
    intro P
    have hyr : 0 < y - r := sub_pos.mpr (hs r (Multiset.mem_cons_self r s))
    have hωr : 0 < ω - r := sub_pos.mpr (lt_of_lt_of_le (hs r (Multiset.mem_cons_self r s)) hyw)
    have ihs := ih fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu)
    dsimp only at ihs
    set Q := C a * (s.map fun u ↦ X - C u).prod
    have hP : P = (X - C r) * Q := by
      dsimp only [P, Q]
      rw [Multiset.map_cons, Multiset.prod_cons]
      ring
    have hdP : Polynomial.derivative P = Q + (X - C r) * Polynomial.derivative Q := by
      rw [hP, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have hPy : 0 < P.eval y := by
      rw [hP, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_pos hyr ihs.1
    have hPω : 0 < P.eval ω := by
      rw [hP, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_pos hωr ihs.2.1
    refine ⟨hPy, hPω, ?_⟩
    rw [hdP, hP]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    have h1 : 0 ≤ Q.eval y * Q.eval ω * (ω - y) :=
      mul_nonneg (mul_nonneg ihs.1.le ihs.2.1.le) (sub_nonneg.mpr hyw)
    have h2 : 0 ≤ (ω - r) * (y - r) *
        ((Polynomial.derivative Q).eval y * Q.eval ω -
          (Polynomial.derivative Q).eval ω * Q.eval y) :=
      mul_nonneg (mul_nonneg hωr.le hyr.le) (sub_nonneg.mpr ihs.2.2)
    nlinarith

private lemma U_eval_pos_and_deriv_ratio_ge {m : ℕ} (hm : 2 ≤ m) {y ω : ℝ}
    (hcos : Real.cos (Real.pi / m) < y) (hyw : y ≤ ω) :
    0 < (U ℝ (m - 1 : ℕ)).eval y ∧ 0 < (U ℝ (m - 1 : ℕ)).eval ω ∧
      (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval y * (U ℝ (m - 1 : ℕ)).eval ω ≥
        (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω * (U ℝ (m - 1 : ℕ)).eval y := by
  set n := m - 1
  have hn_pos : 0 < n := by omega
  have hcard : (U ℝ n).roots.card = (U ℝ n).natDegree := by
    rw [roots_U_real, natDegree_U_natCast]
    change ((Finset.range n).image (fun k : ℕ ↦ Real.cos ((k + 1) * Real.pi / (n + 1)))).card = n
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have hsplits : (U ℝ n).Splits := splits_iff_card_roots.mpr hcard
  have heq : U ℝ n = C (U ℝ n).leadingCoeff *
      ((U ℝ n).roots.map fun r ↦ X - C r).prod :=
    hsplits.eq_prod_roots
  have hlead : 0 < (U ℝ n).leadingCoeff := by
    rw [leadingCoeff_U_natCast]
    positivity
  have hroots : ∀ r ∈ (U ℝ n).roots, r < y := by
    intro r hr
    rw [roots_U_real] at hr
    change r ∈ (Finset.range n).image (fun k : ℕ ↦ Real.cos ((k + 1) * Real.pi / (n + 1))) at hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hmn : (n + 1 : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
    have harg1 : Real.pi / m ≤ (k + 1) * Real.pi / (n + 1) := by
      rw [hmn]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Real.pi_pos]
    have harg2 : (k + 1) * Real.pi / (n + 1) ≤ Real.pi := by
      rw [hmn, div_le_iff₀ (by positivity)]
      have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (by omega)
      nlinarith [Real.pi_pos]
    have hcos_le : Real.cos ((k + 1) * Real.pi / (n + 1)) ≤ Real.cos (Real.pi / m) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by positivity)) harg2 harg1
    exact lt_of_le_of_lt hcos_le hcos
  have hmul := multiset_roots_log_deriv_mono (U ℝ n).leadingCoeff hlead (U ℝ n).roots hyw hroots
  rw [← heq] at hmul
  exact hmul

private lemma cos_pi_div_lt_rkcOmegaZero_sub_three_mul_rkcOmegaOne {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (1 / 2 : ℝ)) :
    Real.cos (Real.pi / m) < rkcOmegaZero m ε - 3 * rkcOmegaOne m ε := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp only [Nat.cast_ofNat, Real.cos_pi_div_two]
    have hT2 : (T ℝ ((2 : ℕ) : ℤ)).eval (rkcOmegaZero 2 ε) =
        2 * rkcOmegaZero 2 ε ^ 2 - 1 := by
      norm_num [T_two]
    have hdT2 : (Polynomial.derivative (T ℝ ((2 : ℕ) : ℤ))).eval (rkcOmegaZero 2 ε) =
        4 * rkcOmegaZero 2 ε := by
      rw [T_derivative_eq_U]
      norm_num [U_one]
      ring
    rw [rkcOmegaOne_def, hT2, hdT2]
    have hω0_def : rkcOmegaZero 2 ε = 1 + ε / 4 := by rw [rkcOmegaZero_def]; norm_num
    have hω0_lo : 1 ≤ rkcOmegaZero 2 ε := one_le_rkcOmegaZero 2 hε.1
    have hω0_hi : rkcOmegaZero 2 ε ≤ 9 / 8 := by linarith [hε.2]
    have hdiff : rkcOmegaZero 2 ε -
        3 * ((2 * rkcOmegaZero 2 ε ^ 2 - 1) / (4 * rkcOmegaZero 2 ε)) =
        (3 - 2 * rkcOmegaZero 2 ε ^ 2) / (4 * rkcOmegaZero 2 ε) := by
      field_simp [show rkcOmegaZero 2 ε ≠ 0 by linarith]
      ring
    rw [hdiff]
    refine div_pos ?_ (by linarith)
    nlinarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsin_lb : 3 / (2 * (m : ℝ)) ≤ Real.sin (Real.pi / (2 * m)) := by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have hpi6 : Real.pi / 6 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have ht0 : 0 ≤ 1 - 3 / (m : ℝ) :=
        sub_nonneg.mpr ((div_le_one hm_pos).mpr (by exact_mod_cast hm3))
      have ht1 : 0 ≤ 3 / (m : ℝ) := by positivity
      have hsum : (1 - 3 / (m : ℝ)) + 3 / (m : ℝ) = 1 := by ring
      have hc := strictConcaveOn_sin_Icc.concaveOn.2 h0 hpi6 ht0 ht1 hsum
      have harg : (1 - 3 / (m : ℝ)) • (0 : ℝ) + (3 / (m : ℝ)) • (Real.pi / 6) =
          Real.pi / (2 * m) := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        field_simp
        ring
      rw [harg, Real.sin_zero, Real.sin_pi_div_six, smul_zero, zero_add, smul_eq_mul] at hc
      calc 3 / (2 * (m : ℝ)) = 3 / (m : ℝ) * (1 / 2) := by ring
        _ ≤ Real.sin (Real.pi / (2 * m)) := hc
    have hcos_ub : Real.cos (Real.pi / m) ≤ 1 - 9 / (2 * (m : ℝ) ^ 2) := by
      have hcos_eq : Real.cos (Real.pi / m) = 1 - 2 * Real.sin (Real.pi / (2 * m)) ^ 2 := by
        have h := Real.cos_two_mul (Real.pi / (2 * m))
        have hcs := Real.cos_sq_add_sin_sq (Real.pi / (2 * m))
        rw [show 2 * (Real.pi / (2 * m)) = Real.pi / m by ring] at h
        linarith
      have hsq : (3 / (2 * (m : ℝ))) ^ 2 ≤ Real.sin (Real.pi / (2 * m)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      have h9 : 2 * (3 / (2 * (m : ℝ))) ^ 2 = 9 / (2 * (m : ℝ) ^ 2) := by ring
      linarith
    have h3ω1 : 3 * rkcOmegaOne m ε < 9 / (2 * (m : ℝ) ^ 2) := by
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
      · rw [rkcOmegaOne_zero_damping]
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
        rw [mul_one_div, div_lt_div_iff₀ hm2_pos (mul_pos two_pos hm2_pos)]
        nlinarith
      · set ω₀ := rkcOmegaZero m ε with hω₀_def
        have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero (by omega) hε_pos
        set θ := Real.arcosh ω₀
        have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
        have hcosh : Real.cosh θ = ω₀ := Real.cosh_arcosh hω₀_gt.le
        have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
        set u := (m : ℝ) * θ
        have hu_pos : 0 < u := mul_pos hm_pos hθ_pos
        have hT : (T ℝ m).eval ω₀ = Real.cosh u := by rw [← hcosh, T_real_cosh, Int.cast_natCast]
        have hU_mul : (U ℝ (m - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh u := by
          have h := U_real_cosh θ ((m - 1 : ℕ) : ℤ)
          rw [hcosh, Int.cast_natCast] at h
          have hadd : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
            exact_mod_cast this
          rwa [hadd] at h
        have hU : (U ℝ (m - 1 : ℕ)).eval ω₀ = Real.sinh u / Real.sinh θ :=
          eq_div_of_mul_eq hsh_pos.ne' hU_mul
        have hω1_sq : rkcOmegaOne m ε * (m : ℝ) ^ 2 = (Real.sinh θ / θ) * (u / Real.tanh u) := by
          rw [rkcOmegaOne_eq_div_U (by omega), ← hω₀_def, hT, hU, Real.tanh_eq_sinh_div_cosh]
          have hsh_u_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu_pos).ne'
          have hch_u_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
          field_simp [hsh_u_ne, hch_u_ne, hm_pos.ne', hθ_pos.ne', hsh_pos.ne']
          rfl
        have hcosh_lb : 1 + θ ^ 2 / 2 < Real.cosh θ := one_add_sq_div_two_lt_cosh' hθ_pos
        have hu2_lt : u ^ 2 < 1 := by
          have hω0_eq : ω₀ = 1 + ε / (m : ℝ) ^ 2 := rkcOmegaZero_def m ε
          have hdiv_gt : θ ^ 2 / 2 < ε / (m : ℝ) ^ 2 := by linarith
          have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
          have hmul := (lt_div_iff₀ hm2_pos).mp hdiv_gt
          have hu2 : u ^ 2 / 2 = θ ^ 2 / 2 * (m : ℝ) ^ 2 := by dsimp only [u]; ring
          linarith [hε.2]
        have hsin_lt : Real.sinh θ / θ < 37 / 36 := by
          have h1 := sinh_div_lt_one_add_cosh_div_two hθ_pos
          have hm3' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          have hω_ub : (1 + Real.cosh θ) / 2 ≤ 37 / 36 := by
            rw [hcosh, hω₀_def, rkcOmegaZero_def]
            have hm2_ge : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            have hdiv : ε / (m : ℝ) ^ 2 ≤ (1 / 2 : ℝ) / 9 :=
              div_le_div₀ (by positivity) hε.2 (by norm_num) hm2_ge
            linarith
          exact h1.trans_le hω_ub
        have hu_lt : u / Real.tanh u < 4 / 3 := by
          have h1 := div_tanh_lt_one_add_sq_div_three hu_pos
          linarith
        have hprod : rkcOmegaOne m ε * (m : ℝ) ^ 2 < (37 / 36) * (4 / 3) := by
          rw [hω1_sq]
          exact mul_lt_mul'' hsin_lt hu_lt (div_pos hsh_pos hθ_pos).le
            (div_pos hu_pos (by
              rw [Real.tanh_eq_sinh_div_cosh]
              exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos u))).le
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2)]
        have h3m2 : 3 * rkcOmegaOne m ε * (2 * (m : ℝ) ^ 2) =
            6 * (rkcOmegaOne m ε * (m : ℝ) ^ 2) := by ring
        rw [h3m2]
        linarith
    have hω0_ge : 1 ≤ rkcOmegaZero m ε := one_le_rkcOmegaZero m hε.1
    linarith

private lemma hyperbolic_fifth_order_pos {m : ℕ} (hm : 2 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    0 < ((2 * (m : ℝ) - 1) * ((m : ℝ) - 1)) * Real.sinh ((2 * (m : ℝ) + 1) * θ) -
      ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.sinh ((2 * (m : ℝ) - 1) * θ) +
      2 * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1)) * Real.sinh θ := by
  set M : ℝ := (m : ℝ)
  have hM : (2 : ℝ) ≤ M := by change (2 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  set A : ℝ := 2 * M + 1
  set B : ℝ := 2 * M - 1
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hBA : B ≤ A := by dsimp [A, B]; linarith
  set cA : ℝ := B * (M - 1)
  set cB : ℝ := A * (M + 1)
  set c1 : ℝ := 2 * (B * A)
  let g0 : ℝ → ℝ := fun t ↦ cA * Real.sinh (A * t) - cB * Real.sinh (B * t) + c1 * Real.sinh t
  let g1 : ℝ → ℝ := fun t ↦
    cA * A * Real.cosh (A * t) - cB * B * Real.cosh (B * t) + c1 * Real.cosh t
  let g2 : ℝ → ℝ := fun t ↦
    cA * A ^ 2 * Real.sinh (A * t) - cB * B ^ 2 * Real.sinh (B * t) + c1 * Real.sinh t
  let g3 : ℝ → ℝ := fun t ↦
    cA * A ^ 3 * Real.cosh (A * t) - cB * B ^ 3 * Real.cosh (B * t) + c1 * Real.cosh t
  let g4 : ℝ → ℝ := fun t ↦
    cA * A ^ 4 * Real.sinh (A * t) - cB * B ^ 4 * Real.sinh (B * t) + c1 * Real.sinh t
  let g5 : ℝ → ℝ := fun t ↦
    cA * A ^ 5 * Real.cosh (A * t) - cB * B ^ 5 * Real.cosh (B * t) + c1 * Real.cosh t
  have hg4_pos : ∀ t : ℝ, 0 < t → 0 < g5 t := fun t ht ↦ by
    dsimp only [g5]
    have hcoeff : 0 < (M - 1) * A ^ 4 - (M + 1) * B ^ 4 := by
      dsimp only [A, B]
      have hexp : (M - 1) * (2 * M + 1) ^ 4 - (M + 1) * (2 * M - 1) ^ 4 =
          32 * M ^ 2 * (M ^ 2 - 1) - 2 := by ring
      rw [hexp]
      have hM2 : 4 ≤ M ^ 2 := by nlinarith
      nlinarith
    have hcosh_le : Real.cosh (B * t) ≤ Real.cosh (A * t) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg hB_pos.le ht.le),
          abs_of_nonneg (mul_nonneg hA_pos.le ht.le)]
        exact mul_le_mul_of_nonneg_right hBA ht.le)
    have hcosh_B_pos : 0 < Real.cosh (B * t) := Real.cosh_pos _
    have hcosh_1_pos : 0 < Real.cosh t := Real.cosh_pos _
    have hterm : cB * B ^ 5 * Real.cosh (B * t) < cA * A ^ 5 * Real.cosh (A * t) := by
      have hc_lt : cB * B ^ 5 < cA * A ^ 5 := by
        dsimp only [cA, cB]
        have h1 : A * (M + 1) * B ^ 5 = B * A * ((M + 1) * B ^ 4) := by ring
        have h2 : B * (M - 1) * A ^ 5 = B * A * ((M - 1) * A ^ 4) := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_left (sub_pos.mp hcoeff) (mul_pos hB_pos hA_pos)
      have hcA_nn : 0 ≤ cA := mul_nonneg hB_pos.le (by linarith)
      calc cB * B ^ 5 * Real.cosh (B * t)
          < cA * A ^ 5 * Real.cosh (B * t) := mul_lt_mul_of_pos_right hc_lt hcosh_B_pos
        _ ≤ cA * A ^ 5 * Real.cosh (A * t) :=
            mul_le_mul_of_nonneg_left hcosh_le (mul_nonneg hcA_nn (pow_nonneg hA_pos.le 5))
    have hc1_pos : 0 < c1 * Real.cosh t :=
      mul_pos (by dsimp [c1]; positivity) hcosh_1_pos
    linarith
  have hd01 : ∀ t, HasDerivAt g0 (g1 t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sinh (A * t)).comp t
      ((hasDerivAt_id' t).const_mul A)).const_mul cA
    have h2 := ((Real.hasDerivAt_sinh (B * t)).comp t
      ((hasDerivAt_id' t).const_mul B)).const_mul cB
    have h3 := (Real.hasDerivAt_sinh t).const_mul c1
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp [g1]; ring)
  have hd12 : ∀ t, HasDerivAt g1 (g2 t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cosh (A * t)).comp t
      ((hasDerivAt_id' t).const_mul A)).const_mul (cA * A)
    have h2 := ((Real.hasDerivAt_cosh (B * t)).comp t
      ((hasDerivAt_id' t).const_mul B)).const_mul (cB * B)
    have h3 := (Real.hasDerivAt_cosh t).const_mul c1
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp [g2]; ring)
  have hd23 : ∀ t, HasDerivAt g2 (g3 t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sinh (A * t)).comp t
      ((hasDerivAt_id' t).const_mul A)).const_mul (cA * A ^ 2)
    have h2 := ((Real.hasDerivAt_sinh (B * t)).comp t
      ((hasDerivAt_id' t).const_mul B)).const_mul (cB * B ^ 2)
    have h3 := (Real.hasDerivAt_sinh t).const_mul c1
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp [g3]; ring)
  have hd34 : ∀ t, HasDerivAt g3 (g4 t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cosh (A * t)).comp t
      ((hasDerivAt_id' t).const_mul A)).const_mul (cA * A ^ 3)
    have h2 := ((Real.hasDerivAt_cosh (B * t)).comp t
      ((hasDerivAt_id' t).const_mul B)).const_mul (cB * B ^ 3)
    have h3 := (Real.hasDerivAt_cosh t).const_mul c1
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp [g4]; ring)
  have hd45 : ∀ t, HasDerivAt g4 (g5 t) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sinh (A * t)).comp t
      ((hasDerivAt_id' t).const_mul A)).const_mul (cA * A ^ 4)
    have h2 := ((Real.hasDerivAt_sinh (B * t)).comp t
      ((hasDerivAt_id' t).const_mul B)).const_mul (cB * B ^ 4)
    have h3 := (Real.hasDerivAt_sinh t).const_mul c1
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp [g5]; ring)
  have hg4_pos' : ∀ t > 0, 0 < g4 t := fun t ht ↦ by
    have hm4 : StrictMonoOn g4 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hd45 x).continuousAt.continuousWithinAt)
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd45 x).deriv]; exact hg4_pos x hx
    have hlt := hm4 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    simpa [g4] using hlt
  have hg3_pos : ∀ t > 0, 0 < g3 t := fun t ht ↦ by
    have hm3 : StrictMonoOn g3 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hd34 x).continuousAt.continuousWithinAt)
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd34 x).deriv]; exact hg4_pos' x hx
    have hlt := hm3 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    have hg3_0 : g3 0 = 0 := by
      dsimp [g3, cA, cB, c1, A, B]
      simp only [mul_zero, Real.cosh_zero, mul_one]
      ring
    linarith
  have hg2_pos : ∀ t > 0, 0 < g2 t := fun t ht ↦ by
    have hm2 : StrictMonoOn g2 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hd23 x).continuousAt.continuousWithinAt)
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd23 x).deriv]; exact hg3_pos x hx
    have hlt := hm2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    simpa [g2] using hlt
  have hg1_pos : ∀ t > 0, 0 < g1 t := fun t ht ↦ by
    have hm1 : StrictMonoOn g1 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hd12 x).continuousAt.continuousWithinAt)
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd12 x).deriv]; exact hg2_pos x hx
    have hlt := hm1 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    have hg1_0 : g1 0 = 0 := by
      dsimp [g1, cA, cB, c1, A, B]
      simp only [mul_zero, Real.cosh_zero, mul_one]
      ring
    linarith
  have hg0_pos : ∀ t > 0, 0 < g0 t := fun t ht ↦ by
    have hm0 : StrictMonoOn g0 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ ↦ (hd01 x).continuousAt.continuousWithinAt)
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd01 x).deriv]; exact hg1_pos x hx
    have hlt := hm0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    simpa [g0] using hlt
  exact hg0_pos θ hθ

private lemma second_deriv_rkcStabilityPoly_zero_ge {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    2 * (((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2)) *
        (U ℝ (m - 1 : ℕ)).eval (rkcOmegaZero m ε) ≤
      rkcOmegaOne m ε *
        (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (rkcOmegaZero m ε) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping]
    have hU0 : (U ℝ ((m - 1 : ℕ) : ℤ)).eval 1 = (m : ℝ) := by
      rw [U_eval_one]
      have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      exact this
    have hdU : 3 * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval 1 =
        ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) := by
      have h := derivative_U_eval_one (R := ℝ) ((m - 1 : ℕ) : ℤ)
      have h1 : (((m - 1 : ℕ) : ℤ) : ℝ) + 2 = (m : ℝ) + 1 := by
        exact_mod_cast (by omega : ((m - 1 : ℕ) : ℤ) + 2 = m + 1)
      have h2 : (((m - 1 : ℕ) : ℤ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast (by omega : ((m - 1 : ℕ) : ℤ) + 1 = m)
      have h3 : (((m - 1 : ℕ) : ℤ) : ℝ) = (m : ℝ) - 1 := by
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
        linarith
      rw [h1, h2, h3] at h
      exact h
    rw [hU0]
    have hdU' : (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval 1 =
        ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) / 3 := by linarith
    rw [hdU']
    field_simp [hm_pos.ne']
    ring_nf
    rfl
  · set ω₀ := rkcOmegaZero m ε with hω₀_def
    have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero (by omega) hε_pos
    set θ := Real.arcosh ω₀
    have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
    have hcosh : Real.cosh θ = ω₀ := Real.cosh_arcosh hω₀_gt.le
    have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
    have hT : (T ℝ m).eval ω₀ = Real.cosh ((m : ℝ) * θ) := by
      rw [← hcosh, T_real_cosh, Int.cast_natCast]
    have hU_mul : (U ℝ (m - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh ((m : ℝ) * θ) := by
      have h := U_real_cosh θ ((m - 1 : ℕ) : ℤ)
      rw [hcosh, Int.cast_natCast] at h
      have hadd : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega)
      rwa [hadd] at h
    have hU : (U ℝ (m - 1 : ℕ)).eval ω₀ = Real.sinh ((m : ℝ) * θ) / Real.sinh θ :=
      eq_div_of_mul_eq hsh_pos.ne' hU_mul
    have hode := congr_arg (Polynomial.eval ω₀)
      (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (m : ℤ))
    have hdT : Polynomial.derivative (T ℝ (m : ℤ)) = (m : ℝ[X]) * U ℝ ((m - 1 : ℕ) : ℤ) := by
      rw [T_derivative_eq_U]
      have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
      rw [hcast, Int.cast_natCast]
    have hddT : Polynomial.derivative^[2] (T ℝ (m : ℤ)) =
        (m : ℝ[X]) * Polynomial.derivative (U ℝ ((m - 1 : ℕ) : ℤ)) := by
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hdT,
        derivative_mul, derivative_natCast, zero_mul, zero_add]
    rw [hddT, hdT] at hode
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_natCast,
      Int.cast_natCast] at hode
    have hcs : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
    have h1sub : 1 - ω₀ ^ 2 = -(Real.sinh θ ^ 2) := by rw [← hcosh]; linarith
    rw [h1sub] at hode
    have hdU_eq : (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀ =
        ((m : ℝ) * (T ℝ m).eval ω₀ - ω₀ * (U ℝ (m - 1 : ℕ)).eval ω₀) / Real.sinh θ ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hsh_pos.ne')]
      have : -(Real.sinh θ ^ 2) * ((m : ℝ) * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀) =
          ω₀ * ((m : ℝ) * (U ℝ (m - 1 : ℕ)).eval ω₀) - (m : ℝ) ^ 2 * (T ℝ m).eval ω₀ := hode
      have hmul' : (m : ℝ) * ((Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀ *
          Real.sinh θ ^ 2) =
          (m : ℝ) * ((m : ℝ) * (T ℝ m).eval ω₀ - ω₀ * (U ℝ (m - 1 : ℕ)).eval ω₀) := by linarith
      exact mul_left_cancel₀ hm_pos.ne' hmul'
    rw [rkcOmegaOne_eq_div_U (by omega), ← hω₀_def, hdU_eq]
    have hU_pos : 0 < (U ℝ (m - 1 : ℕ)).eval ω₀ := eval_U_real_pos_of_one_le (m - 1) hω₀_gt.le
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos (mul_pos hm_pos hU_pos) (pow_pos hsh_pos 2))]
    rw [hT, hU, ← hcosh]
    have hsh_m_pos : 0 < Real.sinh ((m : ℝ) * θ) :=
      Real.sinh_pos_iff.mpr (mul_pos hm_pos hθ_pos)
    have hident1 : 2 * Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ) =
        Real.sinh (2 * ((m : ℝ) * θ)) := by
      rw [Real.sinh_two_mul]; ring
    have hident2 : 2 * Real.cosh ((m : ℝ) * θ) ^ 2 = Real.cosh (2 * ((m : ℝ) * θ)) + 1 := by
      have h1 := Real.cosh_two_mul ((m : ℝ) * θ)
      have h2 := Real.cosh_sq_sub_sinh_sq ((m : ℝ) * θ)
      linarith
    have hident3 : 2 * Real.sinh ((m : ℝ) * θ) ^ 2 = Real.cosh (2 * ((m : ℝ) * θ)) - 1 := by
      have h1 := Real.cosh_two_mul ((m : ℝ) * θ)
      have h2 := Real.cosh_sq_sub_sinh_sq ((m : ℝ) * θ)
      linarith
    have hadd1 : Real.sinh ((2 * (m : ℝ) + 1) * θ) =
        Real.sinh (2 * ((m : ℝ) * θ)) * Real.cosh θ +
          Real.cosh (2 * ((m : ℝ) * θ)) * Real.sinh θ := by
      rw [show (2 * (m : ℝ) + 1) * θ = 2 * ((m : ℝ) * θ) + θ by ring, Real.sinh_add]
    have hsub1 : Real.sinh ((2 * (m : ℝ) - 1) * θ) =
        Real.sinh (2 * ((m : ℝ) * θ)) * Real.cosh θ -
          Real.cosh (2 * ((m : ℝ) * θ)) * Real.sinh θ := by
      rw [show (2 * (m : ℝ) - 1) * θ = 2 * ((m : ℝ) * θ) - θ by ring, Real.sinh_sub]
    have hgap := hyperbolic_fifth_order_pos hm hθ_pos
    have hgap_rew :
        ((2 * (m : ℝ) - 1) * ((m : ℝ) - 1)) * Real.sinh ((2 * (m : ℝ) + 1) * θ) -
          ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.sinh ((2 * (m : ℝ) - 1) * θ) +
          2 * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1)) * Real.sinh θ =
        12 * (m : ℝ) * (((m : ℝ) * Real.cosh ((m : ℝ) * θ) ^ 2 * Real.sinh θ -
            Real.cosh θ * Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ)) -
          ((m : ℝ) ^ 2 - 1) / (3 * (m : ℝ)) * Real.sinh ((m : ℝ) * θ) ^ 2 * Real.sinh θ) := by
      rw [hadd1, hsub1]
      have hc2 : Real.cosh ((m : ℝ) * θ) ^ 2 = (Real.cosh (2 * ((m : ℝ) * θ)) + 1) / 2 := by
        linarith
      have hs2 : Real.sinh ((m : ℝ) * θ) ^ 2 = (Real.cosh (2 * ((m : ℝ) * θ)) - 1) / 2 := by
        linarith
      have h2cs : Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ) =
          Real.sinh (2 * ((m : ℝ) * θ)) / 2 := by linarith
      have hcs' : Real.cosh θ * Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ) =
          Real.cosh θ * (Real.sinh (2 * ((m : ℝ) * θ)) / 2) := by
        rw [mul_assoc, h2cs]
      rw [hc2, hs2, hcs']
      field_simp [hm_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (m : ℝ) * Real.cosh ((m : ℝ) * θ) ^ 2 * Real.sinh θ -
        Real.cosh θ * Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ) -
        ((m : ℝ) ^ 2 - 1) / (3 * (m : ℝ)) * Real.sinh ((m : ℝ) * θ) ^ 2 * Real.sinh θ := by
      rw [hgap_rew] at hgap
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hgap |>.le
    have hmul_eq :
        Real.cosh ((m : ℝ) * θ) *
            ((m : ℝ) * Real.cosh ((m : ℝ) * θ) -
              Real.cosh θ * (Real.sinh ((m : ℝ) * θ) / Real.sinh θ)) =
          ((m : ℝ) * Real.cosh ((m : ℝ) * θ) ^ 2 * Real.sinh θ -
            Real.cosh θ * Real.cosh ((m : ℝ) * θ) * Real.sinh ((m : ℝ) * θ)) /
            Real.sinh θ := by
      field_simp [hsh_pos.ne']
    have hlhs_eq :
        2 * (((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2)) *
            (Real.sinh ((m : ℝ) * θ) / Real.sinh θ) *
            ((m : ℝ) * (Real.sinh ((m : ℝ) * θ) / Real.sinh θ) * Real.sinh θ ^ 2) =
          ((m : ℝ) ^ 2 - 1) / (3 * (m : ℝ)) * Real.sinh ((m : ℝ) * θ) ^ 2 := by
      field_simp [hm_pos.ne', hsh_pos.ne']
      ring
    rw [hlhs_eq, hmul_eq, le_div_iff₀ hsh_pos]
    linarith

/-- Sharp damped Chebyshev rational-derivative ratio bound: for every integer `m ≥ 2`,
damping `ε ∈ [0, 1 / 2]`, and `x ∈ (0, ℓ_m^ε]`,
`((m² - 1) / (6 m²) + x⁻¹) (1 - R_m^ε(-x)) ≤ 1`. -/
theorem rkcStabilityPoly_ratio_bound_le_one {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 (1 / 2 : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (rkcStabilityLimit m ε)) :
    (((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2) + x⁻¹) *
        (1 - rkcStabilityPoly m ε (-x)) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set c : ℝ := ((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ) ^ 2)
  have hc_pos : 0 < c := by
    dsimp [c]
    refine div_pos ?_ (by positivity)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hc_lt : c < 1 / 6 := by
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    ring_nf
    linarith
  by_cases hx3 : 3 ≤ x
  · have hmem : -x ∈ Set.Icc (-rkcStabilityLimit m ε) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hR : |rkcStabilityPoly m ε (-x)| ≤ 1 := abs_rkcStabilityPoly_le_one (by omega) hε.1 hmem
    have h1sub_nn : 0 ≤ 1 - rkcStabilityPoly m ε (-x) := sub_nonneg.mpr (abs_le.mp hR).2
    have h1sub_le : 1 - rkcStabilityPoly m ε (-x) ≤ 2 := by linarith [(abs_le.mp hR).1]
    have hxinv : x⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hx3
    have hfac : c + x⁻¹ ≤ 1 / 2 := by linarith
    calc (c + x⁻¹) * (1 - rkcStabilityPoly m ε (-x))
        ≤ (1 / 2) * 2 := mul_le_mul hfac h1sub_le h1sub_nn (by positivity)
      _ = 1 := by norm_num
  · push Not at hx3
    set ω₀ := rkcOmegaZero m ε
    set ω₁ := rkcOmegaOne m ε
    have hω₀ : 1 ≤ ω₀ := one_le_rkcOmegaZero m hε.1
    have hω₁ : 0 < ω₁ := rkcOmegaOne_pos (by omega) hε.1
    have hU0_pos : 0 < (U ℝ (m - 1 : ℕ)).eval ω₀ := eval_U_real_pos_of_one_le (m - 1) hω₀
    let f : ℝ → ℝ := fun t ↦ (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) / (U ℝ (m - 1 : ℕ)).eval ω₀
    have hf0 : f 0 = 1 := by simp [f, div_self hU0_pos.ne']
    have hcos_lt : ∀ t ∈ Set.Icc 0 x, Real.cos (Real.pi / m) < ω₀ - ω₁ * t := by
      intro t ht
      have h1 := cos_pi_div_lt_rkcOmegaZero_sub_three_mul_rkcOmegaOne hm hε
      have h2 : ω₁ * t ≤ 3 * ω₁ := by
        simpa only [mul_comm 3 ω₁] using mul_le_mul_of_nonneg_left (ht.2.trans hx3.le) hω₁.le
      linarith
    have hderiv_R : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - rkcStabilityPoly m ε (-s)) (f t) t := by
      intro t
      have h1 := (hasDerivAt_rkcStabilityPoly m ε (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun s ↦ 1 - rkcStabilityPoly m ε (-s))
          (0 - rkcOmegaOne m ε * (Polynomial.derivative (T ℝ m)).eval
            (rkcOmegaZero m ε + rkcOmegaOne m ε * -t) / (T ℝ m).eval (rkcOmegaZero m ε) * -1)
          t := by
        simpa only [Function.comp_def] using (hasDerivAt_const t (1 : ℝ)).fun_sub h1
      convert h2 using 1
      have hT_pos : 0 < (T ℝ m).eval ω₀ :=
        lt_of_lt_of_le zero_lt_one (one_le_eval_T_real m hω₀)
      have hω1_eq := rkcOmegaOne_eq_div_U (s := m) (by omega) ε
      rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
      have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
      have harg : rkcOmegaZero m ε + rkcOmegaOne m ε * -t = ω₀ - ω₁ * t := by
        dsimp [ω₀, ω₁]; ring
      rw [hcast, harg]
      have hcoef : rkcOmegaOne m ε * (m : ℝ) / (T ℝ m).eval (rkcOmegaZero m ε) =
          ((U ℝ (m - 1 : ℕ)).eval ω₀)⁻¹ := by
        rw [hω1_eq, inv_eq_one_div]
        have hT_ne : (T ℝ m).eval (rkcOmegaZero m ε) ≠ 0 := hT_pos.ne'
        have hU_ne : (U ℝ (m - 1 : ℕ)).eval (rkcOmegaZero m ε) ≠ 0 := hU0_pos.ne'
        change _ / _ = 1 / (U ℝ (m - 1 : ℕ)).eval (rkcOmegaZero m ε)
        field_simp [hT_ne, hU_ne, hm_pos.ne']
      dsimp only [f]
      calc (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) / (U ℝ (m - 1 : ℕ)).eval ω₀
          = ((U ℝ (m - 1 : ℕ)).eval ω₀)⁻¹ * (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) := by ring
        _ = (rkcOmegaOne m ε * (m : ℝ) / (T ℝ m).eval (rkcOmegaZero m ε)) *
              (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) := by rw [← hcoef]
        _ = 0 - rkcOmegaOne m ε * ((m : ℝ) * (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t)) /
              (T ℝ m).eval (rkcOmegaZero m ε) * -1 := by ring
    have hf_deriv : ∀ t : ℝ, HasDerivAt f
        (-ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
          (U ℝ (m - 1 : ℕ)).eval ω₀) t := by
      intro t
      have hlin : HasDerivAt (fun s ↦ ω₀ - ω₁ * s) (-ω₁) t := by
        simpa only [zero_sub, mul_one] using
          (hasDerivAt_const t ω₀).fun_sub ((hasDerivAt_id' t).const_mul ω₁)
      have hcomp := (((U ℝ (m - 1 : ℕ)).hasDerivAt (ω₀ - ω₁ * t)).comp t hlin).div_const
        ((U ℝ (m - 1 : ℕ)).eval ω₀)
      simpa only [f, Function.comp_def, mul_comm (-ω₁) _] using hcomp
    have hf_nonneg : ∀ t ∈ Set.Icc 0 x, 0 ≤ f t := fun t ht ↦ by
      have hu := U_eval_pos_and_deriv_ratio_ge (ω := ω₀) hm (hcos_lt t ht)
        (by linarith [mul_nonneg hω₁.le ht.1])
      exact (div_pos hu.1 hU0_pos).le
    have hf_ineq : ∀ t ∈ Set.Icc 0 x,
        ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
            (U ℝ (m - 1 : ℕ)).eval ω₀ ≥ 2 * c * f t := by
      intro t ht
      have hu := U_eval_pos_and_deriv_ratio_ge (ω := ω₀) hm (hcos_lt t ht)
        (by linarith [mul_nonneg hω₁.le ht.1])
      have h2 := second_deriv_rkcStabilityPoly_zero_ge hm hε.1
      have h3 : (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) *
          (U ℝ (m - 1 : ℕ)).eval ω₀ ≥
          (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀ *
            (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) := hu.2.2
      have h4 : (2 * c * (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t)) * (U ℝ (m - 1 : ℕ)).eval ω₀ ≤
          (ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t)) *
            (U ℝ (m - 1 : ℕ)).eval ω₀ := by
        calc (2 * c * (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t)) * (U ℝ (m - 1 : ℕ)).eval ω₀
            = (2 * c * (U ℝ (m - 1 : ℕ)).eval ω₀) * (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) := by ring
          _ ≤ (ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀) *
                (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t) :=
              mul_le_mul_of_nonneg_right h2 hu.1.le
          _ = ω₁ * ((Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval ω₀ *
                (U ℝ (m - 1 : ℕ)).eval (ω₀ - ω₁ * t)) := by ring
          _ ≤ ω₁ * ((Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) *
                (U ℝ (m - 1 : ℕ)).eval ω₀) :=
              mul_le_mul_of_nonneg_left h3 hω₁.le
          _ = (ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t)) *
                (U ℝ (m - 1 : ℕ)).eval ω₀ := by ring
      have h5 := le_of_mul_le_mul_right h4 hU0_pos
      dsimp only [f]
      rw [ge_iff_le, mul_div_assoc', div_le_div_iff_of_pos_right hU0_pos]
      exact h5
    let φ : ℝ → ℝ := fun t ↦ f t * (1 + c * t) ^ 2
    have hφ_anti : AntitoneOn φ (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
      · exact ((U ℝ (m - 1 : ℕ)).continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id)) |>.div_const _ |>.mul
          ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)).continuousOn
      · exact fun t _ ↦
          ((hf_deriv t).mul ((((hasDerivAt_id' t).const_mul c).const_add 1).pow 2)).differentiableAt
            |>.differentiableWithinAt
      · intro t ht
        have htc : t ∈ Set.Icc 0 x := interior_subset ht
        have hdφ : HasDerivAt φ
            ((-ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
                (U ℝ (m - 1 : ℕ)).eval ω₀) * (1 + c * t) ^ 2 +
              f t * (2 * (1 + c * t) * c)) t := by
          have hlin : HasDerivAt (fun s ↦ 1 + c * s) c t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul c)
          have hsq : HasDerivAt (fun s ↦ (1 + c * s) ^ 2) (2 * (1 + c * t) ^ 1 * c) t :=
            hlin.pow 2
          convert (hf_deriv t).mul hsq using 1
          ring
        rw [hdφ.deriv]
        have h1ct : 0 < 1 + c * t := by nlinarith [hc_pos, htc.1]
        have hle := hf_ineq t htc
        have hneg : (-ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
            (U ℝ (m - 1 : ℕ)).eval ω₀) ≤ -(2 * c * f t) := by
          have : -ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
              (U ℝ (m - 1 : ℕ)).eval ω₀ =
              -(ω₁ * (Polynomial.derivative (U ℝ (m - 1 : ℕ))).eval (ω₀ - ω₁ * t) /
                (U ℝ (m - 1 : ℕ)).eval ω₀) := by ring
          rw [this]; linarith
        have hfnn := hf_nonneg t htc
        nlinarith [sq_nonneg (1 + c * t), mul_nonneg (mul_nonneg hc_pos.le hc_pos.le)
          (mul_nonneg htc.1 (mul_nonneg h1ct.le hfnn))]
    have hf_ub : ∀ t ∈ Set.Icc 0 x, f t ≤ (1 + c * t) ^ (-(2 : ℤ)) := fun t ht ↦ by
      have hφt : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, hx.1.le⟩ ht ht.1
      have hφ0 : φ 0 = 1 := by simp [φ, hf0]
      have h1ct_pos : 0 < 1 + c * t := by nlinarith [hc_pos, ht.1]
      rw [hφ0] at hφt
      change f t * (1 + c * t) ^ 2 ≤ 1 at hφt
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_eq_one_div]
      exact (le_div_iff₀ (pow_pos h1ct_pos 2)).mpr hφt
    have hint1 : IntervalIntegrable f volume 0 x :=
      ((U ℝ (m - 1 : ℕ)).continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_id)) |>.div_const _)
        |>.intervalIntegrable 0 x
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 + c * t) ^ (-(2 : ℤ))) volume 0 x :=
      ContinuousOn.intervalIntegrable (by
        intro t ht
        rw [Set.uIcc_of_le hx.1.le] at ht
        have h1ct : 1 + c * t ≠ 0 := by nlinarith [hc_pos, ht.1]
        exact (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).zpow₀
          (-(2 : ℤ)) (Or.inl h1ct)).continuousWithinAt)
    have hftc1 : ∫ t in (0 : ℝ)..x, f t = 1 - rkcStabilityPoly m ε (-x) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_R t) hint1
      simpa [rkcStabilityPoly_zero (s := m) hε.1] using h
    have hftc2 : ∫ t in (0 : ℝ)..x, (1 + c * t) ^ (-(2 : ℤ)) = x / (1 + c * x) := by
      let G : ℝ → ℝ := fun t ↦ t / (1 + c * t)
      have hG : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G ((1 + c * t) ^ (-(2 : ℤ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hx.1.le] at ht
        have h1ct : 1 + c * t ≠ 0 := by nlinarith [hc_pos, ht.1]
        have hlin : HasDerivAt (fun s ↦ 1 + c * s) c t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul c)
        have hq := (hasDerivAt_id' t).fun_div hlin h1ct
        convert hq using 1
        rw [zpow_neg]
        norm_cast
        field_simp [h1ct]
        ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint2
      simpa [G] using h
    have hmono_int := intervalIntegral.integral_mono_on hx.1.le hint1 hint2 hf_ub
    rw [hftc1, hftc2] at hmono_int
    have h1cx_pos : 0 < 1 + c * x := by nlinarith [hc_pos, hx.1]
    have hfac_eq : c + x⁻¹ = (1 + c * x) / x := by field_simp [hx.1.ne']; ring
    rw [hfac_eq]
    calc (1 + c * x) / x * (1 - rkcStabilityPoly m ε (-x))
        ≤ (1 + c * x) / x * (x / (1 + c * x)) :=
          mul_le_mul_of_nonneg_left hmono_int (div_nonneg h1cx_pos.le hx.1.le)
      _ = 1 := by field_simp [hx.1.ne', h1cx_pos.ne']

/-! ### Concrete Sharpness and Base-Case Witnesses -/

/-- Base-case trough witness: at `m = 2` and `ε = 1 / 2`, evaluating `R_2^(1/2)` at the
midpoint `-17 / 8` achieves the exact trough `-1 / T_2(9 / 8) = -64 / 97 > -(1 + 1 / 2)⁻¹`. -/
theorem rkcStabilityPoly_trough_sharpness_two :
    -(1 + (1 / 2 : ℝ))⁻¹ ≤ rkcStabilityPoly 2 (1 / 2) (-17 / 8) := by
  refine neg_inv_one_add_le_rkcStabilityPoly (by decide : 1 ≤ 2) (by norm_num) ⟨?_, by norm_num⟩
  rw [rkcBeta_def]
  norm_num

/-- Base-case ratio witness: at `m = 2`, `ε = 0`, and `x = 4 ∈ (0, 8]`,
`((2² - 1) / (6 · 2²) + 4⁻¹) (1 - R_2^0(-4)) = (1 / 8 + 1 / 4) · 2 = 3 / 4 ≤ 1`. -/
theorem rkcStabilityPoly_ratio_sharpness_two :
    (((2 : ℝ) ^ 2 - 1) / (6 * (2 : ℝ) ^ 2) + (4 : ℝ)⁻¹) *
        (1 - rkcStabilityPoly 2 0 (-4)) = 3 / 4 := by
  rw [rkcStabilityPoly_zero_damping]
  have harg : (1 : ℝ) + (-4 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [harg]
  norm_num [T_two]

end NumericalAnalysis
