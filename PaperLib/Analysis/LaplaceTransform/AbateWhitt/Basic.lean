module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Abate–Whitt Trapezoidal Discretization, Folded Damped Profile, and Jump Midpoint Convergence

Develops the Abate–Whitt trapezoidal discretization of the unilateral Bromwich cosine inversion
integral along $\mathrm{Re}(s) = a / (2x)$, introduces the $2x$-folded damped profile and its
unit-periodic complex lift on $\mathbb{R}^1$, establishes its symmetric Dirichlet-kernel Fourier
partial-sum representation, and proves symmetric Dini convergence and jump-midpoint convergence.

## Main declarations

- `abateWhittFreq`, `abateWhittTerm`, `abateWhittDisc`, `abateWhittPartialSum`: complex Bromwich
  quadrature frequencies, signed Laplace terms, infinite discretized inversion, and finite partial
  sums.
- `bromwichCosine_damped_eq_of_causal`, `trapezoidalBromwichSum_eq_abateWhittPartialSum`: causal
  Bromwich cosine integral along $\sigma = a / (2x)$ and composite trapezoidal quadrature identity.
- `abateWhittFoldedProfile`, `abateWhittAliasingTerm`, `abateWhittPeriodicProfile`: $2x$-folded
  damped profile, positive odd-multiple aliasing terms, and unit-periodic complex lift.
- `summable_foldedProfile_midpoint_iff`, `exp_half_mul_abateWhittFoldedProfile_self`,
  `integrableOn_abateWhittFoldedProfile`, `integral_abateWhittFoldedProfile_mul_cos`,
  `abateWhittPartialSum_eq_fourierPartialSum`: midpoint aliasing identity, half-line interval
  folding, and symmetric Fourier partial-sum bridge.
- `tendsto_abateWhittPartialSum_of_dini`, `tendsto_abateWhittPartialSum_midpoint`,
  `abateWhittDisc_eq_midpoint_of_summable`: symmetric Dini convergence and jump-midpoint limits.

## References

* Mark Fackrell, Hritika Gupta, Peter G. Taylor, *Performance Evaluation of Small Call Centres
  in a Transient Regime*, arXiv:2403.16399 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BromwichDiscretization

open Filter LaplaceTransform MeasureTheory Set

/-- The $k$-th complex Bromwich quadrature frequency $s_k(a, x) = (a + 2 k \pi i) / (2 x)$ for
$a, x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
noncomputable def abateWhittFreq (a x : ℝ) (k : ℕ) : ℂ :=
  ((a : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I) / (2 * (x : ℂ))

/-- Unfolding lemma for `abateWhittFreq`. -/
lemma abateWhittFreq_def (a x : ℝ) (k : ℕ) : abateWhittFreq a x k =
    ((a : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I) / (2 * (x : ℂ)) := rfl

/-- Signed $k$-th Abate–Whitt Laplace term $(-1)^k \mathrm{Re}(\mathcal{L}\{f\}(s_k(a, x)))$ for
$f : \mathbb{R} \to \mathbb{R}$, $a, x \in \mathbb{R}$, and $k \in \mathbb{N}$. -/
noncomputable def abateWhittTerm (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (laplaceTransform f (abateWhittFreq a x k)).re

/-- Unfolding lemma for `abateWhittTerm`. -/
lemma abateWhittTerm_def (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) :
    abateWhittTerm f a x k = (-1 : ℝ) ^ k * (laplaceTransform f (abateWhittFreq a x k)).re := rfl

/-- The signed Abate–Whitt Laplace term vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittTerm_zero_fun (a x : ℝ) (k : ℕ) :
    abateWhittTerm 0 a x k = 0 := by simp [abateWhittTerm_def]

/-- Infinite Abate–Whitt trapezoidal discretized Laplace inversion $f_{\mathrm{disc}}(f, a, x)$ for
$f : \mathbb{R} \to \mathbb{R}$ and $a, x \in \mathbb{R}$. -/
noncomputable def abateWhittDisc (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  Real.exp (a / 2) / (2 * x) * (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re +
    Real.exp (a / 2) / x * ∑' k : ℕ, abateWhittTerm f a x (k + 1)

/-- Unfolding lemma for `abateWhittDisc`. -/
lemma abateWhittDisc_def (f : ℝ → ℝ) (a x : ℝ) : abateWhittDisc f a x =
    Real.exp (a / 2) / (2 * x) * (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re +
      Real.exp (a / 2) / x * ∑' k : ℕ, abateWhittTerm f a x (k + 1) := rfl

/-- The infinite Abate–Whitt discretization vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittDisc_zero_fun (a x : ℝ) :
    abateWhittDisc 0 a x = 0 := by simp [abateWhittDisc_def]

/-- Truncated Abate–Whitt partial sum $s_\ell(f, a, x)$ over $k \in \{1, \dots, \ell\}$ for
$f : \mathbb{R} \to \mathbb{R}$, $a, x \in \mathbb{R}$, and $\ell \in \mathbb{N}$. -/
noncomputable def abateWhittPartialSum (f : ℝ → ℝ) (a x : ℝ) (ℓ : ℕ) : ℝ :=
  Real.exp (a / 2) / (2 * x) * (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re +
    Real.exp (a / 2) / x * ∑ k ∈ Finset.Icc 1 ℓ, abateWhittTerm f a x k

/-- Unfolding lemma for `abateWhittPartialSum`. -/
lemma abateWhittPartialSum_def (f : ℝ → ℝ) (a x : ℝ) (ℓ : ℕ) : abateWhittPartialSum f a x ℓ =
    Real.exp (a / 2) / (2 * x) * (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re +
      Real.exp (a / 2) / x * ∑ k ∈ Finset.Icc 1 ℓ, abateWhittTerm f a x k := rfl

/-- Every truncated Abate–Whitt partial sum vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittPartialSum_zero_fun (a x : ℝ) (ℓ : ℕ) :
    abateWhittPartialSum 0 a x ℓ = 0 := by simp [abateWhittPartialSum_def]

/-- The $k = 0$ Abate–Whitt quadrature frequency simplifies to $a / (2 x)$. -/
@[simp, grind =] lemma abateWhittFreq_zero (a x : ℝ) :
    abateWhittFreq a x 0 = (a : ℂ) / (2 * (x : ℂ)) := by simp [abateWhittFreq_def]

/-- Decomposition of `abateWhittFreq` into real and imaginary parts $a / (2x) + i k \pi / x$ when
$x \neq 0$. -/
lemma abateWhittFreq_eq_add_I (a : ℝ) {x : ℝ} (hx : x ≠ 0) (k : ℕ) : abateWhittFreq a x k =
    ((a / (2 * x) : ℝ) : ℂ) + Complex.I * (((k : ℝ) * Real.pi / x : ℝ) : ℂ) := by
  rw [abateWhittFreq_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx]

/-- Real part of `LaplaceTransform.laplaceTransform` at $a / (2x)$ equals
`LaplaceTransform.realLaplaceTransform` at $a / (2x)$. -/
@[simp, grind =] theorem re_laplaceTransform_div_two_mul (f : ℝ → ℝ) (a x : ℝ) :
    (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re = realLaplaceTransform f (a / (2 * x)) := by
  rw [show ((a : ℂ) / (2 * (x : ℂ))) = ((a / (2 * x) : ℝ) : ℂ) by push_cast; rfl,
    laplaceTransform_ofReal, Complex.ofReal_re]

/-- At index $k = 0$, `abateWhittTerm` reduces to `LaplaceTransform.realLaplaceTransform` at
$a / (2x)$. -/
@[simp, grind =] theorem abateWhittTerm_zero (f : ℝ → ℝ) (a x : ℝ) :
    abateWhittTerm f a x 0 = realLaplaceTransform f (a / (2 * x)) := by simp [abateWhittTerm_def]

/-- Expansion of `abateWhittDisc` via `LaplaceTransform.realLaplaceTransform` and complex
quadrature nodes. -/
theorem abateWhittDisc_eq_realLaplaceTransform (f : ℝ → ℝ) (a x : ℝ) : abateWhittDisc f a x =
    Real.exp (a / 2) / (2 * x) * realLaplaceTransform f (a / (2 * x)) + Real.exp (a / 2) / x *
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (laplaceTransform f
        (((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) / (2 * (x : ℂ)))).re := by
  simp [abateWhittDisc_def, abateWhittTerm_def, abateWhittFreq_def]

/-- Expansion of `abateWhittPartialSum` via `LaplaceTransform.realLaplaceTransform` and finite mode
sum. -/
theorem abateWhittPartialSum_eq_realLaplaceTransform (f : ℝ → ℝ) (a x : ℝ) (ℓ : ℕ) :
    abateWhittPartialSum f a x ℓ =
      Real.exp (a / 2) / (2 * x) * realLaplaceTransform f (a / (2 * x)) + Real.exp (a / 2) / x *
        ∑ k ∈ Finset.Icc 1 ℓ, (-1 : ℝ) ^ k * (laplaceTransform f
          (((a : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I) / (2 * (x : ℂ)))).re := by
  simp [abateWhittPartialSum_def, abateWhittTerm_def, abateWhittFreq_def]

/-- At $\ell = 0$, `abateWhittPartialSum` retains only the $k = 0$ half-weight term. -/
@[simp, grind =] theorem abateWhittPartialSum_zero (f : ℝ → ℝ) (a x : ℝ) :
    abateWhittPartialSum f a x 0 =
      Real.exp (a / 2) / (2 * x) * realLaplaceTransform f (a / (2 * x)) := by
  simp [abateWhittPartialSum_def]

/-- Step-up recurrence for `abateWhittPartialSum` from $\ell$ to $\ell + 1$. -/
@[simp, grind =] theorem abateWhittPartialSum_succ (f : ℝ → ℝ) (a x : ℝ) (ℓ : ℕ) :
    abateWhittPartialSum f a x (ℓ + 1) =
      abateWhittPartialSum f a x ℓ + Real.exp (a / 2) / x * abateWhittTerm f a x (ℓ + 1) := by
  rw [abateWhittPartialSum_def, abateWhittPartialSum_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ), mul_add, add_assoc]

/-- Reindexing identity $\sum_{k \in \{1, \dots, \ell\}} g(k) = \sum_{k=0}^{\ell-1} g(k + 1)$. -/
lemma sum_Icc_succ_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (ℓ : ℕ) :
    ∑ k ∈ Finset.Icc 1 ℓ, g k = ∑ k ∈ Finset.range ℓ, g (k + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ), Finset.sum_range_succ, ih]

/-- `abateWhittPartialSum` converges to `abateWhittDisc` when `abateWhittTerm` is summable. -/
theorem tendsto_abateWhittPartialSum_of_summable {f : ℝ → ℝ} {a x : ℝ}
    (hsum : Summable (fun k : ℕ ↦ abateWhittTerm f a x (k + 1))) :
    Tendsto (abateWhittPartialSum f a x) atTop (nhds (abateWhittDisc f a x)) := by
  have hfun : abateWhittPartialSum f a x = fun ℓ : ℕ ↦
      Real.exp (a / 2) / (2 * x) * (laplaceTransform f ((a : ℂ) / (2 * (x : ℂ)))).re +
        Real.exp (a / 2) / x * ∑ k ∈ Finset.range ℓ, abateWhittTerm f a x (k + 1) := by
    ext ℓ
    rw [abateWhittPartialSum_def, sum_Icc_succ_eq_sum_range]
  rw [hfun, abateWhittDisc_def]
  exact tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.const_mul _)

/-- Causal Bromwich cosine integral along $\sigma = a / (2x)$ for $x > 0$. -/
theorem bromwichCosine_damped_eq_of_causal {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (h_int : Integrable (fun u : ℝ ↦
      Complex.exp ((((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
        laplaceTransform f (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))))
    (h_re_int : Integrable (bromwichReIntegrand f (a / (2 * x)) x))
    (h_neg_int : Integrable (bromwichReIntegrand f (a / (2 * x)) (-x)))
    (h_cos_int : IntegrableOn (fun u : ℝ ↦ (laplaceTransform f
      (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x)) (Ioi 0))
    (h_sin_int : IntegrableOn (fun u : ℝ ↦ (laplaceTransform f
      (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * x)) (Ioi 0))
    (h_inv : (f x : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp ((((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
        laplaceTransform f (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ)))
    (h_causal_univ : (∫ u : ℝ, ((laplaceTransform f
        (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x) +
      (laplaceTransform f
        (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * x))) = 0) :
    f x = 2 * Real.exp (a / 2) / Real.pi * ∫ u in Ioi (0 : ℝ), (laplaceTransform f
      (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x) := by
  have h := bromwichInversion_eq_cosineIntegral_of_causal h_int h_re_int h_neg_int h_cos_int
    h_sin_int h_inv h_causal_univ
  rwa [show a / (2 * x) * x = a / 2 by field_simp [hx.ne']] at h

/-- Composite trapezoidal Bromwich sum with step $\pi / (2x)$ equals `abateWhittPartialSum`. -/
theorem trapezoidalBromwichSum_eq_abateWhittPartialSum (f : ℝ → ℝ) (a : ℝ) {x : ℝ} (hx : 0 < x)
    (ℓ : ℕ) : 2 * Real.exp ((a / (2 * x)) * x) / Real.pi * (Real.pi / (2 * x)) *
      ((1 / 2) * (laplaceTransform f ((a / (2 * x) : ℝ) : ℂ)).re + ∑ j ∈ Finset.Icc 1 (2 * ℓ),
        Real.cos ((j : ℝ) * (Real.pi / (2 * x)) * x) * (laplaceTransform f
          (((a / (2 * x) : ℝ) : ℂ) + Complex.I * (((j : ℝ) * (Real.pi / (2 * x)) : ℝ) : ℂ))).re) =
      abateWhittPartialSum f a x ℓ := by
  have hx_ne : x ≠ 0 := hx.ne'; have hσx : a / (2 * x) * x = a / 2 := by field_simp [hx_ne]
  have hpref : 2 * Real.exp (a / 2) / Real.pi * (Real.pi / (2 * x)) = Real.exp (a / 2) / x := by
    field_simp [hx_ne, Real.pi_pos.ne']
  have hsum : (∑ j ∈ Finset.Icc 1 (2 * ℓ), Real.cos ((j : ℝ) * (Real.pi / (2 * x)) * x) *
      (laplaceTransform f (((a / (2 * x) : ℝ) : ℂ) +
        Complex.I * (((j : ℝ) * (Real.pi / (2 * x)) : ℝ) : ℂ))).re) =
      ∑ k ∈ Finset.Icc 1 ℓ, abateWhittTerm f a x k := by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [show 2 * (ℓ + 1) = 2 * ℓ + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ)]
      have hodd_cos : Real.cos (((2 * ℓ + 1 : ℕ) : ℝ) * (Real.pi / (2 * x)) * x) = 0 := by
        rw [show (((2 * ℓ + 1 : ℕ) : ℝ) * (Real.pi / (2 * x)) * x) =
          (ℓ : ℝ) * Real.pi + Real.pi / 2 by push_cast; field_simp [hx_ne],
          Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
      have heven_cos : Real.cos (((2 * ℓ + 2 : ℕ) : ℝ) * (Real.pi / (2 * x)) * x) =
          (-1 : ℝ) ^ (ℓ + 1) := by
        rw [show (((2 * ℓ + 2 : ℕ) : ℝ) * (Real.pi / (2 * x)) * x) =
          ((ℓ + 1 : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hx_ne], Real.cos_nat_mul_pi]
      have heven_freq : (((a / (2 * x) : ℝ) : ℂ) +
          Complex.I * (((((2 * ℓ + 2 : ℕ) : ℝ) * (Real.pi / (2 * x))) : ℝ) : ℂ)) =
          abateWhittFreq a x (ℓ + 1) := by
        rw [abateWhittFreq_eq_add_I a hx_ne (ℓ + 1)]; congr 2; push_cast; field_simp [hx_ne]
      rw [hodd_cos, zero_mul, add_zero, heven_cos, heven_freq, abateWhittTerm_def]
  rw [hσx, hpref, hsum, laplaceTransform_ofReal, Complex.ofReal_re, abateWhittPartialSum_def,
    re_laplaceTransform_div_two_mul]
  ring

end BromwichDiscretization

section FoldedProfile

open Filter FourierSeries Function intervalIntegral LaplaceTransform MeasureTheory Real Set

/-- Folded damped profile $G_{f, a, x}(u) = \sum_{m=0}^\infty e^{-(a/(2x))(2mx + u)} f(2mx + u)$ for
$f : \mathbb{R} \to \mathbb{R}$ and $a, x, u \in \mathbb{R}$. -/
noncomputable def abateWhittFoldedProfile (f : ℝ → ℝ) (a x u : ℝ) : ℝ :=
  ∑' m : ℕ, exp (-(a / (2 * x)) * (2 * (m : ℝ) * x + u)) * f (2 * (m : ℝ) * x + u)

/-- Unfolding lemma for `abateWhittFoldedProfile`. -/
lemma abateWhittFoldedProfile_def (f : ℝ → ℝ) (a x u : ℝ) : abateWhittFoldedProfile f a x u =
    ∑' m : ℕ, exp (-(a / (2 * x)) * (2 * (m : ℝ) * x + u)) * f (2 * (m : ℝ) * x + u) := rfl

/-- The folded damped profile vanishes identically for the zero function. -/
@[simp, grind =] lemma abateWhittFoldedProfile_zero_fun (a x u : ℝ) :
    abateWhittFoldedProfile 0 a x u = 0 := by simp [abateWhittFoldedProfile_def]

/-- The $(k + 1)$-st positive odd-multiple aliasing term $e^{-a(k + 1)} f((2(k + 1) + 1)x)$ for
$f : \mathbb{R} \to \mathbb{R}$, $a, x \in \mathbb{R}$, and $k \in \mathbb{N}$. -/
noncomputable def abateWhittAliasingTerm (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) : ℝ :=
  exp (-a * ((k + 1 : ℕ) : ℝ)) * f ((2 * ((k + 1 : ℕ) : ℝ) + 1) * x)

/-- Unfolding lemma for `abateWhittAliasingTerm`. -/
lemma abateWhittAliasingTerm_def (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) : abateWhittAliasingTerm f a x k =
    exp (-a * ((k + 1 : ℕ) : ℝ)) * f ((2 * ((k + 1 : ℕ) : ℝ) + 1) * x) := rfl

/-- Every Abate–Whitt aliasing term vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittAliasingTerm_zero_fun (a x : ℝ) (k : ℕ) :
    abateWhittAliasingTerm 0 a x k = 0 := by simp [abateWhittAliasingTerm_def]

/-- Unit-periodic complex lift $y \mapsto G_{f, a, x}(2 x \{y_0\})$ on `Fin 1 → ℝ` of
`abateWhittFoldedProfile` for $f : \mathbb{R} \to \mathbb{R}$ and $a, x \in \mathbb{R}$. -/
noncomputable def abateWhittPeriodicProfile (f : ℝ → ℝ) (a x : ℝ) (y : Fin 1 → ℝ) : ℂ :=
  (abateWhittFoldedProfile f a x (2 * x * Int.fract (y 0)) : ℂ)

/-- Unfolding lemma for `abateWhittPeriodicProfile`. -/
lemma abateWhittPeriodicProfile_def (f : ℝ → ℝ) (a x : ℝ) (y : Fin 1 → ℝ) :
    abateWhittPeriodicProfile f a x y =
      (abateWhittFoldedProfile f a x (2 * x * Int.fract (y 0)) : ℂ) := rfl

/-- The unit-periodic complex lift vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittPeriodicProfile_zero_fun (a x : ℝ) (y : Fin 1 → ℝ) :
    abateWhittPeriodicProfile 0 a x y = 0 := by simp [abateWhittPeriodicProfile_def]

private lemma foldedProfile_term_midpoint (f : ℝ → ℝ) (a : ℝ) {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    exp (-(a / (2 * x)) * (2 * (m : ℝ) * x + x)) * f (2 * (m : ℝ) * x + x) =
      exp (-(a / 2)) * (exp (-a * (m : ℝ)) * f ((2 * (m : ℝ) + 1) * x)) := by
  rw [show -(a / (2 * x)) * (2 * (m : ℝ) * x + x) = -(a / 2) + (-a * (m : ℝ)) by
    field_simp [hx]; ring, exp_add, show 2 * (m : ℝ) * x + x = (2 * (m : ℝ) + 1) * x by ring,
    mul_assoc]

/-- Midpoint summability of `abateWhittFoldedProfile` iff `abateWhittAliasingTerm` is summable. -/
theorem summable_foldedProfile_midpoint_iff (f : ℝ → ℝ) (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Summable (fun m : ℕ ↦ exp (-(a / (2 * x)) * (2 * (m : ℝ) * x + x)) * f (2 * (m : ℝ) * x + x)) ↔
      Summable (abateWhittAliasingTerm f a x) := by
  simp_rw [foldedProfile_term_midpoint f a hx]
  rw [summable_mul_left_iff (exp_ne_zero _), ← summable_nat_add_iff 1]; rfl

/-- Midpoint identity $e^{a/2} G_{f, a, x}(x) = f(x) + \sum_{k=0}^\infty \alpha_k(f, a, x)$. -/
theorem exp_half_mul_abateWhittFoldedProfile_self {f : ℝ → ℝ} {a x : ℝ} (hx : x ≠ 0)
    (hsum : Summable (abateWhittAliasingTerm f a x)) :
    exp (a / 2) * abateWhittFoldedProfile f a x x =
      f x + ∑' k : ℕ, abateWhittAliasingTerm f a x k := by
  have hsum0 : Summable (fun m : ℕ ↦ exp (-a * (m : ℝ)) * f ((2 * (m : ℝ) + 1) * x)) := by
    rwa [← summable_nat_add_iff 1]
  rw [abateWhittFoldedProfile_def]; simp_rw [foldedProfile_term_midpoint f a hx]
  rw [tsum_mul_left, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    hsum0.tsum_eq_zero_add]
  simp [abateWhittAliasingTerm_def]

/-- Integrability of a product $g \cdot \varphi$ when $g$ is integrable on $s$ and $\varphi$ is
continuous with $|\varphi| \le 1$. -/
lemma integrableOn_mul_unit_bdd {g : ℝ → ℝ} (φ : ℝ → ℝ) {s : Set ℝ} (hg : IntegrableOn g s)
    (hφ : Continuous φ) (hb : ∀ t, |φ t| ≤ 1) : IntegrableOn (fun t ↦ g t * φ t) s := by
  refine hg.norm.mono' (hg.1.mul hφ.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul, Real.norm_eq_abs (φ t)]; exact mul_le_of_le_one_right (norm_nonneg _) (hb t)

private lemma iUnion_Ioc_two_mul (x : ℝ) (hx : 0 < x) :
    (⋃ m : ℕ, Ioc (2 * (m : ℝ) * x) (2 * ((m + 1 : ℕ) : ℝ) * x)) = Ioi 0 := by
  ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  refine ⟨fun ⟨m, hm1, _⟩ ↦ lt_of_le_of_lt (by positivity) hm1, fun ht ↦ ?_⟩
  have hq : 0 < t / (2 * x) := div_pos ht (by positivity); let n : ℕ := Nat.ceil (t / (2 * x))
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq).ne'
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt : ((n - 1 : ℕ) : ℝ) < t / (2 * x) := by
      rcases eq_or_lt_of_le hn_pos with h1 | hgt
      · rw [← h1]; simp [hq]
      · exact Nat.lt_ceil.mp (by omega)
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * x)
    rwa [div_mul_cancel₀ _ (by positivity), ← mul_assoc, mul_comm ((n - 1 : ℕ) : ℝ) 2] at hmul
  · have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (t / (2 * x))) (by positivity : 0 ≤ 2 * x)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; rw [Nat.sub_add_cancel hn_pos]; linarith

private lemma pairwise_disjoint_Ioc_two_mul (x : ℝ) (hx : 0 < x) :
    Pairwise (Disjoint on fun m : ℕ ↦ Ioc (2 * (m : ℝ) * x) (2 * ((m + 1 : ℕ) : ℝ) * x)) := by
  refine pairwise_disjoint_on _ |>.2 fun m n hmn ↦
    Set.disjoint_iff.mpr fun t ⟨⟨_, hm2⟩, ⟨hn1, _⟩⟩ ↦ ?_
  have hmn_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; nlinarith

private lemma preimage_add_Ioc_two_mul (x : ℝ) (m : ℕ) : (fun u : ℝ ↦ 2 * (m : ℝ) * x + u) ⁻¹'
    Ioc (2 * (m : ℝ) * x) (2 * ((m + 1 : ℕ) : ℝ) * x) = Ioc 0 (2 * x) := by
  ext u; simp only [mem_preimage, mem_Ioc]; push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma setIntegral_Ioc_shift_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) {x : ℝ} (m : ℕ) : (∫ u in Ioc 0 (2 * x), h (2 * (m : ℝ) * x + u)) =
      ∫ t in Ioc (2 * (m : ℝ) * x) (2 * ((m + 1 : ℕ) : ℝ) * x), h t := by
  rw [← preimage_add_Ioc_two_mul x m]
  exact (measurePreserving_add_left volume (2 * (m : ℝ) * x)).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) h _

private lemma hasSum_setIntegral_Ioc_two_mul {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hh : IntegrableOn h (Ioi 0)) :
    HasSum (fun m : ℕ ↦ ∫ u in Ioc 0 (2 * x), h (2 * (m : ℝ) * x + u)) (∫ t in Ioi 0, h t) := by
  simp_rw [setIntegral_Ioc_shift_two_mul h]; rw [← iUnion_Ioc_two_mul x hx] at hh ⊢
  exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_two_mul x hx) hh

private lemma integrableOn_shift_two_mul {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hh : IntegrableOn h (Ioi 0)) (m : ℕ) :
    IntegrableOn (fun u ↦ h (2 * (m : ℝ) * x + u)) (Ioc 0 (2 * x)) := by
  have hsub : Ioc (2 * (m : ℝ) * x) (2 * ((m + 1 : ℕ) : ℝ) * x) ⊆ Ioi 0 := by
    rw [← iUnion_Ioc_two_mul x hx]
    exact subset_iUnion (fun k : ℕ ↦ Ioc (2 * (k : ℝ) * x) (2 * ((k + 1 : ℕ) : ℝ) * x)) m
  rw [← preimage_add_Ioc_two_mul x m]
  exact (measurePreserving_add_left volume (2 * (m : ℝ) * x)).integrableOn_comp_preimage
    (measurableEmbedding_addLeft _) |>.mpr (hh.mono_set hsub)

/-- Integrability on $(0, 2x]$ of the $2x$-periodically folded series
$u \mapsto \sum_{m=0}^\infty h(2 m x + u)$ of an integrable function $h$ on $(0, \infty)$. -/
lemma integrableOn_tsum_shift {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hh : IntegrableOn h (Ioi 0)) :
    IntegrableOn (fun u ↦ ∑' m : ℕ, h (2 * (m : ℝ) * x + u)) (Ioc 0 (2 * x)) := by
  let μ := volume.restrict (Ioc 0 (2 * x))
  let F : ℕ → ℝ → ℝ := fun m u ↦ h (2 * (m : ℝ) * x + u)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦
    (integrableOn_shift_two_mul hx hh m).integrable
  have hF_sum : Summable (fun m : ℕ ↦ ∫ u, ‖F m u‖ ∂μ) :=
    (hasSum_setIntegral_Ioc_two_mul hx hh.norm).summable
  have hlin_lt : (∑' m : ℕ, ∫⁻ u, ‖F m u‖ₑ ∂μ) < ⊤ := by
    simp_rw [fun m ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  refine ⟨AEStronglyMeasurable.tsum fun m ↦ (hF_int m).1, ?_⟩
  refine (lintegral_mono fun u ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
  rwa [lintegral_tsum fun m ↦ (hF_int m).1.eNorm]

/-- Interval-folding identity $\int_{(0, 2x]} \sum_{m=0}^\infty h(2 m x + u)\,du =
\int_{(0, \infty)} h(t)\,dt$ for $x > 0$ and $h$ integrable on $(0, \infty)$. -/
lemma setIntegral_tsum_shift {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hh : IntegrableOn h (Ioi 0)) :
    (∫ u in Ioc 0 (2 * x), ∑' m : ℕ, h (2 * (m : ℝ) * x + u)) = ∫ t in Ioi 0, h t :=
  (hasSum_integral_of_summable_integral_norm
    (fun m ↦ (integrableOn_shift_two_mul hx hh m).integrable)
    (hasSum_setIntegral_Ioc_two_mul hx hh.norm).summable).unique
    (hasSum_setIntegral_Ioc_two_mul hx hh)

/-- `abateWhittFoldedProfile` is integrable on $(0, 2x]$ under half-line damped integrability. -/
theorem integrableOn_abateWhittFoldedProfile {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0)) :
    IntegrableOn (abateWhittFoldedProfile f a x) (Ioc 0 (2 * x)) :=
  integrableOn_tsum_shift hx hf

/-- Cosine integral of `abateWhittFoldedProfile` equals $\mathrm{Re}(\mathcal{L}\{f\}(s_k))$. -/
theorem integral_abateWhittFoldedProfile_mul_cos {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0)) (k : ℕ) :
    (∫ u in (0 : ℝ)..(2 * x),
      abateWhittFoldedProfile f a x u * cos ((k : ℝ) * Real.pi * u / x)) =
      (laplaceTransform f (abateWhittFreq a x k)).re := by
  have hx_ne : x ≠ 0 := hx.ne'
  let h : ℝ → ℝ := fun t ↦ exp (-(a / (2 * x)) * t) * f t * cos ((k : ℝ) * Real.pi / x * t)
  have hh := integrableOn_mul_unit_bdd (fun t ↦ cos ((k : ℝ) * Real.pi / x * t)) hf (by fun_prop)
    (fun _ ↦ abs_cos_le_one _)
  have hcos_shift : ∀ (m : ℕ) (u : ℝ),
      cos ((k : ℝ) * Real.pi / x * (2 * (m : ℝ) * x + u)) =
        cos ((k : ℝ) * Real.pi * u / x) := fun m u ↦ by
    rw [show (k : ℝ) * Real.pi / x * (2 * (m : ℝ) * x + u) =
      (k : ℝ) * Real.pi * u / x + (((m * k : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; field_simp [hx_ne]; ring, cos_add_int_mul_two_pi]
  have htsum_eq : ∀ u : ℝ, (∑' m : ℕ, h (2 * (m : ℝ) * x + u)) =
      abateWhittFoldedProfile f a x u * cos ((k : ℝ) * Real.pi * u / x) := fun u ↦ by
    dsimp [h]; rw [abateWhittFoldedProfile_def]; simp_rw [hcos_shift, tsum_mul_right]
  rw [integral_of_le (by positivity : (0 : ℝ) ≤ 2 * x), ← funext htsum_eq,
    setIntegral_tsum_shift hx hh, abateWhittFreq_eq_add_I a hx_ne k,
    re_laplaceTransform_eq_integral_cos hf]

private lemma realDirichletKernel_half_sub (ℓ : ℕ) (y : ℝ) : realDirichletKernel ℓ (1 / 2 - y) =
    1 + 2 * ∑ k ∈ Finset.Icc 1 ℓ, (-1 : ℝ) ^ k * cos (2 * Real.pi * (k : ℝ) * y) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [realDirichletKernel_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ)]
    have hcos : cos (2 * Real.pi * ((ℓ : ℝ) + 1) * (1 / 2 - y)) =
        (-1 : ℝ) ^ (ℓ + 1) * cos (2 * Real.pi * ((ℓ + 1 : ℕ) : ℝ) * y) := by
      rw [show 2 * Real.pi * ((ℓ : ℝ) + 1) * (1 / 2 - y) =
        -(2 * Real.pi * ((ℓ + 1 : ℕ) : ℝ) * y) + ((ℓ + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        cos_add_nat_mul_pi, cos_neg, mul_comm]
    rw [hcos]; ring

/-- `abateWhittPeriodicProfile` is $\mathbb{Z}^1$-periodic. -/
lemma isZPeriodic_abateWhittPeriodicProfile (f : ℝ → ℝ) (a x : ℝ) :
    IsZPeriodic (abateWhittPeriodicProfile f a x) :=
  fun y k ↦ by
    simp only [abateWhittPeriodicProfile_def, Pi.add_apply, intCastVec_apply, Int.fract_add_intCast]

/-- Almost-everywhere agreement of `abateWhittPeriodicProfile` with $y \mapsto G_{f, a, x}(2 x y)$
on $(0, 1]$. -/
lemma abateWhittPeriodicProfile_ae_eq {f : ℝ → ℝ} {a x : ℝ} :
    (fun y : ℝ ↦ abateWhittPeriodicProfile f a x (fun _ ↦ y)) =ᵐ[volume.restrict (Ioc 0 1)]
      (fun y : ℝ ↦ (abateWhittFoldedProfile f a x (2 * x * y) : ℂ)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun y hy ↦ by
    simp only [abateWhittPeriodicProfile_def, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]

/-- Interval integrability of `abateWhittPeriodicProfile` on $[0, 1]$ under half-line damped
integrability. -/
lemma intervalIntegrable_abateWhittPeriodicProfile {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0)) :
    IntervalIntegrable (fun y : ℝ ↦ abateWhittPeriodicProfile f a x (fun _ ↦ y)) volume 0 1 := by
  have hG_int : IntervalIntegrable (abateWhittFoldedProfile f a x) volume 0 (2 * x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_abateWhittFoldedProfile hx hf)
  have hG_scale : IntervalIntegrable (fun y : ℝ ↦ abateWhittFoldedProfile f a x (2 * x * y))
      volume 0 1 := by
    simpa [hx.ne'] using hG_int.comp_mul_left (c := 2 * x)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hG_scale ⊢
  exact hG_scale.ofReal.congr abateWhittPeriodicProfile_ae_eq.symm

/-- Representation of `abateWhittPartialSum` via the symmetric Fourier partial sum
`FourierSeries.fourierPartialSum` of `abateWhittPeriodicProfile` at $1 / 2$. -/
theorem abateWhittPartialSum_eq_fourierPartialSum {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0)) (ℓ : ℕ) :
    abateWhittPartialSum f a x ℓ = exp (a / 2) *
      (fourierPartialSum (abateWhittPeriodicProfile f a x) (symmFreqBox ℓ) (fun _ ↦ 1 / 2)).re := by
  let G := abateWhittFoldedProfile f a x; have hx_ne : x ≠ 0 := hx.ne'
  have hG_int : IntervalIntegrable G volume 0 (2 * x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_abateWhittFoldedProfile hx hf)
  rw [fourierPartialSum_symmFreqBox_eq_integral_zero_one
    (intervalIntegrable_abateWhittPeriodicProfile hx hf) ℓ (fun _ ↦ 1 / 2)]
  have hint_eq : (∫ y in (0 : ℝ)..1,
      abateWhittPeriodicProfile f a x (fun _ ↦ y) * dirichletKernel ℓ (1 / 2 - y)) =
      ((∫ y in (0 : ℝ)..1, G (2 * x * y) * realDirichletKernel ℓ (1 / 2 - y) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, integral_of_le zero_le_one, integral_of_le zero_le_one]
    refine integral_congr_ae ?_; filter_upwards [abateWhittPeriodicProfile_ae_eq] with y hy
    rw [hy, dirichletKernel_eq_ofReal_realDirichletKernel, Complex.ofReal_mul]
  rw [hint_eq, Complex.ofReal_re]
  have hchg : (∫ y in (0 : ℝ)..1, G (2 * x * y) * realDirichletKernel ℓ (1 / 2 - y)) =
      (1 / (2 * x)) *
        ∫ u in (0 : ℝ)..(2 * x), G u * realDirichletKernel ℓ (1 / 2 - u / (2 * x)) := by
    have hsmul := smul_integral_comp_mul_left
      (fun u : ℝ ↦ G u * realDirichletKernel ℓ (1 / 2 - u / (2 * x))) (2 * x) (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, ← integral_congr fun y _ ↦ by
      rw [mul_div_cancel_left₀ y (by positivity : (2 * x) ≠ 0)]] at hsmul
    rw [← hsmul]; field_simp [hx_ne]
  rw [hchg]
  have hexpand : (∫ u in (0 : ℝ)..(2 * x), G u * realDirichletKernel ℓ (1 / 2 - u / (2 * x))) =
      (∫ u in (0 : ℝ)..(2 * x), G u) + 2 * ∑ k ∈ Finset.Icc 1 ℓ,
        (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..(2 * x), G u * cos ((k : ℝ) * Real.pi * u / x) := by
    have hpt : ∀ u : ℝ, G u * realDirichletKernel ℓ (1 / 2 - u / (2 * x)) =
        G u + ∑ k ∈ Finset.Icc 1 ℓ,
          (2 * (-1 : ℝ) ^ k) * (G u * cos ((k : ℝ) * Real.pi * u / x)) :=
      fun u ↦ by
        rw [realDirichletKernel_half_sub, mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 * Real.pi * (k : ℝ) * (u / (2 * x)) = (k : ℝ) * Real.pi * u / x by
          field_simp [hx_ne]]; ring
    have hterm_int : ∀ k ∈ Finset.Icc 1 ℓ, IntervalIntegrable
        (fun u : ℝ ↦ (2 * (-1 : ℝ) ^ k) * (G u * cos ((k : ℝ) * Real.pi * u / x)))
        volume 0 (2 * x) :=
      fun k _ ↦ (hG_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))).const_mul _
    have hsum_int := (IntervalIntegrable.sum (Finset.Icc 1 ℓ) hterm_int).congr fun u _ ↦
      Finset.sum_apply u _ _
    simp_rw [hpt]; rw [integral_add hG_int hsum_int, integral_finsetSum hterm_int, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  have h0 := integral_abateWhittFoldedProfile_mul_cos hx hf 0
  simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero, mul_one, abateWhittFreq_zero,
    re_laplaceTransform_div_two_mul] at h0
  rw [hexpand]; dsimp only [G]; rw [h0]; simp_rw [integral_abateWhittFoldedProfile_mul_cos hx hf]
  rw [abateWhittPartialSum_def, re_laplaceTransform_div_two_mul]
  simp_rw [abateWhittTerm_def]
  field_simp [hx_ne]

/-- Symmetric Dini convergence $\lim_{\ell \to \infty} s_\ell(f, a, x) = e^{a/2} L$ at $x > 0$. -/
theorem tendsto_abateWhittPartialSum_of_dini {f : ℝ → ℝ} {a x L δ : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ x) (hdini : IntervalIntegrable (fun τ : ℝ ↦
      (abateWhittFoldedProfile f a x (x + τ) + abateWhittFoldedProfile f a x (x - τ) - 2 * L) / τ)
      volume 0 δ) : Tendsto (abateWhittPartialSum f a x) atTop (nhds (exp (a / 2) * L)) := by
  let G := abateWhittFoldedProfile f a x
  let F := abateWhittPeriodicProfile f a x
  have hx_ne : x ≠ 0 := hx.ne'; let δ₁ : ℝ := δ / (4 * x)
  have hδ₁_pos : 0 < δ₁ := div_pos hδ_pos (by positivity)
  have hδ₁_le : δ₁ ≤ 1 / 4 := by
    dsimp [δ₁]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hF_dini : SatisfiesSymmetricDini F (fun _ ↦ 1 / 2) (L : ℂ) := by
    rw [satisfiesSymmetricDini_iff]
    refine ⟨δ₁, hδ₁_pos, ?_⟩
    have hsub : IntervalIntegrable (fun τ : ℝ ↦ (G (x + τ) + G (x - τ) - 2 * L) / τ)
        volume 0 (2 * x * δ₁) := by
      rw [show 2 * x * δ₁ = δ / 2 by dsimp [δ₁]; field_simp [hx_ne]; ring]
      exact hdini.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le hδ_pos.le]; exact ⟨by linarith, by linarith⟩))
    have hcomp0 := hsub.comp_mul_left (c := 2 * x)
    rw [zero_div, mul_div_cancel_left₀ _ (by positivity)] at hcomp0
    have hcomp := hcomp0.const_mul (2 * x)
    have hcompC : IntervalIntegrable (fun t : ℝ ↦
        (((2 * x) * ((G (x + 2 * x * t) + G (x - 2 * x * t) - 2 * L) / (2 * x * t)) : ℝ) : ℂ))
        volume 0 δ₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₁_pos.le] at hcomp ⊢; exact hcomp.ofReal
    refine hcompC.congr fun t ht ↦ ?_
    rw [uIoc_of_le hδ₁_pos.le] at ht; have ht_pos : 0 < t := ht.1
    have ht_lt : t ≤ 1 / 4 := ht.2.trans hδ₁_le
    have hf1 : Int.fract ((1 / 2 : ℝ) + t) = 1 / 2 + t :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hf2 : Int.fract ((1 / 2 : ℝ) - t) = 1 / 2 - t :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hmul_div : (2 * x) * ((G (x + 2 * x * t) + G (x - 2 * x * t) - 2 * L) / (2 * x * t)) =
        (G (x + 2 * x * t) + G (x - 2 * x * t) - 2 * L) / t := by field_simp [hx_ne, ht_pos.ne']
    dsimp [F, G]; simp only [abateWhittPeriodicProfile_def]
    rw [hmul_div, hf1, hf2, show 2 * x * (1 / 2 + t) = x + 2 * x * t by ring,
      show 2 * x * (1 / 2 - t) = x - 2 * x * t by ring]
    push_cast; rfl
  have htend := tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini
    (isZPeriodic_abateWhittPeriodicProfile f a x)
    (intervalIntegrable_abateWhittPeriodicProfile hx hf) hF_dini
  have hre : Tendsto (fun ℓ : ℕ ↦ exp (a / 2) *
      (fourierPartialSum F (symmFreqBox ℓ) (fun _ ↦ 1 / 2)).re) atTop (nhds (exp (a / 2) * L)) := by
    simpa [Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _ |>.comp htend).const_mul (exp (a / 2))
  exact hre.congr fun ℓ ↦ (abateWhittPartialSum_eq_fourierPartialSum hx hf ℓ).symm

/-- Midpoint convergence $s_\ell(f, a, x) \to e^{a/2}(G_+ + G_-)/2$ under Lipschitz bounds. -/
theorem tendsto_abateWhittPartialSum_midpoint {f : ℝ → ℝ} {a x Gpos Gneg δ C : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ x)
    (hpos : ∀ τ ∈ Ioc 0 δ, |abateWhittFoldedProfile f a x (x + τ) - Gpos| ≤ C * τ)
    (hneg : ∀ τ ∈ Ioc 0 δ, |abateWhittFoldedProfile f a x (x - τ) - Gneg| ≤ C * τ) :
    Tendsto (abateWhittPartialSum f a x) atTop (nhds (exp (a / 2) * ((Gpos + Gneg) / 2))) := by
  let G := abateWhittFoldedProfile f a x
  let δ₀ : ℝ := δ / 2; have hδ₀_pos : 0 < δ₀ := half_pos hδ_pos
  have hδ₀_le : δ₀ ≤ x := by dsimp [δ₀]; linarith
  refine tendsto_abateWhittPartialSum_of_dini hx hf hδ₀_pos hδ₀_le ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le]
  have hG_int : IntervalIntegrable G volume 0 (2 * x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_abateWhittFoldedProfile hx hf)
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ G (x + τ)) volume 0 δ₀ := by
    have hsub : IntervalIntegrable G volume x (x + δ₀) := hG_int.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by positivity)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by positivity)]; exact ⟨by linarith, by linarith⟩))
    have hc := hsub.comp_add_left x; rwa [sub_self, add_sub_cancel_left] at hc
  have h2 : IntervalIntegrable (fun τ : ℝ ↦ G (x - τ)) volume 0 δ₀ := by
    have hsub : IntervalIntegrable G volume (x - δ₀) x := hG_int.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by positivity)]; exact ⟨by linarith, by linarith⟩)
      (by rw [uIcc_of_le (by positivity)]; exact ⟨by linarith, by linarith⟩))
    have hc := (hsub.comp_sub_left x).symm; rwa [sub_self, sub_sub_cancel] at hc
  have hm1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le).mp h1).1
  have hm2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le).mp h2).1
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ (G (x + τ) + G (x - τ) - 2 * ((Gpos + Gneg) / 2)) / τ)
      (volume.restrict (Ioc 0 δ₀)) := by
    simp_rw [div_eq_mul_inv]
    exact ((hm1.add hm2).sub aestronglyMeasurable_const).mul measurable_id.inv.aestronglyMeasurable
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (2 * C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτ_in : τ ∈ Ioc 0 δ := ⟨hτ.1, hτ.2.trans (by dsimp [δ₀]; linarith)⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ.1, div_le_iff₀ hτ.1,
    show G (x + τ) + G (x - τ) - 2 * ((Gpos + Gneg) / 2) =
      (G (x + τ) - Gpos) + (G (x - τ) - Gneg) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hpos τ hτ_in) (hneg τ hτ_in)).trans_eq (by ring))

/-- `abateWhittDisc` equals $e^{a/2}(G_+ + G_-)/2$ under summability and Lipschitz bounds. -/
theorem abateWhittDisc_eq_midpoint_of_summable {f : ℝ → ℝ} {a x Gpos Gneg δ C : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0))
    (hsum : Summable (fun k : ℕ ↦ abateWhittTerm f a x (k + 1))) (hδ_pos : 0 < δ) (hδ_le : δ ≤ x)
    (hpos : ∀ τ ∈ Ioc 0 δ, |abateWhittFoldedProfile f a x (x + τ) - Gpos| ≤ C * τ)
    (hneg : ∀ τ ∈ Ioc 0 δ, |abateWhittFoldedProfile f a x (x - τ) - Gneg| ≤ C * τ) :
    abateWhittDisc f a x = exp (a / 2) * ((Gpos + Gneg) / 2) :=
  tendsto_nhds_unique (tendsto_abateWhittPartialSum_of_summable hsum)
    (tendsto_abateWhittPartialSum_midpoint hx hf hδ_pos hδ_le hpos hneg)

end FoldedProfile
