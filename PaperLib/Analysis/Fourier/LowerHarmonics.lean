module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Higher-Order Circle Spectral Gap and Lower-Harmonic Orthogonality

This module establishes the order-`N` spectral-gap inequality and its rigidity characterization on
the compact additive circle `AddCircle T` (`0 < T`), introduces the real vector-valued predicate
`FourierSeries.IsOrthogonalToLowerHarmonics` of orthogonality to trigonometric modes of frequency
strictly below `N` on compact intervals `[a, b]`, proves its low-order characterizations, linear
and periodic-derivative closure properties, and equivalence with vanishing complex Fourier
coefficients `fourierCoeffOn`, and verifies exact cutoff sharpness on pure harmonics.

All results are proved under standard Lean axioms.

## Main declarations

* `FourierSeries.mul_integral_norm_sq_le_tsum_frequency_sq_fourierCoeff`,
  `FourierSeries.mul_integral_norm_sq_eq_tsum_frequency_sq_fourierCoeff_iff`,
  `FourierSeries.fourierCoeff_eq_zero_of_mul_integral_norm_sq_eq_tsum_frequency_sq`: order-`N`
  circle spectral gap, equality characterization by `±N` Fourier modes, and vanishing of
  non-extremal Fourier coefficients.
* `FourierSeries.IsOrthogonalToLowerHarmonics`: predicate asserting that all cosine and sine
  moments of order `< N` on `a..b` vanish, with low-order characterizations
  (`FourierSeries.isOrthogonalToLowerHarmonics_one_iff`,
  `FourierSeries.isOrthogonalToLowerHarmonics_two_iff`,
  `FourierSeries.isOrthogonalToLowerHarmonics_two_two_pi_iff`) and complex Fourier bridge
  `FourierSeries.isOrthogonalToLowerHarmonics_iff_fourierCoeffOn_eq_zero`.
* `FourierSeries.IsOrthogonalToLowerHarmonics.comp_continuousLinearMap`,
  `FourierSeries.IsOrthogonalToLowerHarmonics.deriv_of_eq_endpoints`,
  `FourierSeries.IsOrthogonalToLowerHarmonics.deriv_of_periodic`,
  `FourierSeries.IsOrthogonalToLowerHarmonics.iteratedDeriv_of_contDiff`,
  `FourierSeries.IsOrthogonalToLowerHarmonics.iteratedDeriv_of_periodic`: functoriality under
  continuous linear maps and invariance under periodic differentiation.
* `FourierSeries.isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi`,
  `FourierSeries.isOrthogonalToLowerHarmonics_sin_nat_mul_two_pi`,
  `FourierSeries.not_isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi`,
  `FourierSeries.isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi_iff`: exact frequency-cutoff
  benchmarks on `[0, 2π]`.

## References

* Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang, *On length-preserving and
  area-preserving inverse curvature flow of planar curves with singularities*, arXiv:2404.11872
  (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Complex intervalIntegral TauCeti
open scoped ContDiff Real Interval

namespace FourierSeries

/-! ### 1. Higher-Order Spectral Gap on the Circle -/

section CircleSpectralGap

variable {T : ℝ} [Fact (0 < T)]

private theorem mul_sq_fourierCoeff_le_frequency_sq
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) {N : ℕ}
    (hlow : ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeff f n = 0) (n : ℤ) :
    (N : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2 := by
  by_cases hn : n.natAbs < N
  · simp [hlow n hn]
  · have hle : (N : ℤ) ≤ n.natAbs := by exact_mod_cast le_of_not_gt hn
    have hsqZ : (N : ℤ) ^ 2 ≤ n ^ 2 := by rcases Int.natAbs_eq n with h | h <;> nlinarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsqZ) (sq_nonneg _)

/-- **Higher-order spectral gap on the circle.** If an `L²` function `f` on `AddCircle T` has
vanishing Fourier coefficients at all frequencies `|n| < N` and summable spectral energy
`∑' n, n² ‖f̂(n)‖²`, then `N² ∫ ‖f‖² ≤ ∑' n, n² ‖f̂(n)‖²`. -/
theorem mul_integral_norm_sq_le_tsum_frequency_sq_fourierCoeff
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) {N : ℕ}
    (hlow : ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeff f n = 0)
    (henergy : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2)) :
    (N : ℝ) ^ 2 * (∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∑' n : ℤ, (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2 := by
  rw [← AddCircle.tsum_sq_fourierCoeff f, ← tsum_mul_left]
  exact ((AddCircle.hasSum_sq_fourierCoeff f).summable.mul_left _).tsum_le_tsum
    (mul_sq_fourierCoeff_le_frequency_sq f hlow) henergy

private theorem fourierCoeff_harmonics_order (a b : ℂ) (N : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff
        (a • AddCircle.fourierLp 2 (N : ℤ) + b • AddCircle.fourierLp 2 (-(N : ℤ)) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) n =
      (if n = (N : ℤ) then a else 0) + (if n = -(N : ℤ) then b else 0) := by
  classical
  rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply, AddCircle.coe_fourierBasis]
  simp [inner_add_right, inner_smul_right,
    orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := T)), mul_ite]

private theorem exists_harmonics_of_fourierCoeff_eq_zero
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) {N : ℕ}
    (h : ∀ n : ℤ, n ≠ (N : ℤ) → n ≠ -(N : ℤ) → AddCircle.fourierCoeff f n = 0) :
    ∃ a b : ℂ, f = a • AddCircle.fourierLp 2 (N : ℤ) + b • AddCircle.fourierLp 2 (-(N : ℤ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
      (s := ({0} : Finset ℤ))
      (f := fun n ↦ AddCircle.fourierCoeff f n • AddCircle.fourierLp (T := T) 2 n) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        simp [h n (by simpa using hn) (by simpa using hn)]
    exact ⟨AddCircle.fourierCoeff f 0, 0,
      by simpa using (AddCircle.hasSum_fourier_series_L2 f).unique hs⟩
  · have hne : (N : ℤ) ≠ -(N : ℤ) := by omega
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
      (s := ({(N : ℤ), -(N : ℤ)} : Finset ℤ))
      (f := fun n ↦ AddCircle.fourierCoeff f n • AddCircle.fourierLp (T := T) 2 n) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [h n hn.1 hn.2]
    refine ⟨AddCircle.fourierCoeff f (N : ℤ), AddCircle.fourierCoeff f (-(N : ℤ)), ?_⟩
    have huniq := (AddCircle.hasSum_fourier_series_L2 f).unique hs
    rwa [Finset.sum_pair hne] at huniq

/-- **Equality in the higher-order circle spectral gap.** Under vanishing of lower Fourier modes
`|n| < N` and summable spectral energy, equality `N² ∫ ‖f‖² = ∑' n, n² ‖f̂(n)‖²` holds if and
only if `f` lies in the span of `fourierLp 2 N` and `fourierLp 2 (-N)`. -/
theorem mul_integral_norm_sq_eq_tsum_frequency_sq_fourierCoeff_iff
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) {N : ℕ}
    (hlow : ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeff f n = 0)
    (henergy : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2)) :
    ((N : ℝ) ^ 2 * (∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∑' n : ℤ, (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2) ↔
      ∃ a b : ℂ, f = a • AddCircle.fourierLp 2 (N : ℤ) + b • AddCircle.fourierLp 2 (-(N : ℤ)) := by
  constructor
  · intro heq
    refine exists_harmonics_of_fourierCoeff_eq_zero f fun n hn₁ hn₂ ↦ ?_
    by_contra hc
    have hge : N ≤ n.natAbs := by
      by_contra hlt
      exact hc (hlow n (lt_of_not_ge hlt))
    have hgt : N < n.natAbs := lt_of_le_of_ne hge fun hEq ↦ by
      rcases Int.natAbs_eq n with hpos | hneg
      · exact hn₁ (hpos.trans (by rw [← hEq]))
      · exact hn₂ (hneg.trans (by rw [← hEq]))
    have hn2 : (N : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
      have hltZ : (N : ℤ) < n.natAbs := by exact_mod_cast hgt
      have hsqZ : (N : ℤ) ^ 2 < n ^ 2 := by rcases Int.natAbs_eq n with h | h <;> nlinarith
      exact_mod_cast hsqZ
    have hstrict : (N : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2 <
        (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2 :=
      mul_lt_mul_of_pos_right hn2 (sq_pos_of_pos (norm_pos_iff.mpr hc))
    have hlt := ((AddCircle.hasSum_sq_fourierCoeff f).summable.mul_left ((N : ℝ) ^ 2)).tsum_lt_tsum
      (mul_sq_fourierCoeff_le_frequency_sq f hlow) hstrict henergy
    rw [tsum_mul_left, AddCircle.tsum_sq_fourierCoeff, heq] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨a, b, hf⟩
    rw [← AddCircle.tsum_sq_fourierCoeff f, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn₁ : n = (N : ℤ)
    · simp [hn₁]
    by_cases hn₂ : n = -(N : ℤ)
    · simp [hn₂]
    have hc : AddCircle.fourierCoeff f n = 0 := by
      rw [hf, fourierCoeff_harmonics_order]; simp [hn₁, hn₂]
    simp [hc]

/-- If an `L²` function on `AddCircle T` has vanishing Fourier modes for `|n| < N`, summable
spectral energy, and attains equality `N² ∫ ‖f‖² = ∑' n, n² ‖f̂(n)‖²`, then every Fourier
coefficient outside `{N, -N}` vanishes. -/
theorem fourierCoeff_eq_zero_of_mul_integral_norm_sq_eq_tsum_frequency_sq
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) {N : ℕ}
    (hlow : ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeff f n = 0)
    (henergy : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2))
    (heq : (N : ℝ) ^ 2 * (∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑' n : ℤ, (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff f n‖ ^ 2)
    {n : ℤ} (hn₁ : n ≠ (N : ℤ)) (hn₂ : n ≠ -(N : ℤ)) : AddCircle.fourierCoeff f n = 0 := by
  obtain ⟨a, b, hf⟩ :=
    (mul_integral_norm_sq_eq_tsum_frequency_sq_fourierCoeff_iff f hlow henergy).1 heq
  rw [hf, fourierCoeff_harmonics_order]
  simp [hn₁, hn₂]

end CircleSpectralGap

/-! ### 2. Lower-Harmonic Orthogonality on Compact Intervals -/

section LowerHarmonics

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function `f : ℝ → V` on `[a, b]` is orthogonal to all lower harmonics of order strictly
less than `N` if its cosine and sine moments of frequencies `0, 1, ..., N - 1` on `a..b`
vanish. -/
def IsOrthogonalToLowerHarmonics (a b : ℝ) (N : ℕ) (f : ℝ → V) : Prop :=
  ∀ k < N, (∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • f x = 0) ∧
    (∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • f x = 0)

/-- Explicit unfolding characterization of `FourierSeries.IsOrthogonalToLowerHarmonics`. -/
theorem isOrthogonalToLowerHarmonics_def (a b : ℝ) (N : ℕ) (f : ℝ → V) :
    IsOrthogonalToLowerHarmonics a b N f ↔
      ∀ k < N, (∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • f x = 0) ∧
        (∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • f x = 0) := Iff.rfl

/-- Equivalence characterization of `FourierSeries.IsOrthogonalToLowerHarmonics`. -/
@[grind =] theorem isOrthogonalToLowerHarmonics_iff {a b : ℝ} {N : ℕ} {f : ℝ → V} :
    IsOrthogonalToLowerHarmonics a b N f ↔
      ∀ k < N, (∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • f x = 0) ∧
        (∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • f x = 0) := Iff.rfl

/-- Elimination of the `k`-th cosine moment from `IsOrthogonalToLowerHarmonics`. -/
theorem IsOrthogonalToLowerHarmonics.integral_cos_smul_eq_zero {a b : ℝ} {N k : ℕ} {f : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hk : k < N) :
    ∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • f x = 0 := (hf k hk).1

/-- Elimination of the `k`-th sine moment from `IsOrthogonalToLowerHarmonics`. -/
theorem IsOrthogonalToLowerHarmonics.integral_sin_smul_eq_zero {a b : ℝ} {N k : ℕ} {f : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hk : k < N) :
    ∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • f x = 0 := (hf k hk).2

/-- Every function is vacuously orthogonal to lower harmonics of order `< 0`. -/
@[simp, grind .] theorem isOrthogonalToLowerHarmonics_zero (a b : ℝ) (f : ℝ → V) :
    IsOrthogonalToLowerHarmonics a b 0 f := by
  simp [isOrthogonalToLowerHarmonics_def]

/-- Inductive step for `IsOrthogonalToLowerHarmonics` at order `N + 1`. -/
@[grind =] theorem isOrthogonalToLowerHarmonics_succ_iff {a b : ℝ} {N : ℕ} {f : ℝ → V} :
    IsOrthogonalToLowerHarmonics a b (N + 1) f ↔
      IsOrthogonalToLowerHarmonics a b N f ∧
        (∫ x in a..b, Real.cos (2 * Real.pi * N * x / (b - a)) • f x = 0) ∧
        (∫ x in a..b, Real.sin (2 * Real.pi * N * x / (b - a)) • f x = 0) := by
  rw [isOrthogonalToLowerHarmonics_def, isOrthogonalToLowerHarmonics_def]
  refine ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h N (Nat.lt_succ_self N)⟩, ?_⟩
  rintro ⟨hlow, hN⟩ k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact hlow k hlt
  · exact hN

/-- Orthogonality to lower harmonics is antitone in the cutoff order (`M ≤ N`). -/
theorem isOrthogonalToLowerHarmonics_mono {a b : ℝ} {M N : ℕ} (hMN : M ≤ N) {f : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) : IsOrthogonalToLowerHarmonics a b M f :=
  fun k hk ↦ hf k (lt_of_lt_of_le hk hMN)

/-- Orthogonality to harmonics of order `< 1` is equivalent to vanishing mean on `a..b`. -/
@[grind =] theorem isOrthogonalToLowerHarmonics_one_iff {a b : ℝ} {f : ℝ → V} :
    IsOrthogonalToLowerHarmonics a b 1 f ↔ ∫ x in a..b, f x = 0 := by
  rw [isOrthogonalToLowerHarmonics_succ_iff]
  simp

/-- Any function orthogonal to lower harmonics of positive order `N ≥ 1` has zero integral. -/
theorem IsOrthogonalToLowerHarmonics.integral_eq_zero {a b : ℝ} {N : ℕ} {f : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hN : 1 ≤ N) : ∫ x in a..b, f x = 0 :=
  isOrthogonalToLowerHarmonics_one_iff.mp (isOrthogonalToLowerHarmonics_mono hN hf)

/-- Orthogonality to harmonics of order `< 2` on `[a, b]` is equivalent to vanishing of the
zeroth and first cosine and sine moments. -/
@[grind =] theorem isOrthogonalToLowerHarmonics_two_iff {a b : ℝ} {f : ℝ → V} :
    IsOrthogonalToLowerHarmonics a b 2 f ↔
      (∫ x in a..b, f x = 0) ∧
      (∫ x in a..b, Real.cos (2 * Real.pi * x / (b - a)) • f x = 0) ∧
      (∫ x in a..b, Real.sin (2 * Real.pi * x / (b - a)) • f x = 0) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isOrthogonalToLowerHarmonics_succ_iff,
    isOrthogonalToLowerHarmonics_one_iff]
  simp

/-- Scalar convenience characterization of order-`2` lower-harmonic orthogonality on `[0, 2π]`. -/
@[grind =] theorem isOrthogonalToLowerHarmonics_two_two_pi_iff {f : ℝ → ℝ} :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 f ↔
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin θ = 0) := by
  rw [isOrthogonalToLowerHarmonics_two_iff]
  have harg (θ : ℝ) : 2 * Real.pi * θ / (2 * Real.pi - 0) = θ := by
    rw [sub_zero, mul_div_cancel_left₀ θ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  simp_rw [harg, smul_eq_mul, mul_comm (Real.cos _), mul_comm (Real.sin _)]

/-- Congruence of `IsOrthogonalToLowerHarmonics` for functions agreeing on `uIoc a b`. -/
theorem IsOrthogonalToLowerHarmonics.congr {a b : ℝ} {N : ℕ} {f g : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hfg : EqOn f g (uIoc a b)) :
    IsOrthogonalToLowerHarmonics a b N g := by
  intro k hk
  have hc : (∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • f x) =
      ∫ x in a..b, Real.cos (2 * Real.pi * k * x / (b - a)) • g x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by rw [hfg hx])
  have hs : (∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • f x) =
      ∫ x in a..b, Real.sin (2 * Real.pi * k * x / (b - a)) • g x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by rw [hfg hx])
  exact ⟨hc.symm.trans (hf k hk).1, hs.symm.trans (hf k hk).2⟩

/-- The zero function is orthogonal to lower harmonics of every order. -/
@[simp, grind .] theorem isOrthogonalToLowerHarmonics_zero_fun (a b : ℝ) (N : ℕ) :
    IsOrthogonalToLowerHarmonics a b N (0 : ℝ → V) := by
  simp [isOrthogonalToLowerHarmonics_def]

/-- The constant zero map is orthogonal to lower harmonics of every order. -/
@[simp, grind .] theorem isOrthogonalToLowerHarmonics_const_zero (a b : ℝ) (N : ℕ) :
    IsOrthogonalToLowerHarmonics a b N (fun _ ↦ (0 : V)) := by
  simp [isOrthogonalToLowerHarmonics_def]

/-- Closure of `IsOrthogonalToLowerHarmonics` under pointwise negation. -/
theorem IsOrthogonalToLowerHarmonics.neg {a b : ℝ} {N : ℕ} {f : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (fun x ↦ -f x) := by
  intro k hk
  simp only [smul_neg, intervalIntegral.integral_neg, (hf k hk).1, (hf k hk).2, neg_zero,
    and_self]

/-- Invariance of `IsOrthogonalToLowerHarmonics` under negation. -/
@[simp, grind =] theorem isOrthogonalToLowerHarmonics_neg_iff {a b : ℝ} {N : ℕ} {f : ℝ → V} :
    IsOrthogonalToLowerHarmonics a b N (-f) ↔ IsOrthogonalToLowerHarmonics a b N f :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Closure of `IsOrthogonalToLowerHarmonics` under real scalar multiplication. -/
theorem IsOrthogonalToLowerHarmonics.const_smul {a b : ℝ} {N : ℕ} {f : ℝ → V} (c : ℝ)
    (hf : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (fun x ↦ c • f x) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · simp_rw [smul_comm _ c (f _)]
    rw [intervalIntegral.integral_smul, (hf k hk).1, smul_zero]
  · simp_rw [smul_comm _ c (f _)]
    rw [intervalIntegral.integral_smul, (hf k hk).2, smul_zero]

private theorem intervalIntegrable_cos_smul {a b : ℝ} {f : ℝ → V}
    (hfi : IntervalIntegrable f volume a b) (k : ℕ) :
    IntervalIntegrable (fun x ↦ Real.cos (2 * Real.pi * k * x / (b - a)) • f x) volume a b :=
  hfi.continuousOn_smul (by fun_prop)

private theorem intervalIntegrable_sin_smul {a b : ℝ} {f : ℝ → V}
    (hfi : IntervalIntegrable f volume a b) (k : ℕ) :
    IntervalIntegrable (fun x ↦ Real.sin (2 * Real.pi * k * x / (b - a)) • f x) volume a b :=
  hfi.continuousOn_smul (by fun_prop)

/-- Closure of `IsOrthogonalToLowerHarmonics` under addition of interval-integrable functions. -/
theorem IsOrthogonalToLowerHarmonics.add {a b : ℝ} {N : ℕ} {f g : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hg : IsOrthogonalToLowerHarmonics a b N g)
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b) :
    IsOrthogonalToLowerHarmonics a b N (fun x ↦ f x + g x) := by
  intro k hk
  simp only [smul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_cos_smul hfi k)
      (intervalIntegrable_cos_smul hgi k),
    intervalIntegral.integral_add (intervalIntegrable_sin_smul hfi k)
      (intervalIntegrable_sin_smul hgi k),
    (hf k hk).1, (hg k hk).1, (hf k hk).2, (hg k hk).2, add_zero]
  exact ⟨rfl, rfl⟩

/-- Closure of `IsOrthogonalToLowerHarmonics` under subtraction of interval-integrable
functions. -/
theorem IsOrthogonalToLowerHarmonics.sub {a b : ℝ} {N : ℕ} {f g : ℝ → V}
    (hf : IsOrthogonalToLowerHarmonics a b N f) (hg : IsOrthogonalToLowerHarmonics a b N g)
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b) :
    IsOrthogonalToLowerHarmonics a b N (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hfi hgi.neg

/-- Continuous linear maps preserve `IsOrthogonalToLowerHarmonics` on interval-integrable
functions valued in a complete normed space. -/
theorem IsOrthogonalToLowerHarmonics.comp_continuousLinearMap [CompleteSpace V]
    {a b : ℝ} {N : ℕ} {f : ℝ → V} (L : V →L[ℝ] W) (hfi : IntervalIntegrable f volume a b)
    (hf : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (fun x ↦ L (f x)) := by
  by_cases hW : CompleteSpace W
  swap
  · intro k _
    simp [intervalIntegral, integral_of_not_completeSpace hW]
  intro k hk
  refine ⟨?_, ?_⟩
  · have hcomm := L.intervalIntegral_comp_comm (intervalIntegrable_cos_smul hfi k)
    simp only [map_smul] at hcomm
    rw [hcomm, (hf k hk).1, map_zero]
  · have hcomm := L.intervalIntegral_comp_comm (intervalIntegrable_sin_smul hfi k)
    simp only [map_smul] at hcomm
    rw [hcomm, (hf k hk).2, map_zero]

/-- **Derivative preservation under equal endpoints.** If `f : ℝ → V` is `C¹` with `f a = f b`
(`a < b`), then `IsOrthogonalToLowerHarmonics a b N f` implies
`IsOrthogonalToLowerHarmonics a b N (deriv f)`. -/
theorem IsOrthogonalToLowerHarmonics.deriv_of_eq_endpoints {a b : ℝ} (hab : a < b) {N : ℕ}
    {f : ℝ → V} (hf : ContDiff ℝ 1 f) (hfab : f a = f b)
    (horth : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (deriv f) := by
  by_cases hV : CompleteSpace V
  swap
  · intro k _
    simp [intervalIntegral, integral_of_not_completeSpace hV]
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hdf : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x ↦ (hf.differentiable one_ne_zero x).hasDerivAt
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  intro k hk
  set w : ℝ := 2 * Real.pi * k / (b - a)
  have hwx (x : ℝ) : 2 * Real.pi * k * x / (b - a) = w * x := by simp only [w]; ring
  have hwb : w * b = w * a + k * (2 * Real.pi) := by
    have hdiff : w * (b - a) = k * (2 * Real.pi) := by simp only [w]; field_simp
    linarith
  have hcos_eq : Real.cos (w * b) = Real.cos (w * a) := by
    rw [hwb]
    simpa [mul_comm (k : ℝ)] using Real.cos_add_nat_mul_two_pi (w * a) k
  have hsin_eq : Real.sin (w * b) = Real.sin (w * a) := by
    rw [hwb]
    simpa [mul_comm (k : ℝ)] using Real.sin_add_nat_mul_two_pi (w * a) k
  simp_rw [hwx]
  refine ⟨?_, ?_⟩
  · have hu (x : ℝ) : HasDerivAt (fun y ↦ Real.cos (w * y)) (-w * Real.sin (w * x)) x := by
      convert ((hasDerivAt_id' x).const_mul w).cos using 1
      ring
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := a) (b := b)
      (u := fun y ↦ Real.cos (w * y)) (v := f) (fun x _ ↦ hu x) (fun x _ ↦ hdf x)
      (Continuous.intervalIntegrable (by fun_prop) a b) (hcont_df.intervalIntegrable a b)
    rw [hibp, hcos_eq, hfab, sub_self, zero_sub]
    have hpull : (∫ x in a..b, (-w * Real.sin (w * x)) • f x) =
        (-w) • ∫ x in a..b, Real.sin (w * x) • f x := by
      simp_rw [mul_smul]
      exact intervalIntegral.integral_smul (-w) _
    have hsin0 : ∫ x in a..b, Real.sin (w * x) • f x = 0 := by
      simpa only [← hwx] using (horth k hk).2
    rw [hpull, hsin0, smul_zero, neg_zero]
  · have hu (x : ℝ) : HasDerivAt (fun y ↦ Real.sin (w * y)) (w * Real.cos (w * x)) x := by
      convert ((hasDerivAt_id' x).const_mul w).sin using 1
      ring
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := a) (b := b)
      (u := fun y ↦ Real.sin (w * y)) (v := f) (fun x _ ↦ hu x) (fun x _ ↦ hdf x)
      (Continuous.intervalIntegrable (by fun_prop) a b) (hcont_df.intervalIntegrable a b)
    rw [hibp, hsin_eq, hfab, sub_self, zero_sub]
    have hpull : (∫ x in a..b, (w * Real.cos (w * x)) • f x) =
        w • ∫ x in a..b, Real.cos (w * x) • f x := by
      simp_rw [mul_smul]
      exact intervalIntegral.integral_smul w _
    have hcos0 : ∫ x in a..b, Real.cos (w * x) • f x = 0 := by
      simpa only [← hwx] using (horth k hk).1
    rw [hpull, hcos0, smul_zero, neg_zero]

/-- **Derivative preservation for `(b - a)`-periodic `C¹` functions.** -/
theorem IsOrthogonalToLowerHarmonics.deriv_of_periodic {a b : ℝ} (hab : a < b) {N : ℕ}
    {f : ℝ → V} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (b - a))
    (horth : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (deriv f) :=
  horth.deriv_of_eq_endpoints hab hf (by simpa using (hper a).symm)

/-- **Iterated-derivative preservation for `(b - a)`-periodic `C^m` functions (`i ≤ m`).** -/
theorem IsOrthogonalToLowerHarmonics.iteratedDeriv_of_contDiff {a b : ℝ} (hab : a < b)
    {N m i : ℕ} {f : ℝ → V} (hf : ContDiff ℝ m f) (hper : Function.Periodic f (b - a))
    (hi : i ≤ m) (horth : IsOrthogonalToLowerHarmonics a b N f) :
    IsOrthogonalToLowerHarmonics a b N (iteratedDeriv i f) := by
  induction i with
  | zero => simpa using horth
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hcd : ContDiff ℝ 1 (iteratedDeriv i f) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hf.of_le (by exact_mod_cast hi))).2
    exact (ih (Nat.le_of_succ_le hi)).deriv_of_periodic hab hcd (hper.iteratedDeriv i)

/-- **Iterated-derivative preservation for smooth `(b - a)`-periodic functions.** -/
theorem IsOrthogonalToLowerHarmonics.iteratedDeriv_of_periodic {a b : ℝ} (hab : a < b)
    {N : ℕ} {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f (b - a))
    (horth : IsOrthogonalToLowerHarmonics a b N f) (i : ℕ) :
    IsOrthogonalToLowerHarmonics a b N (iteratedDeriv i f) :=
  horth.iteratedDeriv_of_contDiff hab (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hper le_rfl

end LowerHarmonics

/-! ### 3. Complex Fourier-Coefficient Bridge -/

section FourierCoeffBridge

private theorem fourier_natCast_coe_apply {T : ℝ} (N : ℕ) (t : ℝ) :
    AddCircle.fourier (N : ℤ) (t : AddCircle T) =
      Real.cos (2 * π * N * t / T) + Real.sin (2 * π * N * t / T) * I := by
  have harg : 2 * (π : ℂ) * I * ((N : ℤ) : ℂ) * t / (T : ℂ) =
      ((2 * π * N * t / T : ℝ) : ℂ) * I := by push_cast; ring
  rw [AddCircle.fourier_coe_apply, harg, Complex.exp_mul_I]
  simp

private theorem fourier_neg_natCast_coe_apply {T : ℝ} (N : ℕ) (t : ℝ) :
    AddCircle.fourier (-(N : ℤ)) (t : AddCircle T) =
      Real.cos (2 * π * N * t / T) - Real.sin (2 * π * N * t / T) * I := by
  have harg : 2 * (π : ℂ) * I * ((-(N : ℤ) : ℤ) : ℂ) * t / (T : ℂ) =
      ((-(2 * π * N * t / T) : ℝ) : ℂ) * I := by push_cast; ring
  rw [AddCircle.fourier_coe_apply, harg, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

/-- **Bridge between `IsOrthogonalToLowerHarmonics` and `fourierCoeffOn`.** An
interval-integrable complex-valued function `g` on `[a, b]` (`a < b`) is orthogonal to all lower
harmonics of order `< N` if and only if `fourierCoeffOn hab g n = 0` whenever `n.natAbs < N`. -/
theorem isOrthogonalToLowerHarmonics_iff_fourierCoeffOn_eq_zero {a b : ℝ} (hab : a < b)
    {N : ℕ} {g : ℝ → ℂ} (hgi : IntervalIntegrable g volume a b) :
    IsOrthogonalToLowerHarmonics a b N g ↔
      ∀ n : ℤ, n.natAbs < N → AddCircle.fourierCoeffOn hab g n = 0 := by
  have hba_inv : (1 / (b - a) : ℝ) ≠ 0 := one_div_ne_zero (sub_pos.2 hab).ne'
  have hdecomp (k : ℕ) :
      (∫ x in a..b, AddCircle.fourier (k : ℤ) (x : AddCircle (b - a)) • g x) =
        (∫ x in a..b, Real.cos (2 * π * k * x / (b - a)) • g x) +
          I * (∫ x in a..b, Real.sin (2 * π * k * x / (b - a)) • g x) ∧
      (∫ x in a..b, AddCircle.fourier (-(k : ℤ)) (x : AddCircle (b - a)) • g x) =
        (∫ x in a..b, Real.cos (2 * π * k * x / (b - a)) • g x) -
          I * (∫ x in a..b, Real.sin (2 * π * k * x / (b - a)) • g x) := by
    have hcos_i : IntervalIntegrable
        (fun x ↦ Real.cos (2 * π * k * x / (b - a)) • g x) volume a b :=
      hgi.continuousOn_smul (by fun_prop)
    have hsin_i : IntervalIntegrable
        (fun x ↦ I * (Real.sin (2 * π * k * x / (b - a)) • g x)) volume a b :=
      (hgi.continuousOn_smul (by fun_prop)).const_mul I
    refine ⟨?_, ?_⟩
    · have hpt (x : ℝ) : AddCircle.fourier (k : ℤ) (x : AddCircle (b - a)) • g x =
          Real.cos (2 * π * k * x / (b - a)) • g x +
            I * (Real.sin (2 * π * k * x / (b - a)) • g x) := by
        rw [fourier_natCast_coe_apply]
        simp only [real_smul, smul_eq_mul]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add hcos_i hsin_i, intervalIntegral.integral_const_mul]
    · have hpt (x : ℝ) : AddCircle.fourier (-(k : ℤ)) (x : AddCircle (b - a)) • g x =
          Real.cos (2 * π * k * x / (b - a)) • g x -
            I * (Real.sin (2 * π * k * x / (b - a)) • g x) := by
        rw [fourier_neg_natCast_coe_apply]
        simp only [real_smul, smul_eq_mul]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub hcos_i hsin_i, intervalIntegral.integral_const_mul]
  rw [isOrthogonalToLowerHarmonics_def]
  constructor
  · intro horth n hn
    obtain ⟨hpos, hneg⟩ := hdecomp n.natAbs
    obtain ⟨hc, hs⟩ := horth n.natAbs hn
    rw [AddCircle.fourierCoeffOn_eq_integral]
    rcases Int.natAbs_eq n with h_eq | h_eq
    · rw [h_eq, hneg, hc, hs]; simp
    · rw [h_eq, neg_neg, hpos, hc, hs]; simp
  · intro hlow k hk
    obtain ⟨hpos, hneg⟩ := hdecomp k
    have hc_pos : ∫ x in a..b, AddCircle.fourier (k : ℤ) (x : AddCircle (b - a)) • g x = 0 := by
      have h0 := hlow (-(k : ℤ)) (by simpa using hk)
      rw [AddCircle.fourierCoeffOn_eq_integral, neg_neg, smul_eq_zero] at h0
      exact h0.resolve_left hba_inv
    have hc_neg : ∫ x in a..b, AddCircle.fourier (-(k : ℤ)) (x : AddCircle (b - a)) • g x = 0 := by
      have h0 := hlow (k : ℤ) (by simpa using hk)
      rw [AddCircle.fourierCoeffOn_eq_integral, smul_eq_zero] at h0
      exact h0.resolve_left hba_inv
    rw [hpos] at hc_pos
    rw [hneg] at hc_neg
    refine ⟨?_, ?_⟩
    · linear_combination (hc_pos + hc_neg) / 2
    · linear_combination (I * (hc_neg - hc_pos)) / 2 +
        (∫ x in a..b, Real.sin (2 * π * k * x / (b - a)) • g x) * I_sq

end FourierCoeffBridge

/-! ### 4. Exact Frequency-Cutoff Benchmarks on `[0, 2π]` -/

section HarmonicWitnesses

private theorem integral_cos_nat_mul_two_pi {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (k * θ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd (θ : ℝ) : HasDerivAt (fun s ↦ Real.sin (k * s) / k) (Real.cos (k * θ)) θ := by
    convert (((hasDerivAt_id' θ).const_mul (k : ℝ)).sin).div_const (k : ℝ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : Real.sin (k * (2 * π)) = 0 := by
    have h := Real.sin_add_nat_mul_two_pi 0 k
    rwa [zero_add, Real.sin_zero] at h
  simp [hsin]

private theorem integral_sin_nat_mul_two_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin (k * θ) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hd (θ : ℝ) :
        HasDerivAt (fun s ↦ -(Real.cos (k * s) / k)) (Real.sin (k * θ)) θ := by
      convert (((hasDerivAt_id' θ).const_mul (k : ℝ)).cos.div_const (k : ℝ)).neg using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcos : Real.cos (k * (2 * π)) = 1 := by
      have h := Real.cos_add_nat_mul_two_pi 0 k
      rwa [zero_add, Real.cos_zero] at h
    simp [hcos]

private theorem two_pi_mul_div_two_pi (k : ℕ) (θ : ℝ) :
    2 * π * k * θ / (2 * π - 0) = k * θ := by
  have := Real.two_pi_pos.ne'; field_simp; ring

/-- For `N ≤ m`, the pure cosine harmonic `θ ↦ cos (m * θ)` is orthogonal to all lower harmonics
of order `< N` on `[0, 2π]`. -/
theorem isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi {N m : ℕ} (hNm : N ≤ m) :
    IsOrthogonalToLowerHarmonics 0 (2 * π) N (fun θ ↦ Real.cos (m * θ)) := by
  intro k hk
  have hklt : k < m := lt_of_lt_of_le hk hNm
  simp_rw [two_pi_mul_div_two_pi, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hpt (θ : ℝ) : Real.cos (k * θ) * Real.cos (m * θ) =
        (Real.cos (((m + k : ℕ) : ℝ) * θ) + Real.cos (((m - k : ℕ) : ℝ) * θ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub hklt.le, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul_two_pi (by omega), integral_cos_nat_mul_two_pi (by omega)]
    norm_num
  · have hpt (θ : ℝ) : Real.sin (k * θ) * Real.cos (m * θ) =
        (Real.sin (((m + k : ℕ) : ℝ) * θ) - Real.sin (((m - k : ℕ) : ℝ) * θ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub hklt.le, add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sin_nat_mul_two_pi (m + k), integral_sin_nat_mul_two_pi (m - k)]
    norm_num

/-- For `N ≤ m`, the pure sine harmonic `θ ↦ sin (m * θ)` is orthogonal to all lower harmonics
of order `< N` on `[0, 2π]`. -/
theorem isOrthogonalToLowerHarmonics_sin_nat_mul_two_pi {N m : ℕ} (hNm : N ≤ m) :
    IsOrthogonalToLowerHarmonics 0 (2 * π) N (fun θ ↦ Real.sin (m * θ)) := by
  intro k hk
  have hklt : k < m := lt_of_lt_of_le hk hNm
  simp_rw [two_pi_mul_div_two_pi, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hpt (θ : ℝ) : Real.cos (k * θ) * Real.sin (m * θ) =
        (Real.sin (((m + k : ℕ) : ℝ) * θ) + Real.sin (((m - k : ℕ) : ℝ) * θ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub hklt.le, add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sin_nat_mul_two_pi (m + k), integral_sin_nat_mul_two_pi (m - k)]
    norm_num
  · have hpt (θ : ℝ) : Real.sin (k * θ) * Real.sin (m * θ) =
        (Real.cos (((m - k : ℕ) : ℝ) * θ) - Real.cos (((m + k : ℕ) : ℝ) * θ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub hklt.le, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul_two_pi (by omega), integral_cos_nat_mul_two_pi (by omega)]
    norm_num

/-- For `m < N`, the cosine harmonic `θ ↦ cos (m * θ)` is *not* orthogonal to lower harmonics of
order `< N` on `[0, 2π]`. -/
theorem not_isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi {N m : ℕ} (hmN : m < N) :
    ¬ IsOrthogonalToLowerHarmonics 0 (2 * π) N (fun θ ↦ Real.cos (m * θ)) := by
  intro horth
  have hc := horth.integral_cos_smul_eq_zero hmN
  simp_rw [two_pi_mul_div_two_pi, smul_eq_mul, ← sq] at hc
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_pow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one] at hc
    exact Real.two_pi_pos.ne' hc
  · have hpt (θ : ℝ) : (Real.cos (m * θ)) ^ 2 =
        (1 + Real.cos (((2 * m : ℕ) : ℝ) * θ)) / 2 := by
      push_cast; have h2 := Real.cos_two_mul (m * θ)
      rw [show 2 * (m * θ) = 2 * (m : ℝ) * θ by ring] at h2; linarith
    simp_rw [hpt] at hc
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul_two_pi (by omega), intervalIntegral.integral_const, smul_eq_mul] at hc
    linarith [Real.pi_pos]

/-- Exact cutoff characterization: `θ ↦ cos (m * θ)` is orthogonal to lower harmonics of order
`< N` on `[0, 2π]` if and only if `N ≤ m`. -/
@[simp] theorem isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi_iff {N m : ℕ} :
    IsOrthogonalToLowerHarmonics 0 (2 * π) N (fun θ ↦ Real.cos (m * θ)) ↔ N ≤ m :=
  ⟨fun h ↦ le_of_not_gt fun hmN ↦ not_isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi hmN h,
    isOrthogonalToLowerHarmonics_cos_nat_mul_two_pi⟩

end HarmonicWitnesses

end FourierSeries
