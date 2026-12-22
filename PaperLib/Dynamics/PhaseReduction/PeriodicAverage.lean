module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Averaging and Kuramoto Order Parameter

Period averages over $[0, T]$, phase averages over $[0, 2\pi]$, shift invariance and
frequency-rescaling identities for periodic observables, elementary trigonometric phase averages,
and the Kuramoto complex mean field and scalar order parameter for finite oscillator ensembles.

## Main declarations

- `Dynamics.periodAverage`, `Dynamics.phaseAverage`: period average over $[0, T]$ and phase average
  over $[0, 2\pi]$.
- `Dynamics.periodAverage_const`, `Dynamics.phaseAverage_const`, `Dynamics.periodAverage_zero`,
  `Dynamics.phaseAverage_zero`, `Dynamics.periodAverage_smul`, `Dynamics.phaseAverage_smul`,
  `Dynamics.periodAverage_add`, `Dynamics.periodAverage_sub`, `Dynamics.phaseAverage_add`,
  `Dynamics.phaseAverage_sub`, `Dynamics.periodAverage_nonneg`, `Dynamics.phaseAverage_nonneg`,
  `Dynamics.periodAverage_mono`, `Dynamics.phaseAverage_mono`, `Dynamics.periodAverage_sum`,
  `Dynamics.phaseAverage_sum`: linearity, monotonicity, and positivity API.
- `Function.Periodic.periodAverage_add_right`, `Function.Periodic.periodAverage_add_left`,
  `Function.Periodic.phaseAverage_add_right`, `Function.Periodic.phaseAverage_add_left`,
  `Dynamics.phaseAverage_bivariate_shift_eq`, `Dynamics.periodAverage_comp_mul_eq_phaseAverage`,
  `Function.Periodic.periodAverage_comp_mul_add_eq_phaseAverage`: periodicity, shift invariance,
  and angular-frequency rescaling identities.
- `Dynamics.phaseAverage_sin`, `Dynamics.phaseAverage_cos`, `Dynamics.phaseAverage_sq_sin`,
  `Dynamics.phaseAverage_sq_cos`: concrete trigonometric phase averages.
- `Dynamics.kuramotoMeanField`, `Dynamics.kuramotoOrderParam`: complex mean field and real order
  parameter of $n$ phase oscillators.
- `Dynamics.kuramotoOrderParam_nonneg`, `Dynamics.kuramotoOrderParam_zero`,
  `Dynamics.kuramotoOrderParam_le_one`, `Dynamics.kuramotoOrderParam_add_const`,
  `Dynamics.kuramotoOrderParam_const`, `Dynamics.kuramotoOrderParam_two_zero_pi`,
  `Dynamics.exists_kuramotoOrderParam_eq_one`, `Dynamics.exists_kuramotoOrderParam_eq_zero`:
  bounds, uniform phase-shift invariance, and synchronization/incoherence witnesses.

## References

* J. Borresen, D. Broomhead, *Desynchronizing Networks Using Phase Resetting*, arXiv:1210.6467
  (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory

namespace Dynamics

/-! ### Period and phase averages -/

/-- The period average $T^{-1} \int_0^T g(t)\,dt$ of a real-valued observable over $[0, T]$. -/
noncomputable def periodAverage (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, g t

/-- The phase average $(2\pi)^{-1} \int_0^{2\pi} g(\theta)\,d\theta$ of a real-valued observable
over one full $2\pi$ phase cycle. -/
noncomputable def phaseAverage (g : ℝ → ℝ) : ℝ :=
  periodAverage (2 * Real.pi) g

theorem periodAverage_def (T : ℝ) (g : ℝ → ℝ) :
    periodAverage T g = T⁻¹ * ∫ t in (0 : ℝ)..T, g t := rfl

theorem phaseAverage_eq_periodAverage (g : ℝ → ℝ) :
    phaseAverage g = periodAverage (2 * Real.pi) g := rfl

theorem phaseAverage_def (g : ℝ → ℝ) :
    phaseAverage g = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := rfl

@[simp]
theorem periodAverage_zero_period (g : ℝ → ℝ) :
    periodAverage 0 g = 0 := by
  simp [periodAverage]

/-- The period average of a constant function over any nonzero period $T$ equals that constant. -/
@[simp]
theorem periodAverage_const {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    periodAverage T (fun _ ↦ c) = c := by
  simp [periodAverage, hT]

/-- The phase average of a constant function equals that constant. -/
@[simp]
theorem phaseAverage_const (c : ℝ) :
    phaseAverage (fun _ ↦ c) = c :=
  periodAverage_const Real.two_pi_pos.ne' c

/-- The period average of the zero function is zero for every $T \in \mathbb{R}$. -/
@[simp]
theorem periodAverage_zero (T : ℝ) :
    periodAverage T (fun _ ↦ 0) = 0 := by
  simp [periodAverage]

/-- The phase average of the zero function is zero. -/
theorem phaseAverage_zero :
    phaseAverage (fun _ ↦ 0) = 0 :=
  phaseAverage_const 0

/-- Period averaging is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem periodAverage_smul (T c : ℝ) (g : ℝ → ℝ) :
    periodAverage T (fun t ↦ c * g t) = c * periodAverage T g := by
  simp only [periodAverage, intervalIntegral.integral_const_mul]
  ring

/-- Phase averaging is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem phaseAverage_smul (c : ℝ) (g : ℝ → ℝ) :
    phaseAverage (fun θ ↦ c * g θ) = c * phaseAverage g :=
  periodAverage_smul (2 * Real.pi) c g

/-- Period averaging is additive on interval-integrable observables. -/
theorem periodAverage_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    periodAverage T (fun t ↦ f t + g t) = periodAverage T f + periodAverage T g := by
  simp only [periodAverage, intervalIntegral.integral_add hf hg, mul_add]

/-- Period averaging preserves differences of interval-integrable observables. -/
theorem periodAverage_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    periodAverage T (fun t ↦ f t - g t) = periodAverage T f - periodAverage T g := by
  simp only [periodAverage, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Phase averaging is additive on observables integrable over $[0, 2\pi]$. -/
theorem phaseAverage_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    phaseAverage (fun θ ↦ f θ + g θ) = phaseAverage f + phaseAverage g :=
  periodAverage_add hf hg

/-- Phase averaging preserves differences of observables integrable over $[0, 2\pi]$. -/
theorem phaseAverage_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    phaseAverage (fun θ ↦ f θ - g θ) = phaseAverage f - phaseAverage g :=
  periodAverage_sub hf hg

/-- The period average over $[0, T]$ ($T \ge 0$) of a nonnegative observable is nonnegative. -/
theorem periodAverage_nonneg {T : ℝ} {g : ℝ → ℝ}
    (hT : 0 ≤ T) (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    0 ≤ periodAverage T g :=
  mul_nonneg (inv_nonneg.mpr hT) (intervalIntegral.integral_nonneg hT hg)

/-- The phase average of an observable nonnegative on $[0, 2\pi]$ is nonnegative. -/
theorem phaseAverage_nonneg {g : ℝ → ℝ}
    (hg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ g θ) :
    0 ≤ phaseAverage g :=
  periodAverage_nonneg Real.two_pi_pos.le hg

/-- Period averaging over $[0, T]$ ($T \ge 0$) is monotone on interval-integrable observables. -/
theorem periodAverage_mono {T : ℝ} {f g : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) :
    periodAverage T f ≤ periodAverage T g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT hf hg hfg)
    (inv_nonneg.mpr hT)

/-- Phase averaging is monotone on observables integrable over $[0, 2\pi]$. -/
theorem phaseAverage_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    (hfg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), f θ ≤ g θ) :
    phaseAverage f ≤ phaseAverage g :=
  periodAverage_mono Real.two_pi_pos.le hf hg hfg

/-- Period averaging commutes with finite sums of interval-integrable observables. -/
theorem periodAverage_sum {ι : Type*} {T : ℝ} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) :
    periodAverage T (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, periodAverage T (f i) := by
  simp only [periodAverage, intervalIntegral.integral_finsetSum hf, Finset.mul_sum]

/-- Phase averaging commutes with finite sums of observables integrable over $[0, 2\pi]$. -/
theorem phaseAverage_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    phaseAverage (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, phaseAverage (f i) :=
  periodAverage_sum hf

/-! ### Periodicity, shift invariance, and frequency rescaling -/

/-- The period average of a $T$-periodic function is invariant under right phase shifts. -/
theorem _root_.Function.Periodic.periodAverage_add_right {T : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g T) (a : ℝ) :
    periodAverage T (fun t ↦ g (t + a)) = periodAverage T g := by
  simp only [periodAverage, intervalIntegral.integral_comp_add_right, zero_add]
  rw [add_comm T a, hg.intervalIntegral_add_eq a 0, zero_add]

/-- The period average of a $T$-periodic function is invariant under left phase shifts. -/
theorem _root_.Function.Periodic.periodAverage_add_left {T : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g T) (a : ℝ) :
    periodAverage T (fun t ↦ g (a + t)) = periodAverage T g := by
  simpa only [add_comm a] using hg.periodAverage_add_right a

/-- The phase average of a $2\pi$-periodic function is invariant under right phase shifts. -/
theorem _root_.Function.Periodic.phaseAverage_add_right {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
    phaseAverage (fun θ ↦ g (θ + a)) = phaseAverage g :=
  hg.periodAverage_add_right a

/-- The phase average of a $2\pi$-periodic function is invariant under left phase shifts. -/
theorem _root_.Function.Periodic.phaseAverage_add_left {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
    phaseAverage (fun θ ↦ g (a + θ)) = phaseAverage g :=
  hg.periodAverage_add_left a

/-- For a jointly $2\pi$-periodic bivariate observable, shifting both phases along the diagonal
reduces the phase average to a function of the phase difference $\psi_2 - \psi_1$. -/
theorem phaseAverage_bivariate_shift_eq {g : ℝ → ℝ → ℝ}
    (hg : ∀ θ₁ θ₂, g (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi) = g θ₁ θ₂)
    (ψ₁ ψ₂ : ℝ) :
    phaseAverage (fun θ ↦ g (θ + ψ₁) (θ + ψ₂)) =
      phaseAverage (fun θ ↦ g θ (θ + (ψ₂ - ψ₁))) := by
  let h : ℝ → ℝ := fun θ ↦ g θ (θ + (ψ₂ - ψ₁))
  have hh : Function.Periodic h (2 * Real.pi) := by
    intro θ
    change g (θ + 2 * Real.pi) (θ + 2 * Real.pi + (ψ₂ - ψ₁)) = g θ (θ + (ψ₂ - ψ₁))
    rw [add_right_comm θ (2 * Real.pi) (ψ₂ - ψ₁), hg]
  have hfun : (fun θ ↦ g (θ + ψ₁) (θ + ψ₂)) = fun θ ↦ h (θ + ψ₁) := by
    funext θ
    change g (θ + ψ₁) (θ + ψ₂) = g (θ + ψ₁) (θ + ψ₁ + (ψ₂ - ψ₁))
    rw [add_assoc, add_sub_cancel]
  rw [hfun]
  exact hh.phaseAverage_add_right ψ₁

/-- Rescaling time by a positive angular frequency $\omega > 0$ identifies the period average over
$T = 2\pi / \omega$ with the phase average over $[0, 2\pi]$. -/
theorem periodAverage_comp_mul_eq_phaseAverage {T ω : ℝ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (g : ℝ → ℝ) :
    periodAverage T (fun t ↦ g (ω * t)) = phaseAverage g := by
  rw [hT, periodAverage, phaseAverage_def,
    intervalIntegral.integral_comp_mul_left g hω.ne', mul_zero,
    mul_div_cancel₀ _ hω.ne', smul_eq_mul, ← mul_assoc, inv_div]
  have hcoeff : ω / (2 * Real.pi) * ω⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hω.ne', one_mul]
  rw [hcoeff]

/-- For a $2\pi$-periodic observable, positive angular frequency $\omega > 0$, and period
$T = 2\pi / \omega$, the period average of $t \mapsto g(\omega t + \psi)$ equals the phase average
of $g$ for every phase offset $\psi \in \mathbb{R}$. -/
theorem _root_.Function.Periodic.periodAverage_comp_mul_add_eq_phaseAverage {T ω : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi))
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (ψ : ℝ) :
    periodAverage T (fun t ↦ g (ω * t + ψ)) = phaseAverage g := by
  rw [periodAverage_comp_mul_eq_phaseAverage hω hT (fun θ ↦ g (θ + ψ))]
  exact hg.phaseAverage_add_right ψ

/-! ### Concrete trigonometric phase averages -/

/-- The phase average of $\sin$ over $[0, 2\pi]$ is $0$. -/
@[simp]
theorem phaseAverage_sin : phaseAverage Real.sin = 0 := by
  rw [phaseAverage_def, integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, mul_zero]

/-- The phase average of $\cos$ over $[0, 2\pi]$ is $0$. -/
@[simp]
theorem phaseAverage_cos : phaseAverage Real.cos = 0 := by
  rw [phaseAverage_def, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero]

/-- The phase average of $\sin^2$ over $[0, 2\pi]$ is $1/2$. -/
@[simp]
theorem phaseAverage_sq_sin : phaseAverage (fun θ ↦ Real.sin θ ^ 2) = 1 / 2 := by
  rw [phaseAverage_def, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero, zero_add]
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, one_div]

/-- The phase average of $\cos^2$ over $[0, 2\pi]$ is $1/2$. -/
@[simp]
theorem phaseAverage_sq_cos : phaseAverage (fun θ ↦ Real.cos θ ^ 2) = 1 / 2 := by
  rw [phaseAverage_def, integral_cos_sq]
  simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_zero, zero_add]
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, one_div]

/-! ### Kuramoto mean field and order parameter -/

/-- The complex Kuramoto mean field $n^{-1} \sum_{j=0}^{n-1} e^{i \phi_j}$ of $n$ phase
oscillators. For $n = 0$, the totalized real inverse yields $0$. -/
noncomputable def kuramotoMeanField (n : ℕ) (ϕ : Fin n → ℝ) : ℂ :=
  ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, Complex.exp (Complex.I * (ϕ j : ℂ))

/-- The scalar Kuramoto order parameter $R(\phi) = \left|n^{-1} \sum_{j=0}^{n-1} e^{i\phi_j}\right|
\in [0, 1]$ measuring phase coherence of $n$ oscillators. -/
noncomputable def kuramotoOrderParam (n : ℕ) (ϕ : Fin n → ℝ) : ℝ :=
  ‖kuramotoMeanField n ϕ‖

theorem kuramotoMeanField_def (n : ℕ) (ϕ : Fin n → ℝ) :
    kuramotoMeanField n ϕ =
      ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, Complex.exp (Complex.I * (ϕ j : ℂ)) := rfl

theorem kuramotoOrderParam_def (n : ℕ) (ϕ : Fin n → ℝ) :
    kuramotoOrderParam n ϕ = ‖kuramotoMeanField n ϕ‖ := rfl

@[simp]
theorem kuramotoMeanField_zero (ϕ : Fin 0 → ℝ) :
    kuramotoMeanField 0 ϕ = 0 := by
  simp [kuramotoMeanField]

/-- The Kuramoto order parameter vanishes for an empty ensemble ($n = 0$). -/
@[simp]
theorem kuramotoOrderParam_zero (ϕ : Fin 0 → ℝ) :
    kuramotoOrderParam 0 ϕ = 0 := by
  simp [kuramotoOrderParam]

/-- The Kuramoto order parameter is always nonnegative. -/
theorem kuramotoOrderParam_nonneg (n : ℕ) (ϕ : Fin n → ℝ) :
    0 ≤ kuramotoOrderParam n ϕ :=
  norm_nonneg _

/-- The Kuramoto order parameter is bounded above by $1$ for every ensemble size $n \in \mathbb{N}$
and every phase configuration $\phi : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem kuramotoOrderParam_le_one (n : ℕ) (ϕ : Fin n → ℝ) :
    kuramotoOrderParam n ϕ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [kuramotoOrderParam, kuramotoMeanField, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hn_pos.le]
    calc
      (n : ℝ)⁻¹ * ‖∑ j : Fin n, Complex.exp (Complex.I * (ϕ j : ℂ))‖
          ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖Complex.exp (Complex.I * (ϕ j : ℂ))‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp
      _ = 1 := by
            simp [hn_pos.ne']

/-- Shifting all oscillator phases by a common angle $\psi$ rotates the Kuramoto mean field by
$e^{i\psi}$. -/
theorem kuramotoMeanField_add_const (n : ℕ) (ϕ : Fin n → ℝ) (ψ : ℝ) :
    kuramotoMeanField n (fun j ↦ ϕ j + ψ) =
      Complex.exp (Complex.I * (ψ : ℂ)) * kuramotoMeanField n ϕ := by
  have hterm :
      (∑ j : Fin n, Complex.exp (Complex.I * ((ϕ j + ψ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (ψ : ℂ)) *
          ∑ j : Fin n, Complex.exp (Complex.I * (ϕ j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  rw [kuramotoMeanField, kuramotoMeanField, hterm, mul_left_comm]

/-- The Kuramoto order parameter is invariant under uniform phase translations. -/
@[simp]
theorem kuramotoOrderParam_add_const (n : ℕ) (ϕ : Fin n → ℝ) (ψ : ℝ) :
    kuramotoOrderParam n (fun j ↦ ϕ j + ψ) = kuramotoOrderParam n ϕ := by
  rw [kuramotoOrderParam, kuramotoMeanField_add_const, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (ψ : ℂ))‖ = 1 := by
    simp
  rw [hunit, one_mul, ← kuramotoOrderParam]

/-- For a synchronized configuration where all $n > 0$ oscillators share phase $\psi$, the Kuramoto
mean field equals $e^{i\psi}$. -/
theorem kuramotoMeanField_const {n : ℕ} (hn : 0 < n) (ψ : ℝ) :
    kuramotoMeanField n (fun _ ↦ ψ) = Complex.exp (Complex.I * (ψ : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [kuramotoMeanField, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Complex.ofReal_natCast]
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- A synchronized configuration of $n > 0$ oscillators with identical phase achieves maximal
Kuramoto order parameter $1$. -/
@[simp]
theorem kuramotoOrderParam_const {n : ℕ} (hn : 0 < n) (ψ : ℝ) :
    kuramotoOrderParam n (fun _ ↦ ψ) = 1 := by
  rw [kuramotoOrderParam, kuramotoMeanField_const hn]
  simp

/-- Two antiphase oscillators at phases $0$ and $\pi$ have Kuramoto order parameter $0$. -/
@[simp]
theorem kuramotoOrderParam_two_zero_pi :
    kuramotoOrderParam 2 ![0, Real.pi] = 0 := by
  have hsum :
      (∑ j : Fin 2, Complex.exp (Complex.I * ((![0, Real.pi] j : ℝ) : ℂ))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [mul_comm Complex.I]
  simp [kuramotoOrderParam, kuramotoMeanField, hsum]

/-- Non-vacuity witness on the nontrivial ensemble `Fin 2`: there exists a phase configuration
achieving Kuramoto order parameter $1$. -/
theorem exists_kuramotoOrderParam_eq_one :
    ∃ ϕ : Fin 2 → ℝ, kuramotoOrderParam 2 ϕ = 1 :=
  ⟨fun _ ↦ 0, kuramotoOrderParam_const (by norm_num) 0⟩

/-- Separation witness on the nontrivial ensemble `Fin 2`: there exists a phase configuration
achieving Kuramoto order parameter $0$. -/
theorem exists_kuramotoOrderParam_eq_zero :
    ∃ ϕ : Fin 2 → ℝ, kuramotoOrderParam 2 ϕ = 0 :=
  ⟨![0, Real.pi], kuramotoOrderParam_two_zero_pi⟩

end Dynamics
