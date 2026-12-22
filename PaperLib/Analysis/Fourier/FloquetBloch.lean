module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Discrete Floquet–Bloch Decomposition of Multiple-Period Functions

Let $\Lambda \in \mathbb{R} \setminus \{0\}$ be a fundamental period, let $M \in \mathbb{N}$, and
put $N = 2M + 1$. A $(2M+1)\Lambda$-periodic function $v(x, y)$ decomposes canonically into
$2M + 1$ quasiperiodic Bloch components indexed by the symmetric discrete quasimomenta
$\tau_m = m \cdot \frac{2\pi}{(2M + 1)\Lambda}$ ($m \in \{-M, \dots, M\}$). This module develops
the discrete Floquet–Bloch analysis operator $\mathcal{M}$ (`Fourier.floquetMode`) and synthesis
operator $\mathcal{N}$ (`Fourier.floquetSynth`) for functions $v \colon \mathbb{R} \to \alpha \to
\mathbb{C}$ with an arbitrary fiber $\alpha$, together with calculus and $L^2$ Parseval
specializations on $\mathbb{R}$ and planar variable-top periodic strips.

## Main declarations

* `Fourier.floquetFreq`, `Fourier.sum_exp_neg_floquetFreq_mul`,
  `Fourier.sum_exp_sub_floquetFreq_mul`: discrete quasimomenta and character orthogonality.
* `Fourier.floquetMode`, `Fourier.floquetSynth`, `Fourier.floquetMode_add_period`,
  `Fourier.floquetSynth_add_multiPeriod`, `Fourier.floquetMode_neg_of_even`,
  `Fourier.floquetMode_zero_even`, `Fourier.floquetMode_neg_of_odd`,
  `Fourier.floquetSynth_floquetMode`, `Fourier.floquetMode_floquetSynth`,
  `Fourier.eq_zero_of_floquetSynth_eq_zero`: Floquet–Bloch operators, symmetries, and inversion.
* `Fourier.sum_norm_sq_floquetMode`, `Fourier.sum_norm_sq_floquetSynth`,
  `Fourier.sum_intervalIntegral_norm_sq_floquetMode`,
  `Fourier.sum_intervalIntegral_norm_sq_floquetMode_of_continuousOn`,
  `Fourier.sum_setIntegral_norm_sq_floquetMode`, `Fourier.setIntegral_norm_sq_floquetSynth`,
  `Fourier.sum_setIntegral_norm_sq_floquetMode_strip`: pointwise, 1D, and 2D Parseval identities.
* `Fourier.hasDerivAt_exp_I_mul_mul`, `Fourier.hasDerivAt_second_exp_I_mul_mul`,
  `Fourier.hasDerivAt_floquetSynth_x`, `Fourier.hasDerivAt_second_floquetSynth_x`,
  `Fourier.hasDerivAt_floquetSynth_y`, `Fourier.hasDerivAt_second_floquetSynth_y`,
  `Fourier.hasDerivAt_floquetMode_x`, `Fourier.hasDerivAt_floquetMode_y`,
  `Fourier.floquetSynth_intertwine_secondOrder`: differential-operator intertwining.
* `Fourier.floquetWitnessMode`, `Fourier.floquetWitnessEven`: explicit $6\pi$-periodic witnesses.

## References

* Vladimir Kozlov, *Spectral properties of the Frechet derivatives of stratified steady Stokes
  waves*, arXiv:2512.03831 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Fourier

/-! ### Discrete Quasimomenta and Character Orthogonality -/

section Quasimomenta

/-- The $m$-th discrete Floquet–Bloch quasimomentum
$\tau_m = m \cdot \frac{2\pi}{(2M + 1)\Lambda}$. -/
def floquetFreq (M : ℕ) (Λ : ℝ) (m : ℤ) : ℝ :=
  (m : ℝ) * (2 * Real.pi / ((2 * M + 1 : ℝ) * Λ))

/-- Function-level definitional formula for `Fourier.floquetFreq`. -/
theorem floquetFreq_def (M : ℕ) (Λ : ℝ) :
    floquetFreq M Λ = fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi / ((2 * M + 1 : ℝ) * Λ)) := by
  ext m; unfold floquetFreq; rfl

/-- Pointwise evaluation formula for `Fourier.floquetFreq`. -/
@[simp, grind =]
theorem floquetFreq_apply (M : ℕ) (Λ : ℝ) (m : ℤ) :
    floquetFreq M Λ m = (m : ℝ) * (2 * Real.pi / ((2 * M + 1 : ℝ) * Λ)) := by
  unfold floquetFreq; rfl

/-- The zeroth Floquet–Bloch quasimomentum vanishes identically. -/
theorem floquetFreq_zero (M : ℕ) (Λ : ℝ) : floquetFreq M Λ 0 = 0 := by simp

/-- Negating the mode index negates the Floquet–Bloch quasimomentum. -/
theorem floquetFreq_neg (M : ℕ) (Λ : ℝ) (m : ℤ) :
    floquetFreq M Λ (-m) = -floquetFreq M Λ m := by simp [neg_mul]

/-- The Floquet–Bloch quasimomentum is additive in the integer mode index. -/
theorem floquetFreq_add (M : ℕ) (Λ : ℝ) (m₁ m₂ : ℤ) :
    floquetFreq M Λ (m₁ + m₂) = floquetFreq M Λ m₁ + floquetFreq M Λ m₂ := by
  simp [add_mul]

/-- The Floquet–Bloch quasimomentum respects subtraction of mode indices. -/
theorem floquetFreq_sub (M : ℕ) (Λ : ℝ) (m₁ m₂ : ℤ) :
    floquetFreq M Λ (m₁ - m₂) = floquetFreq M Λ m₁ - floquetFreq M Λ m₂ := by
  simp [sub_mul]

/-- For $\Lambda > 0$ and $m > 0$, the discrete quasimomentum $\tau_m$ is strictly positive. -/
theorem floquetFreq_pos_of_pos {M : ℕ} {Λ : ℝ} {m : ℤ} (hΛ : 0 < Λ) (hm : 0 < m) :
    0 < floquetFreq M Λ m := by
  rw [floquetFreq_apply]
  exact mul_pos (Int.cast_pos.mpr hm) (div_pos (by positivity) (by positivity))

/-- For $\Lambda > 0$ and $m \le M$, $\tau_m$ lies strictly below $2\pi / \Lambda$. -/
theorem floquetFreq_lt_period {M : ℕ} {Λ : ℝ} {m : ℤ} (hΛ : 0 < Λ) (hm : m ≤ M) :
    floquetFreq M Λ m < 2 * Real.pi / Λ := by
  rw [floquetFreq_apply]
  have hN : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hm_lt : (m : ℝ) < 2 * (M : ℝ) + 1 := by
    have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    linarith
  have hrew : (m : ℝ) * (2 * Real.pi / ((2 * (M : ℝ) + 1) * Λ)) =
      ((m : ℝ) / (2 * (M : ℝ) + 1)) * (2 * Real.pi / Λ) := by field_simp
  rw [hrew]
  have hfrac : (m : ℝ) / (2 * (M : ℝ) + 1) < 1 := (div_lt_one hN).mpr hm_lt
  have hpi : 0 < 2 * Real.pi / Λ := by positivity
  nlinarith

/-- Product of $\tau_m$ with one fundamental period $\Lambda$ when $\Lambda \neq 0$. -/
theorem floquetFreq_mul_period {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0) (m : ℤ) :
    floquetFreq M Λ m * Λ = (m : ℝ) * (2 * Real.pi / (2 * M + 1 : ℝ)) := by
  rw [floquetFreq_apply]
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Product of $\tau_m$ with the multiple period $(2M + 1)\Lambda$ equals $2\pi m$. -/
theorem floquetFreq_mul_multiPeriod {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0) (m : ℤ) :
    floquetFreq M Λ m * (((2 * M + 1 : ℕ) : ℝ) * Λ) = (m : ℝ) * (2 * Real.pi) := by
  rw [floquetFreq_apply]; have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

private lemma card_Icc_neg_self (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]; omega

private lemma dvd_iff_eq_zero_of_abs_le {M : ℕ} {k : ℤ}
    (hk1 : -(2 * (M : ℤ)) ≤ k) (hk2 : k ≤ 2 * (M : ℤ)) :
    (2 * (M : ℤ) + 1) ∣ k ↔ k = 0 := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ h ▸ dvd_zero _⟩
  have hq0 : q = 0 := by nlinarith
  simp [hq, hq0]

private lemma exp_neg_I_floquetFreq_mul_eq_zpow {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0) (m k : ℤ) :
    Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) * (((k : ℝ) : ℂ) * (Λ : ℂ))))) =
      (Complex.exp (-(Complex.I *
        (((k : ℝ) * (2 * Real.pi / (2 * M + 1 : ℝ)) : ℝ) : ℂ)))) ^ m := by
  rw [← Complex.exp_intCast_mul]; congr 1
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  have hreal : floquetFreq M Λ m * ((k : ℝ) * Λ) =
      (m : ℝ) * ((k : ℝ) * (2 * Real.pi / (2 * (M : ℝ) + 1))) := by
    rw [floquetFreq_apply]; field_simp
  have hcast : (floquetFreq M Λ m : ℂ) * (((k : ℝ) : ℂ) * (Λ : ℂ)) =
      (m : ℂ) * (((k : ℝ) * (2 * Real.pi / (2 * (M : ℝ) + 1)) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcast]; ring

private lemma sum_Icc_neg_self_zpow (M : ℕ) {ω : ℂ} (hω : ω ≠ 0) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ω ^ m =
      ω ^ (-(M : ℤ)) * ∑ j ∈ Finset.range (2 * M + 1), ω ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ (m + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨(j : ℤ) - (M : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro m hm; simp only [Finset.mem_Icc] at hm
    rw [← zpow_natCast, ← zpow_add₀ hω]; congr 1; omega

/-- Exact discrete character orthogonality over the symmetric frequency window $\{-M, \dots, M\}$:
for $\Lambda \neq 0$ and $k \in \mathbb{Z}$, $\sum_{m = -M}^{M} e^{-i \tau_m k \Lambda}$ equals
$2M + 1$ when $(2M + 1) \mid k$ and $0$ otherwise. -/
theorem sum_exp_neg_floquetFreq_mul {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0) (k : ℤ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Complex.exp (-(Complex.I * (floquetFreq M Λ m * ((k : ℝ) * Λ)))) =
      if (2 * (M : ℤ) + 1) ∣ k then ((2 * M + 1 : ℕ) : ℂ) else 0 := by
  have hN_ne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  by_cases hdiv : (2 * (M : ℤ) + 1) ∣ k
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨q, rfl⟩
    have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (-(Complex.I *
            (floquetFreq M Λ m * ((((2 * (M : ℤ) + 1) * q : ℤ) : ℝ) * Λ)))) = 1 := by
      intro m _
      have hreal : floquetFreq M Λ m * ((((2 * (M : ℤ) + 1) * q : ℤ) : ℝ) * Λ) =
          ((m * q : ℤ) : ℝ) * (2 * Real.pi) := by rw [floquetFreq_apply]; push_cast; field_simp
      have hcast : (floquetFreq M Λ m : ℂ) *
            (((((2 * (M : ℤ) + 1) * q : ℤ) : ℝ) : ℂ) * (Λ : ℂ)) =
          ((m * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast hreal
      have hexp : -(Complex.I * ((floquetFreq M Λ m : ℂ) *
            (((((2 * (M : ℤ) + 1) * q : ℤ) : ℝ) : ℂ) * (Λ : ℂ)))) =
          ((-(m * q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [hcast]; push_cast; ring
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I (-(m * q))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_Icc_neg_self, nsmul_eq_mul, mul_one]
  · simp only [hdiv, ↓reduceIte]
    set θ : ℝ := (k : ℝ) * (2 * Real.pi / (2 * (M : ℝ) + 1))
    set ω : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
    rw [Finset.sum_congr rfl fun m _ ↦ exp_neg_I_floquetFreq_mul_eq_zpow hΛ m k,
      sum_Icc_neg_self_zpow M (Complex.exp_ne_zero _)]
    have hω_ne_one : ω ≠ 1 := by
      intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
      have hcast_eq : ((-θ : ℝ) : ℂ) * Complex.I =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        calc
          ((-θ : ℝ) : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by push_cast; ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hθ : -θ = (n : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hcast_eq)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hdiv_r : -((k : ℝ) / (2 * (M : ℝ) + 1)) = (n : ℝ) := by
        apply mul_right_cancel₀ hpi
        have hθ' : θ = ((k : ℝ) / (2 * (M : ℝ) + 1)) * (2 * Real.pi) := by dsimp only [θ]; ring
        linarith
      have hint_r : (k : ℝ) = (((2 * (M : ℤ) + 1) * (-n) : ℤ) : ℝ) := by
        have h2' : (k : ℝ) = -(n : ℝ) * (2 * (M : ℝ) + 1) := (div_eq_iff hN_ne).mp (by linarith)
        push_cast; linarith
      exact hdiv ⟨-n, by exact_mod_cast hint_r⟩
    have hω_pow : ω ^ (2 * M + 1) = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hreal : ((2 * M + 1 : ℕ) : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
        dsimp only [θ]; push_cast; field_simp
      have hcast : ((2 * M + 1 : ℕ) : ℂ) * (θ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
        exact_mod_cast hreal
      have hexp : ((2 * M + 1 : ℕ) : ℂ) * (-(Complex.I * (θ : ℂ))) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : ((2 * M + 1 : ℕ) : ℂ) * (-(Complex.I * (θ : ℂ))) =
            -(Complex.I * (((2 * M + 1 : ℕ) : ℂ) * (θ : ℂ))) := by ring
        rw [h1, hcast]; push_cast; ring
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hgeom : ∑ j ∈ Finset.range (2 * M + 1), ω ^ j = 0 := by
      have hmul := geom_sum_mul ω (2 * M + 1)
      rw [hω_pow, sub_self] at hmul
      exact mul_right_cancel₀ (sub_ne_zero.mpr hω_ne_one) (by simpa using hmul)
    rw [hgeom, mul_zero]

/-- Dual discrete character orthogonality on the symmetric spatial-shift window $\{-M, \dots, M\}$:
for $\Lambda \neq 0$ and $m_1, m_2 \in \{-M, \dots, M\}$,
$\sum_{k = -M}^{M} e^{i (\tau_{m_1} - \tau_{m_2}) k \Lambda}$ equals $2M + 1$ if $m_1 = m_2$ and
$0$ otherwise. -/
theorem sum_exp_sub_floquetFreq_mul {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    {m₁ m₂ : ℤ} (hm₁ : m₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hm₂ : m₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Complex.exp (Complex.I * ((floquetFreq M Λ m₁ - floquetFreq M Λ m₂) * ((k : ℝ) * Λ))) =
      if m₁ = m₂ then ((2 * M + 1 : ℕ) : ℂ) else 0 := by
  have hcongr :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (Complex.I * ((floquetFreq M Λ m₁ - floquetFreq M Λ m₂) * ((k : ℝ) * Λ))) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * (floquetFreq M Λ k * (((m₂ - m₁ : ℤ) : ℝ) * Λ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    have hreal : (floquetFreq M Λ m₁ - floquetFreq M Λ m₂) * ((k : ℝ) * Λ) =
        -(floquetFreq M Λ k * (((m₂ - m₁ : ℤ) : ℝ) * Λ)) := by
      simp only [floquetFreq_apply, Int.cast_sub]; ring
    have hcast :
        ((floquetFreq M Λ m₁ : ℂ) - (floquetFreq M Λ m₂ : ℂ)) * (((k : ℝ) : ℂ) * (Λ : ℂ)) =
          -((floquetFreq M Λ k : ℂ) * ((((m₂ - m₁ : ℤ) : ℝ) : ℂ) * (Λ : ℂ))) := by
      exact_mod_cast hreal
    rw [hcast]; ring
  rw [hcongr, sum_exp_neg_floquetFreq_mul hΛ (m₂ - m₁)]
  simp only [Finset.mem_Icc] at hm₁ hm₂
  have hdiv : (2 * (M : ℤ) + 1) ∣ (m₂ - m₁) ↔ m₁ = m₂ := by
    rw [dvd_iff_eq_zero_of_abs_le (by omega) (by omega), sub_eq_zero, eq_comm]
  simp only [hdiv]

end Quasimomenta

/-! ### Floquet–Bloch Analysis, Synthesis, Periodicity, Parity, and Inversion -/

section Operators

variable {α : Type*}

/-- The discrete Floquet–Bloch analysis operator $\mathcal{M}$:
$(\mathcal{M}v)(m, x, y) = \sum_{k = -M}^{M} e^{-i \tau_m (x + k\Lambda)}\,v(x + k\Lambda, y)$.
-/
def floquetMode (M : ℕ) (Λ : ℝ) (v : ℝ → α → ℂ) (m : ℤ) (x : ℝ) (y : α) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
      v (x + (k : ℝ) * Λ) y

/-- Function-level definitional formula for `Fourier.floquetMode`. -/
theorem floquetMode_def (M : ℕ) (Λ : ℝ) (v : ℝ → α → ℂ) :
    floquetMode M Λ v = fun (m : ℤ) (x : ℝ) (y : α) ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
          v (x + (k : ℝ) * Λ) y := by
  ext m x y; unfold floquetMode; rfl

/-- Pointwise evaluation formula for `Fourier.floquetMode`. -/
@[simp, grind =]
theorem floquetMode_apply (M : ℕ) (Λ : ℝ) (v : ℝ → α → ℂ) (m : ℤ) (x : ℝ) (y : α) :
    floquetMode M Λ v m x y =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
          v (x + (k : ℝ) * Λ) y := by
  unfold floquetMode; rfl

/-- The discrete Floquet–Bloch synthesis operator $\mathcal{N}$:
$(\mathcal{N}V)(x, y) = \sum_{m = -M}^{M} e^{i \tau_m x}\,V(m, x, y)$. -/
def floquetSynth (M : ℕ) (Λ : ℝ) (V : ℤ → ℝ → α → ℂ) (x : ℝ) (y : α) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    Complex.exp (Complex.I * (floquetFreq M Λ m * x)) * V m x y

/-- Function-level definitional formula for `Fourier.floquetSynth`. -/
theorem floquetSynth_def (M : ℕ) (Λ : ℝ) (V : ℤ → ℝ → α → ℂ) :
    floquetSynth M Λ V = fun (x : ℝ) (y : α) ↦
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (Complex.I * (floquetFreq M Λ m * x)) * V m x y := by
  ext x y; unfold floquetSynth; rfl

/-- Pointwise evaluation formula for `Fourier.floquetSynth`. -/
@[simp, grind =]
theorem floquetSynth_apply (M : ℕ) (Λ : ℝ) (V : ℤ → ℝ → α → ℂ) (x : ℝ) (y : α) :
    floquetSynth M Λ V x y =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (Complex.I * (floquetFreq M Λ m * x)) * V m x y := by
  unfold floquetSynth; rfl

@[simp] theorem floquetMode_zero (M : ℕ) (Λ : ℝ) : floquetMode M Λ (0 : ℝ → α → ℂ) = 0 := by
  ext m x y; simp

@[simp] theorem floquetMode_add (M : ℕ) (Λ : ℝ) (v w : ℝ → α → ℂ) :
    floquetMode M Λ (v + w) = floquetMode M Λ v + floquetMode M Λ w := by
  ext m x y; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem floquetMode_sub (M : ℕ) (Λ : ℝ) (v w : ℝ → α → ℂ) :
    floquetMode M Λ (v - w) = floquetMode M Λ v - floquetMode M Λ w := by
  ext m x y; simp [mul_sub, Finset.sum_sub_distrib]

@[simp] theorem floquetMode_neg (M : ℕ) (Λ : ℝ) (v : ℝ → α → ℂ) :
    floquetMode M Λ (-v) = -floquetMode M Λ v := by
  ext m x y; simp [Finset.sum_neg_distrib]

@[simp] theorem floquetMode_smul (M : ℕ) (Λ : ℝ) (c : ℂ) (v : ℝ → α → ℂ) :
    floquetMode M Λ (c • v) = c • floquetMode M Λ v := by
  ext m x y; simp only [floquetMode_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem floquetSynth_zero (M : ℕ) (Λ : ℝ) :
    floquetSynth M Λ (0 : ℤ → ℝ → α → ℂ) = 0 := by ext x y; simp

@[simp] theorem floquetSynth_add (M : ℕ) (Λ : ℝ) (V W : ℤ → ℝ → α → ℂ) :
    floquetSynth M Λ (V + W) = floquetSynth M Λ V + floquetSynth M Λ W := by
  ext x y; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem floquetSynth_sub (M : ℕ) (Λ : ℝ) (V W : ℤ → ℝ → α → ℂ) :
    floquetSynth M Λ (V - W) = floquetSynth M Λ V - floquetSynth M Λ W := by
  ext x y; simp [mul_sub, Finset.sum_sub_distrib]

@[simp] theorem floquetSynth_neg (M : ℕ) (Λ : ℝ) (V : ℤ → ℝ → α → ℂ) :
    floquetSynth M Λ (-V) = -floquetSynth M Λ V := by
  ext x y; simp [Finset.sum_neg_distrib]

@[simp] theorem floquetSynth_smul (M : ℕ) (Λ : ℝ) (c : ℂ) (V : ℤ → ℝ → α → ℂ) :
    floquetSynth M Λ (c • V) = c • floquetSynth M Λ V := by
  ext x y; simp only [floquetSynth_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact $\Lambda$-periodicity of every Floquet–Bloch mode for $(2M+1)\Lambda$-periodic $v$. -/
theorem floquetMode_add_period {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hΛ : Λ ≠ 0) (hv : ∀ x y, v (x + ((2 * M + 1 : ℕ) : ℝ) * Λ) y = v x y)
    (m : ℤ) (x : ℝ) (y : α) :
    floquetMode M Λ v m (x + Λ) y = floquetMode M Λ v m x y := by
  simp only [floquetMode_apply]
  refine Finset.sum_bij (fun k _ ↦ if k = (M : ℤ) then -(M : ℤ) else k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega
  · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; split_ifs at heq <;> omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    by_cases hjm : j = -(M : ℤ)
    · exact ⟨(M : ℤ), by simp only [Finset.mem_Icc]; omega, by simp [hjm]⟩
    · exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by simp [show j - 1 ≠ (M : ℤ) by omega]⟩
  · intro k hk; simp only [Finset.mem_Icc] at hk
    split_ifs with hkm
    · subst hkm
      have hx : x + Λ + (((M : ℤ) : ℝ) * Λ) =
          (x + (((-(M : ℤ) : ℤ) : ℝ) * Λ)) + ((2 * M + 1 : ℕ) : ℝ) * Λ := by push_cast; ring
      rw [hx, hv]; congr 1
      have hmul := floquetFreq_mul_multiPeriod (M := M) hΛ m
      have hreal : floquetFreq M Λ m * ((x + Λ) + ((M : ℤ) : ℝ) * Λ) =
          floquetFreq M Λ m * (x + ((-(M : ℤ) : ℤ) : ℝ) * Λ) + (m : ℝ) * (2 * Real.pi) := by
        rw [hx, mul_add, hmul]
      have hcast :
          (floquetFreq M Λ m : ℂ) * (((x + Λ : ℝ) : ℂ) + (((M : ℤ) : ℝ) : ℂ) * (Λ : ℂ)) =
            (floquetFreq M Λ m : ℂ) * ((x : ℂ) + (((-(M : ℤ) : ℤ) : ℝ) : ℂ) * (Λ : ℂ)) +
              (m : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast hreal
      have hphase :
          -(Complex.I * ((floquetFreq M Λ m : ℂ) *
              (((x + Λ : ℝ) : ℂ) + (((M : ℤ) : ℝ) : ℂ) * (Λ : ℂ)))) =
            -(Complex.I * ((floquetFreq M Λ m : ℂ) *
                ((x : ℂ) + (((-(M : ℤ) : ℤ) : ℝ) : ℂ) * (Λ : ℂ)))) +
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [hcast]; push_cast; ring
      rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have hx : x + Λ + (k : ℝ) * Λ = x + ((k + 1 : ℤ) : ℝ) * Λ := by push_cast; ring
      have hxc : ((x + Λ : ℝ) : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ) =
          (x : ℂ) + (((k + 1 : ℤ) : ℝ) : ℂ) * (Λ : ℂ) := by exact_mod_cast hx
      rw [hx, hxc]

/-- Integer-multiple $\Lambda$-periodicity of every Floquet–Bloch mode. -/
theorem floquetMode_add_int_mul_period {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hΛ : Λ ≠ 0) (hv : ∀ x y, v (x + ((2 * M + 1 : ℕ) : ℝ) * Λ) y = v x y)
    (m n : ℤ) (x : ℝ) (y : α) :
    floquetMode M Λ v m (x + (n : ℝ) * Λ) y = floquetMode M Λ v m x y := by
  have hper : Function.Periodic (fun t ↦ floquetMode M Λ v m t y) Λ :=
    fun t ↦ floquetMode_add_period hΛ hv m t y
  simpa [mul_comm] using hper.int_mul n x

/-- Exact $(2M+1)\Lambda$-periodicity of Floquet–Bloch synthesis of $\Lambda$-periodic modes. -/
theorem floquetSynth_add_multiPeriod {M : ℕ} {Λ : ℝ} {V : ℤ → ℝ → α → ℂ}
    (hΛ : Λ ≠ 0)
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x y, V m (x + Λ) y = V m x y)
    (x : ℝ) (y : α) :
    floquetSynth M Λ V (x + ((2 * M + 1 : ℕ) : ℝ) * Λ) y = floquetSynth M Λ V x y := by
  simp only [floquetSynth_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hper : Function.Periodic (fun t ↦ V m t y) Λ := fun t ↦ hV m hm t y
  have hVm : V m (x + ((2 * M + 1 : ℕ) : ℝ) * Λ) y = V m x y := by
    simpa [mul_comm] using hper.nat_mul (2 * M + 1) x
  rw [hVm]; congr 1
  have hmul := floquetFreq_mul_multiPeriod (M := M) hΛ m
  have hreal : floquetFreq M Λ m * (x + ((2 * M + 1 : ℕ) : ℝ) * Λ) =
      floquetFreq M Λ m * x + (m : ℝ) * (2 * Real.pi) := by rw [mul_add, hmul]
  have hcast : (floquetFreq M Λ m : ℂ) * ((x + ((2 * M + 1 : ℕ) : ℝ) * Λ : ℝ) : ℂ) =
      (floquetFreq M Λ m : ℂ) * (x : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast hreal
  have hphase :
      Complex.I * ((floquetFreq M Λ m : ℂ) * ((x + ((2 * M + 1 : ℕ) : ℝ) * Λ : ℝ) : ℂ)) =
        Complex.I * ((floquetFreq M Λ m : ℂ) * (x : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact parity symmetry of Floquet–Bloch modes for even functions:
$(\mathcal{M}v)(m, -x, y) = (\mathcal{M}v)(-m, x, y)$. -/
theorem floquetMode_neg_of_even {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hv : ∀ x y, v (-x) y = v x y) (m : ℤ) (x : ℝ) (y : α) :
    floquetMode M Λ v m (-x) y = floquetMode M Λ v (-m) x y := by
  simp only [floquetMode_apply]
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩
  · intro k _
    have harg : -x + (k : ℝ) * Λ = -(x + ((-k : ℤ) : ℝ) * Λ) := by push_cast; ring
    rw [harg, hv]; congr 2; rw [floquetFreq_neg]; push_cast; ring

/-- The zeroth Floquet–Bloch mode of an even function is even in $x$. -/
theorem floquetMode_zero_even {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hv : ∀ x y, v (-x) y = v x y) (x : ℝ) (y : α) :
    floquetMode M Λ v 0 (-x) y = floquetMode M Λ v 0 x y := by
  simpa using floquetMode_neg_of_even (M := M) (Λ := Λ) hv 0 x y

/-- Exact parity antisymmetry of Floquet–Bloch modes for odd functions:
$(\mathcal{M}v)(m, -x, y) = -(\mathcal{M}v)(-m, x, y)$. -/
theorem floquetMode_neg_of_odd {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hv : ∀ x y, v (-x) y = -v x y) (m : ℤ) (x : ℝ) (y : α) :
    floquetMode M Λ v m (-x) y = -floquetMode M Λ v (-m) x y := by
  simp only [floquetMode_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩
  · intro k _
    have harg : -x + (k : ℝ) * Λ = -(x + ((-k : ℤ) : ℝ) * Λ) := by push_cast; ring
    rw [harg, hv, mul_neg]; congr 3; rw [floquetFreq_neg]; push_cast; ring

/-- The zeroth Floquet–Bloch mode of an odd function is odd in $x$. -/
theorem floquetMode_zero_odd {M : ℕ} {Λ : ℝ} {v : ℝ → α → ℂ}
    (hv : ∀ x y, v (-x) y = -v x y) (x : ℝ) (y : α) :
    floquetMode M Λ v 0 (-x) y = -floquetMode M Λ v 0 x y := by
  simpa using floquetMode_neg_of_odd (M := M) (Λ := Λ) hv 0 x y

/-- Evenness of Floquet–Bloch synthesis under mode-reflection symmetry
$V(m, -x, y) = V(-m, x, y)$. -/
theorem floquetSynth_neg_of_symm {M : ℕ} {Λ : ℝ} {V : ℤ → ℝ → α → ℂ}
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x y, V m (-x) y = V (-m) x y)
    (x : ℝ) (y : α) :
    floquetSynth M Λ V (-x) y = floquetSynth M Λ V x y := by
  simp only [floquetSynth_apply]
  refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩
  · intro m hm; rw [hV m hm x y]; congr 2; rw [floquetFreq_neg]; push_cast; ring

/-- Exact left algebraic inversion: $(\mathcal{N}(\mathcal{M}v))(x, y) = (2M + 1)\,v(x, y)$. -/
theorem floquetSynth_floquetMode {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (v : ℝ → α → ℂ) (x : ℝ) (y : α) :
    floquetSynth M Λ (floquetMode M Λ v) x y = ((2 * M + 1 : ℕ) : ℂ) * v x y := by
  simp only [floquetSynth_apply, floquetMode_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner :
      ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (Complex.I * (floquetFreq M Λ m * x)) *
            (Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
              v (x + (k : ℝ) * Λ) y) =
          (if k = 0 then ((2 * M + 1 : ℕ) : ℂ) else 0) * v (x + (k : ℝ) * Λ) y := by
    intro k hk
    have hfactor :
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (Complex.I * (floquetFreq M Λ m * x)) *
            (Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
              v (x + (k : ℝ) * Λ) y) =
          (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            Complex.exp (-(Complex.I * (floquetFreq M Λ m * ((k : ℝ) * Λ))))) *
            v (x + (k : ℝ) * Λ) y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfactor, sum_exp_neg_floquetFreq_mul hΛ k]
    simp only [Finset.mem_Icc] at hk
    have hdiv : (2 * (M : ℤ) + 1) ∣ k ↔ k = 0 :=
      dvd_iff_eq_zero_of_abs_le (by omega) (by omega)
    simp only [hdiv]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro k _ hk0; simp [hk0]
  · intro hnot; exact absurd (by simp only [Finset.mem_Icc]; omega) hnot

/-- Exact right algebraic inversion on $\Lambda$-periodic modes:
$(\mathcal{M}(\mathcal{N}V))(m, x, y) = (2M + 1)\,V(m, x, y)$ for $|m| \le M$. -/
theorem floquetMode_floquetSynth {M : ℕ} {Λ : ℝ} {V : ℤ → ℝ → α → ℂ} {y : α}
    (hΛ : Λ ≠ 0)
    (hV : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x, V n (x + Λ) y = V n x y)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) (x : ℝ) :
    floquetMode M Λ (floquetSynth M Λ V) m x y = ((2 * M + 1 : ℕ) : ℂ) * V m x y := by
  simp only [floquetMode_apply, floquetSynth_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner :
      ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
            (Complex.exp (Complex.I * (floquetFreq M Λ n * ((x + (k : ℝ) * Λ : ℝ) : ℂ))) *
              V n (x + (k : ℝ) * Λ) y) =
          (if n = m then ((2 * M + 1 : ℕ) : ℂ) else 0) *
            (Complex.exp (Complex.I * ((floquetFreq M Λ n - floquetFreq M Λ m) * x)) *
              V n x y) := by
    intro n hn
    have hper : Function.Periodic (fun t ↦ V n t y) Λ := fun t ↦ hV n hn t
    have hfactor :
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
            (Complex.exp (Complex.I * (floquetFreq M Λ n * ((x + (k : ℝ) * Λ : ℝ) : ℂ))) *
              V n (x + (k : ℝ) * Λ) y) =
          (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            Complex.exp (Complex.I *
              ((floquetFreq M Λ n - floquetFreq M Λ m) * ((k : ℝ) * Λ)))) *
            (Complex.exp (Complex.I * ((floquetFreq M Λ n - floquetFreq M Λ m) * x)) *
              V n x y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hVnk : V n (x + (k : ℝ) * Λ) y = V n x y := by
        simpa [mul_comm] using hper.int_mul k x
      rw [hVnk]
      have hexp :
          Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
              Complex.exp (Complex.I * (floquetFreq M Λ n * ((x + (k : ℝ) * Λ : ℝ) : ℂ))) =
            Complex.exp (Complex.I *
              ((floquetFreq M Λ n - floquetFreq M Λ m) * ((k : ℝ) * Λ))) *
              Complex.exp (Complex.I * ((floquetFreq M Λ n - floquetFreq M Λ m) * x)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc
        Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
            (Complex.exp (Complex.I * (floquetFreq M Λ n * ((x + (k : ℝ) * Λ : ℝ) : ℂ))) *
              V n x y)
            = (Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
                Complex.exp (Complex.I * (floquetFreq M Λ n * ((x + (k : ℝ) * Λ : ℝ) : ℂ)))) *
                V n x y := by ring
        _ = _ := by rw [hexp]; ring
    rw [hfactor, sum_exp_sub_floquetFreq_mul hΛ hn hm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single m]
  · simp
  · intro n _ hnm; simp [hnm]
  · intro hnot; exact absurd hm hnot

/-- Mode-wise decoupling uniqueness: if $\Lambda \neq 0$, each mode $V(m, \cdot, y)$ ($|m| \le M$)
is $\Lambda$-periodic, and $(\mathcal{N}V)(\cdot, y) \equiv 0$, then every mode vanishes. -/
theorem eq_zero_of_floquetSynth_eq_zero {M : ℕ} {Λ : ℝ} {V : ℤ → ℝ → α → ℂ} {y : α}
    (hΛ : Λ ≠ 0)
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x, V m (x + Λ) y = V m x y)
    (h0 : ∀ x, floquetSynth M Λ V x y = 0) :
    ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x, V m x y = 0 := by
  intro m hm x
  have hinv := floquetMode_floquetSynth hΛ hV hm x
  have hmode0 : floquetMode M Λ (floquetSynth M Λ V) m x y = 0 := by
    rw [floquetMode_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by rw [h0, mul_zero]
  rw [hmode0] at hinv
  have hN : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * M))
  exact (mul_eq_zero.mp hinv.symm).resolve_left hN

end Operators

/-! ### Pointwise, One-Dimensional, and Two-Dimensional Parseval Identities -/

section Parseval

variable {α : Type*}

/-- Exact pointwise sum-of-squares Parseval identity for Floquet–Bloch analysis. -/
theorem sum_norm_sq_floquetMode {M : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (v : ℝ → α → ℂ) (x : ℝ) (y : α) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖floquetMode M Λ v m x y‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖v (x + (k : ℝ) * Λ) y‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * conj z := fun z ↦ by rw [Complex.mul_conj']
  simp_rw [hnorm_sq, floquetMode_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ k₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k₁ : ℝ) * Λ)))) *
              v (x + (k₁ : ℝ) * Λ) y *
              (conj (Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k₂ : ℝ) * Λ))))) *
                conj (v (x + (k₂ : ℝ) * Λ) y)) =
        ∑ k₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              Complex.exp (-(Complex.I * (floquetFreq M Λ m * (((k₁ - k₂ : ℤ) : ℝ) * Λ))))) *
              (v (x + (k₁ : ℝ) * Λ) y * conj (v (x + (k₂ : ℝ) * Λ) y)) := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Complex.exp_conj]
    have hconj :
        conj (-(Complex.I * ((floquetFreq M Λ m : ℂ) * ((x : ℂ) + ((k₂ : ℝ) : ℂ) * (Λ : ℂ))))) =
          Complex.I * ((floquetFreq M Λ m : ℂ) * ((x : ℂ) + ((k₂ : ℝ) : ℂ) * (Λ : ℂ))) := by
      simp only [map_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hconj]
    have hexp :
        Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((x : ℂ) + ((k₁ : ℝ) : ℂ) * (Λ : ℂ))))) *
          Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((x : ℂ) + ((k₂ : ℝ) : ℂ) * (Λ : ℂ)))) =
          Complex.exp (-(Complex.I * (floquetFreq M Λ m * (((k₁ - k₂ : ℤ) : ℝ) * Λ)))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((x : ℂ) + ((k₁ : ℝ) : ℂ) * (Λ : ℂ))))) * v (x + (k₁ : ℝ) * Λ) y *
          (Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((x : ℂ) + ((k₂ : ℝ) : ℂ) * (Λ : ℂ)))) * conj (v (x + (k₂ : ℝ) * Λ) y))
          = (Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
                ((x : ℂ) + ((k₁ : ℝ) : ℂ) * (Λ : ℂ))))) *
              Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) *
                ((x : ℂ) + ((k₂ : ℝ) : ℂ) * (Λ : ℂ))))) *
              (v (x + (k₁ : ℝ) * Λ) y * conj (v (x + (k₂ : ℝ) * Λ) y)) := by ring
      _ = _ := by rw [hexp]
  rw [hswap]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hdiag :
      ∀ k₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * (floquetFreq M Λ m * (((k₁ - k₂ : ℤ) : ℝ) * Λ))))) *
          (v (x + (k₁ : ℝ) * Λ) y * conj (v (x + (k₂ : ℝ) * Λ) y)) =
        (if k₂ = k₁ then ((2 * M + 1 : ℕ) : ℂ) else 0) *
          (v (x + (k₁ : ℝ) * Λ) y * conj (v (x + (k₂ : ℝ) * Λ) y)) := by
    intro k₂ hk₂; rw [sum_exp_neg_floquetFreq_mul hΛ (k₁ - k₂)]
    simp only [Finset.mem_Icc] at hk₁ hk₂
    have hdiv : (2 * (M : ℤ) + 1) ∣ (k₁ - k₂) ↔ k₂ = k₁ := by
      rw [dvd_iff_eq_zero_of_abs_le (by omega) (by omega), sub_eq_zero, eq_comm]
    simp only [hdiv]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_eq_single k₁]
  · simp
  · intro k₂ _ hk₂; simp [hk₂]
  · intro hnot; exact absurd hk₁ hnot

/-- Exact pointwise sum-of-squares Parseval identity for Floquet–Bloch synthesis. -/
theorem sum_norm_sq_floquetSynth {M : ℕ} {Λ : ℝ} {V : ℤ → ℝ → α → ℂ} {y : α}
    (hΛ : Λ ≠ 0)
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x, V m (x + Λ) y = V m x y)
    (x : ℝ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖floquetSynth M Λ V (x + (k : ℝ) * Λ) y‖ ^ 2 =
      (2 * M + 1 : ℝ) * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖V m x y‖ ^ 2 := by
  have hL := sum_norm_sq_floquetMode (M := M) hΛ (floquetSynth M Λ V) x y
  have hmode :
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖floquetMode M Λ (floquetSynth M Λ V) m x y‖ ^ 2 =
        (2 * M + 1 : ℝ) ^ 2 * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖V m x y‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [floquetMode_floquetSynth hΛ hV hm x, norm_mul, mul_pow]
    have hN : ‖((2 * M + 1 : ℕ) : ℂ)‖ = (2 * (M : ℝ) + 1) := by
      rw [Complex.norm_natCast]; push_cast; ring
    rw [hN]
  rw [hmode] at hL
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  nlinarith

private lemma sum_intervalIntegral_shifted_cells {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∫ x in (-Λ / 2)..(Λ / 2), f (x + (k : ℝ) * Λ) =
      ∫ x in ((-(M : ℝ) - 1 / 2) * Λ)..(((M : ℝ) + 1 / 2) * Λ), f x := by
  have hshift : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ x in (-Λ / 2)..(Λ / 2), f (x + (k : ℝ) * Λ) =
        ∫ x in (((k : ℝ) - 1 / 2) * Λ)..(((k : ℝ) + 1 / 2) * Λ), f x := by
    intro k _; rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> ring
  rw [Finset.sum_congr rfl hshift]
  let pt : ℕ → ℝ := fun j ↦ (((j : ℝ) - (M : ℝ)) - 1 / 2) * Λ
  have hreindex :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∫ x in (((k : ℝ) - 1 / 2) * Λ)..(((k : ℝ) + 1 / 2) * Λ), f x =
        ∑ j ∈ Finset.range (2 * M + 1), ∫ x in pt j..pt (j + 1), f x := by
    refine Finset.sum_bij (fun k _ ↦ (k + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - (M : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      have hk_eq : (((k + (M : ℤ)).toNat : ℕ) : ℝ) - (M : ℝ) = (k : ℝ) := by
        have h1 : ((k + (M : ℤ)).toNat : ℤ) = k + (M : ℤ) := by omega
        have h2 : (((k + (M : ℤ)).toNat : ℕ) : ℝ) = (k : ℝ) + (M : ℝ) := by exact_mod_cast h1
        linarith
      simp only [pt, Nat.cast_add, Nat.cast_one]
      have ha : ((k : ℝ) - 1 / 2) * Λ =
          ((((k + (M : ℤ)).toNat : ℕ) : ℝ) - (M : ℝ) - 1 / 2) * Λ := by rw [hk_eq]
      have hb : ((k : ℝ) + 1 / 2) * Λ =
          ((((k + (M : ℤ)).toNat : ℕ) : ℝ) + 1 - (M : ℝ) - 1 / 2) * Λ := by
        have h' : (k : ℝ) + 1 / 2 = (((k + (M : ℤ)).toNat : ℕ) : ℝ) + 1 - (M : ℝ) - 1 / 2 := by
          linarith
        rw [h']
      rw [ha, hb]
  rw [hreindex]
  have hadj : ∀ j < 2 * M + 1, IntervalIntegrable f volume (pt j) (pt (j + 1)) := by
    intro j hj
    have hj_le : (j : ℝ) + 1 ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hj
    have hlo : (-(M : ℝ) - 1 / 2) * Λ ≤ pt j := by
      simp only [pt]; have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith
    have hhi : pt (j + 1) ≤ ((M : ℝ) + 1 / 2) * Λ := by
      simp only [pt, Nat.cast_add, Nat.cast_one]; nlinarith
    have hord : pt j ≤ pt (j + 1) := by simp only [pt, Nat.cast_add, Nat.cast_one]; nlinarith
    have hsub : Set.uIcc (pt j) (pt (j + 1)) ⊆
        Set.uIcc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) := by
      rw [Set.uIcc_of_le hord, Set.uIcc_of_le (by nlinarith)]
      exact Set.Icc_subset_Icc hlo hhi
    exact hf.mono_set hsub
  rw [intervalIntegral.sum_integral_adjacent_intervals hadj]
  simp only [pt, Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  congr 1 <;> ring

private lemma aestronglyMeasurable_floquetMode_Ioc {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {v : ℝ → α → ℂ} {y : α}
    (hv : AEStronglyMeasurable (fun x ↦ v x y)
      (volume.restrict (Set.Ioc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ))))
    (m : ℤ) :
    AEStronglyMeasurable (fun x ↦ floquetMode M Λ v m x y)
      (volume.restrict (Set.Ioc (-Λ / 2) (Λ / 2))) := by
  have heq : (fun x : ℝ ↦ floquetMode M Λ v m x y) =
      fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((x : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ))))) * v (x + (k : ℝ) * Λ) y := by
    ext x; exact floquetMode_apply M Λ v m x y
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  have hexp : Continuous fun x : ℝ ↦
      Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
        ((x : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ))))) := by fun_prop
  refine hexp.aestronglyMeasurable.mul ?_
  simp only [Finset.mem_Icc] at hk
  have hk1 : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
  have hsub : Set.Ioc (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ⊆
      Set.Ioc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) :=
    Set.Ioc_subset_Ioc (by nlinarith) (by nlinarith)
  have hvk := hv.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (k : ℝ) * Λ)
      (volume.restrict (Set.Ioc (-Λ / 2) (Λ / 2)))
      (volume.restrict (Set.Ioc (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ))) := by
    have hpre : (fun x : ℝ ↦ x + (k : ℝ) * Λ) ⁻¹'
        Set.Ioc (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) = Set.Ioc (-Λ / 2) (Λ / 2) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_add_right volume ((k : ℝ) * Λ)).restrict_preimage measurableSet_Ioc
  exact hvk.comp_measurePreserving hmp

/-- One-dimensional interval $L^2$ Parseval identity for Floquet–Bloch modes. -/
theorem sum_intervalIntegral_norm_sq_floquetMode {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {v : ℝ → α → ℂ} {y : α}
    (hv : MemLp (fun x ↦ v x y) 2
      (volume.restrict (Set.Ioc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ)))) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ x in (-Λ / 2)..(Λ / 2), ‖floquetMode M Λ v m x y‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∫ x in ((-(M : ℝ) - 1 / 2) * Λ)..(((M : ℝ) + 1 / 2) * Λ), ‖v x y‖ ^ 2 := by
  have hle_big : (-(M : ℝ) - 1 / 2) * Λ ≤ ((M : ℝ) + 1 / 2) * Λ := by nlinarith
  have hle_small : -Λ / 2 ≤ Λ / 2 := by linarith
  have hv_int_big : IntervalIntegrable (fun x ↦ ‖v x y‖ ^ 2) volume
      ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_big]
    exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hv_shift_int : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntervalIntegrable (fun x ↦ ‖v (x + (k : ℝ) * Λ) y‖ ^ 2) volume (-Λ / 2) (Λ / 2) := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    have hk1 : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
    have hsub : Set.uIcc (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ⊆
        Set.uIcc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) := by
      rw [Set.uIcc_of_le (by nlinarith), Set.uIcc_of_le hle_big]
      exact Set.Icc_subset_Icc (by nlinarith) (by nlinarith)
    have hcomp := (hv_int_big.mono_set hsub).comp_add_right ((k : ℝ) * Λ)
    convert hcomp using 1 <;> ring
  have hrhs_int : IntervalIntegrable
      (fun x ↦ (2 * (M : ℝ) + 1) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖v (x + (k : ℝ) * Λ) y‖ ^ 2)
      volume (-Λ / 2) (Λ / 2) := by
    have hsum : IntervalIntegrable
        (fun x ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖v (x + (k : ℝ) * Λ) y‖ ^ 2)
        volume (-Λ / 2) (Λ / 2) :=
      ⟨integrable_finsetSum _ fun k hk ↦ (hv_shift_int k hk).1,
        integrable_finsetSum _ fun k hk ↦ (hv_shift_int k hk).2⟩
    exact hsum.const_mul _
  have hmode_int : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntervalIntegrable (fun x ↦ ‖floquetMode M Λ v m x y‖ ^ 2) volume (-Λ / 2) (Λ / 2) := by
    intro m hm; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_small]
    have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_small).mp hrhs_int
    have hmeas := ((aestronglyMeasurable_floquetMode_Ioc hΛ hv.aestronglyMeasurable m).norm).pow 2
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sum_norm_sq_floquetMode hΛ.ne' v x y]
    exact Finset.single_le_sum (f := fun j ↦ ‖floquetMode M Λ v j x y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hm
  rw [← intervalIntegral.integral_finsetSum hmode_int]
  simp_rw [sum_norm_sq_floquetMode hΛ.ne' v]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hv_shift_int,
    sum_intervalIntegral_shifted_cells hΛ hv_int_big]

/-- One-dimensional interval $L^2$ Parseval identity for continuous functions on
$[-(M + 1/2)\Lambda, (M + 1/2)\Lambda]$. -/
theorem sum_intervalIntegral_norm_sq_floquetMode_of_continuousOn {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {v : ℝ → α → ℂ} {y : α}
    (hv : ContinuousOn (fun x ↦ v x y)
      (Set.Icc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ))) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ x in (-Λ / 2)..(Λ / 2), ‖floquetMode M Λ v m x y‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∫ x in ((-(M : ℝ) - 1 / 2) * Λ)..(((M : ℝ) + 1 / 2) * Λ), ‖v x y‖ ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ v x y)
      (volume.restrict (Set.Ioc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ))) :=
    (hv.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hle : (-(M : ℝ) - 1 / 2) * Λ ≤ ((M : ℝ) + 1 / 2) * Λ := by nlinarith
  have hsq : IntegrableOn (fun x ↦ ‖v x y‖ ^ 2)
      (Set.Ioc ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact ((hv.norm).pow 2).intervalIntegrable_of_Icc hle
  exact sum_intervalIntegral_norm_sq_floquetMode hΛ
    ((memLp_two_iff_integrable_sq_norm hmeas).mpr hsq)

private lemma measure_vertical_line_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = c} = 0 := by
  have hset : {q : ℝ × ℝ | q.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]; simp

private lemma biUnion_shifted_cells_ae_eq {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {S : Set (ℝ × ℝ)} :
    (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S})
      =ᵐ[volume]
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧ q ∈ S} := by
  let cell : ℤ → Set (ℝ × ℝ) := fun k ↦
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  let ΩM : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  change (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k) =ᵐ[volume] ΩM
  have hsub : (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k) ⊆ ΩM := by
    intro q hq
    simp only [cell, ΩM, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc] at hq ⊢
    rcases hq with ⟨k, ⟨hk1, hk2⟩, ⟨hx1, hx2⟩, hqS⟩
    have hk1' : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk2
    exact ⟨⟨by nlinarith, by nlinarith⟩, hqS⟩
  have hdiff_sub :
      ΩM \ (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k) ⊆
        ⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), {q : ℝ × ℝ | q.1 = ((k : ℝ) + 1 / 2) * Λ} := by
    intro q ⟨⟨⟨hx1, hx2⟩, hqS⟩, hnot⟩
    simp only [cell, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, not_exists] at hnot ⊢
    let k : ℤ := ⌊q.1 / Λ + 1 / 2⌋
    have hk_le : (k : ℝ) ≤ q.1 / Λ + 1 / 2 := Int.floor_le _
    have hk_gt : q.1 / Λ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hq_lo : -(M : ℝ) < q.1 / Λ + 1 / 2 := by
      have : -(M : ℝ) - 1 / 2 < q.1 / Λ := (lt_div_iff₀ hΛ).mpr hx1; linarith
    have hq_hi : q.1 / Λ + 1 / 2 < (M : ℝ) + 1 := by
      have : q.1 / Λ < (M : ℝ) + 1 / 2 := (div_lt_iff₀ hΛ).mpr hx2; linarith
    have hk1 : -(M : ℤ) ≤ k := by
      have h1 : ((-(M : ℤ) : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : -(M : ℤ) < k + 1 := by exact_mod_cast h1
      omega
    have hk2 : k ≤ (M : ℤ) := by
      have h1 : (k : ℝ) < ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : k < (M : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hlt_right : q.1 < ((k : ℝ) + 1 / 2) * Λ := (div_lt_iff₀ hΛ).mp (by linarith)
    have hle_left : ((k : ℝ) - 1 / 2) * Λ ≤ q.1 := (le_div_iff₀ hΛ).mp (by linarith)
    rcases lt_or_eq_of_le hle_left with hlt_left | heq_left
    · exact absurd ⟨⟨hlt_left, hlt_right⟩, hqS⟩ (hnot k ⟨hk1, hk2⟩)
    · have hk_gt_negM : -(M : ℤ) < k := by
        by_contra hle; have hkeq : k = -(M : ℤ) := by omega
        have hkreal : (k : ℝ) = -(M : ℝ) := by exact_mod_cast hkeq
        rw [hkreal] at heq_left; linarith
      exact ⟨k - 1, ⟨by omega, by omega⟩, by push_cast; linarith⟩
  have hdiff_zero :
      (volume : Measure (ℝ × ℝ)) (ΩM \ ⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k) = 0 :=
    measure_mono_null hdiff_sub <|
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ _ ↦
        measure_vertical_line_zero _
  have hrev_zero :
      (volume : Measure (ℝ × ℝ)) ((⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k) \ ΩM) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  exact (ae_eq_set.mpr ⟨hdiff_zero, hrev_zero⟩).symm

private lemma cell_pairwiseDisjoint {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (S : Set (ℝ × ℝ)) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ).PairwiseDisjoint
      (fun k ↦ {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧
        q ∈ S}) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
  intro q hq₁ hq₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    nlinarith [hq₁.1.2, hq₂.1.1]
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    nlinarith [hq₂.1.2, hq₁.1.1]

private lemma periodic_set_add_int_mul {Λ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S) (k : ℤ) (q : ℝ × ℝ) :
    (q.1 + (k : ℝ) * Λ, q.2) ∈ S ↔ q ∈ S := by
  rcases q with ⟨x, y⟩; dsimp only
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hx : x + (((n : ℤ) + 1 : ℤ) : ℝ) * Λ = (x + ((n : ℤ) : ℝ) * Λ) + Λ := by push_cast; ring
    rw [hx, hS]; exact ih
  | pred n ih =>
    have hback : ∀ t : ℝ, (t - Λ, y) ∈ S ↔ (t, y) ∈ S := fun t ↦ by
      simpa [sub_add_cancel] using (hS (t - Λ) y).symm
    have hx : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Λ = (x + ((-(n : ℤ) : ℤ) : ℝ) * Λ) - Λ := by
      push_cast; ring
    rw [hx, hback]; exact ih

private def prodShiftFstEquiv (c : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl ℝ)

private lemma prodShiftFstEquiv_apply (c : ℝ) (q : ℝ × ℝ) :
    prodShiftFstEquiv c q = (q.1 + c, q.2) := rfl

private lemma measurePreserving_prodShiftFstEquiv (c : ℝ) :
    MeasurePreserving (prodShiftFstEquiv c)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume c).prod (MeasurePreserving.id volume)

private lemma measurePreserving_shift_cell {Λ : ℝ} {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS_per : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S) (k : ℤ) :
    MeasurePreserving (prodShiftFstEquiv ((k : ℝ) * Λ))
      (volume.restrict {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S})
      (volume.restrict
        {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}) := by
  have hpre : prodShiftFstEquiv ((k : ℝ) * Λ) ⁻¹'
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S} =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S} := by
    ext q; simp only [Set.mem_preimage, prodShiftFstEquiv_apply, Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [periodic_set_add_int_mul hS_per k q]
    exact ⟨fun ⟨⟨h1, h2⟩, hS⟩ ↦ ⟨⟨by linarith, by linarith⟩, hS⟩,
      fun ⟨⟨h1, h2⟩, hS⟩ ↦ ⟨⟨by linarith, by linarith⟩, hS⟩⟩
  rw [← hpre]
  exact (measurePreserving_prodShiftFstEquiv ((k : ℝ) * Λ)).restrict_preimage
    ((measurableSet_Ioo.preimage measurable_fst).inter hS_meas)

private lemma measurePreserving_unshift_cell {Λ : ℝ} {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS_per : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S) (k : ℤ) :
    MeasurePreserving (prodShiftFstEquiv (-((k : ℝ) * Λ)))
      (volume.restrict
        {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S})
      (volume.restrict {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S}) := by
  have hpre : prodShiftFstEquiv (-((k : ℝ) * Λ)) ⁻¹'
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S} =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S} := by
    ext q; simp only [Set.mem_preimage, prodShiftFstEquiv_apply, Set.mem_ofPred_eq, Set.mem_Ioo]
    have hneg : q.1 + -((k : ℝ) * Λ) = q.1 + ((-k : ℤ) : ℝ) * Λ := by push_cast; ring
    rw [hneg, periodic_set_add_int_mul hS_per (-k) q]
    exact ⟨fun ⟨⟨h1, h2⟩, hS⟩ ↦ ⟨⟨by linarith, by linarith⟩, hS⟩,
      fun ⟨⟨h1, h2⟩, hS⟩ ↦ ⟨⟨by linarith, by linarith⟩, hS⟩⟩
  rw [← hpre]
  exact (measurePreserving_prodShiftFstEquiv (-((k : ℝ) * Λ))).restrict_preimage
    ((measurableSet_Ioo.preimage measurable_fst).inter hS_meas)

/-- Two-dimensional variable-domain $L^2$ Parseval identity for Floquet–Bloch modes. -/
theorem sum_setIntegral_norm_sq_floquetMode {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_per : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S)
    {v : ℝ → ℝ → ℂ}
    (hv : MemLp (fun q : ℝ × ℝ ↦ v q.1 q.2) 2
      (volume.restrict
        {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧ q ∈ S})) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S},
        ‖floquetMode M Λ v m q.1 q.2‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧
          q ∈ S}, ‖v q.1 q.2‖ ^ 2 := by
  let Ω₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S}
  let ΩM : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  let cell : ℤ → Set (ℝ × ℝ) := fun k ↦
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  have hcell_sub : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cell k ⊆ ΩM := by
    intro k hk q ⟨⟨h1, h2⟩, hqS⟩; simp only [Finset.mem_Icc] at hk
    have hk1 : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
    exact ⟨⟨by nlinarith, by nlinarith⟩, hqS⟩
  have hcell_meas : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), MeasurableSet (cell k) := fun k _ ↦
    (measurableSet_Ioo.preimage measurable_fst).inter hS_meas
  have hv_sq_int : IntegrableOn (fun q : ℝ × ℝ ↦ ‖v q.1 q.2‖ ^ 2) ΩM volume :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hv_cell_int : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖v q.1 q.2‖ ^ 2) (cell k) volume :=
    fun k hk ↦ hv_sq_int.mono_set (hcell_sub k hk)
  have hv_shift_int : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖v (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2) Ω₀ volume := fun k hk ↦
    (measurePreserving_shift_cell hS_meas hS_per k).integrable_comp_of_integrable (hv_cell_int k hk)
  have hmode_meas : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ floquetMode M Λ v m q.1 q.2)
        (volume.restrict Ω₀) := by
    intro m _
    have heq : (fun q : ℝ × ℝ ↦ floquetMode M Λ v m q.1 q.2) =
        fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
              ((q.1 : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ))))) * v (q.1 + (k : ℝ) * Λ) q.2 := by
      ext q; exact floquetMode_apply M Λ v m q.1 q.2
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hexp : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
          ((q.1 : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ))))) := by fun_prop
    refine hexp.aestronglyMeasurable.mul ?_
    have hvk := hv.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hcell_sub k hk) le_rfl)
    exact hvk.comp_measurePreserving (measurePreserving_shift_cell hS_meas hS_per k)
  have hrhs_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ (2 * (M : ℝ) + 1) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖v (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2) Ω₀ volume :=
    (integrable_finsetSum _ hv_shift_int).const_mul _
  have hmode_int : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖floquetMode M Λ v m q.1 q.2‖ ^ 2) Ω₀ volume := by
    intro m hm
    refine hrhs_int.mono' (((hmode_meas m hm).norm).pow 2) (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sum_norm_sq_floquetMode hΛ.ne' v q.1 q.2]
    exact Finset.single_le_sum (f := fun j ↦ ‖floquetMode M Λ v j q.1 q.2‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hm
  change ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ q in Ω₀, ‖floquetMode M Λ v m q.1 q.2‖ ^ 2 =
    (2 * (M : ℝ) + 1) * ∫ q in ΩM, ‖v q.1 q.2‖ ^ 2
  rw [← integral_finsetSum _ hmode_int]
  simp_rw [sum_norm_sq_floquetMode hΛ.ne' v]
  rw [integral_const_mul, integral_finsetSum _ hv_shift_int]; congr 1
  have hshift_eq : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ q in Ω₀, ‖v (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2 = ∫ q in cell k, ‖v q.1 q.2‖ ^ 2 := fun k _ ↦
    (measurePreserving_shift_cell hS_meas hS_per k).integral_comp'
      (fun q : ℝ × ℝ ↦ ‖v q.1 q.2‖ ^ 2)
  rw [Finset.sum_congr rfl hshift_eq,
    ← integral_biUnion_finset (Finset.Icc (-(M : ℤ)) (M : ℤ)) hcell_meas
      (cell_pairwiseDisjoint hΛ S) hv_cell_int]
  exact setIntegral_congr_set (biUnion_shifted_cells_ae_eq hΛ)

/-- Dual two-dimensional variable-domain $L^2$ Parseval identity for Floquet–Bloch synthesis. -/
theorem setIntegral_norm_sq_floquetSynth {M : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_per : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S)
    {V : ℤ → ℝ → ℝ → ℂ}
    (hV_per : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ x y, V m (x + Λ) y = V m x y)
    (hV_Lp : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      MemLp (fun q : ℝ × ℝ ↦ V m q.1 q.2) 2
        (volume.restrict {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S})) :
    ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧
        q ∈ S}, ‖floquetSynth M Λ V q.1 q.2‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S}, ‖V m q.1 q.2‖ ^ 2 := by
  let Ω₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ q ∈ S}
  let ΩM : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  let cell : ℤ → Set (ℝ × ℝ) := fun k ↦
    {q : ℝ × ℝ | q.1 ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Λ) (((k : ℝ) + 1 / 2) * Λ) ∧ q ∈ S}
  have hcell_meas : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), MeasurableSet (cell k) := fun k _ ↦
    (measurableSet_Ioo.preimage measurable_fst).inter hS_meas
  have hV_sq : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖V m q.1 q.2‖ ^ 2) Ω₀ volume :=
    fun m hm ↦ (memLp_two_iff_integrable_sq_norm (hV_Lp m hm).aestronglyMeasurable).mp (hV_Lp m hm)
  have hrhs_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ (2 * (M : ℝ) + 1) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖V m q.1 q.2‖ ^ 2) Ω₀ volume :=
    (integrable_finsetSum _ hV_sq).const_mul _
  have hsynth_meas_shift : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2)
        (volume.restrict Ω₀) := by
    intro k _
    have heq : (fun q : ℝ × ℝ ↦ floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2) =
        fun q : ℝ × ℝ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) *
            ((q.1 + (k : ℝ) * Λ : ℝ) : ℂ))) * V m q.1 q.2 := by
      ext q; rw [floquetSynth_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hper : Function.Periodic (fun t ↦ V m t q.2) Λ := fun t ↦ hV_per m hm t q.2
      have hVmk : V m (q.1 + (k : ℝ) * Λ) q.2 = V m q.1 q.2 := by
        simpa [mul_comm] using hper.int_mul k q.1
      rw [hVmk]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun m hm ↦ ?_
    have hexp : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) *
          ((q.1 + (k : ℝ) * Λ : ℝ) : ℂ))) := by fun_prop
    exact hexp.aestronglyMeasurable.mul (hV_Lp m hm).aestronglyMeasurable
  have hsynth_int_shift : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2)
        Ω₀ volume := by
    intro k hk
    refine hrhs_int.mono' (((hsynth_meas_shift k hk).norm).pow 2)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      ← sum_norm_sq_floquetSynth hΛ.ne' (fun m hm t ↦ hV_per m hm t q.2) q.1]
    exact Finset.single_le_sum
      (f := fun j : ℤ ↦ ‖floquetSynth M Λ V (q.1 + (j : ℝ) * Λ) q.2‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hk
  have hsynth_cell_int : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      IntegrableOn (fun q : ℝ × ℝ ↦ ‖floquetSynth M Λ V q.1 q.2‖ ^ 2) (cell k) volume := by
    intro k hk
    have hcomp := (measurePreserving_unshift_cell hS_meas hS_per k).integrable_comp_of_integrable
      (hsynth_int_shift k hk)
    have hfun_eq :
        ((fun q : ℝ × ℝ ↦ ‖floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2) ∘
          prodShiftFstEquiv (-((k : ℝ) * Λ))) =
          fun q : ℝ × ℝ ↦ ‖floquetSynth M Λ V q.1 q.2‖ ^ 2 := by
      ext q; simp only [Function.comp_apply, prodShiftFstEquiv_apply, neg_add_cancel_right]
    rwa [hfun_eq] at hcomp
  change ∫ q in ΩM, ‖floquetSynth M Λ V q.1 q.2‖ ^ 2 =
    (2 * (M : ℝ) + 1) * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∫ q in Ω₀, ‖V m q.1 q.2‖ ^ 2
  rw [← setIntegral_congr_set (biUnion_shifted_cells_ae_eq hΛ),
    integral_biUnion_finset (Finset.Icc (-(M : ℤ)) (M : ℤ)) hcell_meas
      (cell_pairwiseDisjoint hΛ S) hsynth_cell_int]
  have hshift_eq : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ q in cell k, ‖floquetSynth M Λ V q.1 q.2‖ ^ 2 =
        ∫ q in Ω₀, ‖floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2 := fun k _ ↦
    ((measurePreserving_shift_cell hS_meas hS_per k).integral_comp'
      (fun q : ℝ × ℝ ↦ ‖floquetSynth M Λ V q.1 q.2‖ ^ 2)).symm
  rw [Finset.sum_congr rfl hshift_eq, ← integral_finsetSum _ hsynth_int_shift]
  have hpt : ∀ q : ℝ × ℝ,
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖floquetSynth M Λ V (q.1 + (k : ℝ) * Λ) q.2‖ ^ 2 =
        (2 * (M : ℝ) + 1) * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖V m q.1 q.2‖ ^ 2 :=
    fun q ↦ sum_norm_sq_floquetSynth hΛ.ne' (fun m hm t ↦ hV_per m hm t q.2) q.1
  simp_rw [hpt]; rw [integral_const_mul, integral_finsetSum _ hV_sq]

/-- Variable-top fluid strip $L^2$ Parseval identity for Floquet–Bloch modes. -/
theorem sum_setIntegral_norm_sq_floquetMode_strip {M : ℕ} {Λ d : ℝ} (hΛ : 0 < Λ)
    {ξ : ℝ → ℝ} (hξ_meas : Measurable ξ) (hξ_per : ∀ x, ξ (x + Λ) = ξ x)
    {v : ℝ → ℝ → ℂ}
    (hv : MemLp (fun q : ℝ × ℝ ↦ v q.1 q.2) 2
      (volume.restrict
        {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧
          -d < q.2 ∧ q.2 < ξ q.1})) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo (-Λ / 2) (Λ / 2) ∧ -d < q.2 ∧ q.2 < ξ q.1},
        ‖floquetMode M Λ v m q.1 q.2‖ ^ 2 =
      (2 * M + 1 : ℝ) *
        ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Ioo ((-(M : ℝ) - 1 / 2) * Λ) (((M : ℝ) + 1 / 2) * Λ) ∧
          -d < q.2 ∧ q.2 < ξ q.1}, ‖v q.1 q.2‖ ^ 2 := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | -d < q.2 ∧ q.2 < ξ q.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hξ_meas.comp measurable_fst))
  have hS_per : ∀ x y, (x + Λ, y) ∈ S ↔ (x, y) ∈ S := fun x y ↦ by
    simp only [S, Set.mem_ofPred_eq, hξ_per x]
  exact sum_setIntegral_norm_sq_floquetMode hΛ hS_meas hS_per hv

end Parseval

/-! ### Differential-Operator Intertwining ($\partial_x \leftrightarrow \partial_x + i\tau_m$) -/

section Derivatives

variable {α : Type*}

/-- First-order modulation derivative rule:
$\frac{\mathrm{d}}{\mathrm{d}x}(e^{i\tau x} f(x)) = e^{i\tau x}(f'(x) + i\tau f(x))$. -/
theorem hasDerivAt_exp_I_mul_mul {f : ℝ → ℂ} {τ x : ℝ} {f' : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((τ : ℂ) * (t : ℂ))) * f t)
      (Complex.exp (Complex.I * ((τ : ℂ) * (x : ℂ))) * (f' + Complex.I * (τ : ℂ) * f x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((τ : ℂ) * (t : ℂ))) (Complex.I * (τ : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ ↦ (τ : ℂ) * (t : ℂ)) (τ : ℂ) x := by
      simpa using h1.const_mul (τ : ℂ)
    simpa using h2.const_mul Complex.I
  convert hlin.cexp.mul hf using 1; ring

/-- Second-order modulation derivative rule:
$\frac{\mathrm{d}}{\mathrm{d}x}(e^{i\tau x}(f'(x) + i\tau f(x)))
  = e^{i\tau x}(f''(x) + 2 i\tau f'(x) - \tau^2 f(x))$. -/
theorem hasDerivAt_second_exp_I_mul_mul {f f' : ℝ → ℂ} {τ x : ℝ} {f'' : ℂ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f'' x) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((τ : ℂ) * (t : ℂ))) *
        (f' t + Complex.I * (τ : ℂ) * f t))
      (Complex.exp (Complex.I * ((τ : ℂ) * (x : ℂ))) *
        (f'' + 2 * Complex.I * (τ : ℂ) * f' x - (τ : ℂ) ^ 2 * f x)) x := by
  have hcomb : HasDerivAt (fun t : ℝ ↦ f' t + Complex.I * (τ : ℂ) * f t)
      (f'' + Complex.I * (τ : ℂ) * f' x) x :=
    hf'.add (hf.const_mul (Complex.I * (τ : ℂ)))
  convert hasDerivAt_exp_I_mul_mul (τ := τ) hcomb using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -(Complex.exp (Complex.I * ((τ : ℂ) * (x : ℂ))) * (τ : ℂ) ^ 2 * f x) * hI2

/-- First horizontal derivative intertwining for Floquet–Bloch synthesis. -/
theorem hasDerivAt_floquetSynth_x {M : ℕ} {Λ : ℝ} {V Vx : ℤ → ℝ → α → ℂ} {x : ℝ} {y : α}
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), HasDerivAt (fun t ↦ V m t y) (Vx m x y) x) :
    HasDerivAt (fun t ↦ floquetSynth M Λ V t y)
      (floquetSynth M Λ
        (fun m t y' ↦ Vx m t y' + Complex.I * floquetFreq M Λ m * V m t y') x y) x := by
  have heq : (fun t : ℝ ↦ floquetSynth M Λ V t y) =
      fun t : ℝ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) * (t : ℂ))) * V m t y := by
    ext t; exact floquetSynth_apply M Λ V t y
  rw [heq, floquetSynth_apply]
  exact HasDerivAt.fun_sum fun m hm ↦ hasDerivAt_exp_I_mul_mul (hV m hm)

/-- Second horizontal derivative intertwining for Floquet–Bloch synthesis. -/
theorem hasDerivAt_second_floquetSynth_x {M : ℕ} {Λ : ℝ} {V Vx Vxx : ℤ → ℝ → α → ℂ}
    {x : ℝ} {y : α}
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), HasDerivAt (fun t ↦ V m t y) (Vx m x y) x)
    (hVx : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), HasDerivAt (fun t ↦ Vx m t y) (Vxx m x y) x) :
    HasDerivAt
      (fun t ↦ floquetSynth M Λ
        (fun m s y' ↦ Vx m s y' + Complex.I * floquetFreq M Λ m * V m s y') t y)
      (floquetSynth M Λ
        (fun m s y' ↦ Vxx m s y' + 2 * Complex.I * floquetFreq M Λ m * Vx m s y' -
          (floquetFreq M Λ m : ℂ) ^ 2 * V m s y') x y) x := by
  have heq :
      (fun t : ℝ ↦ floquetSynth M Λ
        (fun m s y' ↦ Vx m s y' + Complex.I * floquetFreq M Λ m * V m s y') t y) =
        fun t : ℝ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (Complex.I * ((floquetFreq M Λ m : ℂ) * (t : ℂ))) *
            (Vx m t y + Complex.I * (floquetFreq M Λ m : ℂ) * V m t y) := by
    ext t; exact floquetSynth_apply M Λ _ t y
  rw [heq, floquetSynth_apply]
  exact HasDerivAt.fun_sum fun m hm ↦ hasDerivAt_second_exp_I_mul_mul (hV m hm) (hVx m hm)

/-- First vertical derivative intertwining for Floquet–Bloch synthesis. -/
theorem hasDerivAt_floquetSynth_y {M : ℕ} {Λ : ℝ} {V Vy : ℤ → ℝ → ℝ → ℂ} {x y : ℝ}
    (hV : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), HasDerivAt (fun s ↦ V m x s) (Vy m x y) y) :
    HasDerivAt (fun s ↦ floquetSynth M Λ V x s) (floquetSynth M Λ Vy x y) y := by
  have heq : (fun s : ℝ ↦ floquetSynth M Λ V x s) =
      fun s : ℝ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (Complex.I * (floquetFreq M Λ m * x)) * V m x s := by
    ext s; exact floquetSynth_apply M Λ V x s
  rw [heq, floquetSynth_apply]
  exact HasDerivAt.fun_sum fun m hm ↦ (hV m hm).const_mul _

/-- Second vertical derivative intertwining for Floquet–Bloch synthesis. -/
theorem hasDerivAt_second_floquetSynth_y {M : ℕ} {Λ : ℝ} {Vy Vyy : ℤ → ℝ → ℝ → ℂ} {x y : ℝ}
    (hVy : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), HasDerivAt (fun s ↦ Vy m x s) (Vyy m x y) y) :
    HasDerivAt (fun s ↦ floquetSynth M Λ Vy x s) (floquetSynth M Λ Vyy x y) y :=
  hasDerivAt_floquetSynth_y hVy

/-- First horizontal derivative intertwining for Floquet–Bloch analysis. -/
theorem hasDerivAt_floquetMode_x {M : ℕ} {Λ : ℝ} {v vx : ℝ → α → ℂ} {m : ℤ} {x : ℝ} {y : α}
    (hv : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      HasDerivAt (fun t ↦ v t y) (vx (x + (k : ℝ) * Λ) y) (x + (k : ℝ) * Λ)) :
    HasDerivAt (fun t ↦ floquetMode M Λ v m t y)
      (floquetMode M Λ vx m x y - Complex.I * floquetFreq M Λ m * floquetMode M Λ v m x y) x := by
  have hsum :
      HasDerivAt (fun t : ℝ ↦ floquetMode M Λ v m t y)
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) *
              ((x : ℂ) + ((k : ℝ) : ℂ) * (Λ : ℂ))))) *
            (vx (x + (k : ℝ) * Λ) y -
              Complex.I * floquetFreq M Λ m * v (x + (k : ℝ) * Λ) y)) x := by
    simp only [floquetMode_def]
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hvk := (hv k hk).comp_add_const x ((k : ℝ) * Λ)
    have hmod := hasDerivAt_exp_I_mul_mul (τ := -floquetFreq M Λ m) hvk
    have hconst := hmod.const_mul
      (Complex.exp (-(Complex.I * ((floquetFreq M Λ m : ℂ) * (((k : ℝ) : ℂ) * (Λ : ℂ))))))
    convert hconst using 1
    · ext t; rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 1
      · congr 1; push_cast; ring
      · push_cast; ring
  convert hsum using 1
  rw [floquetMode_apply, floquetMode_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First vertical derivative intertwining for Floquet–Bloch analysis. -/
theorem hasDerivAt_floquetMode_y {M : ℕ} {Λ : ℝ} {v vy : ℝ → ℝ → ℂ} {m : ℤ} {x y : ℝ}
    (hv : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      HasDerivAt (fun s ↦ v (x + (k : ℝ) * Λ) s) (vy (x + (k : ℝ) * Λ) y) y) :
    HasDerivAt (fun s ↦ floquetMode M Λ v m x s) (floquetMode M Λ vy m x y) y := by
  have heq : (fun s : ℝ ↦ floquetMode M Λ v m x s) =
      fun s : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Complex.exp (-(Complex.I * (floquetFreq M Λ m * (x + (k : ℝ) * Λ)))) *
          v (x + (k : ℝ) * Λ) s := by
    ext s; exact floquetMode_apply M Λ v m x s
  rw [heq, floquetMode_apply]
  exact HasDerivAt.fun_sum fun k hk ↦ (hv k hk).const_mul _

/-- General second-order linear differential-operator intertwining for Floquet–Bloch synthesis. -/
theorem floquetSynth_intertwine_secondOrder {M : ℕ} {Λ : ℝ}
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ : ℂ)
    (V Vx Vy Vxx Vxy Vyy : ℤ → ℝ → α → ℂ) (x : ℝ) (y : α) :
    a₂₀ * floquetSynth M Λ
        (fun m s y' ↦ Vxx m s y' + 2 * Complex.I * floquetFreq M Λ m * Vx m s y' -
          (floquetFreq M Λ m : ℂ) ^ 2 * V m s y') x y +
      a₁₁ * floquetSynth M Λ
        (fun m s y' ↦ Vxy m s y' + Complex.I * floquetFreq M Λ m * Vy m s y') x y +
      a₀₂ * floquetSynth M Λ Vyy x y +
      a₁₀ * floquetSynth M Λ
        (fun m s y' ↦ Vx m s y' + Complex.I * floquetFreq M Λ m * V m s y') x y +
      a₀₁ * floquetSynth M Λ Vy x y +
      a₀₀ * floquetSynth M Λ V x y =
      floquetSynth M Λ
        (fun m s y' ↦
          a₂₀ * (Vxx m s y' + 2 * Complex.I * floquetFreq M Λ m * Vx m s y' -
            (floquetFreq M Λ m : ℂ) ^ 2 * V m s y') +
          a₁₁ * (Vxy m s y' + Complex.I * floquetFreq M Λ m * Vy m s y') +
          a₀₂ * Vyy m s y' +
          a₁₀ * (Vx m s y' + Complex.I * floquetFreq M Λ m * V m s y') +
          a₀₁ * Vy m s y' +
          a₀₀ * V m s y') x y := by
  simp only [floquetSynth_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Derivatives

/-! ### Explicit Three-Period Witnesses ($M = 1$, $\Lambda = 2\pi$) -/

section Witnesses

/-- Nontrivial $6\pi$-periodic complex exponential witness $v_+(x, y) = e^{i x / 3}$. -/
def floquetWitnessMode (x _y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x / 3 : ℝ) : ℂ))

/-- Function-level definitional formula for `Fourier.floquetWitnessMode`. -/
theorem floquetWitnessMode_def :
    floquetWitnessMode = fun x _y : ℝ ↦ Complex.exp (Complex.I * ((x / 3 : ℝ) : ℂ)) := by
  ext x y; unfold floquetWitnessMode; rfl

/-- Pointwise evaluation formula for `Fourier.floquetWitnessMode`. -/
@[simp, grind =]
theorem floquetWitnessMode_apply (x y : ℝ) :
    floquetWitnessMode x y = Complex.exp (Complex.I * ((x / 3 : ℝ) : ℂ)) := by
  unfold floquetWitnessMode; rfl

private lemma floquetFreq_one_two_pi (m : ℤ) :
    floquetFreq 1 (2 * Real.pi) m = (m : ℝ) / 3 := by
  rw [floquetFreq_apply]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast; field_simp; ring

/-- The witness `floquetWitnessMode` is $(2 \cdot 1 + 1) \cdot 2\pi = 6\pi$-periodic in $x$. -/
theorem floquetWitnessMode_periodic (x y : ℝ) :
    floquetWitnessMode (x + ((2 * 1 + 1 : ℕ) : ℝ) * (2 * Real.pi)) y =
      floquetWitnessMode x y := by
  simp only [floquetWitnessMode_apply]
  have hphase : Complex.I * (((x + ((2 * 1 + 1 : ℕ) : ℝ) * (2 * Real.pi)) / 3 : ℝ) : ℂ) =
      Complex.I * ((x / 3 : ℝ) : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The witness `floquetWitnessMode` fails fundamental $2\pi$-periodicity. -/
theorem floquetWitnessMode_not_fundamental_periodic :
    floquetWitnessMode (0 + 2 * Real.pi) 0 ≠ floquetWitnessMode 0 0 := by
  simp only [floquetWitnessMode_apply, zero_add, zero_div, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  intro h
  have hre := congr_arg Complex.re h
  have harg : Complex.I * (((2 * Real.pi / 3 : ℝ) : ℂ)) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [harg, Complex.exp_ofReal_mul_I_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have hrew : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hcos, Complex.one_re] at hre; norm_num at hre

private lemma floquetWitnessMode_eq_floquetSynth :
    floquetWitnessMode =
      floquetSynth 1 (2 * Real.pi) (fun m _ _ ↦ if m = 1 then (1 : ℂ) else 0) := by
  ext x y
  have hmem : (1 : ℤ) ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) := by decide
  rw [floquetSynth_apply, floquetWitnessMode_apply, Finset.sum_eq_single (1 : ℤ)]
  · rw [ite_eq_left rfl, mul_one, floquetFreq_one_two_pi]; push_cast; ring_nf
  · intro m _ hm1; simp [hm1]
  · intro hnot; exact absurd hmem hnot

/-- Exact isolation of the $m = 1$ Floquet–Bloch mode of `floquetWitnessMode` (value $3$). -/
theorem floquetMode_floquetWitnessMode_one (x y : ℝ) :
    floquetMode 1 (2 * Real.pi) floquetWitnessMode 1 x y = 3 := by
  rw [floquetWitnessMode_eq_floquetSynth,
    floquetMode_floquetSynth (by positivity) (fun _ _ _ ↦ rfl) (by decide) x]
  norm_num

/-- Exact vanishing of the $m = 0$ Floquet–Bloch mode of `floquetWitnessMode`. -/
theorem floquetMode_floquetWitnessMode_zero (x y : ℝ) :
    floquetMode 1 (2 * Real.pi) floquetWitnessMode 0 x y = 0 := by
  rw [floquetWitnessMode_eq_floquetSynth,
    floquetMode_floquetSynth (by positivity) (fun _ _ _ ↦ rfl) (by decide) x]
  norm_num

/-- Exact vanishing of the $m = -1$ Floquet–Bloch mode of `floquetWitnessMode`. -/
theorem floquetMode_floquetWitnessMode_neg_one (x y : ℝ) :
    floquetMode 1 (2 * Real.pi) floquetWitnessMode (-1) x y = 0 := by
  rw [floquetWitnessMode_eq_floquetSynth,
    floquetMode_floquetSynth (by positivity) (fun _ _ _ ↦ rfl) (by decide) x]
  norm_num

/-- Exact Floquet–Bloch synthesis recovery on `floquetWitnessMode`. -/
theorem floquetSynth_floquetMode_floquetWitnessMode (x y : ℝ) :
    floquetSynth 1 (2 * Real.pi) (floquetMode 1 (2 * Real.pi) floquetWitnessMode) x y =
      3 * floquetWitnessMode x y := by
  simpa using floquetSynth_floquetMode (M := 1) (Λ := 2 * Real.pi) (by positivity)
    floquetWitnessMode x y

/-- Exact pointwise Parseval evaluation on `floquetWitnessMode`: both sides equal $9$. -/
theorem sum_norm_sq_floquetMode_floquetWitnessMode (x y : ℝ) :
    ∑ m ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ),
      ‖floquetMode 1 (2 * Real.pi) floquetWitnessMode m x y‖ ^ 2 = 9 := by
  have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = ({-1, 0, 1} : Finset ℤ) := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, or_self, not_false_eq_true, Int.reduceEq]
  rw [floquetMode_floquetWitnessMode_neg_one, floquetMode_floquetWitnessMode_zero,
    floquetMode_floquetWitnessMode_one]
  norm_num

/-- Even $6\pi$-periodic witness $v_{\mathrm{even}}(x, y) = \cos(x / 3)$. -/
def floquetWitnessEven (x _y : ℝ) : ℂ :=
  Complex.cos ((x / 3 : ℝ) : ℂ)

/-- Function-level definitional formula for `Fourier.floquetWitnessEven`. -/
theorem floquetWitnessEven_def :
    floquetWitnessEven = fun x _y : ℝ ↦ Complex.cos ((x / 3 : ℝ) : ℂ) := by
  ext x y; unfold floquetWitnessEven; rfl

/-- Pointwise evaluation formula for `Fourier.floquetWitnessEven`. -/
@[simp, grind =]
theorem floquetWitnessEven_apply (x y : ℝ) :
    floquetWitnessEven x y = Complex.cos ((x / 3 : ℝ) : ℂ) := by
  unfold floquetWitnessEven; rfl

/-- The witness `floquetWitnessEven` is even in $x$. -/
theorem floquetWitnessEven_even (x y : ℝ) :
    floquetWitnessEven (-x) y = floquetWitnessEven x y := by
  simp [neg_div, Complex.cos_neg]

/-- Mode-reflection parity symmetry specialized to `floquetWitnessEven`. -/
theorem floquetMode_floquetWitnessEven_neg (m : ℤ) (x y : ℝ) :
    floquetMode 1 (2 * Real.pi) floquetWitnessEven m (-x) y =
      floquetMode 1 (2 * Real.pi) floquetWitnessEven (-m) x y :=
  floquetMode_neg_of_even floquetWitnessEven_even m x y

end Witnesses

end Fourier
