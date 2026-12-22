module

public import PaperLib.Analysis.Fourier.DirichletKernel.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Fejér–Dirichlet Gain Deviation and Non-Asymptotic Main-Lobe Bounds

This module develops the normalized Fejér–Dirichlet gain
`Fourier.normalizedPhaseGain N x = ‖phaseSum N x‖ ^ 2 / N` and the coherent gain deviation
`Fourier.phaseGainLoss N x = N - normalizedPhaseGain N x` for `N : ℕ` and `x : ℝ`:

1. **Definitions, symmetries, periodicity, and closed forms**: evaluation at `N = 0`, `N = 1`, and
   `x = 0`, evenness under `x ↦ -x`, `2π`-periodicity and integer `2π`-shift invariance, half-angle
   quotient formulas away from `2πℤ`, and Bartlett-weighted cosine and sine-squared expansions.
2. **Global bounds, extremal equality, and main-lobe monotonicity**: global enclosures
   `0 ≤ normalizedPhaseGain N x ≤ N` and `0 ≤ phaseGainLoss N x ≤ N` for `0 < N`, characterization
   of peak attainment `normalizedPhaseGain N x = N ↔ x ∈ 2πℤ` for `2 ≤ N`, and monotonicity
   (and strict monotonicity for `2 ≤ N`) of `phaseGainLoss N` across the main lobe `[0, π / N]`.
3. **Non-asymptotic two-sided quadratic approximation and small-angle limit**: elementary global
   sine-squared bounds `u ^ 2 - u ^ 4 / 3 ≤ sin u ^ 2 ≤ u ^ 2`, exact polynomial identities for
   `∑_{1 ≤ d < N} (N - d) d ^ 2` and `∑_{1 ≤ d < N} (N - d) d ^ 4`, global two-sided
   quartic–quadratic enclosures for `phaseGainLoss N x` and `normalizedPhaseGain N x`, cubic
   approximation error bound, and the small-angle curvature limit
4. **Concrete evaluations and sharpness witnesses**: explicit formulas at `N = 2` (`x = π / 2`,
   `x = π`, `x = 2π`), first sidelobe null and rational enclosure at `N = 3`, and high-resolution
   small-angle enclosure at `N = 64`, `x = 1 / 10000`.

## Main declarations

* `Fourier.normalizedPhaseGain`, `Fourier.phaseGainLoss`, `Fourier.normalizedPhaseGain_def`,
  `Fourier.phaseGainLoss_def`: definitions and unfolding lemmas.
* `Fourier.normalizedPhaseGain_zero`, `Fourier.phaseGainLoss_zero`,
  `Fourier.normalizedPhaseGain_one`, `Fourier.phaseGainLoss_one`,
  `Fourier.normalizedPhaseGain_at_zero`, `Fourier.phaseGainLoss_at_zero`,
  `Fourier.normalizedPhaseGain_neg`, `Fourier.phaseGainLoss_neg`,
  `Fourier.normalizedPhaseGain_add_two_pi`, `Fourier.phaseGainLoss_add_two_pi`,
  `Fourier.normalizedPhaseGain_add_int_mul_two_pi`, `Fourier.phaseGainLoss_add_int_mul_two_pi`:
  base evaluations, even reflection, and `2π`-periodicity.
* `Fourier.normalizedPhaseGain_eq_sin_div_sin`, `Fourier.phaseGainLoss_eq_sin_div_sin`,
  `Fourier.normalizedPhaseGain_eq_sum_cos`, `Fourier.phaseGainLoss_eq_sum_sin_sq`: trigonometric
  quotient and Bartlett-weighted expansions.
* `Fourier.normalizedPhaseGain_nonneg`, `Fourier.normalizedPhaseGain_le`,
  `Fourier.phaseGainLoss_nonneg`, `Fourier.phaseGainLoss_le`,
  `Fourier.normalizedPhaseGain_eq_self_iff`, `Fourier.phaseGainLoss_eq_zero_iff`: global bounds
  and extremal equality characterization.
* `Fourier.phaseGainLoss_mono_on`, `Fourier.normalizedPhaseGain_anti_on`,
  `Fourier.phaseGainLoss_strictMono_on`, `Fourier.normalizedPhaseGain_strictAnti_on`: main-lobe
  monotonicity and strict monotonicity on `[0, π / N]`.
* `Fourier.sin_sq_le_sq`, `Fourier.sq_sub_pow_four_div_three_le_sin_sq`,
  `Fourier.sum_Ico_sub_mul_sq`, `Fourier.sum_Ico_sub_mul_pow_four`,
  `Fourier.phaseGainLoss_le_quadratic`, `Fourier.phaseGainLoss_le_cubic_mul_sq`,
  `Fourier.quadratic_sub_quartic_le_phaseGainLoss`, `Fourier.abs_phaseGainLoss_sub_cubic_le`,
  `Fourier.tendsto_phaseGainLoss_div_sq`: sine-squared Taylor bounds, finite moment identities,
  non-asymptotic quadratic approximations, and small-angle curvature limit.
* `Fourier.normalizedPhaseGain_two_eq`, `Fourier.phaseGainLoss_two_eq`,
  `Fourier.normalizedPhaseGain_two_pi_div_two`, `Fourier.phaseGainLoss_two_pi_div_two`,
  `Fourier.normalizedPhaseGain_two_pi`, `Fourier.phaseGainLoss_two_pi`,
  `Fourier.phaseGainLoss_two_two_pi`, `Fourier.normalizedPhaseGain_three_two_pi_div_three`,
  `Fourier.phaseGainLoss_three_two_pi_div_three`, `Fourier.phaseGainLoss_three_half_mem_Icc`,
  `Fourier.phaseGainLoss_sixtyFour_witness`: concrete evaluations and sharpness witnesses.

## References

* Juha Park, Ian P. Roberts, Wonjae Shin, *Beyond Beam Sweeping: One-Shot Satellite Acquisition
  with Doppler-Aware Rainbow Beamforming*, arXiv:2512.22828 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

namespace Fourier

/-! ### 1. Definitions, Symmetries, Periodicity, and Closed Forms -/

/-- Normalized Fejér–Dirichlet gain `‖phaseSum N x‖ ^ 2 / N` of order `N : ℕ` at real frequency
`x : ℝ`. -/
def normalizedPhaseGain (N : ℕ) (x : ℝ) : ℝ :=
  ‖phaseSum N x‖ ^ 2 / N

/-- Gain deviation `N - normalizedPhaseGain N x` measuring the coherent phase shortfall of order
`N : ℕ` at real frequency `x : ℝ`. -/
def phaseGainLoss (N : ℕ) (x : ℝ) : ℝ :=
  N - normalizedPhaseGain N x

/-- Definitional unfolding of `Fourier.normalizedPhaseGain`. -/
theorem normalizedPhaseGain_def (N : ℕ) (x : ℝ) :
    normalizedPhaseGain N x = ‖phaseSum N x‖ ^ 2 / N :=
  rfl

/-- Definitional unfolding of `Fourier.phaseGainLoss`. -/
theorem phaseGainLoss_def (N : ℕ) (x : ℝ) :
    phaseGainLoss N x = N - normalizedPhaseGain N x :=
  rfl

/-- At order `N = 0`, the normalized Fejér–Dirichlet gain vanishes. -/
@[simp, grind =]
theorem normalizedPhaseGain_zero (x : ℝ) : normalizedPhaseGain 0 x = 0 := by
  simp [normalizedPhaseGain_def]

/-- At order `N = 0`, the gain deviation vanishes. -/
@[simp, grind =]
theorem phaseGainLoss_zero (x : ℝ) : phaseGainLoss 0 x = 0 := by
  simp [phaseGainLoss_def]

/-- At order `N = 1`, the normalized Fejér–Dirichlet gain is identically `1`. -/
@[simp, grind =]
theorem normalizedPhaseGain_one (x : ℝ) : normalizedPhaseGain 1 x = 1 := by
  simp [normalizedPhaseGain_def]

/-- At order `N = 1`, the gain deviation vanishes identically. -/
@[simp, grind =]
theorem phaseGainLoss_one (x : ℝ) : phaseGainLoss 1 x = 0 := by
  simp [phaseGainLoss_def]

/-- At frequency `x = 0` and positive order `0 < N`, the normalized Fejér–Dirichlet gain equals
`N`. -/
@[simp]
theorem normalizedPhaseGain_at_zero {N : ℕ} (hN : 0 < N) :
    normalizedPhaseGain N 0 = N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [normalizedPhaseGain_def, phaseSum_at_zero, Complex.norm_natCast, sq,
    mul_div_cancel_right₀ _ hN0]

/-- At frequency `x = 0` and positive order `0 < N`, the gain deviation vanishes. -/
@[simp]
theorem phaseGainLoss_at_zero {N : ℕ} (hN : 0 < N) :
    phaseGainLoss N 0 = 0 := by
  rw [phaseGainLoss_def, normalizedPhaseGain_at_zero hN, sub_self]

/-- Even reflection symmetry of `normalizedPhaseGain` under `x ↦ -x`. -/
@[simp]
theorem normalizedPhaseGain_neg (N : ℕ) (x : ℝ) :
    normalizedPhaseGain N (-x) = normalizedPhaseGain N x := by
  simp [normalizedPhaseGain_def, phaseSum_neg]

/-- Even reflection symmetry of `phaseGainLoss` under `x ↦ -x`. -/
@[simp]
theorem phaseGainLoss_neg (N : ℕ) (x : ℝ) :
    phaseGainLoss N (-x) = phaseGainLoss N x := by
  simp [phaseGainLoss_def]

/-- Periodicity of `normalizedPhaseGain` with period `2 * π`. -/
@[simp]
theorem normalizedPhaseGain_add_two_pi (N : ℕ) (x : ℝ) :
    normalizedPhaseGain N (x + 2 * Real.pi) = normalizedPhaseGain N x := by
  simp [normalizedPhaseGain_def, phaseSum_add_two_pi]

/-- Periodicity of `phaseGainLoss` with period `2 * π`. -/
@[simp]
theorem phaseGainLoss_add_two_pi (N : ℕ) (x : ℝ) :
    phaseGainLoss N (x + 2 * Real.pi) = phaseGainLoss N x := by
  simp [phaseGainLoss_def]

/-- Shifting the frequency by an integer multiple of `2 * π` preserves `normalizedPhaseGain`. -/
@[simp]
theorem normalizedPhaseGain_add_int_mul_two_pi (N : ℕ) (x : ℝ) (γ : ℤ) :
    normalizedPhaseGain N (x + 2 * γ * Real.pi) = normalizedPhaseGain N x := by
  simp [normalizedPhaseGain_def, phaseSum_add_int_mul_two_pi]

/-- Shifting the frequency by an integer multiple of `2 * π` preserves `phaseGainLoss`. -/
@[simp]
theorem phaseGainLoss_add_int_mul_two_pi (N : ℕ) (x : ℝ) (γ : ℤ) :
    phaseGainLoss N (x + 2 * γ * Real.pi) = phaseGainLoss N x := by
  simp [phaseGainLoss_def]

/-- Fejér–Dirichlet sine-squared quotient formula for `normalizedPhaseGain` away from
`2 * π * ℤ`. -/
theorem normalizedPhaseGain_eq_sin_div_sin {N : ℕ} {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    normalizedPhaseGain N x = Real.sin (N * x / 2) ^ 2 / (N * Real.sin (x / 2) ^ 2) := by
  rw [normalizedPhaseGain_def, normSq_phaseSum_eq_sin_div_sin hx]
  ring

/-- Trigonometric quotient formula for `phaseGainLoss` away from `2 * π * ℤ`. -/
theorem phaseGainLoss_eq_sin_div_sin {N : ℕ} {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    phaseGainLoss N x = N - Real.sin (N * x / 2) ^ 2 / (N * Real.sin (x / 2) ^ 2) := by
  rw [phaseGainLoss_def, normalizedPhaseGain_eq_sin_div_sin hx]

/-- Bartlett-weighted cosine expansion of `normalizedPhaseGain` for `0 < N`. -/
theorem normalizedPhaseGain_eq_sum_cos {N : ℕ} (hN : 0 < N) (x : ℝ) :
    normalizedPhaseGain N x =
      1 + (2 / N) * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.cos (d * x) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [normalizedPhaseGain_def, normSq_phaseSum_eq_sum_cos]
  field_simp
  simp only [mul_comm _ x]

/-- Singularity-free Bartlett-weighted sine-squared representation of `phaseGainLoss` for
`0 < N`. -/
theorem phaseGainLoss_eq_sum_sin_sq {N : ℕ} (hN : 0 < N) (x : ℝ) :
    phaseGainLoss N x =
      (4 / N) * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [phaseGainLoss_def, normalizedPhaseGain_def]
  calc
    (N : ℝ) - ‖phaseSum N x‖ ^ 2 / (N : ℝ)
        = ((N : ℝ) ^ 2 - ‖phaseSum N x‖ ^ 2) / (N : ℝ) := by field_simp
    _ = (4 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2) /
          (N : ℝ) := by rw [natCast_sq_sub_normSq_phaseSum]
    _ = (4 / (N : ℝ)) *
          ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 := by ring

/-! ### 2. Global Bounds, Extremal Equality, and Main-Lobe Monotonicity -/

/-- Nonnegativity of `normalizedPhaseGain N x` for all `N : ℕ` and `x : ℝ`. -/
theorem normalizedPhaseGain_nonneg (N : ℕ) (x : ℝ) : 0 ≤ normalizedPhaseGain N x := by
  rw [normalizedPhaseGain_def]
  positivity

/-- Global upper bound `normalizedPhaseGain N x ≤ N` for `0 < N`. -/
theorem normalizedPhaseGain_le {N : ℕ} (hN : 0 < N) (x : ℝ) :
    normalizedPhaseGain N x ≤ N := by
  rw [normalizedPhaseGain_def, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  simpa [sq] using normSq_phaseSum_le N x

/-- Nonnegativity of the gain deviation `phaseGainLoss N x` for `0 < N`. -/
theorem phaseGainLoss_nonneg {N : ℕ} (hN : 0 < N) (x : ℝ) :
    0 ≤ phaseGainLoss N x := by
  rw [phaseGainLoss_def, sub_nonneg]
  exact normalizedPhaseGain_le hN x

/-- Global upper bound `phaseGainLoss N x ≤ N` for all `N : ℕ` and `x : ℝ`. -/
theorem phaseGainLoss_le (N : ℕ) (x : ℝ) :
    phaseGainLoss N x ≤ N := by
  rw [phaseGainLoss_def]
  linarith [normalizedPhaseGain_nonneg N x]

/-- For `2 ≤ N`, the normalized Fejér–Dirichlet gain attains its peak `N` if and only if `x` is an
integer multiple of `2 * π`. -/
theorem normalizedPhaseGain_eq_self_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    normalizedPhaseGain N x = N ↔ ∃ γ : ℤ, x = 2 * γ * Real.pi := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalizedPhaseGain_def, div_eq_iff hN0, ← sq, normSq_phaseSum_eq_iff hN x]

/-- For `2 ≤ N`, the gain deviation vanishes if and only if `x` is an integer multiple of
`2 * π`. -/
theorem phaseGainLoss_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    phaseGainLoss N x = 0 ↔ ∃ γ : ℤ, x = 2 * γ * Real.pi := by
  rw [phaseGainLoss_def, sub_eq_zero, eq_comm, normalizedPhaseGain_eq_self_iff hN x]

/-- Monotonicity of `phaseGainLoss N` on the main lobe `[0, π / N]`. -/
theorem phaseGainLoss_mono_on {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : N * y ≤ Real.pi) :
    phaseGainLoss N x ≤ phaseGainLoss N y := by
  rw [phaseGainLoss_eq_sum_sin_sq hN x, phaseGainLoss_eq_sum_sin_sq hN y]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
  rw [Finset.mem_Ico] at hd
  have hy0 : 0 ≤ y := hx.trans hxy
  have hdN : (d : ℝ) ≤ N := Nat.cast_le.mpr hd.2.le
  have hdx0 : 0 ≤ (d : ℝ) * x / 2 := by positivity
  have hdx_neg : -(Real.pi / 2) ≤ (d : ℝ) * x / 2 := by linarith [Real.pi_pos]
  have hdxy : (d : ℝ) * x / 2 ≤ (d : ℝ) * y / 2 := by gcongr
  have hdyπ2 : (d : ℝ) * y / 2 ≤ Real.pi / 2 := by
    have hdyN : (d : ℝ) * y ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_right hdN hy0
    linarith
  have hdyπ : (d : ℝ) * y / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin ((d : ℝ) * x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hdx0 (hdxy.trans hdyπ)
  have hsin_le : Real.sin ((d : ℝ) * x / 2) ≤ Real.sin ((d : ℝ) * y / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hdx_neg hdyπ2 hdxy
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nonneg hsin_le 2) (Nat.cast_nonneg _)

/-- Antitonicity of `normalizedPhaseGain N` on the main lobe `[0, π / N]`. -/
theorem normalizedPhaseGain_anti_on {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : N * y ≤ Real.pi) :
    normalizedPhaseGain N y ≤ normalizedPhaseGain N x := by
  have hloss := phaseGainLoss_mono_on hN hx hxy hy
  rw [phaseGainLoss_def, phaseGainLoss_def] at hloss
  linarith

/-- Strict monotonicity of `phaseGainLoss N` on the main lobe `[0, π / N]` when `2 ≤ N`. -/
theorem phaseGainLoss_strictMono_on {N : ℕ} (hN : 2 ≤ N) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : N * y ≤ Real.pi) :
    phaseGainLoss N x < phaseGainLoss N y := by
  have hNpos : 0 < N := by omega
  rw [phaseGainLoss_eq_sum_sin_sq hNpos x, phaseGainLoss_eq_sum_sin_sq hNpos y]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hterm_le : ∀ d ∈ Finset.Ico 1 N,
      ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 ≤
        ((N - d : ℕ) : ℝ) * Real.sin (d * y / 2) ^ 2 := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hy0 : 0 ≤ y := hx.trans hxy.le
    have hdN : (d : ℝ) ≤ N := Nat.cast_le.mpr hd.2.le
    have hdx0 : 0 ≤ (d : ℝ) * x / 2 := by positivity
    have hdx_neg : -(Real.pi / 2) ≤ (d : ℝ) * x / 2 := by linarith [Real.pi_pos]
    have hdxy : (d : ℝ) * x / 2 ≤ (d : ℝ) * y / 2 := by gcongr
    have hdyπ2 : (d : ℝ) * y / 2 ≤ Real.pi / 2 := by
      have hdyN : (d : ℝ) * y ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_right hdN hy0
      linarith
    have hdyπ : (d : ℝ) * y / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin_nonneg : 0 ≤ Real.sin ((d : ℝ) * x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hdx0 (hdxy.trans hdyπ)
    have hsin_le : Real.sin ((d : ℝ) * x / 2) ≤ Real.sin ((d : ℝ) * y / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two hdx_neg hdyπ2 hdxy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nonneg hsin_le 2) (Nat.cast_nonneg _)
  refine Finset.sum_lt_sum hterm_le ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN⟩, ?_⟩
  simp only [Nat.cast_one, one_mul]
  have hx0 : 0 ≤ x / 2 := by positivity
  have hx_neg : -(Real.pi / 2) ≤ x / 2 := by linarith [Real.pi_pos]
  have hxy2 : x / 2 < y / 2 := by linarith
  have hyπ2 : y / 2 < Real.pi / 2 := by
    have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (x / 2) < Real.sin (y / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two hx_neg hyπ2.le hxy2
  have hsq_lt : Real.sin (x / 2) ^ 2 < Real.sin (y / 2) ^ 2 :=
    pow_lt_pow_left₀ hsin_lt hsin_nonneg (by decide)
  have hcoeff_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_lt_mul_of_pos_left hsq_lt hcoeff_pos

/-- Strict antitonicity of `normalizedPhaseGain N` on `[0, π / N]` when `2 ≤ N`. -/
theorem normalizedPhaseGain_strictAnti_on {N : ℕ} (hN : 2 ≤ N) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : N * y ≤ Real.pi) :
    normalizedPhaseGain N y < normalizedPhaseGain N x := by
  have hloss := phaseGainLoss_strictMono_on hN hx hxy hy
  rw [phaseGainLoss_def, phaseGainLoss_def] at hloss
  linarith

/-! ### 3. Elementary Sine-Squared Bounds and Finite Moment Sums -/

/-- Elementary global upper bound `sin u ^ 2 ≤ u ^ 2` for all `u : ℝ`. -/
theorem sin_sq_le_sq (u : ℝ) : Real.sin u ^ 2 ≤ u ^ 2 :=
  Real.sin_sq_le_sq

/-- Elementary global quartic–quadratic lower bound `u ^ 2 - u ^ 4 / 3 ≤ sin u ^ 2` for all
`u : ℝ`. -/
theorem sq_sub_pow_four_div_three_le_sin_sq (u : ℝ) :
    u ^ 2 - u ^ 4 / 3 ≤ Real.sin u ^ 2 := by
  wlog hu : 0 ≤ u
  · have hneg : 0 ≤ -u := neg_nonneg.mpr (le_of_not_ge hu)
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    simpa [h4] using this (-u) hneg
  rcases le_or_gt (u ^ 2) 3 with hu3 | hu3
  · have h0 : 0 ≤ u - u ^ 3 / 6 := by
      have hfac : u - u ^ 3 / 6 = u * (6 - u ^ 2) / 6 := by ring
      rw [hfac]
      have h6 : 0 ≤ 6 - u ^ 2 := by linarith
      positivity
    have hsin : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu
    have hsq : (u - u ^ 3 / 6) ^ 2 ≤ Real.sin u ^ 2 :=
      pow_le_pow_left₀ h0 hsin 2
    have hexp : u ^ 2 - u ^ 4 / 3 ≤ (u - u ^ 3 / 6) ^ 2 := by
      have hdiff : (u - u ^ 3 / 6) ^ 2 - (u ^ 2 - u ^ 4 / 3) = u ^ 6 / 36 := by ring
      have hpos : 0 ≤ u ^ 6 / 36 := by positivity
      linarith
    exact hexp.trans hsq
  · have hnonpos : u ^ 2 - u ^ 4 / 3 ≤ 0 := by
      have hfac : u ^ 2 - u ^ 4 / 3 = u ^ 2 * (3 - u ^ 2) / 3 := by ring
      rw [hfac]
      have h3 : u ^ 2 * (3 - u ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith)
      linarith
    exact hnonpos.trans (sq_nonneg _)

private lemma sum_Ico_sq (M : ℕ) :
    ∑ d ∈ Finset.Ico 1 (M + 1), (d : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_Ico_pow_four (M : ℕ) :
    ∑ d ∈ Finset.Ico 1 (M + 1), (d : ℝ) ^ 4 =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) *
        (3 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) / 30 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_Ico_sub_mul_pow_succ (k m : ℕ) :
    ∑ d ∈ Finset.Ico 1 (k + 1), ((k + 1 - d : ℕ) : ℝ) * (d : ℝ) ^ m =
      (∑ d ∈ Finset.Ico 1 k, ((k - d : ℕ) : ℝ) * (d : ℝ) ^ m) +
        ∑ d ∈ Finset.Ico 1 (k + 1), (d : ℝ) ^ m := by
  cases k with
  | zero =>
    simp
  | succ n =>
    have hsplit :
        ∑ d ∈ Finset.Ico 1 (n + 2), ((n + 2 - d : ℕ) : ℝ) * (d : ℝ) ^ m =
          (∑ d ∈ Finset.Ico 1 (n + 2), ((n + 1 - d : ℕ) : ℝ) * (d : ℝ) ^ m) +
            ∑ d ∈ Finset.Ico 1 (n + 2), (d : ℝ) ^ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      have hsub : n + 2 - d = (n + 1 - d) + 1 := by omega
      have hsubR : ((n + 2 - d : ℕ) : ℝ) = ((n + 1 - d : ℕ) : ℝ) + 1 := by
        exact_mod_cast hsub
      rw [hsubR]
      ring
    have htop :
        ∑ d ∈ Finset.Ico 1 (n + 2), ((n + 1 - d : ℕ) : ℝ) * (d : ℝ) ^ m =
          ∑ d ∈ Finset.Ico 1 (n + 1), ((n + 1 - d : ℕ) : ℝ) * (d : ℝ) ^ m := by
      rw [Finset.sum_Ico_succ_top (by omega)]
      simp
    rw [hsplit, htop]

/-- Exact finite sum identity `∑_{1 ≤ d < N} (N - d) * d ^ 2 = N ^ 2 * (N ^ 2 - 1) / 12`. -/
theorem sum_Ico_sub_mul_sq (N : ℕ) :
    ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_sub_mul_pow_succ, ih, sum_Ico_sq]
    push_cast
    ring

/-- Exact finite sum identity
`∑_{1 ≤ d < N} (N - d) * d ^ 4 = N ^ 2 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) / 60`. -/
theorem sum_Ico_sub_mul_pow_four (N : ℕ) :
    ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 4 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 60 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_sub_mul_pow_succ, ih, sum_Ico_pow_four]
    push_cast
    ring

/-! ### 4. Non-Asymptotic Quadratic Approximation and Small-Angle Limit -/

/-- Non-asymptotic quadratic upper bound on `phaseGainLoss N x` for all `0 < N` and `x : ℝ`. -/
theorem phaseGainLoss_le_quadratic {N : ℕ} (hN : 0 < N) (x : ℝ) :
    phaseGainLoss N x ≤ (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [phaseGainLoss_eq_sum_sin_sq hN x]
  have hsum :
      ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 ≤
        (∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2) * (x ^ 2 / 4) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hsin : Real.sin ((d : ℝ) * x / 2) ^ 2 ≤ (d : ℝ) ^ 2 * (x ^ 2 / 4) := by
      have hsq := sin_sq_le_sq ((d : ℝ) * x / 2)
      have halg : ((d : ℝ) * x / 2) ^ 2 = (d : ℝ) ^ 2 * (x ^ 2 / 4) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg (N - d))).trans_eq (by ring)
  have hmul :
      (4 / (N : ℝ)) * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 ≤
        (4 / (N : ℝ)) *
          ((∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2) * (x ^ 2 / 4)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  rw [sum_Ico_sub_mul_sq] at hmul
  have heq :
      (4 / (N : ℝ)) * (((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12) * (x ^ 2 / 4)) =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 := by
    field_simp
  exact hmul.trans_eq heq

/-- Simplified cubic-times-square upper bound `phaseGainLoss N x ≤ N ^ 3 / 12 * x ^ 2` for all
`0 < N` and `x : ℝ`. -/
theorem phaseGainLoss_le_cubic_mul_sq {N : ℕ} (hN : 0 < N) (x : ℝ) :
    phaseGainLoss N x ≤ (N : ℝ) ^ 3 / 12 * x ^ 2 := by
  have hquad := phaseGainLoss_le_quadratic hN x
  have hdiff :
      (N : ℝ) ^ 3 / 12 * x ^ 2 - (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 =
        (N : ℝ) / 12 * x ^ 2 := by
    ring
  have hnonneg : 0 ≤ (N : ℝ) / 12 * x ^ 2 := by positivity
  linarith

/-- Non-asymptotic quartic–quadratic lower bound on `phaseGainLoss N x` for all `0 < N` and
`x : ℝ`. -/
theorem quadratic_sub_quartic_le_phaseGainLoss {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 -
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720 * x ^ 4 ≤
      phaseGainLoss N x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [phaseGainLoss_eq_sum_sin_sq hN x]
  have hsum :
      (∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2) * (x ^ 2 / 4) -
          (∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 4) * (x ^ 4 / 48) ≤
        ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hlow :
        (d : ℝ) ^ 2 * (x ^ 2 / 4) - (d : ℝ) ^ 4 * (x ^ 4 / 48) ≤
          Real.sin ((d : ℝ) * x / 2) ^ 2 := by
      have hsq := sq_sub_pow_four_div_three_le_sin_sq ((d : ℝ) * x / 2)
      have halg :
          ((d : ℝ) * x / 2) ^ 2 - ((d : ℝ) * x / 2) ^ 4 / 3 =
            (d : ℝ) ^ 2 * (x ^ 2 / 4) - (d : ℝ) ^ 4 * (x ^ 4 / 48) := by
        ring
      linarith
    have hmul_le := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (N - d))
    have halg2 :
        ((N - d : ℕ) : ℝ) * ((d : ℝ) ^ 2 * (x ^ 2 / 4) - (d : ℝ) ^ 4 * (x ^ 4 / 48)) =
          ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2 * (x ^ 2 / 4) -
            ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 4 * (x ^ 4 / 48) := by
      ring
    linarith
  have hmul :
      (4 / (N : ℝ)) *
          ((∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 2) * (x ^ 2 / 4) -
            (∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * (d : ℝ) ^ 4) * (x ^ 4 / 48)) ≤
        (4 / (N : ℝ)) * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  rw [sum_Ico_sub_mul_sq, sum_Ico_sub_mul_pow_four] at hmul
  have heq :
      (4 / (N : ℝ)) *
          (((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12) * (x ^ 2 / 4) -
            ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 60) * (x ^ 4 / 48)) =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 -
          (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720 * x ^ 4 := by
    field_simp
    ring
  exact hmul.trans_eq' heq

/-- Equivalent two-sided quadratic–quartic lower bound on `normalizedPhaseGain N x` for `0 < N`. -/
theorem sub_quadratic_le_normalizedPhaseGain {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (N : ℝ) - (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 ≤ normalizedPhaseGain N x := by
  have h := phaseGainLoss_le_quadratic hN x
  rw [phaseGainLoss_def] at h
  linarith

/-- Equivalent two-sided quadratic–quartic upper bound on `normalizedPhaseGain N x` for
`0 < N`. -/
theorem normalizedPhaseGain_le_sub_quadratic_add_quartic {N : ℕ} (hN : 0 < N) (x : ℝ) :
    normalizedPhaseGain N x ≤
      (N : ℝ) - (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 +
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720 * x ^ 4 := by
  have h := quadratic_sub_quartic_le_phaseGainLoss hN x
  rw [phaseGainLoss_def] at h
  linarith

/-- Explicit cubic-approximation error bound
`|phaseGainLoss N x - N ^ 3 / 12 * x ^ 2| ≤ N / 12 * x ^ 2 + N ^ 5 / 360 * x ^ 4` for all
`0 < N` and `x : ℝ`. -/
theorem abs_phaseGainLoss_sub_cubic_le {N : ℕ} (hN : 0 < N) (x : ℝ) :
    |phaseGainLoss N x - (N : ℝ) ^ 3 / 12 * x ^ 2| ≤
      (N : ℝ) / 12 * x ^ 2 + (N : ℝ) ^ 5 / 360 * x ^ 4 := by
  have hupper :
      phaseGainLoss N x - (N : ℝ) ^ 3 / 12 * x ^ 2 ≤
        (N : ℝ) / 12 * x ^ 2 + (N : ℝ) ^ 5 / 360 * x ^ 4 := by
    have hcubic := phaseGainLoss_le_cubic_mul_sq hN x
    have hnonneg : 0 ≤ (N : ℝ) / 12 * x ^ 2 + (N : ℝ) ^ 5 / 360 * x ^ 4 := by positivity
    linarith
  have hlower :
      -((N : ℝ) / 12 * x ^ 2 + (N : ℝ) ^ 5 / 360 * x ^ 4) ≤
        phaseGainLoss N x - (N : ℝ) ^ 3 / 12 * x ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hpoly :
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) ≤ 2 * (N : ℝ) ^ 5 := by
      have hfac :
          2 * (N : ℝ) ^ 5 - (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) =
            (N : ℝ) * (5 * ((N : ℝ) - 1) ^ 2 + 10 * ((N : ℝ) - 1) + 2) := by
        ring
      have hnonneg : 0 ≤ (N : ℝ) * (5 * ((N : ℝ) - 1) ^ 2 + 10 * ((N : ℝ) - 1) + 2) := by
        have hm1 : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr h1
        positivity
      linarith
    have hquartic :
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720 * x ^ 4 ≤
          (N : ℝ) ^ 5 / 360 * x ^ 4 := by
      have hx4 : 0 ≤ x ^ 4 / 720 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hpoly hx4
      have hl :
          (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) * (x ^ 4 / 720) =
            (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720 * x ^ 4 := by
        ring
      have hr : 2 * (N : ℝ) ^ 5 * (x ^ 4 / 720) = (N : ℝ) ^ 5 / 360 * x ^ 4 := by ring
      linarith
    have hlow_loss := quadratic_sub_quartic_le_phaseGainLoss hN x
    have hquad_split :
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * x ^ 2 =
          (N : ℝ) ^ 3 / 12 * x ^ 2 - (N : ℝ) / 12 * x ^ 2 := by
      ring
    linarith
  exact abs_sub_le_iff.mpr ⟨hupper, by linarith⟩

/-- Small-angle quadratic limit `lim_{x → 0} phaseGainLoss N x / x ^ 2 = N * (N ^ 2 - 1) / 12`
for every `0 < N`. -/
theorem tendsto_phaseGainLoss_div_sq {N : ℕ} (hN : 0 < N) :
    Filter.Tendsto (fun x : ℝ ↦ phaseGainLoss N x / x ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12)) := by
  let c : ℝ := (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12
  let d : ℝ := (N : ℝ) * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 - 3) / 720
  have hlow_tend :
      Filter.Tendsto (fun x : ℝ ↦ c - d * x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    have hcont : Continuous (fun x : ℝ ↦ c - d * x ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhigh_tend :
      Filter.Tendsto (fun _ : ℝ ↦ c) (nhdsWithin 0 {0}ᶜ) (nhds c) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hx0 : x ≠ 0 := hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hle := div_le_div_of_nonneg_right (quadratic_sub_quartic_le_phaseGainLoss hN x) hx2.le
    have hl : (c * x ^ 2 - d * x ^ 4) / x ^ 2 = c - d * x ^ 2 := by
      field_simp
    exact hle.trans_eq' hl
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hx0 : x ≠ 0 := hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hle := div_le_div_of_nonneg_right (phaseGainLoss_le_quadratic hN x) hx2.le
    have hr : c * x ^ 2 / x ^ 2 = c := mul_div_cancel_right₀ c hx2.ne'
    exact hle.trans_eq hr

/-! ### 5. Concrete Evaluations and Sharpness Witnesses -/

/-- Exact formula `normalizedPhaseGain 2 x = 1 + cos x` at order `N = 2`. -/
theorem normalizedPhaseGain_two_eq (x : ℝ) :
    normalizedPhaseGain 2 x = 1 + Real.cos x := by
  rw [normalizedPhaseGain_eq_sum_cos (by decide)]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco]
  norm_num

/-- Exact formula `phaseGainLoss 2 x = 1 - cos x` at order `N = 2`. -/
theorem phaseGainLoss_two_eq (x : ℝ) :
    phaseGainLoss 2 x = 1 - Real.cos x := by
  rw [phaseGainLoss_def, normalizedPhaseGain_two_eq]
  ring

/-- Main-lobe endpoint evaluation `normalizedPhaseGain 2 (π / 2) = 1`. -/
theorem normalizedPhaseGain_two_pi_div_two :
    normalizedPhaseGain 2 (Real.pi / 2) = 1 := by
  rw [normalizedPhaseGain_two_eq, Real.cos_pi_div_two, add_zero]

/-- Main-lobe endpoint evaluation `phaseGainLoss 2 (π / 2) = 1`. -/
theorem phaseGainLoss_two_pi_div_two :
    phaseGainLoss 2 (Real.pi / 2) = 1 := by
  rw [phaseGainLoss_two_eq, Real.cos_pi_div_two, sub_zero]

/-- Exact cancellation witness `normalizedPhaseGain 2 π = 0`, attaining the lower bound `0`. -/
theorem normalizedPhaseGain_two_pi :
    normalizedPhaseGain 2 Real.pi = 0 := by
  rw [normalizedPhaseGain_two_eq, Real.cos_pi, add_neg_cancel]

/-- Maximum gain-loss witness `phaseGainLoss 2 π = 2`, attaining `phaseGainLoss N x ≤ N`. -/
theorem phaseGainLoss_two_pi :
    phaseGainLoss 2 Real.pi = 2 := by
  rw [phaseGainLoss_two_eq, Real.cos_pi]
  norm_num

/-- Sidelobe non-monotonicity witness `phaseGainLoss 2 (2 * π) = 0 < 2 = phaseGainLoss 2 π`. -/
theorem phaseGainLoss_two_two_pi :
    phaseGainLoss 2 (2 * Real.pi) = 0 := by
  rw [phaseGainLoss_two_eq, Real.cos_two_pi, sub_self]

/-- First sidelobe null witness `normalizedPhaseGain 3 (2 * π / 3) = 0`. -/
theorem normalizedPhaseGain_three_two_pi_div_three :
    normalizedPhaseGain 3 (2 * Real.pi / 3) = 0 := by
  rw [normalizedPhaseGain_def, normSq_phaseSum_three_two_pi_div_three, zero_div]

/-- First sidelobe full-loss witness `phaseGainLoss 3 (2 * π / 3) = 3`. -/
theorem phaseGainLoss_three_two_pi_div_three :
    phaseGainLoss 3 (2 * Real.pi / 3) = 3 := by
  rw [phaseGainLoss_def, normalizedPhaseGain_three_two_pi_div_three, sub_zero]
  norm_num

/-- Explicit rational quadratic enclosure `15 / 32 ≤ phaseGainLoss 3 (1 / 2) ≤ 1 / 2` at order
`N = 3` and frequency `x = 1 / 2`. -/
theorem phaseGainLoss_three_half_mem_Icc :
    15 / 32 ≤ phaseGainLoss 3 (1 / 2) ∧ phaseGainLoss 3 (1 / 2) ≤ 1 / 2 := by
  have hlo := quadratic_sub_quartic_le_phaseGainLoss (N := 3) (by decide) (1 / 2)
  have hhi := phaseGainLoss_le_quadratic (N := 3) (by decide) (1 / 2)
  norm_num at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Explicit small-angle rational quadratic enclosure at order `N = 64` and frequency
`x = 1 / 10000`. -/
theorem phaseGainLoss_sixtyFour_witness :
    273 / 1250000 - 745199 / 2500000000000000 ≤ phaseGainLoss 64 (1 / 10000) ∧
      phaseGainLoss 64 (1 / 10000) ≤ 273 / 1250000 := by
  have hlo := quadratic_sub_quartic_le_phaseGainLoss (N := 64) (by decide) (1 / 10000)
  have hhi := phaseGainLoss_le_quadratic (N := 64) (by decide) (1 / 10000)
  norm_num at hlo hhi
  exact ⟨by linarith, hhi⟩

end Fourier
