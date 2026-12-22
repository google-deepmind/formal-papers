module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# One-Sided Exponential Sums and Fejér–Dirichlet Kernels

This module develops the one-sided complex exponential sum
`Fourier.phaseSum N x = ∑ n : Fin N, Complex.exp (Complex.I * (n : ℕ) * x)` for `N : ℕ` and
`x : ℝ`, together with its algebraic, trigonometric, and extremal properties:

1. **Basic properties and symmetries**: evaluations at `N = 0`, `N = 1`, and `x = 0`, one-step
   recurrence in `N`, conjugate reflection under `x ↦ -x`, `2π`-periodicity and integer
   `2π`-shift invariance, and triangle-inequality bounds `‖phaseSum N x‖ ≤ N` and
   `‖phaseSum N x‖² ≤ N²`.
2. **Geometric-series closed form**: the cleared-denominator telescoping identity
   `phaseSum N x * (exp (I * x) - 1) = exp (I * N * x) - 1`, the half-angle trigonometric quotient
   `phaseSum N x = exp (I * (N - 1) * x / 2) * (sin (N * x / 2) / sin (x / 2))` away from
   `2πℤ`, and the Fejér-type squared modulus `‖phaseSum N x‖² = sin²(N x / 2) / sin²(x / 2)`.
3. **Bartlett-weighted cosine expansion and squared-norm defect**: the autocorrelation expansion
   `‖phaseSum N x‖² = N + 2 ∑_{1 ≤ d < N} (N - d) cos (d x)` and the nonnegative sine-squared
   defect `N² - ‖phaseSum N x‖² = 4 ∑_{1 ≤ d < N} (N - d) sin²(d x / 2)`.
4. **Extremal equality characterization and concrete witnesses**: for `2 ≤ N`, equality
   `‖phaseSum N x‖ = N` (equivalently `‖phaseSum N x‖² = N²`) holds if and only if
   `x ∈ 2πℤ`, contrasted with `‖phaseSum 1 π‖ = 1` at `N = 1` and exact cancellation witnesses
   `‖phaseSum 2 π‖² = 0` and `‖phaseSum 3 (2π / 3)‖² = 0`.

## Main declarations

* `Fourier.phaseSum`, `Fourier.phaseSum_def`, `Fourier.phaseSum_zero`, `Fourier.phaseSum_one`,
  `Fourier.phaseSum_at_zero`, `Fourier.phaseSum_succ`, `Fourier.phaseSum_neg`,
  `Fourier.phaseSum_add_two_pi`, `Fourier.phaseSum_add_int_mul_two_pi`, `Fourier.norm_phaseSum_le`,
  `Fourier.normSq_phaseSum_le`: definition, base values, symmetries, periodicity, and triangle
  bounds for the one-sided exponential sum.
* `Fourier.phaseSum_mul_exp_sub_one`, `Fourier.phaseSum_eq_exp_mul_sin_div_sin`,
  `Fourier.normSq_phaseSum_eq_sin_div_sin`: geometric-series identity and half-angle trigonometric
  closed forms.
* `Fourier.normSq_phaseSum_eq_sum_cos`, `Fourier.natCast_sq_sub_normSq_phaseSum`: Bartlett-weighted
  cosine expansion and sine-squared defect from `N²`.
* `Fourier.norm_phaseSum_eq_iff`, `Fourier.normSq_phaseSum_eq_iff`: characterization of extremal
  equality `‖phaseSum N x‖ = N` for `2 ≤ N`.
* `Fourier.normSq_phaseSum_two_pi`, `Fourier.norm_phaseSum_one_pi`,
  `Fourier.normSq_phaseSum_three_two_pi_div_three`: cancellation and `N = 1` sharpness witnesses.

## References

* Juha Park, Ian P. Roberts, Wonjae Shin, *Beyond Beam Sweeping: One-Shot Satellite Acquisition
  with Doppler-Aware Rainbow Beamforming*, arXiv:2512.22828 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

namespace Fourier

/-! ### 1. Definition, Symmetries, Periodicity, and Triangle Bounds -/

/-- One-sided complex exponential sum $\sum_{n=0}^{N-1} e^{i n x}$ of length `N : ℕ` at real
frequency `x : ℝ`. -/
def phaseSum (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n : Fin N, Complex.exp (Complex.I * (n : ℕ) * x)

/-- Definitional unfolding of `Fourier.phaseSum`. -/
theorem phaseSum_def (N : ℕ) (x : ℝ) :
    phaseSum N x = ∑ n : Fin N, Complex.exp (Complex.I * (n : ℕ) * x) :=
  rfl

/-- At length `N = 0`, the one-sided exponential sum vanishes. -/
@[simp, grind =]
theorem phaseSum_zero (x : ℝ) : phaseSum 0 x = 0 := by
  simp [phaseSum_def]

/-- At length `N = 1`, the one-sided exponential sum is identically `1`. -/
@[simp, grind =]
theorem phaseSum_one (x : ℝ) : phaseSum 1 x = 1 := by
  simp [phaseSum_def]

/-- At frequency `x = 0`, the one-sided exponential sum equals `N`. -/
@[simp]
theorem phaseSum_at_zero (N : ℕ) : phaseSum N 0 = N := by
  simp [phaseSum_def]

/-- One-step recurrence `phaseSum (N + 1) x = phaseSum N x + exp (I * N * x)`. -/
theorem phaseSum_succ (N : ℕ) (x : ℝ) :
    phaseSum (N + 1) x = phaseSum N x + Complex.exp (Complex.I * N * x) := by
  simp [phaseSum_def, Fin.sum_univ_castSucc]

/-- Negating the frequency conjugates the one-sided exponential sum. -/
theorem phaseSum_neg (N : ℕ) (x : ℝ) : phaseSum N (-x) = star (phaseSum N x) := by
  rw [phaseSum_def, phaseSum_def, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_neg]

/-- Periodicity of `phaseSum` with period `2 * π`. -/
theorem phaseSum_add_two_pi (N : ℕ) (x : ℝ) :
    phaseSum N (x + 2 * Real.pi) = phaseSum N x := by
  rw [phaseSum_def, phaseSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : Complex.I * ((n : ℕ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * ((n : ℕ) : ℂ) * (x : ℂ) + (n : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Shifting the frequency by an integer multiple of `2 * π` preserves `phaseSum`. -/
theorem phaseSum_add_int_mul_two_pi (N : ℕ) (x : ℝ) (γ : ℤ) :
    phaseSum N (x + 2 * γ * Real.pi) = phaseSum N x := by
  rw [phaseSum_def, phaseSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : Complex.I * ((n : ℕ) : ℂ) * ((x + 2 * (γ : ℝ) * Real.pi : ℝ) : ℂ) =
      Complex.I * ((n : ℕ) : ℂ) * (x : ℂ) +
        (((n : ℕ) : ℤ) * γ : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Triangle-inequality upper bound `‖phaseSum N x‖ ≤ N`. -/
theorem norm_phaseSum_le (N : ℕ) (x : ℝ) : ‖phaseSum N x‖ ≤ N := by
  rw [phaseSum_def]
  calc
    ‖∑ n : Fin N, Complex.exp (Complex.I * (n : ℕ) * x)‖
        ≤ ∑ n : Fin N, ‖Complex.exp (Complex.I * (n : ℕ) * x)‖ := norm_sum_le _ _
    _ = ∑ _n : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show Complex.I * ((n : ℕ) : ℂ) * (x : ℂ) = (((n : ℕ) * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    _ = N := by simp

/-- Squared-modulus upper bound `‖phaseSum N x‖ ^ 2 ≤ N ^ 2`. -/
theorem normSq_phaseSum_le (N : ℕ) (x : ℝ) : ‖phaseSum N x‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_phaseSum_le N x) 2

/-! ### 2. Geometric-Series Identity and Trigonometric Closed Forms -/

/-- Cleared-denominator geometric-series identity
`phaseSum N x * (exp (I * x) - 1) = exp (I * N * x) - 1`. -/
theorem phaseSum_mul_exp_sub_one (N : ℕ) (x : ℝ) :
    phaseSum N x * (Complex.exp (Complex.I * x) - 1) = Complex.exp (Complex.I * N * x) - 1 := by
  have hgeom : phaseSum N x = ∑ n ∈ Finset.range N, Complex.exp (Complex.I * x) ^ n := by
    rw [phaseSum_def, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ Complex.exp (Complex.I * n * x))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hgeom, geom_sum_mul, ← Complex.exp_natCast_mul]
  congr 2
  ring

private lemma exp_I_mul_sub_one (θ : ℝ) :
    Complex.exp (Complex.I * θ) - 1 =
      2 * Complex.I * Complex.exp (Complex.I * θ / 2) * Real.sin (θ / 2) := by
  have h1 : Complex.exp (Complex.I * θ) =
      Complex.exp (Complex.I * θ / 2) * Complex.exp (Complex.I * θ / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Complex.I * θ / 2) * Complex.exp (-(Complex.I * θ / 2)) := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsub : Complex.exp (Complex.I * θ / 2) - Complex.exp (-(Complex.I * θ / 2)) =
      2 * Complex.I * Real.sin (θ / 2) := by
    have hp : Complex.exp (Complex.I * θ / 2) =
        Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I := by
      rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    have hm : Complex.exp (-(Complex.I * θ / 2)) =
        Real.cos (θ / 2) - Real.sin (θ / 2) * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ) / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hp, hm]
    ring
  calc
    Complex.exp (Complex.I * θ) - 1
        = Complex.exp (Complex.I * θ / 2) *
            (Complex.exp (Complex.I * θ / 2) - Complex.exp (-(Complex.I * θ / 2))) := by
          rw [h1, h2]
          ring
    _ = 2 * Complex.I * Complex.exp (Complex.I * θ / 2) * Real.sin (θ / 2) := by
          rw [hsub]
          ring

/-- Half-angle trigonometric quotient formula for `phaseSum N x` away from `2 * π * ℤ`. -/
theorem phaseSum_eq_exp_mul_sin_div_sin {N : ℕ} {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    phaseSum N x =
      Complex.exp (Complex.I * ((N : ℝ) - 1) * x / 2) *
        (Real.sin (N * x / 2) / Real.sin (x / 2)) := by
  have hmul := phaseSum_mul_exp_sub_one N x
  have hNx : Complex.I * (N : ℂ) * x = Complex.I * ((N * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [exp_I_mul_sub_one x, hNx, exp_I_mul_sub_one (N * x)] at hmul
  have hden : (2 * Complex.I * Complex.exp (Complex.I * x / 2) * Real.sin (x / 2) : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) ?_
    exact Complex.ofReal_ne_zero.mpr hx
  apply mul_right_cancel₀ hden
  rw [hmul]
  have hexp : Complex.exp (Complex.I * ((N : ℝ) - 1) * x / 2) *
      Complex.exp (Complex.I * x / 2) =
      Complex.exp (Complex.I * ((N * x : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hxC : (Real.sin (x / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  symm
  calc
    Complex.exp (Complex.I * ((N : ℝ) - 1) * x / 2) *
        ((Real.sin (N * x / 2) : ℂ) / Real.sin (x / 2)) *
        (2 * Complex.I * Complex.exp (Complex.I * x / 2) * Real.sin (x / 2))
        = 2 * Complex.I *
            (Complex.exp (Complex.I * ((N : ℝ) - 1) * x / 2) * Complex.exp (Complex.I * x / 2)) *
            ((Real.sin (N * x / 2) : ℂ) * ((Real.sin (x / 2) : ℂ) / Real.sin (x / 2))) := by
          ring
    _ = 2 * Complex.I * Complex.exp (Complex.I * ((N * x : ℝ) : ℂ) / 2) *
          Real.sin (N * x / 2) := by
          rw [hexp, div_self hxC, mul_one]

/-- Squared modulus of `phaseSum N x` as `sin (N * x / 2) ^ 2 / sin (x / 2) ^ 2` whenever
`sin (x / 2) ≠ 0`. -/
theorem normSq_phaseSum_eq_sin_div_sin {N : ℕ} {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ‖phaseSum N x‖ ^ 2 = Real.sin (N * x / 2) ^ 2 / Real.sin (x / 2) ^ 2 := by
  rw [phaseSum_eq_exp_mul_sin_div_sin hx, norm_mul]
  have hexp_norm : ‖Complex.exp (Complex.I * ((N : ℝ) - 1) * x / 2)‖ = 1 := by
    rw [show Complex.I * ((N : ℝ) - 1) * x / 2 =
        (((((N : ℝ) - 1) * x / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, one_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow]

/-! ### 3. Bartlett-Weighted Cosine Expansion and Squared-Norm Defect -/

private lemma normSq_phaseSum_succ (N : ℕ) (x : ℝ) :
    ‖phaseSum (N + 1) x‖ ^ 2 =
      ‖phaseSum N x‖ ^ 2 + 1 + 2 * ∑ d ∈ Finset.Ico 1 (N + 1), Real.cos (d * x) := by
  rw [phaseSum_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have hw_normSq : Complex.normSq (Complex.exp (Complex.I * N * x)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      show Complex.I * (N : ℂ) * x = (((N : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hcross :
      (phaseSum N x * starRingEnd ℂ (Complex.exp (Complex.I * N * x))).re =
        ∑ d ∈ Finset.Ico 1 (N + 1), Real.cos (d * x) := by
    rw [phaseSum_def, ← Complex.exp_conj, Finset.sum_mul, Complex.re_sum]
    have hterm :
        (∑ n : Fin N,
          (Complex.exp (Complex.I * (n : ℕ) * x) *
            Complex.exp (starRingEnd ℂ (Complex.I * N * x))).re) =
          ∑ n : Fin N, Real.cos (((N - (n : ℕ) : ℕ) : ℝ) * x) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hconj : starRingEnd ℂ (Complex.I * (N : ℂ) * x) = -(Complex.I * N * x) := by
        simp
      have hexp :
          Complex.exp (Complex.I * (n : ℕ) * x) * Complex.exp (-(Complex.I * N * x)) =
            Complex.exp ((-(((N - (n : ℕ) : ℕ) : ℝ) * x) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hsub : ((N - (n : ℕ) : ℕ) : ℂ) = (N : ℂ) - (n : ℕ) := by
          exact_mod_cast Nat.cast_sub n.isLt.le
        push_cast
        rw [hsub]
        ring
      rw [hconj, hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hterm]
    refine Finset.sum_nbij (fun n : Fin N ↦ N - (n : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n _
      rw [Finset.mem_Ico]
      omega
    · intro n₁ _ n₂ _ h
      dsimp only at h
      have h1 : (n₁ : ℕ) < N := n₁.isLt
      have h2 : (n₂ : ℕ) < N := n₂.isLt
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_Ico] at hd
      refine ⟨⟨N - d, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      simp only []
      omega
  rw [Complex.normSq_eq_norm_sq, hw_normSq, hcross]

/-- Bartlett-weighted cosine expansion of `‖phaseSum N x‖ ^ 2`. -/
theorem normSq_phaseSum_eq_sum_cos (N : ℕ) (x : ℝ) :
    ‖phaseSum N x‖ ^ 2 =
      (N : ℝ) + 2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.cos (d * x) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [normSq_phaseSum_succ, ih]
    cases N with
    | zero =>
      simp
    | succ k =>
      have hins :
          Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) :=
        Nat.Ico_succ_right_eq_insert_Ico (by omega)
      have hnotmem : k + 1 ∉ Finset.Ico 1 (k + 1) := by
        simp
      rw [hins, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hcomb :
          (∑ d ∈ Finset.Ico 1 (k + 1), ((k + 1 - d : ℕ) : ℝ) * Real.cos (d * x)) +
            ∑ d ∈ Finset.Ico 1 (k + 1), Real.cos (d * x) =
          ∑ d ∈ Finset.Ico 1 (k + 1), ((k + 2 - d : ℕ) : ℝ) * Real.cos (d * x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Ico] at hd
        have hsub : k + 1 - d + 1 = k + 2 - d := by omega
        have hsubR : ((k + 1 - d : ℕ) : ℝ) + 1 = ((k + 2 - d : ℕ) : ℝ) := by
          exact_mod_cast hsub
        rw [← hsubR]
        ring
      have hlast : ((k + 2 - (k + 1) : ℕ) : ℝ) = 1 := by norm_num
      rw [hlast, one_mul]
      push_cast
      linarith [hcomb]

/-- Squared-norm defect `N ^ 2 - ‖phaseSum N x‖ ^ 2` expressed as a nonnegative weighted sum of
`sin (d * x / 2) ^ 2`. -/
theorem natCast_sq_sub_normSq_phaseSum (N : ℕ) (x : ℝ) :
    (N : ℝ) ^ 2 - ‖phaseSum N x‖ ^ 2 =
      4 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 := by
  have hzero := normSq_phaseSum_eq_sum_cos N 0
  rw [phaseSum_at_zero, Complex.norm_natCast] at hzero
  have hsum0 : (N : ℝ) ^ 2 =
      (N : ℝ) + 2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) := by
    simpa using hzero
  rw [hsum0, normSq_phaseSum_eq_sum_cos N x]
  have hdiff :
      ((N : ℝ) + 2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ)) -
        ((N : ℝ) + 2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.cos (d * x)) =
      2 * ((∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ)) -
        ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.cos (d * x)) := by
    ring
  rw [hdiff, ← Finset.sum_sub_distrib]
  have hcos : ∀ d ∈ Finset.Ico 1 N,
      ((N - d : ℕ) : ℝ) - ((N - d : ℕ) : ℝ) * Real.cos (d * x) =
        2 * (((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2) := by
    intro d _
    have h2 : Real.cos ((d : ℝ) * x) = 1 - 2 * Real.sin ((d : ℝ) * x / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((d : ℝ) * x / 2)
      have hpyth := Real.sin_sq_add_cos_sq ((d : ℝ) * x / 2)
      rw [show 2 * ((d : ℝ) * x / 2) = (d : ℝ) * x by ring] at h
      linarith
    rw [h2]
    ring
  rw [Finset.sum_congr rfl hcos, ← Finset.mul_sum]
  ring

/-! ### 4. Extremal Equality Characterization and Concrete Witnesses -/

/-- For `2 ≤ N`, `‖phaseSum N x‖ ^ 2 = N ^ 2` if and only if `x` is an integer multiple of
`2 * π`. -/
theorem normSq_phaseSum_eq_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ‖phaseSum N x‖ ^ 2 = (N : ℝ) ^ 2 ↔ ∃ γ : ℤ, x = 2 * γ * Real.pi := by
  constructor
  · intro hsq
    have hdef := natCast_sq_sub_normSq_phaseSum N x
    rw [hsq, sub_self] at hdef
    have hsum_zero :
        ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 = 0 := by
      linarith
    have hnonneg : ∀ d ∈ Finset.Ico 1 N,
        0 ≤ ((N - d : ℕ) : ℝ) * Real.sin (d * x / 2) ^ 2 := fun d _ ↦ by positivity
    have hmem : (1 : ℕ) ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, hN⟩
    have hterm1 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero 1 hmem
    have hcoeff_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin_sq : Real.sin (x / 2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hterm1 with h0 | h0
      · exact absurd h0 hcoeff_ne
      · simpa using h0
    have hsin : Real.sin (x / 2) = 0 := sq_eq_zero_iff.mp hsin_sq
    obtain ⟨γ, hγ⟩ := Real.sin_eq_zero_iff.mp hsin
    exact ⟨γ, by linarith⟩
  · rintro ⟨γ, rfl⟩
    have hper := phaseSum_add_int_mul_two_pi N 0 γ
    rw [zero_add] at hper
    rw [hper, phaseSum_at_zero, Complex.norm_natCast]

/-- For `2 ≤ N`, `‖phaseSum N x‖ = N` if and only if `x` is an integer multiple of `2 * π`. -/
theorem norm_phaseSum_eq_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ‖phaseSum N x‖ = N ↔ ∃ γ : ℤ, x = 2 * γ * Real.pi := by
  have hsq : ‖phaseSum N x‖ = N ↔ ‖phaseSum N x‖ ^ 2 = (N : ℝ) ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)).symm
  exact hsq.trans (normSq_phaseSum_eq_iff hN x)

/-- Concrete cancellation witness at `N = 2`, `x = π`: `‖phaseSum 2 π‖ ^ 2 = 0`. -/
theorem normSq_phaseSum_two_pi : ‖phaseSum 2 Real.pi‖ ^ 2 = 0 := by
  have hx : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    norm_num
  rw [normSq_phaseSum_eq_sin_div_sin hx]
  norm_num

/-- Sharpness witness at `N = 1`, `x = π`: `‖phaseSum 1 π‖ = 1` even though `π ∉ 2πℤ`. -/
theorem norm_phaseSum_one_pi : ‖phaseSum 1 Real.pi‖ = 1 := by
  rw [phaseSum_one, norm_one]

/-- Concrete cancellation witness at `N = 3`, `x = 2π / 3`: `‖phaseSum 3 (2π / 3)‖ ^ 2 = 0`. -/
theorem normSq_phaseSum_three_two_pi_div_three :
    ‖phaseSum 3 (2 * Real.pi / 3)‖ ^ 2 = 0 := by
  have hx : Real.sin ((2 * Real.pi / 3) / 2) ≠ 0 := by
    rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    positivity
  rw [normSq_phaseSum_eq_sin_div_sin hx,
    show ((3 : ℕ) : ℝ) * (2 * Real.pi / 3) / 2 = Real.pi by push_cast; ring, Real.sin_pi]
  norm_num

end Fourier
