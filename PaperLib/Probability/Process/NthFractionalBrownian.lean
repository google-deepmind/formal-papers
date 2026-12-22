module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.RingTheory.Binomial

import PaperLib.Probability.Process.PathDifferentiability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Nth-Order Fractional Brownian Motion: Kernel, Integral Recursion, and Existence

This module defines the `n`-th order fractional Brownian motion (`n`-fBm) normalization constant
`nfbmConst` and covariance kernel `nfbmCov` for arbitrary order `n : ℕ` and Hurst parameter `H : ℝ`,
establishes the double-integral recursion relating `(n + 1, H)` to `(n, H - 1)` via the Fundamental
Theorem of Calculus, defines the process predicate `IsNthOrderFractionalBrownianMotion`, proves
existence of an everywhere-continuous `(n - 1)`-times continuously differentiable realization on
`(0, ∞)` for every `n ≥ 1` and `n - 1 < H < n` by inductive integration and characteristic-function
Gaussianity, deduces positive semidefiniteness `isCovarianceKernel_nfbmCov` (with a sharp negative
witness at `H = 3 / 2, n = 1`), and transfers `C¹` (`n ≥ 2`) and `C²` (`n ≥ 3`) path regularity to
arbitrary `n`-fBm realizations.

## Main declarations

* `ProbabilityTheory.nfbmConst`, `ProbabilityTheory.nfbmConst_def`,
  `ProbabilityTheory.nfbmConst_apply`, `ProbabilityTheory.nfbmConst_pos`,
  `ProbabilityTheory.nfbmConst_pos_of_Ioo`, `ProbabilityTheory.nfbmConst_eq_const_sub_one`:
  normalization constant `C_H = (Γ(2H + 1) |sin(πH)|)⁻¹`, positivity, and shift recurrence.
* `ProbabilityTheory.nfbmCov`, `ProbabilityTheory.nfbmCov_def`,
  `ProbabilityTheory.nfbmCov_apply`, `ProbabilityTheory.nfbmCov_symm`,
  `ProbabilityTheory.nfbmCov_zero_left`, `ProbabilityTheory.nfbmCov_zero_right`,
  `ProbabilityTheory.nfbmCov_one_apply`, `ProbabilityTheory.nfbmCov_smul`,
  `ProbabilityTheory.nfbmCov_self`, `ProbabilityTheory.nfbmCov_self_pos`:
  `n`-th order fractional Brownian covariance kernel, symmetry, boundary vanishing, `n = 1`
  reduction, `2H`-self-similarity, and closed-form diagonal positivity.
* `ProbabilityTheory.nfbmCov_succ_eq_integral`: double-integral recursion from `(n, H - 1)` to
  `(n + 1, H)`.
* `ProbabilityTheory.IsNthOrderFractionalBrownianMotion`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.isProbabilityMeasure`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.aemeasurable`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.integrable_eval`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.memLp_two_eval`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.variance_eval`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.hasLaw_eval`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.eval_zero_ae_eq_zero`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.hasLaw_sub`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.integral_sub_sq`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.congr`:
  `n`-th order fractional Brownian motion predicate and marginal/increment laws.
* `ProbabilityTheory.exists_contDiff_isNthOrderFractionalBrownianMotion`,
  `ProbabilityTheory.isCovarianceKernel_nfbmCov`,
  `ProbabilityTheory.not_isCovarianceKernel_nfbmCov_two_one`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.ae_contDiffOn_Ioi_one`,
  `ProbabilityTheory.IsNthOrderFractionalBrownianMotion.ae_contDiffOn_Ioi_two`,
  `ProbabilityTheory.not_isNthOrderFractionalBrownianMotion_zero`:
  inductive `C^{n - 1}` realization, positive semidefiniteness with sharpness witness, law-transfer
  path smoothness (`C¹` for `n ≥ 2`, `C²` for `n ≥ 3`), and a proof that the zero process
  fails to be an `n`-fBm.

## References

* Xiyue Han, *A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional
  Brownian motion*, arXiv:2105.02385 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Normalization constant and covariance kernel -/

section NfbmKernel

/-- Normalization constant `(Real.Gamma (2 * H + 1) * |Real.sin (Real.pi * H)|)⁻¹` for
`n`-th order fractional Brownian motion with Hurst exponent `H : ℝ`. -/
noncomputable def nfbmConst (H : ℝ) : ℝ :=
  (Real.Gamma (2 * H + 1) * |Real.sin (Real.pi * H)|)⁻¹

/-- Definitional expansion of `nfbmConst`. -/
theorem nfbmConst_def (H : ℝ) :
    nfbmConst H = (Real.Gamma (2 * H + 1) * |Real.sin (Real.pi * H)|)⁻¹ := by
  unfold nfbmConst; rfl

/-- Pointwise evaluation formula for `nfbmConst`. -/
@[grind =]
theorem nfbmConst_apply (H : ℝ) :
    nfbmConst H = (Real.Gamma (2 * H + 1) * |Real.sin (Real.pi * H)|)⁻¹ := by
  unfold nfbmConst; rfl

/-- `nfbmConst H` is strictly positive whenever `0 < H` and `H` is not an integer. -/
theorem nfbmConst_pos {H : ℝ} (hH0 : 0 < H) (hH : ∀ k : ℤ, H ≠ k) : 0 < nfbmConst H := by
  rw [nfbmConst_apply, inv_pos]
  have hgam : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : Real.sin (Real.pi * H) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro k hk
    apply hH k
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (k : ℝ) * Real.pi = H * Real.pi := by linarith
    exact (mul_right_cancel₀ hpi heq).symm
  exact mul_pos hgam (abs_pos.mpr hsin)

/-- `nfbmConst H` is strictly positive on every open unit interval `(n - 1, n)` (`1 ≤ n`). -/
theorem nfbmConst_pos_of_Ioo {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) : 0 < nfbmConst H := by
  have hpos : 0 < H := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine nfbmConst_pos hpos fun k hk ↦ ?_
  subst hk
  have h1 : ((n : ℤ) : ℝ) - 1 < (k : ℝ) := by simpa using hH0
  have hlt1 : (n : ℤ) - 1 < k := by exact_mod_cast h1
  have hlt2 : k < (n : ℤ) := by exact_mod_cast hH1
  omega

/-- Shift recurrence for `nfbmConst` under `H ↦ H - 1` when `1 < H`. -/
theorem nfbmConst_eq_const_sub_one {H : ℝ} (hH : 1 < H) :
    nfbmConst H = (2 * H * (2 * H - 1))⁻¹ * nfbmConst (H - 1) := by
  have h2H : 2 * H ≠ 0 := by linarith
  have h2H1 : 2 * H - 1 ≠ 0 := by linarith
  have hgam1 : Real.Gamma (2 * H + 1) = 2 * H * Real.Gamma (2 * H) := Real.Gamma_add_one h2H
  have hgam2 : Real.Gamma (2 * H) = (2 * H - 1) * Real.Gamma (2 * (H - 1) + 1) := by
    conv_lhs => rw [show (2 : ℝ) * H = (2 * H - 1) + 1 by ring, Real.Gamma_add_one h2H1]
    rw [show 2 * (H - 1) + 1 = 2 * H - 1 by ring]
  have hsin : |Real.sin (Real.pi * H)| = |Real.sin (Real.pi * (H - 1))| := by
    rw [mul_sub_one, Real.sin_sub_pi, abs_neg]
  rw [nfbmConst_apply, nfbmConst_apply, hgam1, hgam2, hsin]
  rw [show 2 * H * ((2 * H - 1) * Real.Gamma (2 * (H - 1) + 1)) * |Real.sin (Real.pi * (H - 1))| =
      (Real.Gamma (2 * (H - 1) + 1) * |Real.sin (Real.pi * (H - 1))|) * (2 * H * (2 * H - 1)) by
    ring, _root_.mul_inv_rev]

/-- The **`n`-th order fractional Brownian motion covariance kernel** with Hurst exponent `H : ℝ`
and order `n : ℕ`. -/
noncomputable def nfbmCov (H : ℝ) (n : ℕ) (s t : ℝ≥0) : ℝ :=
  (-1 : ℝ) ^ n * (nfbmConst H / 2) *
    (|(t : ℝ) - (s : ℝ)| ^ (2 * H) -
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
        ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j)))

/-- Definitional expansion of `nfbmCov`. -/
theorem nfbmCov_def (H : ℝ) :
    nfbmCov H = fun (n : ℕ) (s t : ℝ≥0) ↦
      (-1 : ℝ) ^ n * (nfbmConst H / 2) *
        (|(t : ℝ) - (s : ℝ)| ^ (2 * H) -
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
            ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j))) := by
  unfold nfbmCov; rfl

/-- Pointwise evaluation formula for `nfbmCov`. -/
@[grind =]
theorem nfbmCov_apply (H : ℝ) (n : ℕ) (s t : ℝ≥0) :
    nfbmCov H n s t =
      (-1 : ℝ) ^ n * (nfbmConst H / 2) *
        (|(t : ℝ) - (s : ℝ)| ^ (2 * H) -
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
            ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j))) := by
  unfold nfbmCov; rfl

/-- Symmetry of `nfbmCov`: `nfbmCov H n s t = nfbmCov H n t s`. -/
theorem nfbmCov_symm (H : ℝ) (n : ℕ) (s t : ℝ≥0) : nfbmCov H n s t = nfbmCov H n t s := by
  simp only [nfbmCov_apply, abs_sub_comm]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j))]

private lemma two_mul_pos_of_sub_lt {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) :
    0 < 2 * H := by have : (1 : ℝ) ≤ n := by { exact_mod_cast hn }; linarith

private lemma two_mul_sub_nat_pos {n j : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH : (n : ℝ) - 1 < H) (hj : j < n) : 0 < 2 * H - (j : ℝ) := by
  have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (hj : j + 1 ≤ n)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Left boundary vanishing of `nfbmCov` when `1 ≤ n` and `(n : ℝ) - 1 < H`. -/
@[simp]
theorem nfbmCov_zero_left {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) (t : ℝ≥0) :
    nfbmCov H n 0 t = 0 := by
  rw [nfbmCov_apply, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
  have hsum :
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
        ((t : ℝ) ^ j * (0 : ℝ) ^ (2 * H - j) + (0 : ℝ) ^ j * (t : ℝ) ^ (2 * H - j))) =
        (t : ℝ) ^ (2 * H) := by
    rw [Finset.sum_eq_single 0]
    · simp [Real.zero_rpow (two_mul_pos_of_sub_lt hn hH).ne']
    · intro j hj hne
      simp [hne, Real.zero_rpow (two_mul_sub_nat_pos hn hH (Finset.mem_range.mp hj)).ne']
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0
  rw [hsum, sub_self, mul_zero]

/-- Right boundary vanishing of `nfbmCov` when `1 ≤ n` and `(n : ℝ) - 1 < H`. -/
@[simp]
theorem nfbmCov_zero_right {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) (s : ℝ≥0) :
    nfbmCov H n s 0 = 0 := by
  rw [nfbmCov_symm, nfbmCov_zero_left hn hH]

/-- At order `n = 1`, `nfbmCov H 1` reduces to `nfbmConst H * fbmCov H`. -/
theorem nfbmCov_one_apply (H : ℝ) (s t : ℝ≥0) :
    nfbmCov H 1 s t = nfbmConst H * fbmCov H s t := by
  rw [nfbmCov_apply, Finset.range_one, Finset.sum_singleton, fbmCov_apply]
  simp only [pow_one, pow_zero, Ring.choose_zero_right, Nat.cast_zero, sub_zero, one_mul]
  ring

/-- `2H`-self-similarity of `nfbmCov`: for `1 ≤ n`, `(n : ℝ) - 1 < H`, and `a s t : ℝ≥0`,
`nfbmCov H n (a * s) (a * t) = (a : ℝ) ^ (2 * H) * nfbmCov H n s t`. -/
theorem nfbmCov_smul {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H)
    (a s t : ℝ≥0) :
    nfbmCov H n (a * s) (a * t) = (a : ℝ) ^ (2 * H) * nfbmCov H n s t := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul, nfbmCov_zero_left hn hH, NNReal.coe_zero,
      Real.zero_rpow (two_mul_pos_of_sub_lt hn hH).ne', zero_mul]
  · have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    rw [nfbmCov_apply, nfbmCov_apply]
    have habs : |((a * t : ℝ≥0) : ℝ) - ((a * s : ℝ≥0) : ℝ)| ^ (2 * H) =
        (a : ℝ) ^ (2 * H) * |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
      push_cast; rw [← mul_sub, abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _)]
    have hsum :
        (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          (((a * t : ℝ≥0) : ℝ) ^ j * ((a * s : ℝ≥0) : ℝ) ^ (2 * H - j) +
            ((a * s : ℝ≥0) : ℝ) ^ j * ((a * t : ℝ≥0) : ℝ) ^ (2 * H - j))) =
          (a : ℝ) ^ (2 * H) *
            ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
              ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rw [mul_pow, mul_pow, Real.mul_rpow ha_pos.le s.coe_nonneg,
        Real.mul_rpow ha_pos.le t.coe_nonneg]
      have hpow : (a : ℝ) ^ j * (a : ℝ) ^ (2 * H - j) = (a : ℝ) ^ (2 * H) := by
        rw [← Real.rpow_natCast (a : ℝ) j, ← Real.rpow_add ha_pos, add_sub_cancel]
      rw [show (a : ℝ) ^ j * (t : ℝ) ^ j * ((a : ℝ) ^ (2 * H - j) * (s : ℝ) ^ (2 * H - j)) +
          (a : ℝ) ^ j * (s : ℝ) ^ j * ((a : ℝ) ^ (2 * H - j) * (t : ℝ) ^ (2 * H - j)) =
          ((a : ℝ) ^ j * (a : ℝ) ^ (2 * H - j)) *
            ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j)) by ring,
        hpow]; ring
    rw [habs, hsum, ← mul_sub]; ring

private lemma alt_sum_choose (r : ℝ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * Ring.choose r j =
      (-1 : ℝ) ^ m * Ring.choose (r - 1) m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, alt_sum_choose r m,
      show Ring.choose r (m + 1) = Ring.choose (r - 1) m + Ring.choose (r - 1) (m + 1) from by
        simpa only [sub_add_cancel] using Ring.choose_succ_succ (r - 1) m,
      pow_succ]
    ring

/-- Closed-form diagonal value of `nfbmCov`: for `1 ≤ n` and `(n : ℝ) - 1 < H`,
`nfbmCov H n t t = nfbmConst H * Ring.choose (2 * H - 1) (n - 1) * (t : ℝ) ^ (2 * H)`. -/
theorem nfbmCov_self {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) (t : ℝ≥0) :
    nfbmCov H n t t = nfbmConst H * Ring.choose (2 * H - 1) (n - 1) * (t : ℝ) ^ (2 * H) := by
  have h2H_ne : 2 * H ≠ 0 := (two_mul_pos_of_sub_lt hn hH).ne'
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_injective ht0.symm
    rw [nfbmCov_zero_left hn hH, NNReal.coe_zero, Real.zero_rpow h2H_ne, mul_zero]
  · rw [nfbmCov_apply, sub_self, abs_zero, Real.zero_rpow h2H_ne, zero_sub]
    have hterm : ∀ j ∈ Finset.range n,
        (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          ((t : ℝ) ^ j * (t : ℝ) ^ (2 * H - j) + (t : ℝ) ^ j * (t : ℝ) ^ (2 * H - j)) =
          (2 * (t : ℝ) ^ (2 * H)) * ((-1 : ℝ) ^ j * Ring.choose (2 * H) j) := fun j _ ↦ by
      rw [← Real.rpow_natCast (t : ℝ) j, ← Real.rpow_add ht_pos, add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [alt_sum_choose (2 * H) m, Nat.succ_sub_one, pow_succ]
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [show (-1 : ℝ) ^ m * (-1) * (nfbmConst H / 2) *
        -(2 * (t : ℝ) ^ (2 * H) * ((-1) ^ m * Ring.choose (2 * H - 1) m)) =
        nfbmConst H * Ring.choose (2 * H - 1) m * (t : ℝ) ^ (2 * H) *
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) by ring, hneg, mul_one]

private lemma choose_sub_one_pos {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) :
    0 < Ring.choose (2 * H - 1) (n - 1) := by
  rw [Ring.choose_eq_smul, smul_eq_mul]
  refine mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (n - 1))) ?_
  have hprod : ∀ k : ℕ, k ≤ n - 1 → 0 < (descPochhammer ℤ k).smeval (2 * H - 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 2 := by
        have h2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        linarith
      exact mul_pos (ih (Nat.le_of_succ_le hk))
        (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
  exact hprod (n - 1) le_rfl

/-- Strict positivity of the diagonal covariance `nfbmCov H n t t` for `t > 0`, `1 ≤ n`, and
`(n : ℝ) - 1 < H < n`. -/
theorem nfbmCov_self_pos {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) {t : ℝ≥0} (ht : 0 < t) :
    0 < nfbmCov H n t t := by
  rw [nfbmCov_self hn hH0 t]
  exact mul_pos (mul_pos (nfbmConst_pos_of_Ioo hn hH0 hH1) (choose_sub_one_pos hn hH0))
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _)

end NfbmKernel

/-! ### Double-integral recursion for `nfbmCov` -/

section IntegralRecursion

private lemma choose_mul_mul_sub {r : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    Ring.choose r j * (j : ℝ) * (r - j) = r * (r - 1) * Ring.choose (r - 2) (j - 1) := by
  rcases j with _ | k
  · omega
  · have h1 (x : ℝ) : ((k + 1 : ℕ) : ℝ) * Ring.choose x (k + 1) = x * Ring.choose (x - 1) k := by
      have hsm := Ring.choose_smul_choose x (n := k + 1) (k := 1) (Nat.succ_pos k)
      rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at hsm
      simpa using hsm
    have h2 (x : ℝ) : ((k + 1 : ℕ) : ℝ) * Ring.choose x (k + 1) = Ring.choose x k * (x - k) := by
      have hsm := Ring.choose_smul_choose x (n := k + 1) (k := k) (Nat.le_succ k)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at hsm; simpa using hsm
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have h1r := h1 r; have h1r1 := h1 (r - 1); have h2r1 := h2 (r - 1)
    rw [hk1] at h1r h1r1 h2r1
    rw [Nat.add_sub_cancel, hk1, show Ring.choose r (k + 1) * ((k : ℝ) + 1) *
        (r - ((k : ℝ) + 1)) = (((k : ℝ) + 1) * Ring.choose r (k + 1)) * (r - 1 - k) by ring, h1r,
      show r * Ring.choose (r - 1) k * (r - 1 - k) =
        r * (Ring.choose (r - 1) k * (r - 1 - k)) by ring, ← h2r1, h1r1,
      show r - 1 - 1 = r - 2 by ring]; ring

private noncomputable def absSubRpowDeriv (α u v : ℝ) : ℝ :=
  α * (max (v - u) 0) ^ (α - 1) - α * (max (u - v) 0) ^ (α - 1)

private lemma continuous_absSubRpowDeriv {α : ℝ} (hα : 1 < α) :
    Continuous (fun p : ℝ × ℝ ↦ absSubRpowDeriv α p.1 p.2) := by
  unfold absSubRpowDeriv
  have hpos : 0 < α - 1 := sub_pos.mpr hα
  have h1 : Continuous fun p : ℝ × ℝ ↦ (max (p.2 - p.1) 0) ^ (α - 1) :=
    ((continuous_snd.sub continuous_fst).max continuous_const).rpow_const fun _ ↦ Or.inr hpos.le
  have h2 : Continuous fun p : ℝ × ℝ ↦ (max (p.1 - p.2) 0) ^ (α - 1) :=
    ((continuous_fst.sub continuous_snd).max continuous_const).rpow_const fun _ ↦ Or.inr hpos.le
  exact (continuous_const.mul h1).sub (continuous_const.mul h2)

private lemma hasDerivAt_zero_of_abs_le {f : ℝ → ℝ} {a C α : ℝ} (hα : 1 < α)
    (hfa : f a = 0) (hbd : ∀ h : ℝ, |f (a + h)| ≤ C * |h| ^ α) :
    HasDerivAt f 0 a := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun h : ℝ ↦ C * |h| ^ (α - 1)) 0 :=
    (continuous_const.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα).le)).continuousAt
  have h0' : C * |(0 : ℝ)| ^ (α - 1) = 0 := by
    rw [abs_zero, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero]
  filter_upwards [hcont.tendsto (h0' ▸ Iic_mem_nhds hc)] with h hh
  rw [hfa, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases eq_or_ne h 0 with rfl | h0
  · simpa [Real.zero_rpow (by linarith : α ≠ 0)] using hbd 0
  · have hpow : |h| ^ α = |h| ^ (α - 1) * |h| := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]
    refine (hbd h).trans ?_
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg h)

private lemma hasDerivAt_abs_sub_rpow {α : ℝ} (hα : 1 < α) (t u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |t - x| ^ α) (absSubRpowDeriv α t u) u := by
  rcases lt_trichotomy u t with hut | rfl | htu
  · have hval : absSubRpowDeriv α t u = -α * (t - u) ^ (α - 1) := by
      unfold absSubRpowDeriv
      rw [max_eq_right (sub_nonpos.mpr hut.le), max_eq_left (sub_nonneg.mpr hut.le),
        Real.zero_rpow (sub_pos.mpr hα).ne']; ring
    have hev : (fun x : ℝ ↦ |t - x| ^ α) =ᶠ[𝓝 u] fun x : ℝ ↦ (t - x) ^ α := by
      filter_upwards [Iio_mem_nhds hut] with x hx; rw [abs_of_pos (sub_pos.mpr hx)]
    rw [hval]
    exact ((((hasDerivAt_id u).const_sub t).rpow_const (p := α)
      (Or.inl (sub_ne_zero.mpr hut.ne'))).congr_deriv
      (by simp only [id_eq]; ring)).congr_of_eventuallyEq hev
  · have hval : absSubRpowDeriv α u u = 0 := by
      simp [absSubRpowDeriv, Real.zero_rpow (sub_pos.mpr hα).ne']
    rw [hval]
    refine hasDerivAt_zero_of_abs_le (C := 1) hα
      (by simp [Real.zero_rpow (by linarith : α ≠ 0)]) fun h ↦ ?_
    rw [show u - (u + h) = -h by ring, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) α), one_mul]
  · have hval : absSubRpowDeriv α t u = α * (u - t) ^ (α - 1) := by
      unfold absSubRpowDeriv
      rw [max_eq_left (sub_nonneg.mpr htu.le), max_eq_right (sub_nonpos.mpr htu.le),
        Real.zero_rpow (sub_pos.mpr hα).ne']; ring
    have hev : (fun x : ℝ ↦ |t - x| ^ α) =ᶠ[𝓝 u] fun x : ℝ ↦ (x - t) ^ α := by
      filter_upwards [Ioi_mem_nhds htu] with x hx; rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
    rw [hval]
    exact ((((hasDerivAt_id u).sub_const t).rpow_const (p := α)
      (Or.inl (sub_ne_zero.mpr htu.ne'))).congr_deriv
      (by simp only [id_eq]; ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_absSubRpowDeriv {α : ℝ} (hα : 2 < α) (u v : ℝ) :
    HasDerivAt (fun y : ℝ ↦ absSubRpowDeriv α y u)
      (-α * (α - 1) * |v - u| ^ (α - 2)) v := by
  rcases lt_trichotomy v u with hvu | rfl | huv
  · have hev : (fun y : ℝ ↦ absSubRpowDeriv α y u) =ᶠ[𝓝 v] fun y : ℝ ↦ α * (u - y) ^ (α - 1) := by
      filter_upwards [Iio_mem_nhds hvu] with y hy
      unfold absSubRpowDeriv
      rw [max_eq_left (sub_nonneg.mpr hy.le), max_eq_right (sub_nonpos.mpr hy.le),
        Real.zero_rpow (by linarith : α - 1 ≠ 0)]; ring
    refine (((((hasDerivAt_id v).const_sub u).rpow_const (p := α - 1)
      (Or.inl (sub_ne_zero.mpr hvu.ne'))).const_mul α).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [id_eq]
    rw [abs_of_neg (sub_neg.mpr hvu), neg_sub, show α - 1 - 1 = α - 2 by ring]; ring
  · have hval : -α * (α - 1) * |v - v| ^ (α - 2) = 0 := by
      rw [sub_self, abs_zero, Real.zero_rpow (by linarith : α - 2 ≠ 0)]; ring
    rw [hval]
    refine hasDerivAt_zero_of_abs_le (C := α) (by linarith : 1 < α - 1)
      (by simp [absSubRpowDeriv, Real.zero_rpow (by linarith : α - 1 ≠ 0)]) fun h ↦ ?_
    unfold absSubRpowDeriv
    have h1 : v - (v + h) = -h := by ring
    have h2 : v + h - v = h := by ring
    rcases le_total h 0 with hh0 | hh0
    · rw [h1, h2, max_eq_left (neg_nonneg.mpr hh0), max_eq_right hh0,
        Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero, sub_zero, abs_mul,
        abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hh0) _),
        abs_of_nonpos hh0]
    · rw [h1, h2, max_eq_right (neg_nonpos.mpr hh0), max_eq_left hh0,
        Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg hh0 _), abs_of_nonneg hh0]
  · have hev :
        (fun y : ℝ ↦ absSubRpowDeriv α y u) =ᶠ[𝓝 v] fun y : ℝ ↦ -α * (y - u) ^ (α - 1) := by
      filter_upwards [Ioi_mem_nhds huv] with y hy
      unfold absSubRpowDeriv
      rw [max_eq_right (sub_nonpos.mpr hy.le), max_eq_left (sub_nonneg.mpr hy.le),
        Real.zero_rpow (by linarith : α - 1 ≠ 0)]; ring
    refine (((((hasDerivAt_id v).sub_const u).rpow_const (p := α - 1)
      (Or.inl (sub_ne_zero.mpr huv.ne'))).const_mul (-α)).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [id_eq]
    rw [abs_of_pos (sub_pos.mpr huv), show α - 1 - 1 = α - 2 by ring]; ring

private noncomputable def nfbmCovDerivU (H : ℝ) (n : ℕ) (u v : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * (nfbmConst H / 2) *
    (absSubRpowDeriv (2 * H) v u -
      ∑ j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
        (j : ℝ) * u ^ (j - 1) * v ^ (2 * H - j) -
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
        (2 * H - j) * v ^ j * u ^ (2 * H - j - 1))

private lemma continuous_nfbmCovDerivU {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H) :
    Continuous (fun p : ℝ × ℝ ↦ nfbmCovDerivU H n p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2H : 1 < 2 * H := by linarith
  have hexp1 : ∀ j ∈ Finset.Ico 1 (n + 1), 0 < 2 * H - (j : ℝ) := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    linarith
  have hexp2 : ∀ j ∈ Finset.range (n + 1), 0 < 2 * H - (j : ℝ) - 1 := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    linarith
  unfold nfbmCovDerivU
  refine continuous_const.mul (((continuous_absSubRpowDeriv h2H).comp
    (continuous_snd.prodMk continuous_fst)).sub ?_ |>.sub ?_)
  · exact continuous_finsetSum _ fun j hj ↦ (continuous_const.mul (continuous_fst.pow _)).mul
      (continuous_snd.rpow_const fun _ ↦ Or.inr (hexp1 j hj).le)
  · exact continuous_finsetSum _ fun j hj ↦ (continuous_const.mul (continuous_snd.pow j)).mul
      (continuous_fst.rpow_const fun _ ↦ Or.inr (hexp2 j hj).le)

private lemma nfbmCovDerivU_zero_right {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    {u : ℝ} (hu : 0 ≤ u) : nfbmCovDerivU H n u 0 = 0 := by
  unfold nfbmCovDerivU
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2H1 : 0 < 2 * H - 1 := by linarith
  have habs : absSubRpowDeriv (2 * H) 0 u = 2 * H * u ^ (2 * H - 1) := by
    unfold absSubRpowDeriv
    rw [sub_zero, zero_sub, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu),
      Real.zero_rpow h2H1.ne', mul_zero, sub_zero]
  have hsum1 : (∑ j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
      (j : ℝ) * u ^ (j - 1) * (0 : ℝ) ^ (2 * H - j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    rw [Real.zero_rpow (by linarith : 2 * H - (j : ℝ) ≠ 0), mul_zero]
  have hsum2 : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
      (2 * H - j) * (0 : ℝ) ^ j * u ^ (2 * H - j - 1)) = 2 * H * u ^ (2 * H - 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hne; simp [hne]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  rw [habs, hsum1, hsum2, sub_zero, sub_self, mul_zero]

private lemma sum_range_ite_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else f j) =
      ∑ j ∈ Finset.Ico 1 (n + 1), f j := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1)

private lemma hasDerivAt_nfbmCov_succ_left {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    {t : ℝ≥0} (_ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ nfbmCov H (n + 1) (Real.toNNReal x) t)
      (nfbmCovDerivU H n u (t : ℝ)) u := by
  have hev : (fun x : ℝ ↦ nfbmCov H (n + 1) (Real.toNNReal x) t) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (nfbmConst H / 2) *
        (|(t : ℝ) - x| ^ (2 * H) -
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
            ((t : ℝ) ^ j * x ^ (2 * H - j) + x ^ j * (t : ℝ) ^ (2 * H - j))) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx; rw [nfbmCov_apply, Real.coe_toNNReal x hx.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2H : 1 < 2 * H := by linarith
  have hd_term (j : ℕ) :
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          ((t : ℝ) ^ j * x ^ (2 * H - j) + x ^ j * (t : ℝ) ^ (2 * H - j)))
        ((-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          ((2 * H - j) * (t : ℝ) ^ j * u ^ (2 * H - j - 1) +
            (if j = 0 then (0 : ℝ) else (j : ℝ) * u ^ (j - 1) * (t : ℝ) ^ (2 * H - j)))) u := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (t : ℝ) ^ j * x ^ (2 * H - j))
        ((2 * H - j) * (t : ℝ) ^ j * u ^ (2 * H - j - 1)) u :=
      ((Real.hasDerivAt_rpow_const (p := 2 * H - j) (Or.inl hu.ne')).const_mul
        ((t : ℝ) ^ j)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ j * (t : ℝ) ^ (2 * H - j))
        (if j = 0 then (0 : ℝ) else (j : ℝ) * u ^ (j - 1) * (t : ℝ) ^ (2 * H - j)) u := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa only [pow_zero, one_mul, ↓reduceIte] using
          hasDerivAt_const u ((t : ℝ) ^ (2 * H - (0 : ℕ)))
      · simp only [hj0, ↓reduceIte]
        exact (hasDerivAt_pow j u).mul_const ((t : ℝ) ^ (2 * H - j))
    exact (hd1.add hd2).const_mul _
  have hd_all := (((hasDerivAt_abs_sub_rpow h2H (t : ℝ) u).sub
    (HasDerivAt.sum fun j (_ : j ∈ Finset.range (n + 1)) ↦ hd_term j)).const_mul
    ((-1 : ℝ) ^ (n + 1) * (nfbmConst H / 2)))
  refine (hd_all.congr_of_eventuallyEq (.of_forall fun _ ↦
    by simp only [Pi.sub_apply, Finset.sum_apply])).congr_deriv ?_
  unfold nfbmCovDerivU
  have hsplit1 := sum_range_ite_zero n fun j ↦
    (-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) * u ^ (j - 1) * (t : ℝ) ^ (2 * H - j)
  have hsplit2 :
      (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
        ((2 * H - j) * (t : ℝ) ^ j * u ^ (2 * H - j - 1) +
          if j = 0 then 0 else (j : ℝ) * u ^ (j - 1) * (t : ℝ) ^ (2 * H - j))) =
        (∑ j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          (j : ℝ) * u ^ (j - 1) * (t : ℝ) ^ (2 * H - j)) +
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
            (2 * H - j) * (t : ℝ) ^ j * u ^ (2 * H - j - 1) := by
    rw [← hsplit1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit2]; ring

private lemma hasDerivAt_nfbmCovDerivU_right {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (_hH0 : (n : ℝ) < H) {u : ℝ} (hu : 0 ≤ u) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun y : ℝ ↦ nfbmCovDerivU H n u y)
      (nfbmCov (H - 1) n (Real.toNNReal u) (Real.toNNReal v)) v := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH_gt_one : 1 < H := by linarith
  have h2H2 : 2 < 2 * H := by linarith
  have hd_t1 (j : ℕ) :
      HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          (j : ℝ) * u ^ (j - 1) * y ^ (2 * H - j))
        ((-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) * (2 * H - j) *
          u ^ (j - 1) * v ^ (2 * H - j - 1)) v :=
    ((Real.hasDerivAt_rpow_const (p := 2 * H - j) (Or.inl hv.ne')).const_mul
      ((-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) * u ^ (j - 1))).congr_deriv (by ring)
  have hd_t2 (j : ℕ) :
      HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          (2 * H - j) * y ^ j * u ^ (2 * H - j - 1))
        (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          (j : ℝ) * (2 * H - j) * v ^ (j - 1) * u ^ (2 * H - j - 1)) v := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa only [pow_zero, ↓reduceIte] using
        hasDerivAt_const v ((-1 : ℝ) ^ (0 : ℕ) * Ring.choose (2 * H) 0 *
          (2 * H - (0 : ℕ)) * 1 * u ^ (2 * H - (0 : ℕ) - 1))
    · simp only [hj0, ↓reduceIte]
      have hmul : (fun y : ℝ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * H) j * (2 * H - j) *
          y ^ j * u ^ (2 * H - j - 1)) =
          fun y : ℝ ↦ ((-1 : ℝ) ^ j * Ring.choose (2 * H) j * (2 * H - j) *
            u ^ (2 * H - j - 1)) * y ^ j := funext fun y ↦ by ring
      rw [hmul]
      exact ((hasDerivAt_pow j v).const_mul _).congr_deriv (by ring)
  have hd_all := (((hasDerivAt_absSubRpowDeriv h2H2 u v).sub
    (HasDerivAt.sum fun j (_ : j ∈ Finset.Ico 1 (n + 1)) ↦ hd_t1 j)).sub
    (HasDerivAt.sum fun j (_ : j ∈ Finset.range (n + 1)) ↦ hd_t2 j)).const_mul
    ((-1 : ℝ) ^ (n + 1) * (nfbmConst H / 2))
  refine (hd_all.congr_of_eventuallyEq (.of_forall fun y ↦
    by simp only [nfbmCovDerivU, Pi.sub_apply, Finset.sum_apply])).congr_deriv ?_
  rw [nfbmCov_apply, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv.le]
  have hs2 := sum_range_ite_zero n fun j ↦
    (-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) * (2 * H - j) *
      v ^ (j - 1) * u ^ (2 * H - j - 1)
  have hsum_eq :
      (∑ j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) *
          (2 * H - j) * u ^ (j - 1) * v ^ (2 * H - j - 1)) +
        (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else
          (-1 : ℝ) ^ j * Ring.choose (2 * H) j * (j : ℝ) * (2 * H - j) *
            v ^ (j - 1) * u ^ (2 * H - j - 1)) =
        -(2 * H * (2 * H - 1)) *
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * Ring.choose (2 * (H - 1)) k *
            (v ^ k * u ^ (2 * (H - 1) - k) + u ^ k * v ^ (2 * (H - 1) - k)) := by
    rw [hs2, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [show (Finset.Ico 1 (n + 1) : Finset ℕ) = (Finset.range n).map (addLeftEmbedding 1) by
      ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [addLeftEmbedding_apply, add_comm 1 k, Nat.add_sub_cancel]
    have hbin := choose_mul_mul_sub (r := 2 * H) (j := k + 1) (Nat.succ_pos k)
    rw [Nat.add_sub_cancel, show (2 * H - 2 : ℝ) = 2 * (H - 1) by ring] at hbin
    rw [show 2 * H - ((k + 1 : ℕ) : ℝ) - 1 = 2 * (H - 1) - (k : ℝ) by push_cast; ring, pow_succ]
    rw [show (-1 : ℝ) ^ k * (-1) * Ring.choose (2 * H) (k + 1) * ↑(k + 1) *
          (2 * H - ↑(k + 1)) * u ^ k * v ^ (2 * (H - 1) - ↑k) +
        (-1 : ℝ) ^ k * (-1) * Ring.choose (2 * H) (k + 1) * ↑(k + 1) *
          (2 * H - ↑(k + 1)) * v ^ k * u ^ (2 * (H - 1) - ↑k) =
        -((-1 : ℝ) ^ k * (Ring.choose (2 * H) (k + 1) * ↑(k + 1) * (2 * H - ↑(k + 1))) *
          (v ^ k * u ^ (2 * (H - 1) - ↑k) + u ^ k * v ^ (2 * (H - 1) - ↑k))) by ring, hbin]
    ring
  have hcancel : (2 * H * (2 * H - 1))⁻¹ * (2 * H * (2 * H - 1)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (by linarith) (by linarith))
  rw [sub_sub, hsum_eq, show (2 * H - 2 : ℝ) = 2 * (H - 1) by ring,
    nfbmConst_eq_const_sub_one hH_gt_one, pow_succ]
  rw [show (-1 : ℝ) ^ n * (-1) * (((2 * H * (2 * H - 1))⁻¹ * nfbmConst (H - 1)) / 2) *
      (-(2 * H) * (2 * H - 1) * |v - u| ^ (2 * (H - 1)) -
        -(2 * H * (2 * H - 1)) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * Ring.choose (2 * (H - 1)) k *
          (v ^ k * u ^ (2 * (H - 1) - k) + u ^ k * v ^ (2 * (H - 1) - k))) =
      ((2 * H * (2 * H - 1))⁻¹ * (2 * H * (2 * H - 1))) *
        ((-1 : ℝ) ^ n * (nfbmConst (H - 1) / 2) * (|v - u| ^ (2 * (H - 1)) -
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * Ring.choose (2 * (H - 1)) k *
            (v ^ k * u ^ (2 * (H - 1) - k) + u ^ k * v ^ (2 * (H - 1) - k)))) by ring,
    hcancel, one_mul]

private lemma continuous_nfbmCov_uncurry {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H) :
    Continuous (Function.uncurry fun u v : ℝ ↦
      nfbmCov H n (Real.toNNReal u) (Real.toNNReal v)) := by
  have h2H : 0 < 2 * H := two_mul_pos_of_sub_lt hn hH
  have hco1 : Continuous (fun p : ℝ × ℝ ↦ (Real.toNNReal p.1 : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_fst
  have hco2 : Continuous (fun p : ℝ × ℝ ↦ (Real.toNNReal p.2 : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_snd
  simp only [nfbmCov_apply]
  refine continuous_const.mul (((hco2.sub hco1).abs.rpow_const fun _ ↦ Or.inr h2H.le).sub ?_)
  refine continuous_finsetSum _ fun j hj ↦ ?_
  have hexp : 0 < 2 * H - (j : ℝ) := two_mul_sub_nat_pos hn hH (Finset.mem_range.mp hj)
  exact continuous_const.mul (((hco2.pow j).mul
    (hco1.rpow_const fun _ ↦ Or.inr hexp.le)).add
    ((hco1.pow j).mul (hco2.rpow_const fun _ ↦ Or.inr hexp.le)))

private lemma continuous_nfbmCov_left {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H)
    (t : ℝ≥0) : Continuous (fun u : ℝ ↦ nfbmCov H n (Real.toNNReal u) t) := by
  have h := (continuous_nfbmCov_uncurry hn hH).comp
    (continuous_id.prodMk (continuous_const (y := (t : ℝ))))
  exact h.congr fun u ↦ by
    dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]; rw [Real.toNNReal_coe]

private lemma continuous_nfbmCov_right {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : (n : ℝ) - 1 < H)
    (u : ℝ) : Continuous (fun v : ℝ ↦ nfbmCov H n (Real.toNNReal u) (Real.toNNReal v)) := by
  have h := (continuous_nfbmCov_uncurry hn hH).comp
    ((continuous_const (y := u)).prodMk continuous_id)
  exact h.congr fun _ ↦ rfl

private lemma continuous_nfbmCovDerivU_left {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    (v : ℝ) : Continuous (fun u : ℝ ↦ nfbmCovDerivU H n u v) :=
  ((continuous_nfbmCovDerivU hn hH0).comp
    (continuous_id.prodMk (continuous_const (y := v)))).congr fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]

private lemma continuous_nfbmCovDerivU_right {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    (u : ℝ) : Continuous (fun v : ℝ ↦ nfbmCovDerivU H n u v) :=
  ((continuous_nfbmCovDerivU hn hH0).comp
    ((continuous_const (y := u)).prodMk continuous_id)).congr fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]

private lemma nfbmCov_succ_outer {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    {s t : ℝ≥0} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..(s : ℝ), nfbmCovDerivU H n u (t : ℝ) = nfbmCov H (n + 1) s t := by
  have hH_succ : ((n + 1 : ℕ) : ℝ) - 1 < H := by push_cast; linarith
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.coe_nonneg
    (continuous_nfbmCov_left (Nat.le_add_left 1 n) hH_succ t).continuousOn
    (fun u hu ↦ hasDerivAt_nfbmCov_succ_left hn hH0 ht hu.1)
    ((continuous_nfbmCovDerivU_left hn hH0 (t : ℝ)).intervalIntegrable 0 (s : ℝ))
  rw [Real.toNNReal_coe, Real.toNNReal_zero,
    nfbmCov_zero_left (Nat.le_add_left 1 n) hH_succ, sub_zero] at hsub
  exact hsub

private lemma nfbmCov_succ_inner {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) < H)
    {u : ℝ} (hu : 0 ≤ u) (t : ℝ≥0) :
    ∫ v in (0 : ℝ)..(t : ℝ), nfbmCov (H - 1) n (Real.toNNReal u) (Real.toNNReal v) =
      nfbmCovDerivU H n u (t : ℝ) := by
  have hH_sub : (n : ℝ) - 1 < H - 1 := by linarith
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (continuous_nfbmCovDerivU_right hn hH0 u).continuousOn
    (fun v hv ↦ hasDerivAt_nfbmCovDerivU_right hn hH0 hu hv.1)
    ((continuous_nfbmCov_right hn hH_sub u).intervalIntegrable 0 (t : ℝ))
  rw [nfbmCovDerivU_zero_right hn hH0 hu, sub_zero] at hsub
  exact hsub

/-- **Integral recursion for `nfbmCov`**: for `1 ≤ n` and `(n : ℝ) < H < (n : ℝ) + 1`,
`nfbmCov H (n + 1) s t` equals the double integral over `[0, s] × [0, t]` of
`nfbmCov (H - 1) n`. -/
theorem nfbmCov_succ_eq_integral {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) < H) (_hH1 : H < (n : ℝ) + 1) (s t : ℝ≥0) :
    nfbmCov H (n + 1) s t =
      ∫ u in (0 : ℝ)..(s : ℝ), ∫ v in (0 : ℝ)..(t : ℝ),
        nfbmCov (H - 1) n (Real.toNNReal u) (Real.toNNReal v) := by
  have hH_succ : ((n + 1 : ℕ) : ℝ) - 1 < H := by push_cast; linarith
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | _
  · obtain rfl : s = 0 := NNReal.coe_injective hs0.symm
    rw [nfbmCov_zero_left (Nat.le_add_left 1 n) hH_succ, NNReal.coe_zero,
      intervalIntegral.integral_same]
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_injective ht0.symm
    rw [nfbmCov_zero_right (Nat.le_add_left 1 n) hH_succ, NNReal.coe_zero]
    simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero]
  rw [← nfbmCov_succ_outer hn hH0 (NNReal.coe_pos.mp ht_pos)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le s.coe_nonneg] at hu
  exact (nfbmCov_succ_inner hn hH0 hu.1 t).symm

end IntegralRecursion

/-! ### `n`-th order fractional Brownian motion predicate and distributional API -/

section IsNthOrderFractionalBrownianMotionDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `B : ℝ≥0 → Ω → ℝ` on `(Ω, P)` is an
**`n`-th order fractional Brownian motion** with Hurst parameter `H : ℝ` if it is a centered
Gaussian process with covariance kernel `nfbmCov H n` and `P`-almost surely continuous sample
paths. -/
structure IsNthOrderFractionalBrownianMotion (H : ℝ) (n : ℕ) (B : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `B` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess B P
  /-- `B t` has zero expectation under `P` for every `t : ℝ≥0`. -/
  integral_eval : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0
  /-- The covariance of `B s` and `B t` under `P` equals `nfbmCov H n s t`. -/
  covariance_eval : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H n s t
  /-- Sample paths `t ↦ B t ω` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (B · ω)

namespace IsNthOrderFractionalBrownianMotion

variable {H : ℝ} {n : ℕ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of an `n`-th order fractional Brownian motion is a probability
measure. -/
theorem isProbabilityMeasure (hB : IsNthOrderFractionalBrownianMotion H n B P) :
    IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `B t` of an `n`-th order fractional Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hB : IsNthOrderFractionalBrownianMotion H n B P) (t : ℝ≥0) :
    AEMeasurable (B t) P := hB.isGaussianProcess.aemeasurable t

/-- Each coordinate `B t` of an `n`-th order fractional Brownian motion is integrable under `P`. -/
theorem integrable_eval (hB : IsNthOrderFractionalBrownianMotion H n B P) (t : ℝ≥0) :
    Integrable (B t) P := (hB.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- Each coordinate `B t` of an `n`-th order fractional Brownian motion belongs to `L²(P)`. -/
theorem memLp_two_eval (hB : IsNthOrderFractionalBrownianMotion H n B P) (t : ℝ≥0) :
    MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- The variance of `B t` for `1 ≤ n` and `(n : ℝ) - 1 < H` equals
`nfbmConst H * Ring.choose (2 * H - 1) (n - 1) * (t : ℝ) ^ (2 * H)`. -/
theorem variance_eval (hB : IsNthOrderFractionalBrownianMotion H n B P)
    (hn : 1 ≤ n) (hH : (n : ℝ) - 1 < H) (t : ℝ≥0) :
    Var[B t; P] = nfbmConst H * Ring.choose (2 * H - 1) (n - 1) * (t : ℝ) ^ (2 * H) := by
  rw [← covariance_self (hB.aemeasurable t), hB.covariance_eval t t, nfbmCov_self hn hH t]

/-- Marginal Gaussian law of `B t` for `1 ≤ n` and `(n : ℝ) - 1 < H`. -/
theorem hasLaw_eval (hB : IsNthOrderFractionalBrownianMotion H n B P)
    (hn : 1 ≤ n) (hH : (n : ℝ) - 1 < H) (t : ℝ≥0) :
    HasLaw (B t)
      (gaussianReal 0
        ((nfbmConst H * Ring.choose (2 * H - 1) (n - 1) * (t : ℝ) ^ (2 * H)).toNNReal)) P where
  aemeasurable := hB.aemeasurable t
  map_eq := by
    rw [(hB.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal,
      hB.integral_eval t, hB.variance_eval hn hH t]

/-- For `1 ≤ n` and `(n : ℝ) - 1 < H`, an `n`-th order fractional Brownian motion starts at `0`
`P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hB : IsNthOrderFractionalBrownianMotion H n B P)
    (hn : 1 ≤ n) (hH : (n : ℝ) - 1 < H) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have hlaw := hB.hasLaw_eval hn hH 0
  rw [NNReal.coe_zero, Real.zero_rpow (two_mul_pos_of_sub_lt hn hH).ne', mul_zero,
    Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

private lemma integral_sub_eval (hB : IsNthOrderFractionalBrownianMotion H n B P) (s t : ℝ≥0) :
    ∫ ω, (B t - B s) ω ∂P = 0 := by
  change ∫ ω, (B t ω - B s ω) ∂P = 0
  rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s), hB.integral_eval t,
    hB.integral_eval s, sub_self]

private lemma variance_sub_eval (hB : IsNthOrderFractionalBrownianMotion H n B P) (s t : ℝ≥0) :
    Var[B t - B s; P] = nfbmCov H n t t + nfbmCov H n s s - 2 * nfbmCov H n s t := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rw [variance_sub (hB.memLp_two_eval t) (hB.memLp_two_eval s),
    ← covariance_self (hB.aemeasurable t), ← covariance_self (hB.aemeasurable s),
    hB.covariance_eval t t, hB.covariance_eval s s, hB.covariance_eval t s, nfbmCov_symm H n t s]
  ring

/-- Gaussian increment law of `B t - B s`. -/
theorem hasLaw_sub (hB : IsNthOrderFractionalBrownianMotion H n B P) (s t : ℝ≥0) :
    HasLaw (B t - B s)
      (gaussianReal 0 ((nfbmCov H n t t + nfbmCov H n s s - 2 * nfbmCov H n s t).toNNReal))
      P := by
  have hgauss : HasGaussianLaw (B t - B s) P := hB.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, integral_sub_eval hB s t, variance_sub_eval hB s t]

/-- Second increment moment `∫ ω, (B t ω - B s ω) ^ 2 ∂P`. -/
theorem integral_sub_sq (hB : IsNthOrderFractionalBrownianMotion H n B P) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = nfbmCov H n t t + nfbmCov H n s s - 2 * nfbmCov H n s t := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hvar := variance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [variance_sub_eval hB s t, show ∫ ω, (B t ω - B s ω) ∂P = ∫ ω, (B t - B s) ω ∂P from rfl,
    integral_sub_eval hB s t] at hvar
  linarith

private lemma covariance_eq_of_ae_eq {P : Measure Ω} {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) : cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg; rw [hωf, hωg]

/-- Any `P`-almost-surely continuous modification of an `n`-th order fractional Brownian motion
is again an `n`-th order fractional Brownian motion with the same parameters. -/
theorem congr (hB : IsNthOrderFractionalBrownianMotion H n B P)
    (hBB' : IsModification P B B') (hB'_cont : ∀ᵐ ω ∂P, Continuous (B' · ω)) :
    IsNthOrderFractionalBrownianMotion H n B' P where
  isGaussianProcess := hB.isGaussianProcess.congr hBB'
  integral_eval t := by rw [← integral_congr_ae (hBB' t), hB.integral_eval t]
  covariance_eval s t := by rw [← covariance_eq_of_ae_eq (hBB' s) (hBB' t), hB.covariance_eval s t]
  ae_continuous := hB'_cont

end IsNthOrderFractionalBrownianMotion

end IsNthOrderFractionalBrownianMotionDef

/-! ### Existence, positive semidefiniteness, and path regularity transfer -/

section ExistenceAndPSD

private lemma continuous_intervalIntegral_left {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (c d : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ y in c..d, f x y) := by
  suffices h : ∀ a b : ℝ, a ≤ b → Continuous (fun x : ℝ ↦ ∫ y in a..b, f x y) by
    rcases le_total c d with hcd | hdc
    · exact h c d hcd
    · have heq : (fun x : ℝ ↦ ∫ y in c..d, f x y) = fun x : ℝ ↦ -(∫ y in d..c, f x y) := by
        ext x; exact intervalIntegral.integral_symm d c
      exact heq ▸ (h d c hdc).neg
  intro a b hab; rw [continuous_iff_continuousAt]; intro x₀
  let K : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc a b
  have hK_ne : K.Nonempty := ⟨(x₀, a), ⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩
  obtain ⟨⟨u₀, v₀⟩, _, hp₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne (continuous_abs.comp hf).continuousOn
  rw [show (fun x : ℝ ↦ ∫ y in a..b, f x y) = fun x : ℝ ↦ ∫ y in Ioc a b, f x y from
    funext fun x ↦ intervalIntegral.integral_of_le hab]
  refine MeasureTheory.continuousAt_of_dominated (F := f) (bound := fun _ ↦ |f u₀ v₀|)
    (μ := volume.restrict (Ioc a b)) (x₀ := x₀) ?_ ?_ (integrableOn_const (by simp)) ?_
  · refine Filter.eventually_of_mem (Ioo_mem_nhds (a := x₀ - 1) (b := x₀ + 1)
      (by linarith) (by linarith)) fun x _ ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Ioo_mem_nhds (a := x₀ - 1) (b := x₀ + 1)
      (by linarith) (by linarith)) fun x hx ↦ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun y hy ↦ by
      have hmax : (abs ∘ Function.uncurry f) (x, y) ≤ (abs ∘ Function.uncurry f) (u₀, v₀) :=
        hp₀ ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2⟩⟩
      simpa only [Real.norm_eq_abs, Function.comp_apply, Function.uncurry_apply_pair] using hmax
  · exact .of_forall fun y ↦ (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma exists_pow_two_div_lt {b δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → b / 2 ^ k < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (b / δ); refine ⟨K, fun k hk ↦ ?_⟩
  have hK_lt : (K : ℝ) < 2 ^ k := by
    exact_mod_cast Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]; nlinarith [(div_lt_iff₀ hδ).mp hK]

private lemma abs_riemannSum_sub_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f)
    {b δ ε : ℝ} (hb : 0 < b) (huc : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |x - y| < δ → |f x - f y| ≤ ε)
    {k : ℕ} (hk : b / 2 ^ k < δ) :
    |(b / 2 ^ k) * ∑ j ∈ Finset.range (2 ^ k), f (j * b / 2 ^ k) - ∫ u in (0 : ℝ)..b, f u| ≤
      ε * b := by
  let N : ℕ := 2 ^ k
  have hN_coe : (N : ℝ) = (2 : ℝ) ^ k := by push_cast [N]; rfl
  have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
  let pts : ℕ → ℝ := fun j ↦ (j : ℝ) * b / 2 ^ k
  have hpts_N : pts N = b := by simp [pts, hN_coe, h2k_pos.ne']
  have hpts_mem (j : ℕ) (hj : j ≤ N) : pts j ∈ Icc 0 b := by
    have hj_le : (j : ℝ) ≤ 2 ^ k := hN_coe ▸ (by exact_mod_cast hj)
    exact ⟨by positivity, (div_le_iff₀ h2k_pos).mpr (by nlinarith [hb.le])⟩
  have hdiff (j : ℕ) : pts (j + 1) - pts j = b / 2 ^ k := by simp [pts, Nat.cast_add]; ring
  have hsum_int :
      ∫ u in (0 : ℝ)..b, f u = ∑ j ∈ Finset.range N, ∫ u in pts j..pts (j + 1), f u := by
    rw [← show pts 0 = 0 by simp [pts], ← hpts_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_rie : (b / 2 ^ k) * ∑ j ∈ Finset.range N, f (pts j) =
      ∑ j ∈ Finset.range N, ∫ _ in pts j..pts (j + 1), f (pts j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
  calc |(b / 2 ^ k) * ∑ j ∈ Finset.range N, f (pts j) - ∫ u in (0 : ℝ)..b, f u|
      = |∑ j ∈ Finset.range N, ∫ u in pts j..pts (j + 1), (f (pts j) - f u)| := by
          rw [hsum_rie, hsum_int, ← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun j _ ↦
            (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
              (hf.intervalIntegrable _ _)).symm)
    _ ≤ ∑ j ∈ Finset.range N, |∫ u in pts j..pts (j + 1), (f (pts j) - f u)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, ε * (b / 2 ^ k) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < N := Finset.mem_range.mp hj
          have hle : pts j ≤ pts (j + 1) := by simp only [pts]; gcongr; exact Nat.le_succ j
          have hbd : ∀ u ∈ Set.uIoc (pts j) (pts (j + 1)), ‖f (pts j) - f u‖ ≤ ε := fun u hu ↦ by
            rw [uIoc_of_le hle] at hu
            have hu_icc : u ∈ Icc 0 b :=
              ⟨(hpts_mem j hj_lt.le).1.trans hu.1.le, hu.2.trans (hpts_mem (j + 1) hj_lt).2⟩
            have hdist : |pts j - u| < δ := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]
              linarith [sub_le_sub_right hu.2 (pts j), hdiff j]
            simpa only [Real.norm_eq_abs] using huc (pts j) (hpts_mem j hj_lt.le) u hu_icc hdist
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hdiff] at hnorm
    _ = ε * b := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_coe]; field_simp [h2k_pos.ne']

private lemma tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun k : ℕ ↦ (b / 2 ^ k) * ∑ j ∈ Finset.range (2 ^ k), f (j * b / 2 ^ k))
      atTop (𝓝 (∫ u in (0 : ℝ)..b, f u)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc 0 b))
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * b)) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_two_div_lt (b := b) hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  have hle := abs_riemannSum_sub_intervalIntegral_le hf hb_pos (δ := δ) (ε := ε / (2 * b))
    (fun x hx y hy hxy ↦ (hδ_unif x hx y hy (by rwa [Real.dist_eq])).le) (hK k hk)
  rw [Real.dist_eq]
  have heq : ε / (2 * b) * b = ε / 2 := by field_simp [hb_pos.ne']
  linarith

private lemma tendsto_riemannSum2_intervalIntegral {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun k : ℕ ↦ (a / 2 ^ k) * (b / 2 ^ k) *
        ∑ j₁ ∈ Finset.range (2 ^ k), ∑ j₂ ∈ Finset.range (2 ^ k),
          f (j₁ * a / 2 ^ k) (j₂ * b / 2 ^ k))
      atTop (𝓝 (∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..b, f u v)) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp
  rcases hb.eq_or_lt with rfl | hb_pos; · simp
  let G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..b, f u v
  have hG_lim := tendsto_riemannSum_intervalIntegral (continuous_intervalIntegral_left hf 0 b)
    ha_pos.le
  rw [Metric.tendsto_atTop] at hG_lim ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hG_lim (ε / 2) (half_pos hε)
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hf.continuousOn (s := Icc 0 a ×ˢ Icc 0 b))
  obtain ⟨δ, hδ, hδ_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (4 * a * b)) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_pow_two_div_lt (b := b) hδ
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hk1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hk_lt := hK₂ k ((le_max_right K₁ K₂).trans hk)
  have hinner (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.range (2 ^ k)) :
      |(b / 2 ^ k) * ∑ j₂ ∈ Finset.range (2 ^ k), f (j₁ * a / 2 ^ k) (j₂ * b / 2 ^ k) -
          G (j₁ * a / 2 ^ k)| ≤ ε / (4 * a * b) * b := by
    have hj₁_le : (j₁ : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj₁)
    have hu_mem : (j₁ : ℝ) * a / 2 ^ k ∈ Icc 0 a :=
      ⟨by positivity,
        (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr (by nlinarith [ha_pos.le])⟩
    refine abs_riemannSum_sub_intervalIntegral_le
      (hf.comp (continuous_const.prodMk continuous_id)) hb_pos ?_ hk_lt
    intro v₁ hv₁ v₂ hv₂ hv12
    have hdist : dist ((j₁ : ℝ) * a / 2 ^ k, v₁) ((j₁ : ℝ) * a / 2 ^ k, v₂) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]; exact hv12
    exact (hδ_unif _ ⟨hu_mem, hv₁⟩ _ ⟨hu_mem, hv₂⟩ hdist).le
  have hdiff1 :
      |(a / 2 ^ k) * (b / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k), ∑ j₂ ∈ Finset.range (2 ^ k),
            f (j₁ * a / 2 ^ k) (j₂ * b / 2 ^ k) -
          (a / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k), G (j₁ * a / 2 ^ k)| ≤ ε / 4 := by
    have hrew :
        (a / 2 ^ k) * (b / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k), ∑ j₂ ∈ Finset.range (2 ^ k),
              f (j₁ * a / 2 ^ k) (j₂ * b / 2 ^ k) -
            (a / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k), G (j₁ * a / 2 ^ k) =
          (a / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k),
            ((b / 2 ^ k) * ∑ j₂ ∈ Finset.range (2 ^ k), f (j₁ * a / 2 ^ k) (j₂ * b / 2 ^ k) -
              G (j₁ * a / 2 ^ k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a / 2 ^ k)]
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hinner)) (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
    exact le_of_eq (by field_simp [ha_pos.ne', hb_pos.ne'])
  rw [Real.dist_eq] at hk1 ⊢
  exact (abs_sub_le _ ((a / 2 ^ k) * ∑ j₁ ∈ Finset.range (2 ^ k), G (j₁ * a / 2 ^ k)) _).trans_lt
    (by linarith)

private noncomputable def nfbmCovDualBilin (H : ℝ) (n : ℕ) (I : Finset ℝ≥0) :
    StrongDual ℝ (I → ℝ) →L[ℝ] StrongDual ℝ (I → ℝ) →L[ℝ] ℝ := by
  classical
  let B : StrongDual ℝ (I → ℝ) →ₗ[ℝ] StrongDual ℝ (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun L₁ ↦
        { toFun := fun L₂ ↦
            ∑ i₁ : I, ∑ i₂ : I, L₁ (Pi.single i₁ 1) * L₂
                (Pi.single i₂ 1) * nfbmCov H n i₁.val i₂.val
          map_add' := fun x y ↦ by simp only [add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun L₁ L₁' ↦ by
        ext L₂; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c L₁ ↦ by
        ext L₂; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
          smul_eq_mul, RingHom.id_apply]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine LinearMap.mkContinuous₂ B (∑ i₁ : I, ∑ i₂ : I, |nfbmCov H n i₁.val i₂.val|) fun L₁ L₂ ↦ ?_
  rw [Real.norm_eq_abs]
  have hL (L : StrongDual ℝ (I → ℝ)) (i : I) : |L (Pi.single i (1 : ℝ))| ≤ ‖L‖ := by
    simpa only [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using
      L.le_opNorm (Pi.single i (1 : ℝ))
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
  rw [abs_mul, abs_mul, mul_comm (|L₁ _| * |L₂ _|)]
  have hm := mul_le_mul (hL L₁ i₁) (hL L₂ i₂) (abs_nonneg _) (norm_nonneg L₁)
  nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (nfbmCov H n i₁.val i₂.val))]

private lemma nfbmCovDualBilin_apply (H : ℝ) (n : ℕ) (I : Finset ℝ≥0)
    (L₁ L₂ : StrongDual ℝ (I → ℝ)) :
    nfbmCovDualBilin H n I L₁ L₂ =
      ∑ i₁ : I, ∑ i₂ : I, L₁ (Pi.single i₁ 1) * L₂
          (Pi.single i₂ 1) * nfbmCov H n i₁.val i₂.val := by
  simp only [nfbmCovDualBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

private lemma dual_apply_eq_sum {I : Finset ℝ≥0} [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    L x = ∑ i : I, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private noncomputable def riemannApprox {Ω : Type*} (B0 : ℝ≥0 → Ω → ℝ) (k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((t : ℝ) / 2 ^ k) * ∑ j ∈ Finset.range (2 ^ k), B0 (Real.toNNReal (j * (t : ℝ) / 2 ^ k)) ω

private lemma aemeasurable_riemannApprox {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {n : ℕ} {B0 : ℝ≥0 → Ω → ℝ} (hB0 : IsNthOrderFractionalBrownianMotion (H - 1) n B0 P)
    (k : ℕ) (t : ℝ≥0) : AEMeasurable (riemannApprox B0 k t) P := by
  have h := (Finset.aemeasurable_sum (Finset.range (2 ^ k)) fun j _ ↦
    hB0.aemeasurable (Real.toNNReal (j * (t : ℝ) / 2 ^ k))).const_mul ((t : ℝ) / 2 ^ k)
  exact h.congr (.of_forall fun ω ↦ by simp only [riemannApprox, Finset.sum_apply])

private lemma riemannApprox_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {n : ℕ} {B0 : ℝ≥0 → Ω → ℝ} (hB0 : IsNthOrderFractionalBrownianMotion (H - 1) n B0 P)
    (I : Finset ℝ≥0) (k : ℕ) (L : StrongDual ℝ (I → ℝ)) :
    HasGaussianLaw (fun ω (i : I) ↦ riemannApprox B0 k i.val ω) P ∧
      ∫ ω, L (fun i ↦ riemannApprox B0 k i.val ω) ∂P = 0 := by
  classical
  have : IsProbabilityMeasure P := hB0.isProbabilityMeasure
  let J : Finset ℝ≥0 :=
    I.biUnion fun t ↦ (Finset.range (2 ^ k)).image fun j : ℕ ↦
      Real.toNNReal ((j : ℝ) * (t : ℝ) / 2 ^ k)
  let T : (J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦
        ((i.val : ℝ) / 2 ^ k) * ∑ j : Finset.range (2 ^ k),
          x ⟨Real.toNNReal ((j.val : ℝ) * (i.val : ℝ) / 2 ^ k),
            Finset.mem_biUnion.mpr ⟨i.val, i.property, Finset.mem_image.mpr ⟨j.val, j.property,
                rfl⟩⟩⟩
      map_add' := fun x y ↦ by ext i; simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring
      cont := continuous_pi fun i ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ continuous_apply _) }
  have hcomp :
      (fun ω (i : I) ↦ riemannApprox B0 k i.val ω) = T ∘ fun ω ↦ J.restrict (B0 · ω) := by
    ext ω i; simp only [Function.comp_apply, riemannApprox, T, Finset.restrict_def]
    rw [← Finset.sum_attach (Finset.range (2 ^ k))]; rfl
  refine ⟨hcomp ▸ (hB0.isGaussianProcess.hasGaussianLaw J).map T, ?_⟩
  have hL_eq : (fun ω ↦ L (fun i ↦ riemannApprox B0 k i.val ω)) = fun ω ↦
      ∑ i : I, L (Pi.single i 1) * (((i.val : ℝ) / 2 ^ k) *
        ∑ j ∈ Finset.range (2 ^ k), B0 (Real.toNNReal (j * (i.val : ℝ) / 2 ^ k)) ω) :=
    funext fun ω ↦ dual_apply_eq_sum L (fun i ↦ riemannApprox B0 k i.val ω)
  rw [hL_eq, integral_finsetSum _ fun i _ ↦
    (Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ hB0.integrable_eval _) _).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hB0.integrable_eval _]
  simp [hB0.integral_eval]

private lemma riemannApprox_variance_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} {n : ℕ} (hn : 1 ≤ n) (hH0 : (n : ℝ) < H) (hH1 : H < (n : ℝ) + 1)
    {B0 : ℝ≥0 → Ω → ℝ} (hB0 : IsNthOrderFractionalBrownianMotion (H - 1) n B0 P)
    (I : Finset ℝ≥0) (L : StrongDual ℝ (I → ℝ)) :
    Tendsto (fun k ↦ Var[L ∘ (fun ω (i : I) ↦ riemannApprox B0 k i.val ω); P])
      atTop (𝓝 (nfbmCovDualBilin H (n + 1) I L L)) := by
  classical
  have : IsProbabilityMeasure P := hB0.isProbabilityMeasure
  have hH_sub0 : (n : ℝ) - 1 < H - 1 := by linarith
  have hvar_k (k : ℕ) :
      Var[L ∘ (fun ω (i : I) ↦ riemannApprox B0 k i.val ω); P] =
        ∑ i₁ : I, ∑ i₂ : I, L (Pi.single i₁ 1) * L (Pi.single i₂ 1) *
          (((i₁.val : ℝ) / 2 ^ k) * ((i₂.val : ℝ) / 2 ^ k) *
            ∑ j₁ ∈ Finset.range (2 ^ k), ∑ j₂ ∈ Finset.range (2 ^ k),
              nfbmCov (H - 1) n (Real.toNNReal (j₁ * (i₁.val : ℝ) / 2 ^ k))
                (Real.toNNReal (j₂ * (i₂.val : ℝ) / 2 ^ k))) := by
    let X : I × Finset.range (2 ^ k) → Ω → ℝ := fun p ω ↦
      (L (Pi.single p.1 1) * ((p.1.val : ℝ) / 2 ^ k)) *
        B0 (Real.toNNReal ((p.2.val : ℝ) * (p.1.val : ℝ) / 2 ^ k)) ω
    have hX_lp (p) : MemLp (X p) 2 P := (hB0.memLp_two_eval _).const_mul _
    have hsum_eq : L ∘ (fun ω (i : I) ↦ riemannApprox B0 k i.val ω) = ∑ p, X p := by
      ext ω
      simp only [Function.comp_apply, Finset.sum_apply,
        dual_apply_eq_sum L (fun i ↦ riemannApprox B0 k i.val ω)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [riemannApprox, X, ← Finset.mul_sum, ← Finset.sum_attach (Finset.range (2 ^ k))]
      rw [Finset.univ_eq_attach]; ring
    rw [hsum_eq, variance_sum hX_lp]
    simp_rw [Fintype.sum_prod_type]
    have hcov_pair (i₁ i₂ : I) (j₁ j₂ : Finset.range (2 ^ k)) :
        cov[X (i₁, j₁), X (i₂, j₂); P] =
          L (Pi.single i₁ 1) * L (Pi.single i₂ 1) *
            (((i₁.val : ℝ) / 2 ^ k) * ((i₂.val : ℝ) / 2 ^ k)) *
            nfbmCov (H - 1) n (Real.toNNReal ((j₁.val : ℝ) * (i₁.val : ℝ) / 2 ^ k))
              (Real.toNNReal ((j₂.val : ℝ) * (i₂.val : ℝ) / 2 ^ k)) := by
      dsimp only [X]
      rw [covariance_const_mul_left, covariance_const_mul_right, hB0.covariance_eval]; ring
    simp_rw [hcov_pair]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp_rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.range (2 ^ k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hvar_k, nfbmCovDualBilin_apply]
  refine tendsto_finsetSum _ fun i₁ _ ↦ tendsto_finsetSum _ fun i₂ _ ↦ tendsto_const_nhds.mul ?_
  rw [nfbmCov_succ_eq_integral hn hH0 hH1 i₁.val i₂.val]
  exact tendsto_riemannSum2_intervalIntegral (continuous_nfbmCov_uncurry hn hH_sub0)
    i₁.val.coe_nonneg i₂.val.coe_nonneg

private lemma nfbm_inductive_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {n : ℕ} (hn : 1 ≤ n) (hH0 : (n : ℝ) < H) (hH1 : H < (n : ℝ) + 1)
    {B0 : ℝ≥0 → Ω → ℝ} (hB0 : IsNthOrderFractionalBrownianMotion (H - 1) n B0 P)
    (hB0_cont : ∀ ω, Continuous (B0 · ω)) (I : Finset ℝ≥0) :
    let Y : Ω → (I → ℝ) := fun ω i ↦ ∫ u in (0 : ℝ)..(i.val : ℝ), B0 (Real.toNNReal u) ω
    AEMeasurable Y P ∧ IsGaussian (P.map Y) ∧
      (0 : I → ℝ) = ∫ x, x ∂(P.map Y) ∧
      nfbmCovDualBilin H (n + 1) I = covarianceBilinDual (P.map Y) := by
  classical
  intro Y
  have : IsProbabilityMeasure P := hB0.isProbabilityMeasure
  let Yk (k : ℕ) (ω : Ω) (i : I) : ℝ := riemannApprox B0 k i.val ω
  have hYk_meas (k : ℕ) : AEMeasurable (Yk k) P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_riemannApprox hB0 k i.val
  have hYk_lim (ω : Ω) : Tendsto (fun k ↦ Yk k ω) atTop (𝓝 (Y ω)) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_riemannSum_intervalIntegral ((hB0_cont ω).comp continuous_real_toNNReal)
      i.val.coe_nonneg
  have hY_meas : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae _ hYk_meas (.of_forall hYk_lim)
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr ‹IsProbabilityMeasure P›
  have hchar (L : StrongDual ℝ (I → ℝ)) :
      charFunDual (P.map Y) L = Complex.exp
        ((L 0 : ℂ) * Complex.I - ((nfbmCovDualBilin H (n + 1) I L L : ℝ) : ℂ) / 2) := by
    have hchar_k (k : ℕ) :
        charFunDual (P.map (Yk k)) L = Complex.exp (-((Var[L ∘ Yk k; P] : ℂ) / 2)) := by
      have hg := riemannApprox_hasGaussianLaw hB0 I k L
      rw [hg.1.charFunDual_map_eq, Function.comp_def, hg.2, Complex.ofReal_zero, zero_mul,
        zero_sub]
    have hchar_lim :
        Tendsto (fun k ↦ Complex.exp (-((Var[L ∘ Yk k; P] : ℂ) / 2))) atTop
          (𝓝 (charFunDual (P.map Y) L)) := by
      simp_rw [← hchar_k]
      have hf_cont : Continuous (fun y : I → ℝ ↦ Complex.exp ((L y : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
      have hrew_k (k : ℕ) :
          charFunDual (P.map (Yk k)) L = ∫ ω, Complex.exp (L (Yk k ω) * Complex.I) ∂P := by
        rw [charFunDual_apply, integral_map (hYk_meas k) hf_cont.aestronglyMeasurable]
      rw [charFunDual_apply, integral_map hY_meas hf_cont.aestronglyMeasurable]; simp_rw [hrew_k]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ hf_cont.comp_aestronglyMeasurable (hYk_meas k).aestronglyMeasurable)
        (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
        (.of_forall fun ω ↦ hf_cont.continuousAt.tendsto.comp (hYk_lim ω))
    have hrhs_lim :
        Tendsto (fun k ↦ Complex.exp (-((Var[L ∘ Yk k; P] : ℂ) / 2))) atTop
          (𝓝 (Complex.exp ((L 0 : ℂ) * Complex.I -
            ((nfbmCovDualBilin H (n + 1) I L L : ℝ) : ℂ) / 2))) := by
      rw [map_zero, Complex.ofReal_zero, zero_mul, zero_sub]
      exact (Complex.continuous_exp.comp
        (continuous_neg.comp (Complex.continuous_ofReal.div_const 2))).continuousAt.tendsto.comp
        (riemannApprox_variance_tendsto hn hH0 hH1 hB0 I L)
    exact tendsto_nhds_unique hchar_lim hrhs_lim
  have hfB_psd : (nfbmCovDualBilin H (n + 1) I).toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun L₁ L₂ ↦ ?_⟩, ⟨fun L ↦ ?_⟩⟩
    · simp only [ContinuousLinearMap.toBilinForm_apply, nfbmCovDualBilin_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i₁ _ ↦
        Finset.sum_congr rfl fun i₂ _ ↦ by rw [nfbmCov_symm H (n + 1) i₂.val i₁.val]; ring
    · exact ge_of_tendsto (riemannApprox_variance_tendsto hn hH0 hH1 hB0 I L)
        (.of_forall fun k ↦ variance_nonneg _ _)
  have hgauss : IsGaussian (P.map Y) :=
    isGaussian_iff_gaussian_charFunDual.mpr ⟨0, nfbmCovDualBilin H (n + 1) I, hfB_psd, hchar⟩
  have hcongr := gaussian_charFunDual_congr hfB_psd hchar
  exact ⟨hY_meas, hgauss, hcongr.1, hcongr.2⟩

private lemma nfbm_inductive_step {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) < H) (hH1 : H < (n : ℝ) + 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B0 : ℝ≥0 → Ω → ℝ}
    (hB0 : IsNthOrderFractionalBrownianMotion (H - 1) n B0 P)
    (hB0_cont : ∀ ω, Continuous (B0 · ω))
    (hB0_cd : ∀ ω, ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ B0 (Real.toNNReal t) ω) (Ioi 0)) :
    let B1 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), B0 (Real.toNNReal u) ω
    IsNthOrderFractionalBrownianMotion H (n + 1) B1 P ∧
      (∀ ω, Continuous (B1 · ω)) ∧
      (∀ ω, ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ B1 (Real.toNNReal t) ω) (Ioi 0)) := by
  classical
  let B1 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), B0 (Real.toNNReal u) ω
  have hB1_cont (ω : Ω) : Continuous (B1 · ω) :=
    Continuous.comp (continuous_iff_continuousAt.mpr fun x ↦
      ((hB0_cont ω).comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 x
        |>.hasDerivAt.continuousAt) NNReal.continuous_coe
  have hB1_cd (ω : Ω) :
      ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ B1 (Real.toNNReal t) ω) (Ioi 0) := by
    have hsucc : ((n : ℕ) : WithTop ℕ∞) = ((n - 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast; omega
    rw [hsucc, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    have hderiv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun t : ℝ ↦ B1 (Real.toNNReal t) ω) (B0 (Real.toNNReal x) ω) x := by
      have hev : (fun t : ℝ ↦ B1 (Real.toNNReal t) ω) =ᶠ[𝓝 x]
          fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, B0 (Real.toNNReal u) ω := by
        filter_upwards [Ioi_mem_nhds hx] with t ht; simp only [B1, Real.coe_toNNReal t ht.le]
      exact (((hB0_cont ω).comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 x
        |>.hasDerivAt).congr_of_eventuallyEq hev
    exact ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), (hB0_cd ω).congr fun x hx ↦ (hderiv x hx).deriv⟩
  have hB1_gp : IsGaussianProcess B1 P :=
    ⟨fun I ↦ ⟨(nfbm_inductive_law hn hH0 hH1 hB0 hB0_cont I).1,
      (nfbm_inductive_law hn hH0 hH1 hB0 hB0_cont I).2.1⟩⟩
  have hB1_int (t : ℝ≥0) : ∫ ω, B1 t ω ∂P = 0 := by
    obtain ⟨hY_meas, hG, hm, _⟩ := nfbm_inductive_law hn hH0 hH1 hB0 hB0_cont {t}
    let p : StrongDual ℝ (({t} : Finset ℝ≥0) → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) ⟨t, Finset.mem_singleton_self t⟩
    have h1 : ∫ ω, B1 t ω ∂P = ∫ x, p x ∂(P.map fun ω i ↦ B1 i.val ω) := by
      rw [integral_map hY_meas p.continuous.aestronglyMeasurable]; rfl
    rw [h1, p.integral_comp_id_comm hG.hasGaussianLaw_id.integrable, ← hm, map_zero]
  have hB1_cov (s t : ℝ≥0) : cov[B1 s, B1 t; P] = nfbmCov H (n + 1) s t := by
    let I : Finset ℝ≥0 := {s, t}
    obtain ⟨hY_meas, hG, _, hcov_bilin⟩ := nfbm_inductive_law hn hH0 hH1 hB0 hB0_cont I
    let p₁ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj (R := ℝ) ⟨s, by simp [I]⟩
    let p₂ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp [I]⟩
    have h1 : cov[B1 s, B1 t; P] = cov[p₁, p₂; P.map fun ω i ↦ B1 i.val ω] := by
      rw [covariance_map p₁.continuous.aestronglyMeasurable p₂.continuous.aestronglyMeasurable
        hY_meas]; rfl
    rw [h1, ← covarianceBilinDual_eq_covariance hG.hasGaussianLaw_id.memLp_two, ← hcov_bilin,
      nfbmCovDualBilin_apply]
    simp_rw [mul_assoc]
    rw [Finset.sum_eq_single ⟨s, by simp [I]⟩]
    · simp only [p₁, ContinuousLinearMap.proj_apply, Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single ⟨t, by simp [I]⟩]
      · simp [p₂]
      · intro j _ hj; simp [p₂, hj.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [p₁, hi.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact ⟨⟨hB1_gp, hB1_int, hB1_cov, .of_forall hB1_cont⟩, hB1_cont, hB1_cd⟩

/-- **Existence of `C^{n - 1}` `n`-th order fractional Brownian motion**: for every `n ≥ 1` and
`(n : ℝ) - 1 < H < n`, there exist a `[Nontrivial]` measurable space `Ω`, a probability measure
`P` on `Ω`, and an `n`-th order fractional Brownian motion `B : ℝ≥0 → Ω → ℝ` under `P` whose
sample paths are everywhere continuous on `ℝ≥0` and everywhere `C^{n - 1}` on `(0, ∞)`. -/
theorem exists_contDiff_isNthOrderFractionalBrownianMotion (n : ℕ) (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
      IsNthOrderFractionalBrownianMotion H n B P ∧ (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ B (Real.toNNReal t) ω) (Ioi 0)) := by
  induction n generalizing H with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | h2
    · have hn0 : n = 0 := by omega
      subst hn0
      have hH0' : 0 < H := by simpa using hH0
      have hH1' : H < 1 := by simpa using hH1
      obtain ⟨P, hP, X, hX, hX_cont, _, _⟩ :=
        exists_continuous_isFractionalBrownianMotion hH0' hH1'.le
      set c : ℝ := √(nfbmConst H)
      have hc_pos : 0 < nfbmConst H :=
        nfbmConst_pos_of_Ioo (n := 1) le_rfl (by simpa using hH0') (by simpa using hH1')
      let B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ c * X t ω
      have hB_gp : IsGaussianProcess B P := ⟨fun I ↦ by
        let T : (I → ℝ) →L[ℝ] (I → ℝ) := c • ContinuousLinearMap.id ℝ (I → ℝ)
        have hcomp : (fun ω ↦ I.restrict (B · ω)) = T ∘ fun ω ↦ I.restrict (X · ω) := by
          ext ω i; simp [T, B, Finset.restrict_def]
        rw [hcomp]; exact (hX.isGaussianProcess.hasGaussianLaw I).map T⟩
      have hB_cov (s t : ℝ≥0) : cov[B s, B t; P] = nfbmCov H 1 s t := by
        simp only [B]; rw [covariance_const_mul_left, covariance_const_mul_right,
          hX.covariance_eval s t, ← mul_assoc, Real.mul_self_sqrt hc_pos.le, nfbmCov_one_apply]
      have hB_cont (ω : ℝ≥0 → ℝ) : Continuous (B · ω) := continuous_const.mul (hX_cont ω)
      exact ⟨ℝ≥0 → ℝ, inferInstance, inferInstance, P, hP, B,
        ⟨hB_gp, fun t ↦ by simp [B, integral_const_mul, hX.integral_eval t], hB_cov,
          .of_forall hB_cont⟩, hB_cont,
        fun ω ↦ contDiffOn_zero.mpr ((hB_cont ω).comp continuous_real_toNNReal).continuousOn⟩
    · have hn_ge : 1 ≤ n := by omega
      obtain ⟨Ω, _, _, P, hP, B0, hB0, hB0_cont, hB0_cd⟩ :=
        ih (H := H - 1) hn_ge (by push_cast at hH0; linarith) (by push_cast at hH1; linarith)
      obtain ⟨hB1, hB1_cont, hB1_cd⟩ := nfbm_inductive_step hn_ge
        (by push_cast at hH0; linarith) (by push_cast at hH1; linarith) hB0 hB0_cont hB0_cd
      exact ⟨Ω, inferInstance, inferInstance, P, hP, _, hB1, hB1_cont, hB1_cd⟩

/-- **Positive semidefiniteness of `nfbmCov`**: for every `n ≥ 1` and `(n : ℝ) - 1 < H < n`,
`nfbmCov H n` is a positive-semidefinite covariance kernel on `ℝ≥0`. -/
theorem isCovarianceKernel_nfbmCov {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) : IsCovarianceKernel (nfbmCov H n) := by
  obtain ⟨Ω, _, _, P, _, B, hB, _, _⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion n hn hH0 hH1
  have := hB.isProbabilityMeasure
  have heq : nfbmCov H n = fun s t ↦ cov[B s, B t; P] := by
    ext s t; exact (hB.covariance_eval s t).symm
  exact heq ▸ isCovarianceKernel_covariance P hB.memLp_two_eval

/-- **Sharpness witness**: at `(H, n) = (3 / 2, 1)`, `nfbmCov (3 / 2) 1` is not positive
semidefinite; on `{1, 2}` the quadratic form evaluated at `(-2, 1)` equals
`-4 * nfbmConst (3 / 2) < 0`. -/
theorem not_isCovarianceKernel_nfbmCov_two_one : ¬ IsCovarianceKernel (nfbmCov (3 / 2) 1) := by
  intro hK; classical
  let I : Finset ℝ≥0 := {1, 2}
  let i₁ : I := ⟨1, by simp [I]⟩; let i₂ : I := ⟨2, by simp [I]⟩
  have hne : i₁ ≠ i₂ := fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)
  have hpair : (Finset.univ : Finset I) = {i₁, i₂} := by
    ext ⟨x, hx⟩; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx; aesop
  have hv := (hK I).dotProduct_mulVec_nonneg fun i ↦ if i = i₁ then (-2 : ℝ) else 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    hpair, Finset.sum_pair hne, ite_true, ite_eq_right_iff.mpr (fun h ↦ (hne.symm h).elim)] at hv
  have hC : 0 < nfbmConst (3 / 2) := nfbmConst_pos (by norm_num) fun k hk ↦ by
    have : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega
  have h11 : nfbmCov (3 / 2) 1 i₁.val i₁.val = nfbmConst (3 / 2) * 1 := by
    rw [nfbmCov_one_apply, fbmCov_apply]; simp only [i₁, NNReal.coe_one, sub_self, abs_zero]
    norm_num
  have h22 : nfbmCov (3 / 2) 1 i₂.val i₂.val = nfbmConst (3 / 2) * 8 := by
    rw [nfbmCov_one_apply, fbmCov_apply]; simp only [i₂, NNReal.coe_ofNat, sub_self, abs_zero]
    rw [show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h12 : nfbmCov (3 / 2) 1 i₁.val i₂.val = nfbmConst (3 / 2) * 4 := by
    rw [nfbmCov_one_apply, fbmCov_apply]; simp only [i₁, i₂, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show |(2 : ℝ) - 1| = 1 by norm_num, show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]; norm_num
  rw [h11, h22, nfbmCov_symm _ _ i₂.val i₁.val, h12] at hv; nlinarith

private lemma map_eq_gaussianProcessLaw_of_isNthOrder {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsNthOrderFractionalBrownianMotion H n B P) :
    P.map (fun ω t ↦ B t ω) =
      gaussianProcessLaw 0 (nfbmCov H n) (isCovarianceKernel_nfbmCov hn hH0 hH1) := by
  obtain ⟨B', hB'_meas, hB'_ind⟩ := exists_measurable_indistinguishable_of_ae_continuousOn_Ioi
    hB.aemeasurable (hB.ae_continuous.mono fun _ h ↦ (h.comp continuous_real_toNNReal).continuousOn)
  have hmod : IsModification P B B' :=
    isModification_iff.mpr fun t ↦ hB'_ind.mono fun _ h ↦ (h t).symm
  have hB' : IsNthOrderFractionalBrownianMotion H n B' P :=
    hB.congr hmod (hB.ae_continuous.mp (hB'_ind.mono fun _ h1 h2 ↦ by
      simpa only [show (B' · _) = (B · _) from funext h1] using h2))
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hB'_meas
    hB'.isGaussianProcess hB'.integral_eval hB'.covariance_eval
  rw [Measure.map_congr (hB'_ind.mono fun _ h ↦ funext fun t ↦ (h t).symm), hmap]; rfl

/-- **Pathwise `C¹` regularity for every `n`-fBm (`n ≥ 2`)**: for `2 ≤ n` and
`(n : ℝ) - 1 < H < n`, any `n`-th order fractional Brownian motion has `P`-almost surely `C¹`
sample paths on `(0, ∞)`. -/
theorem IsNthOrderFractionalBrownianMotion.ae_contDiffOn_Ioi_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 2 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsNthOrderFractionalBrownianMotion H n B P) :
    ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (fun t : ℝ ↦ B (Real.toNNReal t) ω) (Ioi 0) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Ω₀, _, _, P₀, _, B₀, hB₀, _, hB₀_cd⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion n hn1 hH0 hH1
  have hmap : P.map (fun ω t ↦ B t ω) = P₀.map (fun ω t ↦ B₀ t ω) := by
    rw [map_eq_gaussianProcessLaw_of_isNthOrder hn1 hH0 hH1 hB,
      map_eq_gaussianProcessLaw_of_isNthOrder hn1 hH0 hH1 hB₀]
  exact ae_contDiffOn_Ioi_one_of_map_eq hB.aemeasurable hB₀.aemeasurable hmap hB.ae_continuous
    (.of_forall fun ω ↦ (hB₀_cd ω).of_le (by norm_cast; omega))

/-- **Pathwise `C²` regularity for every `n`-fBm (`n ≥ 3`)**: for `3 ≤ n` and
`(n : ℝ) - 1 < H < n`, any `n`-th order fractional Brownian motion has `P`-almost surely `C²`
sample paths on `(0, ∞)`. -/
theorem IsNthOrderFractionalBrownianMotion.ae_contDiffOn_Ioi_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 3 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsNthOrderFractionalBrownianMotion H n B P) :
    ∀ᵐ ω ∂P, ContDiffOn ℝ 2 (fun t : ℝ ↦ B (Real.toNNReal t) ω) (Ioi 0) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Ω₀, _, _, P₀, _, B₀, hB₀, _, hB₀_cd⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion n hn1 hH0 hH1
  have hmap : P.map (fun ω t ↦ B t ω) = P₀.map (fun ω t ↦ B₀ t ω) := by
    rw [map_eq_gaussianProcessLaw_of_isNthOrder hn1 hH0 hH1 hB,
      map_eq_gaussianProcessLaw_of_isNthOrder hn1 hH0 hH1 hB₀]
  exact ae_contDiffOn_Ioi_two_of_map_eq hB.aemeasurable hB₀.aemeasurable hmap hB.ae_continuous
    (.of_forall fun ω ↦ (hB₀_cd ω).of_le (by norm_cast; omega))

/-- **Non-tautology witness on the `[Nontrivial]` canonical path space `ℝ≥0 → ℝ`**: for any
`1 ≤ n`, `(n : ℝ) - 1 < H < n`, and any measure `P` on `ℝ≥0 → ℝ`, the identically zero process
is not an `n`-th order fractional Brownian motion because `cov[0, 0; P] = 0 < nfbmCov H n 1 1`. -/
theorem not_isNthOrderFractionalBrownianMotion_zero {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) (P : Measure (ℝ≥0 → ℝ)) :
    ¬ IsNthOrderFractionalBrownianMotion H n (fun _ _ ↦ (0 : ℝ)) P := fun hB ↦ by
  have hcov := hB.covariance_eval 1 1
  have hzero : cov[(fun _ : ℝ≥0 → ℝ ↦ (0 : ℝ)), (fun _ : ℝ≥0 → ℝ ↦ (0 : ℝ)); P] = 0 := by
    simp [covariance]
  rw [hzero] at hcov
  exact (nfbmCov_self_pos hn hH0 hH1 zero_lt_one).ne hcov

end ExistenceAndPSD

end ProbabilityTheory
