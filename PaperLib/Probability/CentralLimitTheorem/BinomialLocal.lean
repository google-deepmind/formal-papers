module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Bernstein.Freedman
import TauCeti.Probability.Moments.Bernstein.Maximal
import TauCeti.Probability.Moments.Bernstein.Moment

/-!
# Quantitative Binomial Local Limit Theorem and Multinomial Point-Mass Bounds

This module establishes two quantitative non-asymptotic local probability estimates purely in
real-analytic standard Lean axioms without complex logarithms or characteristic functions:

1. **Quantitative Petrov Binomial Local Limit Theorem**: for every `n ≥ 1`, `q ∈ (0, 1)`, and
   integer `k : ℤ`, with variance `σ² = n * q * (1 - q)`, the point mass of
   `Bin(n, q).map Int.ofNat` at `{k}` approximates the Gaussian density
   `(2 * π * σ²)^(-1/2) * exp (-(k - n * q)² / (2 * σ²))` up to a universal explicit error
   `10000 / σ²` (equivalently, `(2 * π * σ²)^(-1/2) * (exp (...) + err)` with
   `|err| ≤ 30000 / √σ²`), proved by splitting at `√σ² ≤ 8`, an outer Bernstein
   deviation region `|k - n * q| > (1 / 2) * σ^(4/3)`, and an inner Stirling–Kullback–Leibler
   expansion using Robbins' `1 / (12 * m)` Stirling remainder and cubic KL Taylor bounds.
2. **Multinomial Point-Mass Upper Bound**: for any nonempty finite index type `ι` of cardinality
   `k₀ ≥ 1`, simplex weights `p : StdSimplex ℝ≥0 ι` (`∀ i, c ≤ p.weights i`, `0 < c`),
   sample size `n ≥ 1`, and count vector `m : ι → ℕ`, `(multinomialMeasure n p).real {m}`
   is at most `B / n ^ ((k₀ - 1) / 2)` for `B = multinomialPointMassConst k₀ c > 0`, with
   uniform-simplex (`p.weights i = 1 / k₀`) and `HasLaw` specializations.

## Main declarations

- `Stirling.log_stirlingSeq_div_sqrt_pi_nonneg`, `Stirling.log_stirlingSeq_div_sqrt_pi_le`:
  Robbins' non-asymptotic `0 ≤ log (stirlingSeq m / √π) ≤ 1 / (12 * m)` remainder bounds.
- `ProbabilityTheory.kl_remainder_abs_le`: cubic Kullback–Leibler Taylor remainder bound
  `|(1 + y) * log (1 + y) - y - y ^ 2 / 2| ≤ |y| ^ 3 / 3` for `y ≥ -1 / 2`.
- `ProbabilityTheory.abs_map_intCast_binomial_real_singleton_sub_gaussian_le`,
  `ProbabilityTheory.abs_binomial_real_singleton_sub_gaussian_le`,
  `ProbabilityTheory.exists_binomial_petrov_local_limit`,
  `ProbabilityTheory.abs_measureReal_eq_sub_gaussian_le_of_hasLaw_binomial`,
  `ProbabilityTheory.abs_measureReal_eq_nat_sub_gaussian_le_of_hasLaw_binomial`,
  `ProbabilityTheory.exists_measureReal_eq_petrov_of_hasLaw_binomial`,
  `ProbabilityTheory.abs_measureReal_eq_sub_gaussian_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.exists_measureReal_eq_petrov_of_hasLaw_map_cast_binomial`: universal
  explicit-constant Petrov binomial local limit theorem in additive, factorized, `ℕ`, and
  `HasLaw` forms.
- `TauCeti.Probability.multinomialPointMassConst`,
  `TauCeti.Probability.multinomialPointMassConst_def`,
  `TauCeti.Probability.multinomialPointMassConst_pos`,
  `TauCeti.Probability.multinomialMeasure_real_singleton_le`,
  `TauCeti.Probability.exists_multinomialMeasure_real_singleton_le`,
  `TauCeti.Probability.multinomialMeasure_real_singleton_uniform_le`,
  `TauCeti.Probability.exists_multinomialMeasure_real_singleton_uniform_le`,
  `TauCeti.Probability.measureReal_eq_le_of_hasLaw_multinomialMeasure`,
  `TauCeti.Probability.measureReal_eq_le_uniform_of_hasLaw_multinomialMeasure`: explicit
  `O(n^(-(k₀ - 1)/2))` multinomial point-mass upper bounds for lower-bounded and uniform simplex
  weights.
- `ProbabilityTheory.binomial_local_limit_witness`,
  `TauCeti.Probability.multinomial_point_mass_witness`: concrete `[Nontrivial]` witnesses.

## References

* Thomas Godland, Zakhar Kabluchko, Christoph Thaele, *Random cones in high dimensions I:
  Donoho-Tanner and Cover-Efron cones*, arXiv:2012.06189 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Stirling

/-! ### Robbins–Stirling `1 / (12 * m)` Log-Remainder Bound -/

/-- For every `m ≥ 1`, the Stirling ratio `stirlingSeq m / √π` satisfies
`0 ≤ log (stirlingSeq m / √π)`. -/
theorem log_stirlingSeq_div_sqrt_pi_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (stirlingSeq m / √Real.pi) := by
  have hm_ne : m ≠ 0 := by omega
  exact Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr
    (sqrt_pi_le_stirlingSeq hm_ne))

/-- **Robbins' `1 / (12 * m)` Stirling remainder upper bound**: for every `m ≥ 1`,
`log (stirlingSeq m / √π) ≤ 1 / (12 * m)`. -/
theorem log_stirlingSeq_div_sqrt_pi_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (stirlingSeq m / √Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < stirlingSeq m := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
    rw [hr]; exact stirlingSeq'_pos r
  have hstep : ∀ N : ℕ,
      Real.log (stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤ Real.log (stirlingSeq (m + N)) := by
    intro N
    let f : ℕ → ℝ := fun k ↦ Real.log (stirlingSeq (m + k))
    let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / (12 * ((m + k : ℕ) : ℝ))
    have hsum : ∑ k ∈ Finset.range N, (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [f, g]
      have hdiff := log_stirlingSeq_sdiff_le (m + k)
      have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      have hmk1_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) + 1 := by positivity
      have hid : (1 : ℝ) / (12 * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + k : ℕ) : ℝ)) - 1 / (12 * (((m + (k + 1) : ℕ) : ℝ))) := by
        push_cast; field_simp [hmk_pos.ne', hmk1_pos.ne']; ring
      simp only [add_assoc] at hdiff
      exact hdiff.trans_eq hid
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [add_zero] at hsum
    have hgN_nn : 0 ≤ (1 : ℝ) / (12 * ((m + N : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ Real.log (stirlingSeq (m + N)))
      Filter.atTop (𝓝 (Real.log √Real.pi)) := by
    have hcomp : Filter.Tendsto (fun N : ℕ ↦ stirlingSeq (m + N))
        Filter.atTop (𝓝 √Real.pi) :=
      (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m)).congr
        fun N ↦ congrArg stirlingSeq (add_comm N m)
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hcomp
  have hlim : Real.log (stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤ Real.log √Real.pi :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
  rw [Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linarith

end Stirling

namespace ProbabilityTheory

/-! ### Elementary Real-Analytic Taylor, Exponential, and Binomial Tail Helpers -/

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (d : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial d : ℝ) / x ^ d := by
  have hd_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hpow : x ^ d / (Nat.factorial d : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le d
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div,
    div_le_one hd_pos] at hmul
  rw [le_div_iff₀ (pow_pos hx d), mul_comm]
  exact hmul

/-- **Cubic Kullback–Leibler Taylor remainder bound**: for every `y ≥ -1 / 2`,
`|(1 + y) * log (1 + y) - y - y ^ 2 / 2| ≤ |y| ^ 3 / 3`. -/
lemma kl_remainder_abs_le {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |(1 + y) * Real.log (1 + y) - y - y ^ 2 / 2| ≤ |y| ^ 3 / 3 := by
  let klFun : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2
  let ψ : ℝ → ℝ := fun t ↦ klFun t + t ^ 3 / 3
  let ψ' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
  have hkl_deriv : ∀ t : ℝ, -(1 : ℝ) < t → HasDerivAt klFun (Real.log (1 + t) - t) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hadd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using hadd.log h1t
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
        (Real.log (1 + t) + 1) t := by
      have hm := hadd.mul hlog
      have hval : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) = Real.log (1 + t) + 1 := by
        field_simp [h1t]
      rwa [hval] at hm
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact ((hmul.sub (hasDerivAt_id t)).sub hsq).congr_deriv (by ring)
  have hψ_deriv : ∀ t : ℝ, -(1 : ℝ) < t → HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hcub : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 3)
    exact (hkl_deriv t ht).add hcub
  have hψ'_deriv : ∀ t : ℝ, -(1 : ℝ) < t →
      HasDerivAt ψ' (t * (1 + 2 * t) / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hfull := (hlog.sub (hasDerivAt_id t)).add hsq
    have hval : 1 / (1 + t) - 1 + 2 * t = t * (1 + 2 * t) / (1 + t) := by
      field_simp [h1t]; ring
    rwa [hval] at hfull
  have hkl0 : klFun 0 = 0 := by simp [klFun]
  have hψ0 : ψ 0 = 0 := by simp [ψ, klFun]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have hlog_le : ∀ t : ℝ, -(1 : ℝ) < t → Real.log (1 + t) - t ≤ 0 := fun t ht ↦ by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)]
  rcases le_total 0 y with hy_nn | hy_np
  · have hkl_anti : AntitoneOn klFun (Set.Icc 0 y) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 y)
        (fun t ht ↦ (hkl_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact (hkl_deriv t (by linarith [ht.1])).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hlog_le t (by linarith [ht.1]))
    have hkl_np : klFun y ≤ 0 := by
      simpa [hkl0] using hkl_anti ⟨le_rfl, hy_nn⟩ ⟨hy_nn, le_rfl⟩ hy_nn
    have hψ'_mono : MonotoneOn ψ' (Set.Icc 0 y) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
        (fun t ht ↦ (hψ'_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact (hψ'_deriv t (by linarith [ht.1])).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have h1t : 0 < 1 + t := by linarith
          positivity)
    have hψ_mono : MonotoneOn ψ (Set.Icc 0 y) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
        (fun t ht ↦ (hψ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact (hψ_deriv t (by linarith [ht.1])).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hle := hψ'_mono ⟨le_rfl, hy_nn⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
          rwa [hψ'0] at hle)
    have hψ_nn : 0 ≤ ψ y := by
      simpa [hψ0] using hψ_mono ⟨le_rfl, hy_nn⟩ ⟨hy_nn, le_rfl⟩ hy_nn
    rw [abs_of_nonpos hkl_np, abs_of_nonneg hy_nn]
    dsimp only [klFun, ψ] at hkl_np hψ_nn ⊢; linarith
  · have hkl_anti : AntitoneOn klFun (Set.Icc y 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y 0)
        (fun t ht ↦ (hkl_deriv t (by linarith [ht.1, hy])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hkl_deriv t (by linarith [ht.1, hy])).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hlog_le t (by linarith [ht.1, hy]))
    have hkl_nn : 0 ≤ klFun y := by
      simpa [hkl0] using hkl_anti ⟨le_rfl, hy_np⟩ ⟨hy_np, le_rfl⟩ hy_np
    have hψ'_anti : AntitoneOn ψ' (Set.Icc y 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y 0)
        (fun t ht ↦ (hψ'_deriv t (by linarith [ht.1, hy])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hψ'_deriv t (by linarith [ht.1, hy])).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht0 : t ≤ 0 := ht.2.le
          have h12t : 0 ≤ 1 + 2 * t := by linarith [ht.1.le, hy]
          have h1t : 0 < 1 + t := by linarith [ht.1.le, hy]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht0 h12t) h1t.le)
    have hψ_mono : MonotoneOn ψ (Set.Icc y 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y 0)
        (fun t ht ↦ (hψ_deriv t (by linarith [ht.1, hy])).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hψ_deriv t (by linarith [ht.1, hy])).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hle := hψ'_anti ⟨ht.1.le, ht.2.le⟩ ⟨hy_np, le_rfl⟩ ht.2.le
          rwa [hψ'0] at hle)
    have hψ_np : ψ y ≤ 0 := by
      simpa [hψ0] using hψ_mono ⟨le_rfl, hy_np⟩ ⟨hy_np, le_rfl⟩ hy_np
    rw [abs_of_nonneg hkl_nn, abs_of_nonpos hy_np]
    dsimp only [klFun, ψ] at hkl_nn hψ_np ⊢
    nlinarith [show (-y) ^ 3 = -(y ^ 3) by ring]

private lemma abs_log_one_add_le {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |Real.log (1 + y)| ≤ 2 * |y| := by
  have h1y_pos : 0 < 1 + y := by linarith
  rcases le_total 0 y with hy_nn | hy_np
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hy_nn]
    linarith [Real.log_le_sub_one_of_pos h1y_pos]
  · have hinv_le : Real.log (1 / (1 + y)) ≤ 1 / (1 + y) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr h1y_pos)
    rw [Real.log_div one_ne_zero h1y_pos.ne', Real.log_one, zero_sub] at hinv_le
    have hdiv_le : 1 / (1 + y) - 1 ≤ -2 * y := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1y_pos]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos h1y_pos.le (by linarith)), abs_of_nonpos hy_np]
    linarith

private lemma abs_exp_sub_one_le_three_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 3 * |x| := by
  have hb := Real.abs_exp_sub_one_sub_id_le hx
  have hsq : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have htri := abs_add_le (Real.exp x - 1 - x) x
  rw [show Real.exp x - 1 - x + x = Real.exp x - 1 by ring] at htri
  linarith [abs_nonneg x]

private lemma mul_exp_neg_sq_half_le (t : ℝ) : t * Real.exp (-t ^ 2 / 2) ≤ 1 := by
  have h2 : t ≤ Real.exp (t ^ 2 / 2) := by
    nlinarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2 / 2)]
  have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t ^ 2 / 2)).le
  rwa [← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul

private lemma pow_three_mul_exp_neg_sq_half_le {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-t ^ 2 / 2) ≤ 8 := by
  have h3 : t ^ 3 ≤ 8 * Real.exp (t ^ 2 / 2) := by
    rcases le_total t 1 with ht1 | ht1
    · have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
      have h1 : t ≤ Real.exp (t ^ 2 / 2) := by
        nlinarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2 / 2)]
      linarith [Real.exp_pos (t ^ 2 / 2)]
    · have h2 := Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) 2
      have hpow : (t ^ 2 / 2) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) = t ^ 4 / 8 := by norm_num; ring
      rw [hpow] at h2
      have ht34 : t ^ 3 ≤ t ^ 4 := by nlinarith [sq_nonneg t]
      linarith
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-t ^ 2 / 2)).le
  rwa [mul_assoc, ← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring,
    Real.exp_zero, mul_one] at hmul

private lemma binomial_abs_sub_ge_le_bernstein (n : ℕ) (p : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - p) + δ / 3))) := by
  let μ : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  let X : Fin n → (Fin n → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - (p : ℝ)
  have hindep : iIndepFun X μ := by
    simpa [X, Function.comp_def] using (iIndepFun_pi (fun _ : Fin n ↦ aemeasurable_id)).comp
      (fun _ (k : ℕ) ↦ (k : ℝ) - (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_nat : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℕ ↦ ω i) Ber((1 : ℕ), 0, p) μ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).hasLaw
  have hlaw_coord : ∀ i : Fin n,
      HasLaw (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) Ber((1 : ℝ), 0, p) μ := fun i ↦
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) μ := fun i _ ↦
    (hlaw_coord i).aemeasurable.sub aemeasurable_const
  have hb_coord (i : Fin n) : ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show (∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1) ↔
        ∀ᵐ ω ∂μ, (fun ω ↦ ω i) ω ∈ {k : ℕ | (k : ℝ) ∈ Set.Icc (0 : ℝ) 1} from
      Iff.rfl, (hlaw_nat i).ae_iff Measurable.of_discrete, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
      (by simp) (by simp)
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = 0 := fun i _ ↦ by
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hinti : Integrable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) μ :=
      Integrable.of_mem_Icc 0 1 (hlaw_coord i).aemeasurable (hb_coord i)
    dsimp only [X]
    rw [integral_sub hinti (integrable_const _), hint, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ) := fun i _ ↦ by
    filter_upwards [hb_coord i] with ω hω
    dsimp only [X]
    rw [abs_le]
    constructor <;> linarith [hω.1, hω.2, unitInterval.nonneg p, unitInterval.le_one p]
  have hvar_coord : ∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ = (p : ℝ) * (1 - p) := fun i ↦ by
    have hvar := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hmean_i := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hvar_eq : Var[fun ω : Fin n → ℕ ↦ (ω i : ℝ); μ] = ∫ ω, X i ω ^ 2 ∂μ := by
      rw [variance_eq_integral (hlaw_coord i).aemeasurable]
      simp [X, hmean_i]
    linarith
  have hvar_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ^ 2 ∂μ =
      (n : ℝ) * (p : ℝ) * (1 - p) := by
    simp [hvar_coord, mul_assoc, mul_left_comm]
  have hsum_law : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) μ := by
    have hindep_nat : iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ ω i) μ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      hindep_nat hlaw_nat
  have hevent : Bin(n, p).real {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|} =
      μ.real {ω | δ ≤ |∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω|} := by
    rw [← hsum_law.measureReal_eq (p := fun k : ℕ ↦ δ ≤ |(k : ℝ) - (p : ℝ) * n|)
      MeasurableSet.of_discrete]
    congr 1; ext ω
    simp [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, mul_comm (n : ℝ) (p : ℝ)]
  rw [hevent]
  have hbern := hindep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 1) (ε := δ)
    hX_meas hmean hb hδ
  simpa [hvar_sum, one_mul] using hbern

private lemma binomial_real_le_half_mean_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) / 8) := by
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
    have hval : ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (Nat.factorial i : ℝ) =
        1 + 3 / 4 + 9 / 32 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hev : Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} =
      Bin(ℝ, n, p).real {x : ℝ | x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} := by
    rw [hcast.measureReal_eq (p := fun x : ℝ ↦ x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n))
      measurableSet_Iic]
  have ht_np : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg one_le_two)
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-Real.log 2) * x)) Bin(ℝ, n, p) :=
    integrable_map_cast_binomial _
  have hle := measure_le_le_exp_mul_mgf ((1 / 2 : ℝ) * ((p : ℝ) * n)) ht_np hint
  have hmgf : mgf id Bin(ℝ, n, p) (-Real.log 2) = (1 - (p : ℝ) / 2) ^ n := by
    rw [TauCeti.Probability.mgf_id_map_cast_binomial, Real.exp_neg, Real.exp_log two_pos]
    congr 1; ring
  have hpow : (1 - (p : ℝ) / 2) ^ n ≤ Real.exp (-((p : ℝ) * n / 2)) := by
    have hbase : 1 - (p : ℝ) / 2 ≤ Real.exp (-((p : ℝ) / 2)) := by
      linarith [Real.add_one_le_exp (-((p : ℝ) / 2))]
    calc (1 - (p : ℝ) / 2) ^ n ≤ Real.exp (-((p : ℝ) / 2)) ^ n :=
          pow_le_pow_left₀ (by linarith [unitInterval.le_one p]) hbase n
      _ = Real.exp (-((p : ℝ) * n / 2)) := by rw [← exp_natCast_mul]; congr 1; ring
  have hrate : -(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n)) + -((p : ℝ) * n / 2) ≤
      -((p : ℝ) * n) / 8 := by
    have hpn_nn : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
    nlinarith
  calc Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)}
      = Bin(ℝ, n, p).real {x : ℝ | x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} := hev
    _ ≤ Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          mgf id Bin(ℝ, n, p) (-Real.log 2) := hle
    _ = Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          (1 - (p : ℝ) / 2) ^ n := by rw [hmgf]
    _ ≤ Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          Real.exp (-((p : ℝ) * n / 2)) := by gcongr
    _ = Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n)) + -((p : ℝ) * n / 2)) :=
          (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((p : ℝ) * n) / 8) := Real.exp_le_exp.mpr hrate

/-! ### Petrov Quantitative Binomial Local Limit Theorem -/

private lemma map_intOfNat_binomial_real_singleton_of_nonneg (n m : ℕ) (q : unitInterval) :
    ((Bin(n, q)).map Int.ofNat).real {(m : ℤ)} =
      (n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (n - m) := by
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : Int.ofNat ⁻¹' {(m : ℤ)} = {m} := by ext j; simp
  rw [hpre, binomial_real_singleton]

private lemma map_intOfNat_binomial_real_singleton_of_neg (n : ℕ) (q : unitInterval) {k : ℤ}
    (hk : k < 0) : ((Bin(n, q)).map Int.ofNat).real {k} = 0 := by
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : Int.ofNat ⁻¹' {k} = ∅ := by ext j; simp; omega
  rw [hpre, measureReal_empty]

private lemma cubeRoot_identities {sd : ℝ} (hsd : 8 < sd) :
    let s : ℝ := sd ^ ((1 : ℝ) / 3)
    0 < s ∧ s ^ 3 = sd ∧ s ^ 6 = sd ^ 2 ∧
      sd ^ ((4 : ℝ) / 3) = s ^ 4 ∧ 2 < s ∧ 4 < s ^ 2 := by
  set s : ℝ := sd ^ ((1 : ℝ) / 3)
  have hsd_pos : 0 < sd := by linarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hsd_pos _
  have hs3 : s ^ 3 = sd := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hsd_pos.le]; norm_num
  have hs6 : s ^ 6 = sd ^ 2 := by rw [← hs3]; ring
  have hs4 : sd ^ ((4 : ℝ) / 3) = s ^ 4 := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hsd_pos.le]; norm_num
  have hs_gt2 : 2 < s := by
    by_contra hle; push Not at hle
    have : s ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hle 3
    linarith
  exact ⟨hs_pos, hs3, hs6, hs4, hs_gt2, by nlinarith⟩

private lemma binomial_llt_case_small {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℤ)
    (hsd : Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ 8) :
    |((Bin(n, q)).map Int.ofNat).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt var
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  have hvar_le64 : var ≤ 64 := by
    have hsq : sd ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ hsd_pos.le hsd 2
    rwa [Real.sq_sqrt hvar_pos.le, show (8 : ℝ) ^ 2 = 64 by norm_num] at hsq
  have hP_nn : 0 ≤ ((Bin(n, q)).map Int.ofNat).real {k} := measureReal_nonneg
  have hP_le : ((Bin(n, q)).map Int.ofNat).real {k} ≤ 64 / var :=
    measureReal_le_one.trans ((one_le_div hvar_pos).mpr hvar_le64)
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * var)) *
      Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var))
  have hG_nn : 0 ≤ G := by positivity
  have hG_le : G ≤ 64 / var := by
    have hexp1 : Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt_le : sd ≤ Real.sqrt (2 * Real.pi * var) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hvar_pos.le (by linarith [Real.two_le_pi]))
    have hinv_sd : 1 / sd ≤ 8 / var := by
      rw [div_le_div_iff₀ hsd_pos hvar_pos, one_mul, ← Real.sq_sqrt hvar_pos.le, sq]
      exact mul_le_mul_of_nonneg_right hsd hsd_pos.le
    calc G ≤ (1 / Real.sqrt (2 * Real.pi * var)) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi * var) := mul_one _
      _ ≤ 1 / sd := one_div_le_one_div_of_le hsd_pos hsqrt_le
      _ ≤ 8 / var := hinv_sd
      _ ≤ 64 / var := div_le_div_of_nonneg_right (by norm_num) hvar_pos.le
  have h10000 : 64 / var ≤ 10000 / var := div_le_div_of_nonneg_right (by norm_num) hvar_pos.le
  rw [abs_le]; constructor <;> linarith

private lemma binomial_llt_case_outer {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℤ)
    (hsd : 8 < Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
    (hΔ : (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ^ ((4 : ℝ) / 3) <
      |(k : ℝ) - (n : ℝ) * (q : ℝ)|) :
    |((Bin(n, q)).map Int.ofNat).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt var
  set s : ℝ := sd ^ ((1 : ℝ) / 3)
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  obtain ⟨hs_pos, _, hs6_sd, hs4, _, hs2_gt4⟩ := cubeRoot_identities hsd
  have hs6 : s ^ 6 = var := hs6_sd.trans (Real.sq_sqrt hvar_pos.le)
  set δ₀ : ℝ := (1 / 2 : ℝ) * s ^ 4
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hΔ' : δ₀ < |(k : ℝ) - (n : ℝ) * (q : ℝ)| := by
    dsimp only [δ₀, s]; rw [← hs4]; exact hΔ
  have hδ₀_le_half : δ₀ ≤ var / 2 := by
    rw [← hs6]; dsimp only [δ₀]; nlinarith [sq_nonneg s]
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * var)) *
      Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var))
  have hG_nn : 0 ≤ G := by positivity
  have hG_le : G ≤ 10000 / var := by
    have hG_exp_arg : s ^ 2 / 8 ≤ ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var) := by
      have hsq : δ₀ ^ 2 ≤ ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hδ₀_pos.le hΔ'.le 2
      calc s ^ 2 / 8 = δ₀ ^ 2 / (2 * var) := by
            dsimp only [δ₀]; rw [← hs6]; field_simp [hs_pos.ne']; ring
        _ ≤ ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var) :=
            div_le_div_of_nonneg_right hsq (by positivity)
    have hexp_le : Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var)) ≤
        Real.exp (-(s ^ 2 / 8)) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hG_exp_arg)
    have hexp_poly : Real.exp (-(s ^ 2 / 8)) ≤ (Nat.factorial 3 : ℝ) / (s ^ 2 / 8) ^ 3 :=
      exp_neg_le_factorial_div_pow (by positivity) 3
    have hpoly_eq : ((Nat.factorial 3 : ℝ) / (s ^ 2 / 8) ^ 3) = 3072 / var := by
      rw [← hs6]; norm_num [Nat.factorial]; ring
    have hsqrt_le : sd ≤ Real.sqrt (2 * Real.pi * var) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hvar_pos.le (by linarith [Real.two_le_pi]))
    calc G ≤ (1 / sd) * Real.exp (-(s ^ 2 / 8)) :=
          mul_le_mul (one_div_le_one_div_of_le hsd_pos hsqrt_le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ ≤ 1 * (3072 / var) := mul_le_mul ((one_div_le hsd_pos zero_lt_one).mpr (by linarith))
          (hpoly_eq ▸ hexp_poly) (Real.exp_pos _).le zero_le_one
      _ ≤ 10000 / var := by
          rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hvar_pos.le
  have hP_nn : 0 ≤ ((Bin(n, q)).map Int.ofNat).real {k} := measureReal_nonneg
  have hP_le : ((Bin(n, q)).map Int.ofNat).real {k} ≤ 10000 / var := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [map_intOfNat_binomial_real_singleton_of_neg n q hk]; positivity
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [map_intOfNat_binomial_real_singleton_of_nonneg]
      have hmem : ({m} : Set ℕ) ⊆ {j : ℕ | δ₀ ≤ |(j : ℝ) - (q : ℝ) * n|} :=
        fun j hj ↦ by
          rw [Set.mem_singleton_iff.mp hj, Set.mem_ofPred_eq]
          simpa [mul_comm (q : ℝ) (n : ℝ)] using hΔ'.le
      have hrate : 3 / 28 * s ^ 2 ≤ δ₀ ^ 2 / (2 * (var + δ₀ / 3)) := by
        have hden : 2 * (var + δ₀ / 3) ≤ 7 / 3 * var := by linarith
        have h1 : δ₀ ^ 2 / (7 / 3 * var) ≤ δ₀ ^ 2 / (2 * (var + δ₀ / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg δ₀) (by positivity) hden
        exact (show 3 / 28 * s ^ 2 = δ₀ ^ 2 / (7 / 3 * var) by
          dsimp only [δ₀]; rw [← hs6]; field_simp [hs_pos.ne']; ring).trans_le h1
      have hexp_poly : Real.exp (-(3 / 28 * s ^ 2)) ≤
          (Nat.factorial 3 : ℝ) / (3 / 28 * s ^ 2) ^ 3 :=
        exp_neg_le_factorial_div_pow (by positivity) 3
      have hpoly_le : 2 * ((Nat.factorial 3 : ℝ) / (3 / 28 * s ^ 2) ^ 3) ≤ 10000 / var := by
        rw [show 2 * ((Nat.factorial 3 : ℝ) / (3 / 28 * s ^ 2) ^ 3) =
            (43904 / 9 : ℝ) * 2 / var by
          rw [← hs6]; norm_num [Nat.factorial]; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hvar_pos.le
      calc (n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (n - m)
          = Bin(n, q).real {m} := (binomial_real_singleton n m q).symm
        _ ≤ Bin(n, q).real {j : ℕ | δ₀ ≤ |(j : ℝ) - (q : ℝ) * n|} :=
            measureReal_mono hmem
        _ ≤ 2 * Real.exp (-δ₀ ^ 2 / (2 * (var + δ₀ / 3))) :=
            binomial_abs_sub_ge_le_bernstein n q hδ₀_pos.le
        _ ≤ 2 * Real.exp (-(3 / 28 * s ^ 2)) := by
            gcongr; rw [neg_div]; exact neg_le_neg hrate
        _ ≤ 2 * ((Nat.factorial 3 : ℝ) / (3 / 28 * s ^ 2) ^ 3) := by gcongr
        _ ≤ 10000 / var := hpoly_le
  rw [abs_le]; constructor <;> linarith

private lemma binomial_log_ratio_identity {n m r : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hmr : m + r = n) {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Δ u v : ℝ} (hu_pos : 0 < 1 + u) (hv_pos : 0 < 1 + v)
    (hm_eq_u : (m : ℝ) = (n : ℝ) * (q : ℝ) * (1 + u))
    (hr_eq_v : (r : ℝ) = (n : ℝ) * (1 - (q : ℝ)) * (1 + v))
    (hu_def : u = Δ / ((n : ℝ) * (q : ℝ))) (hv_def : v = -Δ / ((n : ℝ) * (1 - (q : ℝ)))) :
    let var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
    let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
    let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
    Real.log ((n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ r) -
        Real.log ((1 / Real.sqrt (2 * Real.pi * var)) * Real.exp (-Δ ^ 2 / (2 * var))) =
      (S n - S m - S r) - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v)) -
        ((n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnq_pos : 0 < (n : ℝ) * (q : ℝ) := mul_pos hn_pos hq0
  have hnq'_pos : 0 < (n : ℝ) * (1 - (q : ℝ)) := mul_pos hn_pos (sub_pos.mpr hq1)
  have hvar_pos : 0 < var := mul_pos hnq_pos (sub_pos.mpr hq1)
  have hfac_log : ∀ {a : ℕ}, 1 ≤ a →
      Real.log (Nat.factorial a : ℝ) = S a + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a : ℝ)) +
        (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) := fun {a} ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hst_pos : 0 < Stirling.stirlingSeq a := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ha; exact Stirling.stirlingSeq'_pos j
    have hlog_div : S a = Real.log (Stirling.stirlingSeq a) - Real.log √Real.pi :=
      Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hlog_div, Stirling.log_stirlingSeq_formula a, Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by norm_num) ha_pos.ne', Real.log_mul (by positivity) ha_pos.ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_div ha_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hchoose_real : (n.choose m : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial r : ℝ)) := by
    have hnat : n.choose m * (Nat.factorial m * Nat.factorial r) = Nat.factorial n := by
      have hle : m ≤ n := by omega
      simpa [show n - m = r by omega, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle
    rw [eq_div_iff (by positivity)]; exact_mod_cast hnat
  have hlogP : Real.log ((n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ r) =
      (S n - S m - S r)
      + (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ))
          - Real.log (2 * Real.pi * (m : ℝ)) - Real.log (2 * Real.pi * (r : ℝ)))
      + ((n : ℝ) * Real.log (n : ℝ) - (m : ℝ) * Real.log (m : ℝ)
          - (r : ℝ) * Real.log (r : ℝ) - ((n : ℝ) - (m : ℝ) - (r : ℝ)))
      + ((m : ℝ) * Real.log (q : ℝ) + (r : ℝ) * Real.log (1 - (q : ℝ))) := by
    rw [hchoose_real, Real.log_mul (by positivity) (pow_pos (sub_pos.mpr hq1) r).ne',
      Real.log_mul (by positivity) (pow_pos hq0 m).ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hfac_log hn, hfac_log hm, hfac_log hr]
    ring
  have hlog_sqrt :
      (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ))
          - Real.log (2 * Real.pi * (m : ℝ)) - Real.log (2 * Real.pi * (r : ℝ))) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * var)
          - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v)) := by
    rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by positivity) hm_pos.ne',
      Real.log_mul (by positivity) hr_pos.ne', Real.log_mul (by positivity) hvar_pos.ne',
      hm_eq_u, hr_eq_v, Real.log_mul hnq_pos.ne' hu_pos.ne', Real.log_mul hnq'_pos.ne' hv_pos.ne',
      Real.log_mul hn_pos.ne' hq0.ne', Real.log_mul hn_pos.ne' (sub_pos.mpr hq1).ne',
      show var = (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) from rfl,
      Real.log_mul (mul_pos hn_pos hq0).ne' (sub_pos.mpr hq1).ne',
      Real.log_mul hn_pos.ne' hq0.ne']
    ring
  have hlog_kl :
      ((n : ℝ) * Real.log (n : ℝ) - (m : ℝ) * Real.log (m : ℝ)
          - (r : ℝ) * Real.log (r : ℝ) - ((n : ℝ) - (m : ℝ) - (r : ℝ)))
        + ((m : ℝ) * Real.log (q : ℝ) + (r : ℝ) * Real.log (1 - (q : ℝ))) =
      -((m : ℝ) * Real.log (1 + u) + (r : ℝ) * Real.log (1 + v)) := by
    have hnr : (n : ℝ) = (m : ℝ) + (r : ℝ) := by exact_mod_cast hmr.symm
    have hlog_m :
        Real.log (m : ℝ) = Real.log (n : ℝ) + Real.log (q : ℝ) + Real.log (1 + u) := by
      rw [hm_eq_u, Real.log_mul hnq_pos.ne' hu_pos.ne', Real.log_mul hn_pos.ne' hq0.ne']
    have hlog_r : Real.log (r : ℝ) =
        Real.log (n : ℝ) + Real.log (1 - (q : ℝ)) + Real.log (1 + v) := by
      rw [hr_eq_v, Real.log_mul hnq'_pos.ne' hv_pos.ne',
        Real.log_mul hn_pos.ne' (sub_pos.mpr hq1).ne']
    rw [hlog_m, hlog_r, hnr]; ring
  have hlogG : Real.log ((1 / Real.sqrt (2 * Real.pi * var)) * Real.exp (-Δ ^ 2 / (2 * var))) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * var) - Δ ^ 2 / (2 * var) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hkl_expand :
      (m : ℝ) * Real.log (1 + u) + (r : ℝ) * Real.log (1 + v) - Δ ^ 2 / (2 * var) =
        (n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v := by
    dsimp only [klFun]; rw [hm_eq_u, hr_eq_v]
    have hlin : (n : ℝ) * (q : ℝ) * u + (n : ℝ) * (1 - (q : ℝ)) * v = 0 := by
      rw [hu_def, hv_def]; field_simp [hnq_pos.ne', hnq'_pos.ne']; ring
    have hquad : (n : ℝ) * (q : ℝ) * (u ^ 2 / 2) + (n : ℝ) * (1 - (q : ℝ)) * (v ^ 2 / 2) =
        Δ ^ 2 / (2 * var) := by
      rw [hu_def, hv_def]; dsimp only [var]; field_simp [hnq_pos.ne', hnq'_pos.ne']; ring
    linarith
  dsimp only [S, klFun] at hlogP hlog_kl hkl_expand ⊢
  linarith [hlogP, hlog_sqrt, hlog_kl, hlogG, hkl_expand]

private lemma binomial_llt_inner_error_bound {n m r : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hr : 1 ≤ r) {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {Δ E : ℝ}
    (hvar_gt64 : 64 < (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
    (hm_gt : (7 / 8 : ℝ) * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) < (m : ℝ))
    (hr_gt : (7 / 8 : ℝ) * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) < (r : ℝ))
    (hu_ge : -(1 / 2 : ℝ) ≤ Δ / ((n : ℝ) * (q : ℝ)))
    (hv_ge : -(1 / 2 : ℝ) ≤ -Δ / ((n : ℝ) * (1 - (q : ℝ))))
    (hE_eq : E =
      (Real.log (Stirling.stirlingSeq n / √Real.pi) -
          Real.log (Stirling.stirlingSeq m / √Real.pi) -
          Real.log (Stirling.stirlingSeq r / √Real.pi)) -
        (1 / 2 : ℝ) * (Real.log (1 + Δ / ((n : ℝ) * (q : ℝ))) +
          Real.log (1 + -Δ / ((n : ℝ) * (1 - (q : ℝ))))) -
        ((n : ℝ) * (q : ℝ) * ((1 + Δ / ((n : ℝ) * (q : ℝ))) *
            Real.log (1 + Δ / ((n : ℝ) * (q : ℝ))) -
            Δ / ((n : ℝ) * (q : ℝ)) - (Δ / ((n : ℝ) * (q : ℝ))) ^ 2 / 2) +
          (n : ℝ) * (1 - (q : ℝ)) * ((1 + -Δ / ((n : ℝ) * (1 - (q : ℝ)))) *
            Real.log (1 + -Δ / ((n : ℝ) * (1 - (q : ℝ)))) -
            -Δ / ((n : ℝ) * (1 - (q : ℝ))) - (-Δ / ((n : ℝ) * (1 - (q : ℝ)))) ^ 2 / 2))) :
    let var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
    let sd : ℝ := Real.sqrt var
    let t : ℝ := |Δ| / sd
    |E| ≤ 1 / (3 * var) + t / sd + t ^ 3 / (3 * sd) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt var
  set t : ℝ := |Δ| / sd
  set u : ℝ := Δ / ((n : ℝ) * (q : ℝ))
  set v : ℝ := -Δ / ((n : ℝ) * (1 - (q : ℝ)))
  let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnq_pos : 0 < (n : ℝ) * (q : ℝ) := mul_pos hn_pos hq0
  have hnq'_pos : 0 < (n : ℝ) * (1 - (q : ℝ)) := mul_pos hn_pos (sub_pos.mpr hq1)
  have hvar_pos : 0 < var := mul_pos hnq_pos (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  have hvar_le_n : var ≤ (n : ℝ) :=
    (mul_le_of_le_one_right hnq_pos.le (by linarith)).trans
      (mul_le_of_le_one_right hn_pos.le hq1.le)
  have hS_bound : |S n - S m - S r| ≤ 1 / (3 * var) := by
    have hSn0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hn
    have hSm0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hm
    have hSr0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hr
    have hSn1 : S n ≤ 1 / (12 * var) := (Stirling.log_stirlingSeq_div_sqrt_pi_le hn).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hSm1 : S m ≤ 1 / (12 * ((7 / 8 : ℝ) * var)) :=
      (Stirling.log_stirlingSeq_div_sqrt_pi_le hm).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hSr1 : S r ≤ 1 / (12 * ((7 / 8 : ℝ) * var)) :=
      (Stirling.log_stirlingSeq_div_sqrt_pi_le hr).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    have h12 : 1 / (12 * var) ≤ 1 / (3 * var) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h21 :
        1 / (12 * ((7 / 8 : ℝ) * var)) + 1 / (12 * ((7 / 8 : ℝ) * var)) ≤ 1 / (3 * var) := by
      have hid21 :
          1 / (12 * ((7 / 8 : ℝ) * var)) + 1 / (12 * ((7 / 8 : ℝ) * var)) =
            1 / ((21 / 4 : ℝ) * var) := by
        field_simp [hvar_pos.ne']; norm_num
      rw [hid21]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hsqrt_bound : |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v))| ≤ t / sd := by
    have huv_sum : |u| + |v| = t / sd := by
      dsimp only [u, v, t, sd]
      rw [abs_div, abs_div, abs_neg, abs_of_pos hnq_pos, abs_of_pos hnq'_pos,
        div_div, Real.mul_self_sqrt hvar_pos.le]
      dsimp only [var]
      field_simp [hnq_pos.ne', hnq'_pos.ne', hvar_pos.ne']; ring
    calc |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v))|
        = (1 / 2 : ℝ) * |Real.log (1 + u) + Real.log (1 + v)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (|Real.log (1 + u)| + |Real.log (1 + v)|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * |u| + 2 * |v|) := by
            gcongr; exacts [abs_log_one_add_le hu_ge, abs_log_one_add_le hv_ge]
      _ = t / sd := by linarith
  have hkl_bound : |(n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v| ≤
      t ^ 3 / (3 * sd) := by
    have hq_sq : (q : ℝ) ^ 2 + (1 - (q : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [hq0.le, hq1.le, sq_nonneg (q : ℝ), sq_nonneg (1 - (q : ℝ))]
    have huv_cub :
        (n : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (n : ℝ) * (1 - (q : ℝ)) * (|v| ^ 3 / 3) ≤
          t ^ 3 / (3 * sd) := by
      have hid :
          (n : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (n : ℝ) * (1 - (q : ℝ)) * (|v| ^ 3 / 3) =
            (|Δ| ^ 3 / (3 * var ^ 2)) * ((1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2) := by
        dsimp only [u, v]
        rw [abs_div, abs_div, abs_neg, abs_of_pos hnq_pos, abs_of_pos hnq'_pos]
        dsimp only [var]; field_simp [hnq_pos.ne', hnq'_pos.ne']
      have hid2 : |Δ| ^ 3 / (3 * var ^ 2) = t ^ 3 / (3 * sd) := by
        dsimp only [t]; rw [show var = sd ^ 2 from (Real.sq_sqrt hvar_pos.le).symm]
        field_simp [hsd_pos.ne']
      exact hid.trans_le ((mul_le_of_le_one_right (by positivity) (by linarith)).trans_eq hid2)
    calc |(n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v|
        ≤ |(n : ℝ) * (q : ℝ) * klFun u| + |(n : ℝ) * (1 - (q : ℝ)) * klFun v| :=
            abs_add_le _ _
      _ = (n : ℝ) * (q : ℝ) * |klFun u| + (n : ℝ) * (1 - (q : ℝ)) * |klFun v| := by
            rw [abs_mul, abs_of_pos hnq_pos, abs_mul, abs_of_pos hnq'_pos]
      _ ≤ (n : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) +
            (n : ℝ) * (1 - (q : ℝ)) * (|v| ^ 3 / 3) := by
            gcongr; exacts [kl_remainder_abs_le hu_ge, kl_remainder_abs_le hv_ge]
      _ ≤ t ^ 3 / (3 * sd) := huv_cub
  calc |E| ≤ |S n - S m - S r - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v))| +
        |(n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v| := by
          rw [hE_eq]; exact abs_sub _ _
    _ ≤ |S n - S m - S r| + |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v))| +
          |(n : ℝ) * (q : ℝ) * klFun u + (n : ℝ) * (1 - (q : ℝ)) * klFun v| := by
          gcongr; exact abs_sub _ _
    _ ≤ 1 / (3 * var) + t / sd + t ^ 3 / (3 * sd) :=
          add_le_add (add_le_add hS_bound hsqrt_bound) hkl_bound

private lemma binomial_llt_case_inner {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℤ)
    (hsd : 8 < Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
    (hΔ : |(k : ℝ) - (n : ℝ) * (q : ℝ)| ≤
      (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ^ ((4 : ℝ) / 3)) :
    |((Bin(n, q)).map Int.ofNat).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt var
  set s : ℝ := sd ^ ((1 : ℝ) / 3)
  set Δ : ℝ := (k : ℝ) - (n : ℝ) * (q : ℝ)
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  obtain ⟨hs_pos, hs3, hs6_sd, hs4, _, hs2_gt4⟩ := cubeRoot_identities hsd
  have hs6 : s ^ 6 = var := hs6_sd.trans (Real.sq_sqrt hvar_pos.le)
  have hvar_gt64 : 64 < var := by
    have hsq : (8 : ℝ) ^ 2 < sd ^ 2 := by nlinarith
    rw [Real.sq_sqrt hvar_pos.le] at hsq; linarith
  have hΔ_bound : |Δ| ≤ (1 / 2 : ℝ) * s ^ 4 := by
    dsimp only [Δ, s]; rw [← hs4]; exact hΔ
  have hΔ_div_var_lt : |Δ| / var < 1 / 8 := by
    rw [← hs6]
    calc |Δ| / s ^ 6 ≤ ((1 / 2 : ℝ) * s ^ 4) / s ^ 6 :=
          div_le_div_of_nonneg_right hΔ_bound (by positivity)
      _ = 1 / (2 * s ^ 2) := by field_simp [hs_pos.ne']
      _ < 1 / 8 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hnq_ge : var ≤ (n : ℝ) * (q : ℝ) :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have hnq'_ge : var ≤ (n : ℝ) * (1 - (q : ℝ)) := by
    have : var = ((n : ℝ) * (1 - (q : ℝ))) * (q : ℝ) := by dsimp only [var]; ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hq1.le
  have hnq_pos : 0 < (n : ℝ) * (q : ℝ) := by linarith
  have hnq'_pos : 0 < (n : ℝ) * (1 - (q : ℝ)) := by linarith
  have hΔ_abs_lt : |Δ| < (1 / 8 : ℝ) * var := (div_lt_iff₀ hvar_pos).mp hΔ_div_var_lt
  have hk_gt : (7 / 8 : ℝ) * ((n : ℝ) * (q : ℝ)) < (k : ℝ) := by
    have h1 := (abs_lt.mp (hΔ_abs_lt.trans_le (by gcongr))).1
    dsimp only [Δ] at h1; linarith
  have hk_lt : (k : ℝ) < (n : ℝ) - (7 / 8 : ℝ) * ((n : ℝ) * (1 - (q : ℝ))) := by
    have h1 : Δ < (1 / 8 : ℝ) * ((n : ℝ) * (1 - (q : ℝ))) :=
      (le_abs_self Δ).trans_lt (hΔ_abs_lt.trans_le (by gcongr))
    dsimp only [Δ] at h1; linarith
  have hk_nn : 0 ≤ k := by
    have h0k : (0 : ℝ) ≤ (k : ℝ) := (lt_trans (by positivity) hk_gt).le
    exact_mod_cast h0k
  obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hk_nn
  have hm_r : (m : ℝ) = (k : ℝ) := by exact_mod_cast hm_eq.symm
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < (m : ℝ) := by rw [hm_r]; nlinarith
    exact_mod_cast h1.le
  have hm_lt_n : m < n := by
    have h1 : (m : ℝ) < (n : ℝ) - 1 := by rw [hm_r]; nlinarith
    exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith)
  set r : ℕ := n - m
  have hr_ge1 : 1 ≤ r := by omega
  have hmr : m + r = n := Nat.add_sub_of_le hm_lt_n.le
  have hr_r : (r : ℝ) = (n : ℝ) - (k : ℝ) := by rw [← hm_r, ← hmr, Nat.cast_add]; ring
  set u : ℝ := Δ / ((n : ℝ) * (q : ℝ))
  set v : ℝ := -Δ / ((n : ℝ) * (1 - (q : ℝ)))
  have hu_abs : |u| < 1 / 8 := by
    rw [abs_div, abs_of_pos hnq_pos, div_lt_iff₀ hnq_pos]; exact hΔ_abs_lt.trans_le (by gcongr)
  have hv_abs : |v| < 1 / 8 := by
    rw [abs_div, abs_neg, abs_of_pos hnq'_pos, div_lt_iff₀ hnq'_pos]
    exact hΔ_abs_lt.trans_le (by gcongr)
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by linarith [(abs_lt.mp hu_abs).1]
  have hv_ge : -(1 / 2 : ℝ) ≤ v := by linarith [(abs_lt.mp hv_abs).1]
  have hm_eq_u : (m : ℝ) = (n : ℝ) * (q : ℝ) * (1 + u) := by
    rw [hm_r]; dsimp only [u, Δ]; field_simp [hnq_pos.ne']; ring
  have hr_eq_v : (r : ℝ) = (n : ℝ) * (1 - (q : ℝ)) * (1 + v) := by
    rw [hr_r]; dsimp only [v, Δ]; field_simp [hnq'_pos.ne']; ring
  have hP_eq : ((Bin(n, q)).map Int.ofNat).real {k} =
      (n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ r := by
    rw [hm_eq, map_intOfNat_binomial_real_singleton_of_nonneg]
  have hP_pos : 0 < ((Bin(n, q)).map Int.ofNat).real {k} := by
    rw [hP_eq]; have := Nat.choose_pos hm_lt_n.le; positivity
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * var)) * Real.exp (-Δ ^ 2 / (2 * var))
  have hG_pos : 0 < G := by positivity
  set E : ℝ := Real.log (((Bin(n, q)).map Int.ofNat).real {k}) - Real.log G
  have hE_eq : E =
      (Real.log (Stirling.stirlingSeq n / √Real.pi) -
          Real.log (Stirling.stirlingSeq m / √Real.pi) -
          Real.log (Stirling.stirlingSeq r / √Real.pi)) -
        (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + v)) -
        ((n : ℝ) * (q : ℝ) * ((1 + u) * Real.log (1 + u) - u - u ^ 2 / 2) +
          (n : ℝ) * (1 - (q : ℝ)) * ((1 + v) * Real.log (1 + v) - v - v ^ 2 / 2)) := by
    dsimp only [E]; rw [hP_eq]
    exact binomial_log_ratio_identity hn hm_ge1 hr_ge1 hmr hq0 hq1 (by linarith) (by linarith)
      hm_eq_u hr_eq_v rfl rfl
  set t : ℝ := |Δ| / sd
  have hm_gt_var : (7 / 8 : ℝ) * var < (m : ℝ) := by
    rw [hm_r]; exact (mul_le_mul_of_nonneg_left hnq_ge (by norm_num)).trans_lt hk_gt
  have hr_gt_var : (7 / 8 : ℝ) * var < (r : ℝ) := by
    rw [hr_r]; linarith [mul_le_mul_of_nonneg_left hnq'_ge (show (0 : ℝ) ≤ 7 / 8 by norm_num)]
  have hE_abs_bound : |E| ≤ 1 / (3 * var) + t / sd + t ^ 3 / (3 * sd) :=
    binomial_llt_inner_error_bound hn hm_ge1 hr_ge1 hq0 hq1 hvar_gt64 hm_gt_var hr_gt_var
      hu_ge hv_ge hE_eq
  clear hE_eq
  have hE_le_one : |E| ≤ 1 := by
    have ht_le : t ≤ s / 2 := by
      dsimp only [t]; rw [← hs3]
      calc |Δ| / s ^ 3 ≤ ((1 / 2 : ℝ) * s ^ 4) / s ^ 3 :=
            div_le_div_of_nonneg_right hΔ_bound (by positivity)
        _ = s / 2 := by field_simp [hs_pos.ne']
    have h1 : 1 / (3 * var) ≤ 1 / 192 := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : t / sd ≤ 1 / 8 := by
      rw [show t / sd = |Δ| / var by
        dsimp only [t]; rw [div_div, ← Real.sq_sqrt hvar_pos.le, sq]]
      exact hΔ_div_var_lt.le
    have h3 : t ^ 3 / (3 * sd) ≤ 1 / 24 := by
      have h3_le : t ^ 3 / (3 * sd) ≤ (s / 2) ^ 3 / (3 * s ^ 3) := by rw [hs3]; gcongr
      have h3_eq : (s / 2) ^ 3 / (3 * s ^ 3) = (s ^ 3 / s ^ 3) / 24 := by ring
      rw [h3_eq, div_self (pow_ne_zero 3 hs_pos.ne')] at h3_le
      linarith
    exact hE_abs_bound.trans (by linarith [h1, h2, h3])
  have hPG : |((Bin(n, q)).map Int.ofNat).real {k} - G| = G * |Real.exp E - 1| := by
    have hmul : ((Bin(n, q)).map Int.ofNat).real {k} = G * Real.exp E := by
      dsimp only [E]; rw [Real.exp_sub, Real.exp_log hP_pos, Real.exp_log hG_pos]
      field_simp [hG_pos.ne']
    rw [hmul, show G * Real.exp E - G = G * (Real.exp E - 1) by ring, abs_mul, abs_of_pos hG_pos]
  have hG_bound : G ≤ (1 / sd) * Real.exp (-t ^ 2 / 2) := by
    have ht_sq : -Δ ^ 2 / (2 * var) = -t ^ 2 / 2 := by
      dsimp only [t]; rw [show var = sd ^ 2 from (Real.sq_sqrt hvar_pos.le).symm]
      field_simp [hsd_pos.ne']; rw [sq_abs]
    dsimp only [G]; rw [ht_sq]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hsd_pos
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hvar_pos.le (by linarith [Real.two_le_pi]))))
      (Real.exp_pos _).le
  rw [hPG]
  calc G * |Real.exp E - 1|
      ≤ ((1 / sd) * Real.exp (-t ^ 2 / 2)) * (3 * |E|) :=
        mul_le_mul hG_bound (abs_exp_sub_one_le_three_mul hE_le_one) (abs_nonneg _) (by positivity)
    _ ≤ ((1 / sd) * Real.exp (-t ^ 2 / 2)) *
          (3 * (1 / (3 * var) + t / sd + t ^ 3 / (3 * sd))) := by
        gcongr
    _ = (Real.exp (-t ^ 2 / 2) / sd + 3 * (t * Real.exp (-t ^ 2 / 2)) +
          t ^ 3 * Real.exp (-t ^ 2 / 2)) / var := by
        rw [show var = sd ^ 2 from (Real.sq_sqrt hvar_pos.le).symm]
        field_simp [hsd_pos.ne']
    _ ≤ (1 + 3 * 1 + 8) / var := by
        refine div_le_div_of_nonneg_right ?_ hvar_pos.le
        have hexp_le1 : Real.exp (-t ^ 2 / 2) / sd ≤ 1 :=
          (div_le_one hsd_pos).mpr
            ((Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) zero_le_two)).trans
              (by linarith [hsd]))
        have hm1 := mul_exp_neg_sq_half_le t
        have hm3 := pow_three_mul_exp_neg_sq_half_le (by positivity : 0 ≤ t)
        linarith
    _ ≤ 10000 / var := div_le_div_of_nonneg_right (by norm_num) hvar_pos.le

/-- **Quantitative Petrov binomial local limit theorem** (additive form on `ℤ`): for every
`n ≥ 1`, `q ∈ (0, 1)`, and `k : ℤ`, with variance `σ² = n * q * (1 - q)`,
`|(Bin(n, q).map Int.ofNat).real {k} - (1 / √(2 * π * σ²)) * exp (-(k - n * q)² / (2 * σ²))|
  ≤ 10000 / σ²`. -/
theorem abs_map_intCast_binomial_real_singleton_sub_gaussian_le {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℤ) :
    |((Bin(n, q)).map Int.ofNat).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  by_cases hsd : Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ 8
  · exact binomial_llt_case_small hn hq0 hq1 k hsd
  · push Not at hsd
    by_cases hΔ : |(k : ℝ) - (n : ℝ) * (q : ℝ)| ≤
        (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ^ ((4 : ℝ) / 3)
    · exact binomial_llt_case_inner hn hq0 hq1 k hsd hΔ
    · push Not at hΔ
      exact binomial_llt_case_outer hn hq0 hq1 k hsd hΔ

/-- **Quantitative Petrov binomial local limit theorem** (`ℕ`-singleton form on `Bin(n, q)`): for
every `n ≥ 1`, `q ∈ (0, 1)`, and `k : ℕ`, with variance `σ² = n * q * (1 - q)`,
`|Bin(n, q).real {k} - (1 / √(2 * π * σ²)) * exp (-(k - n * q)² / (2 * σ²))|
  ≤ 10000 / σ²`. -/
theorem abs_binomial_real_singleton_sub_gaussian_le {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℕ) :
    |Bin(n, q).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  have h := abs_map_intCast_binomial_real_singleton_sub_gaussian_le hn hq0 hq1 (k : ℤ)
  rw [map_intOfNat_binomial_real_singleton_of_nonneg, ← binomial_real_singleton] at h
  simpa using h

/-- **Factorized Petrov binomial local limit theorem**: for every `n ≥ 1`, `q ∈ (0, 1)`, and
`k : ℤ`, with `σ² = n * q * (1 - q)`, there exists `err : ℝ` with `|err| ≤ 30000 / √σ²`
such that `(Bin(n, q).map Int.ofNat).real {k} =
  (1 / √(2 * π * σ²)) * (exp (-(k - n * q)² / (2 * σ²)) + err)`. -/
theorem exists_binomial_petrov_local_limit {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℤ) :
    ∃ err : ℝ,
      ((Bin(n, q)).map Int.ofNat).real {k} =
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          (Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) + err) ∧
      |err| ≤ 30000 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  set var : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt var
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * var)) *
      Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 / (2 * var))
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * var) := by positivity
  let err : ℝ := Real.sqrt (2 * Real.pi * var) * (((Bin(n, q)).map Int.ofNat).real {k} - G)
  refine ⟨err, ?_, ?_⟩
  · dsimp only [err, G]; field_simp [hden_pos.ne']; ring
  · have hbound := abs_map_intCast_binomial_real_singleton_sub_gaussian_le hn hq0 hq1 k
    have h2pi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
    have hsqrt_eq : Real.sqrt (2 * Real.pi * var) = Real.sqrt (2 * Real.pi) * sd :=
      Real.sqrt_mul (by positivity) var
    dsimp only [err]
    rw [abs_mul, abs_of_pos hden_pos, hsqrt_eq]
    calc Real.sqrt (2 * Real.pi) * sd * |((Bin(n, q)).map Int.ofNat).real {k} - G|
        ≤ (3 * sd) * (10000 / var) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2pi_le hsd_pos.le) hbound
            (abs_nonneg _) (by positivity)
      _ = 30000 / sd := by
          rw [show var = sd ^ 2 from (Real.sq_sqrt hvar_pos.le).symm]
          field_simp [hsd_pos.ne']; ring

/-- **Quantitative Petrov binomial local limit theorem** (`HasLaw` wrapper for `ℕ`-valued binomial
random variables at `ℤ` targets). -/
theorem abs_measureReal_eq_sub_gaussian_le_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Bin(n, q) P)
    (k : ℤ) :
    |P.real {ω | (X ω : ℤ) = k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  have hmap : P.real {ω | (X ω : ℤ) = k} = ((Bin(n, q)).map Int.ofNat).real {k} := by
    rw [hX.measureReal_eq (p := fun m : ℕ ↦ (m : ℤ) = k) MeasurableSet.of_discrete,
      map_measureReal_apply (by fun_prop) (measurableSet_singleton k)]
    rfl
  rw [hmap]
  exact abs_map_intCast_binomial_real_singleton_sub_gaussian_le hn hq0 hq1 k

/-- **Quantitative Petrov binomial local limit theorem** (`HasLaw` wrapper for `ℕ`-valued binomial
random variables at `ℕ` targets). -/
theorem abs_measureReal_eq_nat_sub_gaussian_le_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Bin(n, q) P)
    (k : ℕ) :
    |P.real {ω | X ω = k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  rw [hX.measureReal_eq (p := fun m : ℕ ↦ m = k) MeasurableSet.of_discrete]
  exact abs_binomial_real_singleton_sub_gaussian_le hn hq0 hq1 k

/-- **Factorized Petrov binomial local limit theorem** (`HasLaw` wrapper for `ℕ`-valued binomial
random variables). -/
theorem exists_measureReal_eq_petrov_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Bin(n, q) P)
    (k : ℤ) :
    ∃ err : ℝ,
      P.real {ω | (X ω : ℤ) = k} =
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          (Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) + err) ∧
      |err| ≤ 30000 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  have hmap : P.real {ω | (X ω : ℤ) = k} = ((Bin(n, q)).map Int.ofNat).real {k} := by
    rw [hX.measureReal_eq (p := fun m : ℕ ↦ (m : ℤ) = k) MeasurableSet.of_discrete,
      map_measureReal_apply (by fun_prop) (measurableSet_singleton k)]
    rfl
  rw [hmap]
  exact exists_binomial_petrov_local_limit hn hq0 hq1 k

/-- **Quantitative Petrov binomial local limit theorem** (`HasLaw` wrapper for `ℤ`-valued cast
binomial random variables `Bin(ℤ, n, q)`). -/
theorem abs_measureReal_eq_sub_gaussian_le_of_hasLaw_map_cast_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℤ} {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hY : HasLaw Y Bin(ℤ, n, q) P) (k : ℤ) :
    |P.real {ω | Y ω = k} -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))))| ≤
      10000 / ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  rw [hY.measureReal_eq (p := fun m : ℤ ↦ m = k) MeasurableSet.of_discrete]
  exact abs_map_intCast_binomial_real_singleton_sub_gaussian_le hn hq0 hq1 k

/-- **Factorized Petrov binomial local limit theorem** (`HasLaw` wrapper for `ℤ`-valued cast
binomial random variables `Bin(ℤ, n, q)`). -/
theorem exists_measureReal_eq_petrov_of_hasLaw_map_cast_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℤ} {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hY : HasLaw Y Bin(ℤ, n, q) P) (k : ℤ) :
    ∃ err : ℝ,
      P.real {ω | Y ω = k} =
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          (Real.exp (-((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) + err) ∧
      |err| ≤ 30000 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  rw [hY.measureReal_eq (p := fun m : ℤ ↦ m = k) MeasurableSet.of_discrete]
  exact exists_binomial_petrov_local_limit hn hq0 hq1 k

/-- Concrete `[Nontrivial]` witness on `Bin(2, 1/2)` at the central integer `k = 1`, verifying
the exact singleton mass `1 / 2`, the Gaussian density `1 / √π`, and both additive and factorized
Petrov local limit bounds. -/
theorem binomial_local_limit_witness :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let var : ℝ := (2 : ℝ) * (q : ℝ) * (1 - (q : ℝ))
    ((Bin(2, q)).map Int.ofNat).real {(1 : ℤ)} = 1 / 2 ∧
    (1 / Real.sqrt (2 * Real.pi * var)) *
        Real.exp (-(((1 : ℤ) : ℝ) - (2 : ℝ) * (q : ℝ)) ^ 2 / (2 * var)) =
      1 / Real.sqrt Real.pi ∧
    |((Bin(2, q)).map Int.ofNat).real {(1 : ℤ)} -
        (1 / Real.sqrt (2 * Real.pi * var)) *
          Real.exp (-(((1 : ℤ) : ℝ) - (2 : ℝ) * (q : ℝ)) ^ 2 / (2 * var))| ≤
      10000 / var ∧
    ∃ err : ℝ,
      ((Bin(2, q)).map Int.ofNat).real {(1 : ℤ)} =
        (1 / Real.sqrt (2 * Real.pi * var)) *
          (Real.exp (-(((1 : ℤ) : ℝ) - (2 : ℝ) * (q : ℝ)) ^ 2 / (2 * var)) + err) ∧
      |err| ≤ 30000 / Real.sqrt var := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq0 : 0 < (q : ℝ) := by norm_num [q]
  have hq1 : (q : ℝ) < 1 := by norm_num [q]
  have hmass : ((Bin(2, q)).map Int.ofNat).real {(1 : ℤ)} = 1 / 2 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, map_intOfNat_binomial_real_singleton_of_nonneg]
    norm_num [q]
  have hdens :
      (1 / Real.sqrt (2 * Real.pi * ((2 : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) *
          Real.exp (-(((1 : ℤ) : ℝ) - (2 : ℝ) * (q : ℝ)) ^ 2 /
            (2 * ((2 : ℝ) * (q : ℝ) * (1 - (q : ℝ))))) = 1 / Real.sqrt Real.pi := by
    have hq_val : (q : ℝ) = 1 / 2 := rfl
    rw [hq_val,
      show (2 : ℝ) * Real.pi * ((2 : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) = Real.pi by ring,
      show -(((1 : ℤ) : ℝ) - (2 : ℝ) * (1 / 2 : ℝ)) ^ 2 /
        (2 * ((2 : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2))) = 0 by norm_num, Real.exp_zero, mul_one]
  exact ⟨hmass, hdens,
    abs_map_intCast_binomial_real_singleton_sub_gaussian_le (by omega) hq0 hq1 1,
    exists_binomial_petrov_local_limit (by omega) hq0 hq1 1⟩

end ProbabilityTheory

namespace TauCeti.Probability

/-! ### Multinomial Point-Mass Upper Bound -/

/-- Explicit positive constant `B(k₀, c)` governing the `O(n^(-(k₀ - 1)/2))` multinomial
point-mass upper bound for `k₀` cells with cell probabilities bounded below by `c > 0`. -/
noncomputable def multinomialPointMassConst (k₀ : ℕ) (c : ℝ) : ℝ :=
  Real.exp 1 / (Real.sqrt (Real.pi * c)) ^ k₀ + (Nat.factorial k₀ : ℝ) * (8 / c) ^ k₀

/-- Defining formula for `multinomialPointMassConst`. -/
theorem multinomialPointMassConst_def (k₀ : ℕ) (c : ℝ) :
    multinomialPointMassConst k₀ c =
      Real.exp 1 / (Real.sqrt (Real.pi * c)) ^ k₀ +
        (Nat.factorial k₀ : ℝ) * (8 / c) ^ k₀ := rfl

/-- Positivity of `multinomialPointMassConst k₀ c` whenever `0 < c`. -/
theorem multinomialPointMassConst_pos (k₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < multinomialPointMassConst k₀ c := by
  rw [multinomialPointMassConst_def]
  have hpi : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  positivity

private lemma factorial_le_exp_one_mul_sqrt_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hant
  refine hant.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  field_simp [show (Real.sqrt 2 : ℝ) ≠ 0 by positivity]

private lemma pow_le_pow_mul_exp_sub {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    x ^ r ≤ (r : ℝ) ^ r * Real.exp (x - r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hbase : x / r ≤ Real.exp (x / r - 1) := by linarith [Real.add_one_le_exp (x / r - 1)]
  have hpow : (x / r) ^ r ≤ Real.exp (x - r) :=
    calc (x / r) ^ r ≤ Real.exp (x / r - 1) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = Real.exp ((r : ℝ) * (x / r - 1)) := (exp_natCast_mul r (x / r - 1)).symm
      _ = Real.exp (x - r) := by congr 1; field_simp [hr_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hpow; linarith

private lemma multinomialMeasure_real_singleton_le_bulk {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, c ≤ (p.weights i : ℝ)) {n : ℕ} (hn : 1 ≤ n) {m : ι → ℕ}
    (hsum : ∑ i, m i = n)
    (hbulk : ∀ i, (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ) ≤ m i) :
    (multinomialMeasure n p).real {m} ≤
      (Real.exp 1 / (Real.sqrt (Real.pi * c)) ^ Fintype.card ι) /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by
    have hi : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) * c := by positivity
    exact_mod_cast hi.trans_le ((mul_le_mul_of_nonneg_left (hp i) (by positivity)).trans (hbulk i))
  have hfac_n :
      (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) := by
    simpa [div_pow] using factorial_le_exp_one_mul_sqrt_mul_pow hn
  have hfac_m_single : ∀ i,
      Real.sqrt (Real.pi * c) * Real.sqrt n * ((m i : ℝ) ^ m i / Real.exp 1 ^ m i) ≤
        (Nat.factorial (m i) : ℝ) := fun i ↦ by
    have hst := Stirling.le_factorial_stirling (m i)
    have hsqrt_ge : Real.sqrt (Real.pi * c) * Real.sqrt n ≤ Real.sqrt (2 * Real.pi * m i) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hmi : (1 / 2 : ℝ) * (n : ℝ) * c ≤ m i :=
        (mul_le_mul_of_nonneg_left (hp i) (by positivity)).trans (hbulk i)
      nlinarith [Real.pi_pos]
    rw [div_pow] at hst
    exact (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans hst
  have hfac_m_prod :
      (Real.sqrt (Real.pi * c)) ^ Fintype.card ι * (Real.sqrt n) ^ Fintype.card ι *
          ((∏ i, (m i : ℝ) ^ m i) / Real.exp 1 ^ n) ≤
        ∏ i, (Nat.factorial (m i) : ℝ) := by
    have hprod : ∏ i : ι, (Real.sqrt (Real.pi * c) * Real.sqrt n *
          ((m i : ℝ) ^ m i / Real.exp 1 ^ m i)) ≤ ∏ i : ι, (Nat.factorial (m i) : ℝ) :=
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ by positivity)
        fun i _ ↦ hfac_m_single i
    have hLHS : ∏ i : ι, (Real.sqrt (Real.pi * c) * Real.sqrt n *
          ((m i : ℝ) ^ m i / Real.exp 1 ^ m i)) =
        (Real.sqrt (Real.pi * c)) ^ Fintype.card ι * (Real.sqrt n) ^ Fintype.card ι *
          ((∏ i, (m i : ℝ) ^ m i) / Real.exp 1 ^ n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum, Finset.card_univ]
    exact hLHS ▸ hprod
  have hgibbs :
      (n : ℝ) ^ n * (∏ i, (p.weights i : ℝ) ^ m i) ≤ ∏ i, (m i : ℝ) ^ m i := by
    have hsplit : (n : ℝ) ^ n * (∏ i, (p.weights i : ℝ) ^ m i) =
        ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ m i := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
    have hprod : ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ m i ≤
        ∏ i : ι, ((m i : ℝ) ^ m i * Real.exp ((n : ℝ) * (p.weights i : ℝ) - m i)) :=
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ by positivity) fun i _ ↦
        pow_le_pow_mul_exp_sub (mul_nonneg hn_pos.le (p.weights i).coe_nonneg) (hm_pos i)
    rw [hsplit]
    calc ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ m i
        ≤ ∏ i : ι,
            ((m i : ℝ) ^ m i * Real.exp ((n : ℝ) * (p.weights i : ℝ) - m i)) := hprod
      _ = (∏ i : ι, (m i : ℝ) ^ m i) *
            Real.exp (∑ i : ι, ((n : ℝ) * (p.weights i : ℝ) - m i)) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ = ∏ i : ι, (m i : ℝ) ^ m i := by
          have hp_sum : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
          have hzero : ∑ i : ι, ((n : ℝ) * (p.weights i : ℝ) - m i) = 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, ← Nat.cast_sum, hsum,
              sub_self]
          rw [hzero, Real.exp_zero, mul_one]
  have hpow_sqrt : (Real.sqrt n) ^ (Fintype.card ι - 1) =
      (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; rw [Nat.cast_sub hcard, Nat.cast_one]; ring
  have hsqrt_prod_eq : (Real.sqrt n) ^ Fintype.card ι =
      Real.sqrt n * (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
    conv_lhs => rw [(Nat.add_sub_of_le hcard).symm, pow_add, pow_one, hpow_sqrt]
  rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
  set M_prod : ℝ := ∏ i : ι, (m i : ℝ) ^ m i
  have hM_pos : 0 < M_prod := Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hm_pos i)) _
  have h1 : ((Nat.factorial n : ℝ) / ∏ i, (Nat.factorial (m i) : ℝ)) *
        ∏ i, (p.weights i : ℝ) ^ m i ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
          ∏ i, (p.weights i : ℝ) ^ m i) /
        ((Real.sqrt (Real.pi * c)) ^ Fintype.card ι * (Real.sqrt n) ^ Fintype.card ι *
          (M_prod / Real.exp 1 ^ n)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfac_n (by positivity))
      (by positivity) hfac_m_prod
  have hnum_le : Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
      ∏ i, (p.weights i : ℝ) ^ m i ≤
      Real.exp 1 * Real.sqrt n * (M_prod / Real.exp 1 ^ n) := by
    calc Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
            ∏ i, (p.weights i : ℝ) ^ m i
        = (Real.exp 1 * Real.sqrt n / Real.exp 1 ^ n) *
            ((n : ℝ) ^ n * ∏ i, (p.weights i : ℝ) ^ m i) := by ring
      _ ≤ (Real.exp 1 * Real.sqrt n / Real.exp 1 ^ n) * M_prod :=
            mul_le_mul_of_nonneg_left hgibbs (by positivity)
      _ = Real.exp 1 * Real.sqrt n * (M_prod / Real.exp 1 ^ n) := by ring
  refine h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_)
  rw [hsqrt_prod_eq]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.rpow_pos_of_pos hn_pos _).ne',
    (pow_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hc)) _).ne', hM_pos.ne',
    (by positivity : (Real.exp 1 ^ n : ℝ) ≠ 0)]

private lemma multinomialMeasure_real_singleton_le_tail {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, c ≤ (p.weights i : ℝ)) {n : ℕ} (hn : 1 ≤ n) {m : ι → ℕ} {i : ι}
    (htail : (m i : ℝ) < (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ)) :
    (multinomialMeasure n p).real {m} ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let S : Set ℕ :=
    {a : ℕ | (a : ℝ) ≤ (1 / 2 : ℝ) * ((p.multinomialCellProbability i : ℝ) * n)}
  have hsub : ({m} : Set (ι → ℕ)) ⊆ (fun k : ι → ℕ ↦ k i) ⁻¹' S := fun k hk ↦ by
    rw [Set.mem_singleton_iff.mp hk, Set.mem_preimage, Set.mem_ofPred_eq,
      Convexity.StdSimplex.coe_multinomialCellProbability]
    linarith
  have hmap : ((multinomialMeasure n p).map (fun k : ι → ℕ ↦ k i)).real S =
      (multinomialMeasure n p).real ((fun k : ι → ℕ ↦ k i) ⁻¹' S) := by
    rw [Measure.real, Measure.real,
      Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete]
  have hcher :=
    ProbabilityTheory.binomial_real_le_half_mean_le_exp n (p.multinomialCellProbability i)
  have hexp_le : Real.exp (-((p.multinomialCellProbability i : ℝ) * n) / 8) ≤
      Real.exp (-(c * (n : ℝ) / 8)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [Convexity.StdSimplex.coe_multinomialCellProbability]; nlinarith [hp i]
  have hexp_poly : Real.exp (-(c * (n : ℝ) / 8)) ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
        (n : ℝ) ^ Fintype.card ι := by
    have h1 := ProbabilityTheory.exp_neg_le_factorial_div_pow
      (x := c * (n : ℝ) / 8) (by positivity) (Fintype.card ι)
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, div_div_eq_mul_div, div_pow]
    field_simp [hc.ne', hn_pos.ne']
  have hrpow_le :
      (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) ≤ (n : ℝ) ^ Fintype.card ι := by
    rw [← Real.rpow_natCast (n : ℝ) (Fintype.card ι)]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hpoly_le :
      (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
          (n : ℝ) ^ Fintype.card ι ≤
        (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
          (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _) hrpow_le
  have hprob : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  calc (multinomialMeasure n p).real {m}
      ≤ (multinomialMeasure n p).real ((fun k : ι → ℕ ↦ k i) ⁻¹' S) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ = ((multinomialMeasure n p).map (fun k : ι → ℕ ↦ k i)).real S := hmap.symm
    _ = Bin(n, p.multinomialCellProbability i).real S := by rw [map_eval_multinomialMeasure]
    _ ≤ Real.exp (-((p.multinomialCellProbability i : ℝ) * n) / 8) := hcher
    _ ≤ Real.exp (-(c * (n : ℝ) / 8)) := hexp_le
    _ ≤ (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
          (n : ℝ) ^ Fintype.card ι := hexp_poly
    _ ≤ (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
          (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := hpoly_le

/-- **Multinomial point-mass upper bound for lower-bounded simplex weights**: for any nonempty
finite type `ι` (`1 ≤ Fintype.card ι`), `c > 0`, `p : StdSimplex NNReal ι` with
`c ≤ p.weights i` for all `i`, sample size `n ≥ 1`, and count vector `m : ι → ℕ`,
`(multinomialMeasure n p).real {m} ≤
  multinomialPointMassConst (Fintype.card ι) c / n ^ ((Fintype.card ι - 1) / 2)`. -/
theorem multinomialMeasure_real_singleton_le {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, c ≤ (p.weights i : ℝ)) {n : ℕ} (hn : 1 ≤ n) (m : ι → ℕ) :
    (multinomialMeasure n p).real {m} ≤
      multinomialPointMassConst (Fintype.card ι) c /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos hn_pos _
  by_cases hsum : ∑ i, m i = n
  · rw [multinomialPointMassConst_def, add_div]
    by_cases hbulk : ∀ i, (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ) ≤ m i
    · have h1 := multinomialMeasure_real_singleton_le_bulk hcard hc hp hn hsum hbulk
      have h2 : 0 ≤ (Nat.factorial (Fintype.card ι) : ℝ) * (8 / c) ^ Fintype.card ι /
          (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by positivity
      linarith
    · push Not at hbulk
      obtain ⟨i, hi⟩ := hbulk
      have h1 := multinomialMeasure_real_singleton_le_tail hcard hc hp hn hi
      have h2 : 0 ≤ (Real.exp 1 / (Real.sqrt (Real.pi * c)) ^ Fintype.card ι) /
          (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by positivity
      linarith
  · rw [multinomialMeasure_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    exact div_nonneg (multinomialPointMassConst_pos (Fintype.card ι) hc).le hrpow_pos.le

/-- **Existential multinomial point-mass upper bound**: for any nonempty finite type `ι` and
`c > 0`, there exists `B > 0` depending only on `Fintype.card ι` and `c` such that
`(multinomialMeasure n p).real {m} ≤ B / n ^ ((Fintype.card ι - 1) / 2)` uniformly over all
`p : StdSimplex NNReal ι` with `c ≤ p.weights i`, all `n ≥ 1`, and all `m : ι → ℕ`. -/
theorem exists_multinomialMeasure_real_singleton_le {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (p : Convexity.StdSimplex NNReal ι), (∀ i, c ≤ (p.weights i : ℝ)) →
        ∀ {n : ℕ}, 1 ≤ n → ∀ m : ι → ℕ,
          (multinomialMeasure n p).real {m} ≤
            B / (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) :=
  ⟨multinomialPointMassConst (Fintype.card ι) c,
    multinomialPointMassConst_pos (Fintype.card ι) hc,
    fun _ hp _ hn m ↦ multinomialMeasure_real_singleton_le hcard hc hp hn m⟩

/-- **Multinomial point-mass upper bound for the uniform simplex**: when
`p.weights i = 1 / Fintype.card ι` for all `i`,
`(multinomialMeasure n p).real {m} ≤
  multinomialPointMassConst (Fintype.card ι) (1 / Fintype.card ι) /
    n ^ ((Fintype.card ι - 1) / 2)`. -/
theorem multinomialMeasure_real_singleton_uniform_le {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, (p.weights i : ℝ) = 1 / (Fintype.card ι : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (m : ι → ℕ) :
    (multinomialMeasure n p).real {m} ≤
      multinomialPointMassConst (Fintype.card ι) (1 / (Fintype.card ι : ℝ)) /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) :=
  multinomialMeasure_real_singleton_le hcard (by positivity) (fun i ↦ (hp i).ge) hn m

/-- **Existential uniform-simplex multinomial point-mass upper bound**: for any nonempty finite
type `ι` (`1 ≤ Fintype.card ι`), there exists `B > 0` depending only on `Fintype.card ι` such
that for any uniform simplex `p`, `n ≥ 1`, and `m : ι → ℕ`,
`(multinomialMeasure n p).real {m} ≤ B / n ^ ((Fintype.card ι - 1) / 2)`. -/
theorem exists_multinomialMeasure_real_singleton_uniform_le {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (p : Convexity.StdSimplex NNReal ι),
        (∀ i, (p.weights i : ℝ) = 1 / (Fintype.card ι : ℝ)) →
        ∀ {n : ℕ}, 1 ≤ n → ∀ m : ι → ℕ,
          (multinomialMeasure n p).real {m} ≤
            B / (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) :=
  ⟨multinomialPointMassConst (Fintype.card ι) (1 / (Fintype.card ι : ℝ)),
    multinomialPointMassConst_pos (Fintype.card ι) (by positivity),
    fun _ hp _ hn m ↦ multinomialMeasure_real_singleton_uniform_le hcard hp hn m⟩

/-- **`HasLaw` wrapper for the multinomial point-mass upper bound** (lower-bounded simplex
weights). -/
theorem measureReal_eq_le_of_hasLaw_multinomialMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ι → ℕ} [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {c : ℝ} (hc : 0 < c) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, c ≤ (p.weights i : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hX : ProbabilityTheory.HasLaw X (multinomialMeasure n p) P) (m : ι → ℕ) :
    P.real {ω | X ω = m} ≤
      multinomialPointMassConst (Fintype.card ι) c /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  rw [hX.measureReal_eq (p := fun k : ι → ℕ ↦ k = m) MeasurableSet.of_discrete]
  exact multinomialMeasure_real_singleton_le hcard hc hp hn m

/-- **`HasLaw` wrapper for the uniform-simplex multinomial point-mass upper bound**. -/
theorem measureReal_eq_le_uniform_of_hasLaw_multinomialMeasure {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ι → ℕ} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, (p.weights i : ℝ) = 1 / (Fintype.card ι : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hX : ProbabilityTheory.HasLaw X (multinomialMeasure n p) P) (m : ι → ℕ) :
    P.real {ω | X ω = m} ≤
      multinomialPointMassConst (Fintype.card ι) (1 / (Fintype.card ι : ℝ)) /
        (n : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  rw [hX.measureReal_eq (p := fun k : ι → ℕ ↦ k = m) MeasurableSet.of_discrete]
  exact multinomialMeasure_real_singleton_uniform_le hcard hp hn m

/-- Concrete `[Nontrivial]` witness on `Fin 2` for the uniform multinomial point-mass upper bound at
`n = 2` and `m = ![1, 1]`, verifying exact mass `1 / 2` and the bound
`1 / 2 ≤ multinomialPointMassConst 2 (1 / 2) / 2 ^ ((2 - 1) / 2)`. -/
theorem multinomial_point_mass_witness :
    let p : Convexity.StdSimplex NNReal (Fin 2) :=
      ⟨Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0),
        fun _ ↦ by positivity,
        by simp [Finsupp.sum_fintype]⟩
    let m : Fin 2 → ℕ := ![1, 1]
    (multinomialMeasure 2 p).real {m} = 1 / 2 ∧
    (multinomialMeasure 2 p).real {m} ≤
      multinomialPointMassConst (Fintype.card (Fin 2)) (1 / (Fintype.card (Fin 2) : ℝ)) /
        (2 : ℝ) ^ (((Fintype.card (Fin 2) : ℝ) - 1) / 2) := by
  intro p m
  have hp : ∀ i : Fin 2, (p.weights i : ℝ) = 1 / (Fintype.card (Fin 2) : ℝ) := fun i ↦ by
    simp [p]
  have hmass : (multinomialMeasure 2 p).real {m} = 1 / 2 := by
    have hsum : ∑ i : Fin 2, m i = 2 := by rw [Fin.sum_univ_two]; norm_num [m]
    rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
      Fin.prod_univ_two, Fin.prod_univ_two,
      show (p.weights 0 : ℝ) = 1 / 2 by simp [p], show (p.weights 1 : ℝ) = 1 / 2 by simp [p]]
    norm_num [m]
  exact ⟨hmass, multinomialMeasure_real_singleton_uniform_le (by simp) hp (by omega) m⟩

end TauCeti.Probability
