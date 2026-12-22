module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Esscher Tilting and Laplace-Tail Integration by Parts for I.I.D. Sums

This module establishes the Esscher tilting identities, Laplace-tail-to-CDF integration by parts,
and moderate-deviation tilted Berry–Esseen perturbation estimates used for non-uniform central
limit bounds on sums of i.i.d. real random variables with finite `(2 + δ)`-th moment
(`0 < δ ≤ 1`).

## Main declarations

* `ProbabilityTheory.abs_exp_sub_sum_range_rpow_le`:
  fractional-order Taylor remainder bound for `Real.exp` on `[-b, b]`.
* `ProbabilityTheory.one_sub_cdf_gaussianReal_le_exp`:
  Chernoff upper-tail bound `1 - Φ(t) ≤ exp(-t² / 2)` for `0 ≤ t`.
* `ProbabilityTheory.integral_Ioi_exp_neg_eq_cdf`:
  Laplace-tail-to-CDF integration-by-parts identity on `(t, ∞)`.
* `ProbabilityTheory.exp_half_sq_mul_integral_Ioi_gaussianReal_eq`:
  Gaussian Esscher-tilted upper-tail identity linking `𝒩(t, 1)` to `1 - Φ(t)`.
* `ProbabilityTheory.measureReal_Ioi_sum_eq_esscher_tilted`:
  Esscher tilting identity expressing upper-tail probabilities of sums of i.i.d. random variables
  as exponentially weighted tail integrals under the tilted product law.
* `ProbabilityTheory.abs_measureReal_Ioi_iid_sum_sub_gaussian_tail_le_of_esscher`:
  non-uniform Gaussian tail approximation for bounded i.i.d. sums in the Esscher-tilting regime
  `n⁻¹ ≤ γ < 10⁻³ * exp(-t² / 4)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Remainder and Gaussian Tail Bounds -/

private lemma continuous_abs_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun x : ℝ ↦ |x| ^ p :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hp

private lemma mul_rpow_one_add {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    x * x ^ (1 + δ) = x ^ (2 + δ) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring

private lemma sq_mul_rpow {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    x ^ 2 * x ^ δ = x ^ (2 + δ) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0)]
  · rw [← Real.rpow_two x, ← Real.rpow_add hx]

private lemma sqrt_nat_rpow_two_add {n : ℕ} {δ : ℝ} (hn : (0 : ℝ) < n) :
    (√(n : ℝ)) ^ (2 + δ) = (n : ℝ) * (n : ℝ) ^ (δ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, show (1 / 2 : ℝ) * (2 + δ) = 1 + δ / 2 by ring,
    Real.rpow_add hn, Real.rpow_one]

/-- Fractional-order Taylor remainder bound for `Real.exp`: for every integer order `m`,
real exponent `p ∈ [0, m]`, and `|v| ≤ b` with `0 < b`,
`|exp v - ∑_{j < m} v^j / j!| ≤ (|v| / b)^p * exp b`. -/
theorem abs_exp_sub_sum_range_rpow_le {m : ℕ} {p b v : ℝ} (hp0 : 0 ≤ p) (hpm : p ≤ m)
    (hb : 0 < b) (hv : |v| ≤ b) :
    |Real.exp v - ∑ j ∈ Finset.range m, v ^ j / (j.factorial : ℝ)| ≤
      (|v| / b) ^ p * Real.exp b := by
  have hexp (x : ℝ) : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail_v : Real.exp v - ∑ j ∈ Finset.range m, v ^ j / (j.factorial : ℝ) =
      ∑' k : ℕ, v ^ (k + m) / ((k + m).factorial : ℝ) := by
    rw [hexp v, ← (Real.summable_pow_div_factorial v).sum_add_tsum_nat_add m]; ring
  have htail_b : ∑' k : ℕ, b ^ (k + m) / ((k + m).factorial : ℝ) ≤ Real.exp b := by
    have hsplit := (Real.summable_pow_div_factorial b).sum_add_tsum_nat_add m
    rw [← hexp b] at hsplit
    linarith [Finset.sum_nonneg (s := Finset.range m)
      (f := fun j : ℕ ↦ b ^ j / (j.factorial : ℝ)) fun j _ ↦ by positivity]
  have hsum_v := (Real.summable_pow_div_factorial |v|).comp_injective (add_left_injective m)
  have hsum_b := (Real.summable_pow_div_factorial b).comp_injective (add_left_injective m)
  have hnorm (k : ℕ) : ‖v ^ (k + m) / ((k + m).factorial : ℝ)‖ =
      |v| ^ (k + m) / ((k + m).factorial : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hnorm_tail : |∑' k : ℕ, v ^ (k + m) / ((k + m).factorial : ℝ)| ≤
      ∑' k : ℕ, |v| ^ (k + m) / ((k + m).factorial : ℝ) := by
    simpa only [Real.norm_eq_abs, hnorm] using
      norm_tsum_le_tsum_norm (hsum_v.congr fun k ↦ (hnorm k).symm)
  have hterm (k : ℕ) : |v| ^ (k + m) / ((k + m).factorial : ℝ) ≤
      (|v| / b) ^ m * (b ^ (k + m) / ((k + m).factorial : ℝ)) := by
    have hpow : |v| ^ (k + m) ≤ (|v| / b) ^ m * b ^ (k + m) := by
      rw [pow_add, pow_add, div_pow]
      calc |v| ^ k * |v| ^ m ≤ b ^ k * |v| ^ m := by gcongr
        _ = |v| ^ m / b ^ m * (b ^ k * b ^ m) := by field_simp [(pow_pos hb m).ne']
    exact (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)).trans_eq (by ring)
  have htsum : ∑' k : ℕ, |v| ^ (k + m) / ((k + m).factorial : ℝ) ≤ (|v| / b) ^ m * Real.exp b :=
    (hsum_v.tsum_le_tsum hterm (hsum_b.mul_left _)).trans (by rw [tsum_mul_left]; gcongr)
  have hratio : (|v| / b) ^ m ≤ (|v| / b) ^ p := by
    rcases eq_or_lt_of_le (abs_nonneg v) with hv0 | hv_pos
    · rw [← hv0, zero_div]
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · rw [Real.rpow_zero]; cases m <;> norm_num
      · have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hpm; linarith
        rw [zero_pow hm0, Real.zero_rpow hp_pos.ne']
    · simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hv_pos hb) ((div_le_one hb).mpr hv) hpm
  rw [htail_v]; exact (hnorm_tail.trans htsum).trans (by gcongr)

private lemma abs_exp_sub_quadratic_le {a y u δ : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hu : |u| ≤ y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |Real.exp (a * u) - (1 + a * u + (a * u) ^ 2 / 2)| ≤
      (Real.exp (a * y) / y ^ (2 + δ)) * |u| ^ (2 + δ) := by
  have h := abs_exp_sub_sum_range_rpow_le (m := 3) (p := 2 + δ) (b := a * y) (v := a * u)
    (by linarith) (by push_cast; linarith) (mul_pos ha hy)
    (by rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hu ha.le)
  rw [show ∑ j ∈ Finset.range 3, (a * u) ^ j / (j.factorial : ℝ) = 1 + a * u + (a * u) ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial],
    abs_mul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne', Real.div_rpow (abs_nonneg u) hy.le] at h
  exact h.trans_eq (by ring)

private lemma abs_mul_exp_sub_linear_le {a y u δ : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hu : |u| ≤ y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |u * (Real.exp (a * u) - (1 + a * u))| ≤ (Real.exp (a * y) / y ^ (1 + δ)) * |u| ^ (2 + δ) := by
  have h := abs_exp_sub_sum_range_rpow_le (m := 2) (p := 1 + δ) (b := a * y) (v := a * u)
    (by linarith) (by push_cast; linarith) (mul_pos ha hy)
    (by rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hu ha.le)
  rw [show ∑ j ∈ Finset.range 2, (a * u) ^ j / (j.factorial : ℝ) = 1 + a * u by
      simp [Finset.sum_range_succ, Nat.factorial],
    abs_mul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne', Real.div_rpow (abs_nonneg u) hy.le] at h
  rw [abs_mul, ← mul_rpow_one_add (abs_nonneg u) hδ0]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg u)).trans_eq (by ring)

private lemma sq_mul_abs_exp_sub_one_le {a y u δ : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hu : |u| ≤ y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    u ^ 2 * |Real.exp (a * u) - 1| ≤ (Real.exp (a * y) / y ^ δ) * |u| ^ (2 + δ) := by
  have h := abs_exp_sub_sum_range_rpow_le (m := 1) (p := δ) (b := a * y) (v := a * u)
    hδ0 (by push_cast; linarith) (mul_pos ha hy)
    (by rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hu ha.le)
  rw [show ∑ j ∈ Finset.range 1, (a * u) ^ j / (j.factorial : ℝ) = 1 by simp,
    abs_mul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne', Real.div_rpow (abs_nonneg u) hy.le] at h
  rw [← sq_mul_rpow (abs_nonneg u) hδ0]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg u)).trans_eq (by rw [sq_abs]; ring)

private lemma exp_quarter_ge_poly (t : ℝ) : 1 + t ^ 2 / 4 + t ^ 4 / 32 ≤ Real.exp (t ^ 2 / 4) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 4) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at h
  linarith

private lemma sq_mul_exp_neg_quarter_le (t : ℝ) : t ^ 2 * Real.exp (-(t ^ 2 / 4)) ≤ 4 := by
  have h1 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
  calc t ^ 2 * Real.exp (-(t ^ 2 / 4)) = 4 * ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) := by ring
    _ ≤ 4 * (Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) := by gcongr
    _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exp_neg_quarter_le_div {t δ : ℝ} (ht : 0 ≤ t) (hδ1 : δ ≤ 1) :
    Real.exp (-(t ^ 2 / 4)) ≤ 32 / (1 + t) ^ (2 + δ) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), mul_comm]
  have hcube : (1 + t) ^ (2 + δ) ≤ (1 + t) ^ 3 := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1 : ℝ) ≤ 1 + t) (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))
  have hexp : (1 + t) ^ 3 ≤ 32 * Real.exp (t ^ 2 / 4) := by
    nlinarith [exp_quarter_ge_poly t, sq_nonneg (t ^ 2 - t / 2), sq_nonneg (t - 3 / 2), sq_nonneg t]
  calc (1 + t) ^ (2 + δ) * Real.exp (-(t ^ 2 / 4))
      ≤ (32 * Real.exp (t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by gcongr; exact hcube.trans hexp
    _ = 32 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma abs_log_one_add_sub_le_sq {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hupper : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
  have hfd : ∀ x > -1, HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := fun x hx ↦ by
    have hx1 : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id' x).const_add 1).log hx1
    have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * x) x :=
      (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).congr_deriv (by ring))
    exact (h1.sub h2).congr_deriv (by field_simp [hx1]; ring)
  have hlower : u - u ^ 2 ≤ Real.log (1 + u) := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx ↦ (hfd x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hfd x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx; have hx' : 0 < x := Set.mem_Ioi.mp hx
          rw [(hfd x (by linarith)).deriv]; positivity)
      have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
      simp only [f, add_zero, Real.log_one, zero_pow two_ne_zero, sub_zero] at hge; linarith
    · have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx ↦ (hfd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            exact (hfd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hfd x (by linarith [hx.1])).deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (by linarith [hx.1]))
      have hge := hanti ⟨hu, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
      simp only [f, add_zero, Real.log_one, zero_pow two_ne_zero, sub_zero] at hge; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Chernoff upper-tail bound for the standard normal distribution: for every `0 ≤ t`,
`1 - cdf (gaussianReal 0 1) t ≤ Real.exp (-(t ^ 2 / 2))`. -/
theorem one_sub_cdf_gaussianReal_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - cdf (gaussianReal 0 1) t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have htail : 1 - cdf (gaussianReal 0 1) t = (gaussianReal 0 1).real (Set.Ioi t) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
    simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hmgf := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1)
    (X := id) t ht (ProbabilityTheory.integrable_exp_mul_gaussianReal t)
  rw [ProbabilityTheory.mgf_id_gaussianReal] at hmgf
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul] at hmgf
  calc 1 - cdf (gaussianReal 0 1) t ≤ (gaussianReal 0 1).real {x : ℝ | t ≤ id x} :=
        htail ▸ measureReal_mono Set.Ioi_subset_Ici_self
    _ ≤ Real.exp (-t * t) * Real.exp (t ^ 2 / 2) := hmgf
    _ = Real.exp (-(t ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring

private lemma abs_cdf_gaussianReal_affine_sub_le {a : ℝ} (ha : 1 / 2 ≤ a) (b x : ℝ) :
    |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) x| ≤ 4 * |a - 1| + |b| := by
  have hd (u : ℝ) : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 u) u :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
  have hinv_pi : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hpdf_le (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    exact (mul_le_mul hinv_pi (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  have habs_pdf (u : ℝ) : |u| * gaussianPDFReal 0 1 u ≤ 1 := by
    have hu_le : |u| ≤ Real.exp (u ^ 2 / 2) := by
      have hsq : u ^ 2 ≤ (Real.exp (u ^ 2 / 2)) ^ 2 := by
        nlinarith [Real.add_one_le_exp (u ^ 2 / 2), sq_nonneg (Real.exp (u ^ 2 / 2) - 1)]
      exact (Real.sqrt_sq_eq_abs u).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.exp_pos _).le))
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    calc |u| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
        ≤ Real.exp (u ^ 2 / 2) * (1 * Real.exp (-(u ^ 2 / 2))) := by gcongr
      _ = 1 := by rw [one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hshift : |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) (a * x)| ≤ |b| := by
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (fun u _ ↦ (hd u).hasDerivWithinAt)
        (fun u _ ↦ by rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]; exact hpdf_le u)
        convex_univ (Set.mem_univ (a * x)) (Set.mem_univ (a * x + b))
  have hscale : |cdf (gaussianReal 0 1) (a * x) - cdf (gaussianReal 0 1) x| ≤ 4 * |a - 1| := by
    simpa [one_mul, Real.norm_eq_abs] using
      (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ cdf (gaussianReal 0 1) (s * x))
        (f' := fun s : ℝ ↦ x * gaussianPDFReal 0 1 (s * x)) (C := 4)
        (fun s _ ↦ (((hd (s * x)).comp s
          ((hasDerivAt_id' s).mul_const x)).congr_deriv (by ring)).hasDerivWithinAt)
        (fun s hs ↦ by
          have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
          have hmul : s * (|x| * gaussianPDFReal 0 1 (s * x)) ≤ 1 := by
            simpa [abs_mul, abs_of_pos hs_pos, mul_assoc] using habs_pdf (s * x)
          have hdiv : |x| * gaussianPDFReal 0 1 (s * x) ≤ s⁻¹ := by
            rwa [← le_div_iff₀' hs_pos, one_div] at hmul
          linarith [(inv_le_comm₀ hs_pos zero_lt_two).mpr (by linarith [Set.mem_Ici.mp hs])])
        (by norm_num : (1 : ℝ) ∈ Set.Ici (1 / 2 : ℝ)) ha
  linarith [abs_sub_le (cdf (gaussianReal 0 1) (a * x + b))
    (cdf (gaussianReal 0 1) (a * x)) (cdf (gaussianReal 0 1) x)]

/-! ### 2. Laplace-Tail Integration by Parts and Esscher Tilting Identities -/

private lemma hasDerivAt_neg_exp_neg_mul (t s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-t * x)) (t * Real.exp (-t * s)) s :=
  (((Real.hasDerivAt_exp (-t * s)).comp s ((hasDerivAt_id' s).const_mul (-t))).neg).congr_deriv
    (by ring)

private lemma tendsto_neg_exp_neg_mul {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ ↦ -Real.exp (-t * s)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id)).neg

private lemma integrableOn_Ioi_mul_exp_neg {t : ℝ} (ht : 0 < t) (u : ℝ) :
    IntegrableOn (fun s : ℝ ↦ t * Real.exp (-t * s)) (Set.Ioi u) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun s : ℝ ↦ -Real.exp (-t * s)) (l := 0)
    (fun s _ ↦ hasDerivAt_neg_exp_neg_mul t s) (fun _ _ ↦ by positivity)
    (tendsto_neg_exp_neg_mul ht)

private lemma integral_Ioi_mul_exp_neg {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∫ s in Set.Ioi u, t * Real.exp (-t * s) = Real.exp (-t * u) := by
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ hasDerivAt_neg_exp_neg_mul t s) (fun _ _ ↦ by positivity)
    (tendsto_neg_exp_neg_mul ht)

private lemma integrableOn_Ioi_exp_neg_mul_cdf_sub (ρ : Measure ℝ)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ t * Real.exp (-t * s) * (cdf ρ s - cdf ρ t))
      (Set.Ioi t) volume := by
  refine (integrableOn_Ioi_mul_exp_neg ht t).mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ t * Real.exp (-t * s)).aestronglyMeasurable.mul
      ((ProbabilityTheory.monotone_cdf ρ).measurable.sub_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((ProbabilityTheory.monotone_cdf ρ) (Set.mem_Ioi.mp hs).le)))]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [ProbabilityTheory.cdf_le_one ρ s, ProbabilityTheory.cdf_nonneg ρ t])

/-- Laplace-tail-to-CDF integration by parts: for any probability measure `ν` on `ℝ` and `0 < t`,
`∫ u in Set.Ioi t, Real.exp (-t * u) ∂ν =
  ∫ s in Set.Ioi t, t * Real.exp (-t * s) * (cdf ν s - cdf ν t)`. -/
theorem integral_Ioi_exp_neg_eq_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) :
    ∫ u in Set.Ioi t, Real.exp (-t * u) ∂ν =
      ∫ s in Set.Ioi t, t * Real.exp (-t * s) * (cdf ν s - cdf ν t) := by
  have hS : MeasurableSet {p : ℝ × ℝ | t < p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  let F : ℝ → ℝ → ℝ≥0∞ := fun u s ↦ ({p : ℝ × ℝ | t < p.1 ∧ p.1 ≤ p.2}).indicator
    (fun p ↦ ENNReal.ofReal (t * Real.exp (-t * p.2))) (u, s)
  have hFm : Measurable (Function.uncurry F) := (ENNReal.continuous_ofReal.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ t * Real.exp (-t * p.2))).measurable.indicator hS
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := ν) (ν := volume) hFm.aemeasurable
  have hlhs : ∫⁻ u, ∫⁻ s, F u s ∂volume ∂ν =
      ∫⁻ u in Set.Ioi t, ENNReal.ofReal (Real.exp (-t * u)) ∂ν := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun u ↦ ?_
    by_cases hu : t < u
    · rw [Set.indicator_of_mem hu, show (fun s ↦ F u s) =
          (Set.Ici u).indicator (fun s ↦ ENNReal.ofReal (t * Real.exp (-t * s))) by
            ext s; by_cases hs : u ≤ s <;> simp [F, Set.indicator, hu, hs],
        MeasureTheory.lintegral_indicator measurableSet_Ici,
        MeasureTheory.setLIntegral_congr MeasureTheory.Ioi_ae_eq_Ici.symm,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_mul_exp_neg ht u)
          (ae_of_all _ fun _ ↦ by positivity), integral_Ioi_mul_exp_neg ht u]
    · rw [Set.indicator_of_notMem hu,
        show (fun s ↦ F u s) = fun _ ↦ 0 by ext s; simp [F, Set.indicator, hu], lintegral_zero]
  have hrhs : ∫⁻ s, ∫⁻ u, F u s ∂ν ∂volume =
      ∫⁻ s in Set.Ioi t, ENNReal.ofReal (t * Real.exp (-t * s) * (cdf ν s - cdf ν t)) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun s ↦ ?_
    by_cases hs : t < s
    · have hIoc : ν.real (Set.Ioc t s) = cdf ν s - cdf ν t := by
        rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
          ← Set.Iic_union_Ioc_eq_Iic hs.le,
          measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
      rw [Set.indicator_of_mem hs, show (fun u ↦ F u s) =
          (Set.Ioc t s).indicator (fun _ ↦ ENNReal.ofReal (t * Real.exp (-t * s))) by
            ext u; by_cases hu : t < u ∧ u ≤ s <;> simp [F, Set.indicator, hu, Set.mem_Ioc],
        MeasureTheory.lintegral_indicator measurableSet_Ioc, MeasureTheory.setLIntegral_const,
        ← MeasureTheory.ofReal_measureReal (measure_ne_top ν _), hIoc,
        ← ENNReal.ofReal_mul (by positivity)]
    · rw [Set.indicator_of_notMem hs, show (fun u ↦ F u s) = fun _ ↦ 0 by
          ext u; have hnot : ¬ (t < u ∧ u ≤ s) := fun ⟨h1, h2⟩ ↦ hs (h1.trans_le h2)
          simp [F, Set.indicator, hnot], lintegral_zero]
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-t * u)) (Set.Ioi t) ν :=
    Integrable.of_bound (by fun_prop) (Real.exp (-t * t)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hu]))
  have hofReal : ENNReal.ofReal (∫ u in Set.Ioi t, Real.exp (-t * u) ∂ν) =
      ENNReal.ofReal (∫ s in Set.Ioi t, t * Real.exp (-t * s) * (cdf ν s - cdf ν t)) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← hlhs, hswap, hrhs,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_exp_neg_mul_cdf_sub ν ht)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact mul_nonneg (by positivity)
              (sub_nonneg.mpr ((ProbabilityTheory.monotone_cdf ν) (Set.mem_Ioi.mp hs).le)))]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
    (setIntegral_nonneg measurableSet_Ioi fun _ hs ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr ((ProbabilityTheory.monotone_cdf ν) hs.le)))).mp
    hofReal

/-- Gaussian Esscher-tilted tail identity: for every `t : ℝ`, tilting `gaussianReal 0 1` by
`exp (t * x)` yields `gaussianReal t 1`, so
`Real.exp (t ^ 2 / 2) * ∫ u in Set.Ioi t, Real.exp (-t * u) ∂(gaussianReal t 1) =
  1 - cdf (gaussianReal 0 1) t`. -/
theorem exp_half_sq_mul_integral_Ioi_gaussianReal_eq (t : ℝ) :
    Real.exp (t ^ 2 / 2) * ∫ u in Set.Ioi t, Real.exp (-t * u) ∂(gaussianReal t 1) =
      1 - cdf (gaussianReal 0 1) t := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero t one_ne_zero,
    MeasureTheory.restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF t 1)
      (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top),
    ← MeasureTheory.integral_const_mul]
  have hcongr : ∫ u in Set.Ioi t, Real.exp (t ^ 2 / 2) *
      ((gaussianPDF t 1 u).toReal • Real.exp (-t * u)) = ∫ u in Set.Ioi t, gaussianPDFReal 0 1 u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [smul_eq_mul, ProbabilityTheory.gaussianPDF_def,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg t 1 u),
        ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
      rw [show Real.exp (t ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-((u - t) ^ 2 / 2)) *
          Real.exp (-t * u)) = (√(2 * Real.pi))⁻¹ *
          (Real.exp (t ^ 2 / 2) * Real.exp (-((u - t) ^ 2 / 2)) * Real.exp (-t * u)) by ring,
        ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [hcongr, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t]
  simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Esscher tilting identity for upper tails of sums of i.i.d. real random variables: if
`μtilde` is the exponential tilt of the law of `barξ 0` with parameter `t` and normalizing
constant `m₀ > 0`, then
`P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} = m₀ ^ n * ∫ u in Set.Ioi t, Real.exp (-t * u) ∂ν`,
where `ν` is the law of the sum of `n` i.i.d. draws from `μtilde`. -/
theorem measureReal_Ioi_sum_eq_esscher_tilted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {barξ : ℕ → Ω → ℝ} {n : ℕ} {t m₀ : ℝ} {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    (hind : iIndepFun barξ P) (hident : ∀ j : ℕ, IdentDistrib (barξ j) (barξ 0) P P)
    (hm0_pos : 0 < m₀) (hμtilde : μtilde = (P.map (barξ 0)).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) :
    P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} =
      m₀ ^ n * ∫ u in Set.Ioi t, Real.exp (-t * u)
        ∂((Measure.infinitePi fun _ : ℕ ↦ μtilde).map fun ω ↦ ∑ j ∈ Finset.range n, ω j) := by
  let μbar : Measure ℝ := P.map (barξ 0)
  have : IsProbabilityMeasure μbar :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr ‹_›
  let Ptilde : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μtilde
  let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i
  have hS : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hfbar : P.map (fun ω (i : Fin n) ↦ barξ i.val ω) = Measure.pi fun _ : Fin n ↦ μbar := by
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n ↦ (hident i.val).aemeasurable_fst)).mp (hind.precomp Fin.val_injective)]
    congr 1; funext i; exact (hident i.val).map_eq
  have hftilde : Ptilde.map (fun ω (i : Fin n) ↦ ω i.val) = Measure.pi fun _ : Fin n ↦ μtilde := by
    have hind_t : iIndepFun (fun i : Fin n ↦ fun ω : ℕ → ℝ ↦ ω i.val) Ptilde :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μtilde) (X := fun _ (x : ℝ) ↦ x)
        fun _ ↦ measurable_id).precomp Fin.val_injective
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n ↦ (measurable_pi_apply i.val).aemeasurable)).mp hind_t]
    congr 1; funext i; exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μtilde) i.val).map_eq
  have hpi_wd : Measure.pi (fun _ : Fin n ↦ μtilde) = (Measure.pi fun _ : Fin n ↦ μbar).withDensity
      (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (t * S x) / m₀ ^ n)) := by
    have : ∀ _ : Fin n, SigmaFinite
        (μbar.withDensity fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) :=
      fun _ ↦ hμtilde ▸ inferInstance
    have hdm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).div_const _)
    rw [show (fun _ : Fin n ↦ μtilde) = fun _ : Fin n ↦
        μbar.withDensity fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀) by funext _; exact hμtilde,
      TauCeti.pi_withDensity (fun _ : Fin n ↦ μbar)
        (f := fun _ x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) (fun _ ↦ hdm)]
    congr 1; funext x; rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    congr 1; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  have hPt_W : Ptilde.map (fun ω ↦ ∑ j ∈ Finset.range n, ω j) =
      (Measure.pi fun _ : Fin n ↦ μtilde).map S := by
    rw [show (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j) = S ∘ (fun ω (i : Fin n) ↦ ω i.val) by
        ext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ ω j) n).symm,
      ← Measure.map_map hS (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val), hftilde]
  have hbar_W : P.map (fun ω ↦ ∑ j ∈ Finset.range n, barξ j ω) =
      (Measure.pi fun _ : Fin n ↦ μbar).map S := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range n, barξ j ω) = S ∘ (fun ω (i : Fin n) ↦ barξ i.val ω) by
        ext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ barξ j ω) n).symm,
      ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable
        (AEMeasurable.of_eval fun i : Fin n ↦ (hident i.val).aemeasurable_fst), hfbar]
  have hwd_m : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (t * S x) / m₀ ^ n)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul hS)).div_const _)
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hPt_W,
    MeasureTheory.integral_map hS.aemeasurable
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-t * u)).measurable.indicator
        measurableSet_Ioi).aestronglyMeasurable, hpi_wd,
    integral_withDensity_eq_integral_toReal_smul hwd_m (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun x : Fin n → ℝ ↦ (ENNReal.ofReal (Real.exp (t * S x) / m₀ ^ n)).toReal •
        (Set.Ioi t).indicator (fun u ↦ Real.exp (-t * u)) (S x)) =
      fun x ↦ (m₀ ^ n)⁻¹ * ({x : Fin n → ℝ | t < S x}).indicator (1 : (Fin n → ℝ) → ℝ) x := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    by_cases hx : t < S x
    · rw [Set.indicator_of_mem (show S x ∈ Set.Ioi t from hx),
        Set.indicator_of_mem (show x ∈ {x : Fin n → ℝ | t < S x} from hx), Pi.one_apply, mul_one,
        div_eq_mul_inv, mul_comm (Real.exp (t * S x)), mul_assoc, ← Real.exp_add]
      simp [show t * S x + -(t * S x) = 0 by ring]
    · rw [Set.indicator_of_notMem (show S x ∉ Set.Ioi t from hx),
        Set.indicator_of_notMem (show x ∉ {x : Fin n → ℝ | t < S x} from hx), mul_zero, mul_zero]
  rw [hpt, integral_const_mul,
    MeasureTheory.integral_indicator_one (measurableSet_lt measurable_const hS), ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hm0_pos n).ne', one_mul]
  have h1 : ((Measure.pi fun _ : Fin n ↦ μbar).map S).real (Set.Ioi t) =
      (Measure.pi fun _ : Fin n ↦ μbar).real {x | t < S x} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Ioi]; rfl
  have h2 : (P.map (fun ω ↦ ∑ j ∈ Finset.range n, barξ j ω)).real (Set.Ioi t) =
      P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hident j).aemeasurable_fst) measurableSet_Ioi]; rfl
  rw [← h2, hbar_W, h1]

/-! ### 3. Esscher-Tilted Moment, CDF, and Tail Approximation Estimates -/

private lemma abs_measureReal_sub_cdf_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) (ν : Measure ℝ)
    (x : ℝ) : |P.real s - cdf ν x| ≤ 1 := by
  have hle : P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  rw [abs_le]; constructor <;>
    linarith [measureReal_nonneg (μ := P) (s := s),
      ProbabilityTheory.cdf_nonneg ν x, ProbabilityTheory.cdf_le_one ν x]

private lemma abs_sub_rpow_le_four_mul_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : ℝ) :
    |x - y| ^ (2 + δ) ≤ 4 * (|x| ^ (2 + δ) + |y| ^ (2 + δ)) := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub x y) (by linarith : 0 ≤ 2 + δ)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ 2 + δ)).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hsum : (|x| + |y|) ^ (2 + δ) =
      (2 : ℝ) ^ (2 + δ) * (1 / 2 * |x| + 1 / 2 * |y|) ^ (2 + δ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h2p : (2 : ℝ) ^ (2 + δ) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))).trans_eq
      (by rw [Real.rpow_natCast]; norm_num)
  exact (h1.trans_eq hsum).trans ((mul_le_mul h2p hconv (by positivity) (by norm_num)).trans_eq
    (by ring))

private lemma abs_integral_rpow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (2 + δ)) μ) :
    |∫ x : ℝ, x ∂μ| ^ (2 + δ) ≤ ∫ x : ℝ, |x| ^ (2 + δ) ∂μ := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [id_eq] using integrable_pow_of_integrable_abs_rpow (k := 2)
      (by push_cast; linarith) aestronglyMeasurable_id hint
  have h1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [pow_one, id_eq] using integrable_pow_of_integrable_abs_rpow (k := 1)
      (by push_cast; linarith) aestronglyMeasurable_id hint
  have hcs : (∫ x : ℝ, x ∂μ) ^ 2 ≤ ∫ x : ℝ, x ^ 2 ∂μ := by
    let c : ℝ := ∫ x : ℝ, x ∂μ
    have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * c * x) μ := hsq.sub (h1.const_mul (2 * c))
    have hnn : 0 ≤ ∫ x : ℝ, (x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun x : ℝ ↦ (x - c) ^ 2) = fun x ↦ (x ^ 2 - 2 * c * x) + c ^ 2 by ext; ring,
      integral_add hsub (integrable_const _), integral_sub hsq (h1.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    change c ^ 2 ≤ _; linarith
  exact (Real.rpow_le_rpow (abs_nonneg _)
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs)) (by linarith)).trans
    (rpow_sqrt_integral_sq_le_integral_abs_rpow hδ0 hint)

private lemma integrable_of_continuous_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {y : ℝ} (hae : ∀ᵐ x ∂μ, |x| ≤ y) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -y) (b := y)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono fun x hx ↦ hC x (abs_le.mp hx))

private lemma integral_esscherTilt_eq {μbar : Measure ℝ} {t m₀ : ℝ} (hm0 : 0 < m₀) (f : ℝ → ℝ) :
    ∫ x, f x ∂(μbar.withDensity fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) =
      (∫ x, Real.exp (t * x) * f x ∂μbar) / m₀ := by
  have hwd : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hwd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]; ring)

private lemma abs_integral_le_of_ae_rpow_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {y C δ : ℝ} (hae : ∀ᵐ x ∂μ, |x| ≤ y) (hδ0 : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ∀ x, |x| ≤ y → |f x| ≤ C * |x| ^ (2 + δ)) :
    |∫ x, f x ∂μ| ≤ C * ∫ x, |x| ^ (2 + δ) ∂μ := by
  have hdom := integrable_of_continuous_of_ae_abs_le hae (f := fun x : ℝ ↦ C * |x| ^ (2 + δ))
    (continuous_const.mul (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)))
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hdom
    (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hf x hx)

private lemma esscher_scale_bounds {n : ℕ} {t γ : ℝ} (ht : 4 < t) (hn : 1 ≤ n)
    (hγ_pos : 0 < γ) (hγ_inv_n : (n : ℝ)⁻¹ ≤ γ)
    (hγ_lt : γ < (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4))) :
    let ε : ℝ := Real.exp (t ^ 2 / 4) * γ
    0 < ε ∧ ε < 1 / 1000 ∧ γ ≤ ε ∧ t ^ 4 / (n : ℝ) ≤ 32 * ε ∧
      t ^ 2 / (n : ℝ) ≤ 2 * ε ∧ t ^ 2 * γ ≤ 4 * ε := by
  intro ε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_c : Real.exp (-(t ^ 2 / 4)) * Real.exp (t ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hε_lt : ε < 1 / 1000 := by
    dsimp [ε]; have hmul := mul_lt_mul_of_pos_left hγ_lt (Real.exp_pos (t ^ 2 / 4))
    rwa [← mul_assoc, mul_comm (Real.exp (t ^ 2 / 4)) (1 / 1000 : ℝ), mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have ht4_div_n : t ^ 4 / (n : ℝ) ≤ 32 * ε := by
    have h4 : t ^ 4 * Real.exp (-(t ^ 2 / 4)) ≤ 32 :=
      calc t ^ 4 * Real.exp (-(t ^ 2 / 4))
          ≤ (32 * Real.exp (t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
            gcongr; linarith [exp_quarter_ge_poly t, sq_nonneg t]
        _ = 32 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc t ^ 4 / (n : ℝ) ≤ t ^ 4 * γ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hγ_inv_n (by positivity)
      _ = (t ^ 4 * Real.exp (-(t ^ 2 / 4))) * ε := by
          dsimp [ε]; linear_combination -t ^ 4 * γ * hexp_c
      _ ≤ 32 * ε := by gcongr
  have ht2_div_n : t ^ 2 / (n : ℝ) ≤ 2 * ε := by
    have h16 : 16 * t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t - 4)]
    linarith [show 16 * (t ^ 2 / (n : ℝ)) ≤ t ^ 4 / (n : ℝ) by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h16 hn_pos.le]
  have ht2_γ : t ^ 2 * γ ≤ 4 * ε :=
    calc t ^ 2 * γ = (t ^ 2 * Real.exp (-(t ^ 2 / 4))) * ε := by
          dsimp [ε]; linear_combination -t ^ 2 * γ * hexp_c
      _ ≤ 4 * ε := by gcongr; exact sq_mul_exp_neg_quarter_le t
  exact ⟨mul_pos (Real.exp_pos _) hγ_pos, hε_lt,
    le_mul_of_one_le_left hγ_pos.le (Real.one_le_exp (by positivity)), ht4_div_n, ht2_div_n, ht2_γ⟩

private lemma esscher_m0_bounds {μbar : Measure ℝ} [IsProbabilityMeasure μbar]
    {n : ℕ} {δ t γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 4 < t) (hn : 1 ≤ n)
    (hae : ∀ᵐ x ∂μbar, |x| ≤ t / 4) (hm1 : |∫ x : ℝ, x ∂μbar| ≤ γ / (n : ℝ))
    (hm2 : |∫ x : ℝ, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ γ / (n : ℝ))
    (hmr : ∫ x : ℝ, |x| ^ (2 + δ) ∂μbar ≤ γ / (n : ℝ))
    (hγ_pos : 0 < γ) (hγ_inv_n : (n : ℝ)⁻¹ ≤ γ)
    (hγ_lt : γ < (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4))) :
    let m₀ : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μbar
    let ε : ℝ := Real.exp (t ^ 2 / 4) * γ
    |m₀ - 1| ≤ t ^ 2 / (2 * (n : ℝ)) + 7 * ε / (n : ℝ) ∧ |m₀ - 1| ≤ 8 * ε ∧
      1 / 2 ≤ m₀ ∧ |m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1| ≤ 48 * ε ∧
      m₀ ^ n ≤ 2 * Real.exp (t ^ 2 / 2) := by
  intro m₀ ε
  obtain ⟨hε_pos, hε_lt, _, ht4_div_n, ht2_div_n, ht2_γ⟩ :=
    esscher_scale_bounds ht hn hγ_pos hγ_inv_n hγ_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ht_pos : 0 < t := by linarith
  have hm0_diff : |m₀ - (1 + t ^ 2 / (2 * (n : ℝ)))| ≤ 7 * ε / (n : ℝ) := by
    have hi1 := integrable_of_continuous_of_ae_abs_le hae (f := fun x ↦ Real.exp (t * x))
      (by fun_prop)
    have hi2 := integrable_of_continuous_of_ae_abs_le hae
      (f := fun x ↦ 1 + t * x + (t * x) ^ 2 / 2) (by fun_prop)
    have hx1 := integrable_of_continuous_of_ae_abs_le hae (f := fun x : ℝ ↦ x) continuous_id
    have hx2 := integrable_of_continuous_of_ae_abs_le hae (continuous_pow 2)
    have h12 : Integrable (fun x : ℝ ↦ 1 + t * x) μbar := (integrable_const 1).add (hx1.const_mul t)
    have hquad : ∫ x, (1 + t * x + (t * x) ^ 2 / 2) ∂μbar =
        1 + t * (∫ x, x ∂μbar) + (t ^ 2 / 2) * (∫ x, x ^ 2 ∂μbar) := by
      rw [show (fun x : ℝ ↦ 1 + t * x + (t * x) ^ 2 / 2) = fun x ↦ (1 + t * x) + (t ^ 2 / 2) * x ^ 2
          by ext x; ring,
        integral_add h12 (hx2.const_mul _), integral_add (integrable_const _) (hx1.const_mul t),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hb1 : |t * ∫ x, x ∂μbar| ≤ 4 * ε / (n : ℝ) := by
      rw [abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul (by nlinarith : t ≤ t ^ 2) hm1 (abs_nonneg _) (by positivity)).trans
        (by rw [← mul_div_assoc]; gcongr)
    have hb2 : |(t ^ 2 / 2) * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ))| ≤ 2 * ε / (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      calc t ^ 2 / 2 * |∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ t ^ 2 * γ / (2 * (n : ℝ)) :=
            (mul_le_mul_of_nonneg_left hm2 (by positivity)).trans_eq (by ring)
        _ ≤ 4 * ε / (2 * (n : ℝ)) := by gcongr
        _ = 2 * ε / (n : ℝ) := by ring
    have hb3 : |∫ x, (Real.exp (t * x) - (1 + t * x + (t * x) ^ 2 / 2)) ∂μbar| ≤ ε / (n : ℝ) := by
      have h := abs_integral_le_of_ae_rpow_bound hae hδ0.le
        (fun x hx ↦ abs_exp_sub_quadratic_le ht_pos (by linarith) hx hδ0.le hδ1)
      have hy2d : 1 ≤ (t / 4) ^ (2 + δ) := Real.one_le_rpow (by linarith) (by linarith)
      rw [show t * (t / 4) = t ^ 2 / 4 by ring] at h
      exact (h.trans (by gcongr : _ ≤ (Real.exp (t ^ 2 / 4) / 1) * (γ / (n : ℝ)))).trans_eq
        (by dsimp [ε]; ring)
    rw [show m₀ - (1 + t ^ 2 / (2 * (n : ℝ))) = t * (∫ x, x ∂μbar) +
      (t ^ 2 / 2) * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)) +
        ∫ x, (Real.exp (t * x) - (1 + t * x + (t * x) ^ 2 / 2)) ∂μbar by
          rw [integral_sub hi1 hi2, hquad]; dsimp [m₀]; ring]
    have htri := (abs_add_le (t * (∫ x, x ∂μbar) + (t ^ 2 / 2) * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)))
      (∫ x, (Real.exp (t * x) - (1 + t * x + (t * x) ^ 2 / 2)) ∂μbar)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show 4 * ε / (n : ℝ) + 2 * ε / (n : ℝ) + ε / (n : ℝ) = 7 * ε / (n : ℝ) by ring]
  have hm0_sub1 : |m₀ - 1| ≤ t ^ 2 / (2 * (n : ℝ)) + 7 * ε / (n : ℝ) := by
    have h2 : |m₀ - 1| ≤ |m₀ - (1 + t ^ 2 / (2 * (n : ℝ)))| + |t ^ 2 / (2 * (n : ℝ))| := by
      simpa [sub_add_eq_sub_sub, sub_zero] using abs_sub_le (m₀ - 1) (t ^ 2 / (2 * (n : ℝ))) 0
    rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / (2 * (n : ℝ)))] at h2; linarith
  have hm0_sub1_8 : |m₀ - 1| ≤ 8 * ε := by
    linarith [show t ^ 2 / (2 * (n : ℝ)) = (t ^ 2 / (n : ℝ)) / 2 by ring,
      div_le_self (by positivity : 0 ≤ 7 * ε) hn_ge1]
  have hm0_ge : 1 / 2 ≤ m₀ := by linarith [(abs_le.mp hm0_sub1_8).1]
  have hm0_pos : 0 < m₀ := by linarith
  have hm0_pow_diff : |m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1| ≤ 48 * ε := by
    let u : ℝ := m₀ - 1
    have hu_sq : (n : ℝ) * u ^ 2 ≤ 17 * ε := by
      have hsq1 : u ^ 2 ≤ 2 * (t ^ 2 / (2 * (n : ℝ))) ^ 2 + 2 * (7 * ε / (n : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg u) hm0_sub1 2; rw [sq_abs] at h
        nlinarith [sq_nonneg (t ^ 2 / (2 * (n : ℝ)) - 7 * ε / (n : ℝ))]
      have h1 : (n : ℝ) * (2 * (t ^ 2 / (2 * (n : ℝ))) ^ 2) ≤ 16 * ε := by
        rw [show (n : ℝ) * (2 * (t ^ 2 / (2 * (n : ℝ))) ^ 2) = (t ^ 4 / (n : ℝ)) / 2 by
          field_simp [hn_pos.ne']]; linarith
      have h2 : (n : ℝ) * (2 * (7 * ε / (n : ℝ)) ^ 2) ≤ ε := by
        rw [show (n : ℝ) * (2 * (7 * ε / (n : ℝ)) ^ 2) = 98 * ε ^ 2 / (n : ℝ) by
          field_simp [hn_pos.ne']; ring]
        exact (div_le_self (by positivity) hn_ge1).trans (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hsq1 hn_pos.le).trans (by linarith)
    have hlog_diff : |(n : ℝ) * Real.log m₀ - t ^ 2 / 2| ≤ 24 * ε := by
      have h1u : 1 + u = m₀ := by dsimp [u]; ring
      rw [show (n : ℝ) * Real.log m₀ - t ^ 2 / 2 =
        (n : ℝ) * (Real.log (1 + u) - u) + (n : ℝ) * (m₀ - (1 + t ^ 2 / (2 * (n : ℝ)))) by
          rw [h1u]; dsimp [u]; field_simp [hn_pos.ne']; ring]
      calc |(n : ℝ) * (Real.log (1 + u) - u) + (n : ℝ) * (m₀ - (1 + t ^ 2 / (2 * (n : ℝ))))|
          ≤ (n : ℝ) * |Real.log (1 + u) - u| + (n : ℝ) * |m₀ - (1 + t ^ 2 / (2 * (n : ℝ)))| := by
            have h := abs_add_le ((n : ℝ) * (Real.log (1 + u) - u))
              ((n : ℝ) * (m₀ - (1 + t ^ 2 / (2 * (n : ℝ)))))
            rwa [abs_mul, abs_mul, abs_of_pos hn_pos] at h
        _ ≤ (n : ℝ) * u ^ 2 + (n : ℝ) * (7 * ε / (n : ℝ)) := by
            gcongr; exact abs_log_one_add_sub_le_sq (by dsimp [u]; linarith)
        _ ≤ 24 * ε := by rw [mul_div_cancel₀ _ hn_pos.ne']; linarith
    rw [show m₀ ^ n * Real.exp (-(t ^ 2 / 2)) = Real.exp ((n : ℝ) * Real.log m₀ - t ^ 2 / 2) by
      rw [sub_eq_add_neg, Real.exp_add, exp_natCast_mul, Real.exp_log hm0_pos]]
    exact (Real.abs_exp_sub_one_le (hlog_diff.trans (by linarith))).trans (by linarith)
  have hm0_pow_le : m₀ ^ n ≤ 2 * Real.exp (t ^ 2 / 2) :=
    calc m₀ ^ n = (m₀ ^ n * Real.exp (-(t ^ 2 / 2))) * Real.exp (t ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 2 * Real.exp (t ^ 2 / 2) := by gcongr; linarith [(abs_le.mp hm0_pow_diff).2]
  exact ⟨hm0_sub1, hm0_sub1_8, hm0_ge, hm0_pow_diff, hm0_pow_le⟩

private lemma esscher_tilted_mean {μbar : Measure ℝ} [IsProbabilityMeasure μbar]
    {n : ℕ} {δ t γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 4 < t) (hn : 1 ≤ n)
    (hae : ∀ᵐ x ∂μbar, |x| ≤ t / 4) (hm1 : |∫ x : ℝ, x ∂μbar| ≤ γ / (n : ℝ))
    (hm2 : |∫ x : ℝ, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ γ / (n : ℝ))
    (hmr : ∫ x : ℝ, |x| ^ (2 + δ) ∂μbar ≤ γ / (n : ℝ))
    (hγ_pos : 0 < γ) (hγ_inv_n : (n : ℝ)⁻¹ ≤ γ)
    (hγ_lt : γ < (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4)))
    (hm0_sub1 : |∫ x : ℝ, Real.exp (t * x) ∂μbar - 1| ≤
      t ^ 2 / (2 * (n : ℝ)) + 7 * (Real.exp (t ^ 2 / 4) * γ) / (n : ℝ))
    (hm0_ge : 1 / 2 ≤ ∫ x : ℝ, Real.exp (t * x) ∂μbar) :
    let m₀ : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μbar
    let μtilde : Measure ℝ := μbar.withDensity fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)
    |(n : ℝ) * (∫ x : ℝ, x ∂μtilde) - t| ≤ 28 * (Real.exp (t ^ 2 / 4) * γ) := by
  intro m₀ μtilde
  obtain ⟨hε_pos, hε_lt, hγ_le_ε, ht4_div_n, _, ht2_γ⟩ :=
    esscher_scale_bounds ht hn hγ_pos hγ_inv_n hγ_lt
  let ε : ℝ := Real.exp (t ^ 2 / 4) * γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have hm0_pos : 0 < m₀ := by linarith
  have hm0_inv_le : m₀⁻¹ ≤ 2 :=
    (inv_le_comm₀ hm0_pos zero_lt_two).mpr (by simpa only [one_div] using hm0_ge)
  have hm0_mu1 : |m₀ * (∫ x : ℝ, x ∂μtilde) - t / (n : ℝ)| ≤ 6 * ε / (n : ℝ) := by
    have hmul : m₀ * (∫ x : ℝ, x ∂μtilde) = ∫ x, x * Real.exp (t * x) ∂μbar := by
      dsimp [μtilde]; rw [integral_esscherTilt_eq hm0_pos, mul_div_cancel₀ _ hm0_pos.ne']
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hi1 := integrable_of_continuous_of_ae_abs_le hae (f := fun x ↦ x * Real.exp (t * x))
      (by fun_prop)
    have hi2 := integrable_of_continuous_of_ae_abs_le hae (f := fun x ↦ x * (1 + t * x))
      (by fun_prop)
    have hx1 := integrable_of_continuous_of_ae_abs_le hae (f := fun x : ℝ ↦ x) continuous_id
    have hx2 := integrable_of_continuous_of_ae_abs_le hae (continuous_pow 2)
    have hsub : ∫ x, x * (Real.exp (t * x) - (1 + t * x)) ∂μbar =
        (∫ x, x * Real.exp (t * x) ∂μbar) - ∫ x, x * (1 + t * x) ∂μbar := by
      rw [← integral_sub hi1 hi2]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hlin : ∫ x, x * (1 + t * x) ∂μbar = (∫ x, x ∂μbar) + t * (∫ x, x ^ 2 ∂μbar) := by
      rw [show (fun x : ℝ ↦ x * (1 + t * x)) = fun x ↦ x + t * x ^ 2 by ext x; ring,
        integral_add hx1 (hx2.const_mul t), integral_const_mul]
    have hb1 : |∫ x, x ∂μbar| ≤ ε / (n : ℝ) := hm1.trans (by gcongr)
    have hb2 : |t * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ))| ≤ 4 * ε / (n : ℝ) := by
      rw [abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul (by nlinarith : t ≤ t ^ 2) hm2 (abs_nonneg _) (by positivity)).trans
        (by rw [← mul_div_assoc]; gcongr)
    have hb3 : |∫ x, x * (Real.exp (t * x) - (1 + t * x)) ∂μbar| ≤ ε / (n : ℝ) := by
      have h := abs_integral_le_of_ae_rpow_bound hae hδ0.le
        (fun x hx ↦ abs_mul_exp_sub_linear_le ht_pos (by linarith) hx hδ0.le hδ1)
      have hy1d : 1 ≤ (t / 4) ^ (1 + δ) := Real.one_le_rpow (by linarith) (by linarith)
      rw [show t * (t / 4) = t ^ 2 / 4 by ring] at h
      exact (h.trans (by gcongr : _ ≤ (Real.exp (t ^ 2 / 4) / 1) * (γ / (n : ℝ)))).trans_eq
        (by dsimp [ε]; ring)
    rw [show m₀ * (∫ x : ℝ, x ∂μtilde) - t / (n : ℝ) =
      (∫ x, x ∂μbar) + t * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)) +
        ∫ x, x * (Real.exp (t * x) - (1 + t * x)) ∂μbar by rw [hmul, hsub, hlin]; ring]
    have htri := (abs_add_le ((∫ x, x ∂μbar) + t * (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)))
      (∫ x, x * (Real.exp (t * x) - (1 + t * x)) ∂μbar)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show ε / (n : ℝ) + 4 * ε / (n : ℝ) + ε / (n : ℝ) = 6 * ε / (n : ℝ) by ring]
  have hm0_M : |m₀ * ((n : ℝ) * ∫ x : ℝ, x ∂μtilde) - t| ≤ 6 * ε := by
    rw [show m₀ * ((n : ℝ) * ∫ x : ℝ, x ∂μtilde) - t =
      (n : ℝ) * (m₀ * (∫ x : ℝ, x ∂μtilde) - t / (n : ℝ))
      by field_simp [hn_pos.ne'], abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left hm0_mu1 hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
  have hm0_t : |(m₀ - 1) * t| ≤ 8 * ε := by
    rw [abs_mul, abs_of_pos ht_pos]
    have ht3_n : t ^ 3 / (2 * (n : ℝ)) ≤ 4 * ε := by
      have h43 : 4 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg ht_pos.le 3]
      linarith [show 8 * (t ^ 3 / (2 * (n : ℝ))) ≤ t ^ 4 / (n : ℝ) by
        rw [show 8 * (t ^ 3 / (2 * (n : ℝ))) = (4 * t ^ 3) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right h43 hn_pos.le]
    have ht_n : t / (n : ℝ) ≤ 1 / 2 := by
      have h64 : 64 * t ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t - 4)]
      linarith [show 64 * (t / (n : ℝ)) ≤ t ^ 4 / (n : ℝ) by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h64 hn_pos.le]
    calc |m₀ - 1| * t ≤ (t ^ 2 / (2 * (n : ℝ)) + 7 * ε / (n : ℝ)) * t := by gcongr
      _ = t ^ 3 / (2 * (n : ℝ)) + 7 * ε * (t / (n : ℝ)) := by ring
      _ ≤ 4 * ε + 7 * ε * (1 / 2) := by gcongr
      _ ≤ 8 * ε := by linarith
  rw [show (n : ℝ) * (∫ x : ℝ, x ∂μtilde) - t =
    m₀⁻¹ * ((m₀ * ((n : ℝ) * ∫ x : ℝ, x ∂μtilde) - t) - (m₀ - 1) * t) by
      field_simp [hm0_pos.ne']; ring, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
  exact (mul_le_mul hm0_inv_le (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans (by linarith)

private lemma esscher_tilted_var_rpow {μbar : Measure ℝ} [IsProbabilityMeasure μbar]
    {n : ℕ} {δ t γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 4 < t) (hn : 1 ≤ n)
    (hae : ∀ᵐ x ∂μbar, |x| ≤ t / 4) (hm2 : |∫ x : ℝ, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ γ / (n : ℝ))
    (hmr : ∫ x : ℝ, |x| ^ (2 + δ) ∂μbar ≤ γ / (n : ℝ))
    (hγ_pos : 0 < γ) (hγ_inv_n : (n : ℝ)⁻¹ ≤ γ)
    (hγ_lt : γ < (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4)))
    (hm0_sub1_8 : |∫ x : ℝ, Real.exp (t * x) ∂μbar - 1| ≤ 8 * (Real.exp (t ^ 2 / 4) * γ))
    (hm0_ge : 1 / 2 ≤ ∫ x : ℝ, Real.exp (t * x) ∂μbar)
    {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    (hμtilde : μtilde = μbar.withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (t * x) / ∫ u : ℝ, Real.exp (t * u) ∂μbar))
    (hM_diff : |(n : ℝ) * (∫ x : ℝ, x ∂μtilde) - t| ≤ 28 * (Real.exp (t ^ 2 / 4) * γ)) :
    let μ₁ : ℝ := ∫ x : ℝ, x ∂μtilde
    let ε : ℝ := Real.exp (t ^ 2 / 4) * γ
    |(n : ℝ) * (∫ x : ℝ, x ^ 2 ∂μtilde - μ₁ ^ 2) - 1| ≤ 28 * ε ∧
      (n : ℝ) * ∫ x : ℝ, |x - μ₁| ^ (2 + δ) ∂μtilde ≤ 16 * ε := by
  intro μ₁ ε
  obtain ⟨hε_pos, hε_lt, hγ_le_ε, _, ht2_div_n, _⟩ :=
    esscher_scale_bounds ht hn hγ_pos hγ_inv_n hγ_lt
  let m₀ : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μbar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have hm0_pos : 0 < m₀ := by linarith
  have hm0_inv_le : m₀⁻¹ ≤ 2 :=
    (inv_le_comm₀ hm0_pos zero_lt_two).mpr (by simpa only [one_div] using hm0_ge)
  have hae_t : ∀ᵐ x ∂μtilde, |x| ≤ t / 4 := hμtilde ▸ (withDensity_absolutelyContinuous _ _) hae
  have hV_diff : |(n : ℝ) * (∫ x : ℝ, x ^ 2 ∂μtilde - μ₁ ^ 2) - 1| ≤ 28 * ε := by
    have hm0_m2 : |m₀ * ∫ x, x ^ 2 ∂μtilde - 1 / (n : ℝ)| ≤ 2 * ε / (n : ℝ) := by
      have hmul : m₀ * ∫ x, x ^ 2 ∂μtilde = ∫ x, x ^ 2 * Real.exp (t * x) ∂μbar := by
        rw [hμtilde, integral_esscherTilt_eq hm0_pos, mul_div_cancel₀ _ hm0_pos.ne']
        exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      have hi1 := integrable_of_continuous_of_ae_abs_le hae (f := fun x ↦ x ^ 2 * Real.exp (t * x))
        (by fun_prop)
      have hi2 := integrable_of_continuous_of_ae_abs_le hae (continuous_pow 2)
      have hsub : ∫ x, x ^ 2 * (Real.exp (t * x) - 1) ∂μbar =
          (∫ x, x ^ 2 * Real.exp (t * x) ∂μbar) - ∫ x, x ^ 2 ∂μbar := by
        rw [← integral_sub hi1 hi2]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hb1 : |∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ ε / (n : ℝ) := hm2.trans (by gcongr)
      have hb2 : |∫ x, x ^ 2 * (Real.exp (t * x) - 1) ∂μbar| ≤ ε / (n : ℝ) := by
        have h := abs_integral_le_of_ae_rpow_bound hae hδ0.le
          (f := fun x : ℝ ↦ x ^ 2 * (Real.exp (t * x) - 1)) fun x hx ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
            exact sq_mul_abs_exp_sub_one_le ht_pos (by linarith) hx hδ0.le hδ1
        have hyd : 1 ≤ (t / 4) ^ δ := Real.one_le_rpow (by linarith) hδ0.le
        rw [show t * (t / 4) = t ^ 2 / 4 by ring] at h
        exact (h.trans (by gcongr : _ ≤ (Real.exp (t ^ 2 / 4) / 1) * (γ / (n : ℝ)))).trans_eq
          (by dsimp [ε]; ring)
      rw [show m₀ * ∫ x, x ^ 2 ∂μtilde - 1 / (n : ℝ) =
        (∫ x, x ^ 2 ∂μbar - 1 / (n : ℝ)) + ∫ x, x ^ 2 * (Real.exp (t * x) - 1) ∂μbar by
          rw [hmul, hsub]; ring]
      exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)
    have hnm2 : |(n : ℝ) * (∫ x, x ^ 2 ∂μtilde) - 1| ≤ 20 * ε := by
      have hm0_nm2 : |m₀ * ((n : ℝ) * ∫ x, x ^ 2 ∂μtilde) - 1| ≤ 2 * ε := by
        rw [show m₀ * ((n : ℝ) * ∫ x, x ^ 2 ∂μtilde) - 1 =
          (n : ℝ) * (m₀ * ∫ x, x ^ 2 ∂μtilde - 1 / (n : ℝ)) by field_simp [hn_pos.ne'],
          abs_mul, abs_of_pos hn_pos]
        exact (mul_le_mul_of_nonneg_left hm0_m2 hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
      rw [show (n : ℝ) * ∫ x, x ^ 2 ∂μtilde - 1 =
        m₀⁻¹ * ((m₀ * ((n : ℝ) * ∫ x, x ^ 2 ∂μtilde) - 1) - (m₀ - 1)) by
          field_simp [hm0_pos.ne']; ring, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
      exact (mul_le_mul hm0_inv_le (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hMsq : (n : ℝ) * μ₁ ^ 2 ≤ 8 * ε := by
      have hM_le : |(n : ℝ) * μ₁| ≤ 2 * t := by
        have h := abs_le.mp hM_diff; rw [abs_le]; constructor <;> linarith
      rw [show (n : ℝ) * μ₁ ^ 2 = ((n : ℝ) * μ₁) ^ 2 / (n : ℝ) by field_simp [hn_pos.ne'], ← sq_abs]
      calc |(n : ℝ) * μ₁| ^ 2 / (n : ℝ) ≤ (2 * t) ^ 2 / (n : ℝ) := by gcongr
        _ = 4 * (t ^ 2 / (n : ℝ)) := by ring
        _ ≤ 8 * ε := by linarith
    rw [show (n : ℝ) * (∫ x : ℝ, x ^ 2 ∂μtilde - μ₁ ^ 2) - 1 =
      ((n : ℝ) * ∫ x, x ^ 2 ∂μtilde - 1) - (n : ℝ) * μ₁ ^ 2 by ring]
    calc |((n : ℝ) * ∫ x, x ^ 2 ∂μtilde - 1) - (n : ℝ) * μ₁ ^ 2|
        ≤ |(n : ℝ) * ∫ x, x ^ 2 ∂μtilde - 1| + |(n : ℝ) * μ₁ ^ 2| := abs_sub _ _
      _ = |(n : ℝ) * ∫ x, x ^ 2 ∂μtilde - 1| + (n : ℝ) * μ₁ ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg _))]
      _ ≤ 28 * ε := by linarith
  have htilde_rpow_c : (n : ℝ) * ∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde ≤ 16 * ε := by
    have hraw : (n : ℝ) * ∫ x, |x| ^ (2 + δ) ∂μtilde ≤ 2 * ε := by
      rw [hμtilde, integral_esscherTilt_eq hm0_pos]
      have hle : ∫ x, Real.exp (t * x) * |x| ^ (2 + δ) ∂μbar ≤
          Real.exp (t ^ 2 / 4) * ∫ x, |x| ^ (2 + δ) ∂μbar := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (integrable_of_continuous_of_ae_abs_le hae
            ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).mul
              (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ))))
          (integrable_of_continuous_of_ae_abs_le hae
            (continuous_const.mul (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ))))
          (hae.mono fun x hx ↦ ?_)
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          rw [show t ^ 2 / 4 = t * (t / 4) by ring]
          exact mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) ht_pos.le))
          (Real.rpow_nonneg (abs_nonneg x) _)
      calc (n : ℝ) * ((∫ x, Real.exp (t * x) * |x| ^ (2 + δ) ∂μbar) / m₀)
          = (n : ℝ) * m₀⁻¹ * ∫ x, Real.exp (t * x) * |x| ^ (2 + δ) ∂μbar := by ring
        _ ≤ (n : ℝ) * 2 * (Real.exp (t ^ 2 / 4) * (γ / (n : ℝ))) := by
            gcongr; exact hle.trans (mul_le_mul_of_nonneg_left hmr (Real.exp_pos _).le)
        _ = 2 * ε := by dsimp [ε]; field_simp [hn_pos.ne']
    have hr_int := integrable_of_continuous_of_ae_abs_le hae_t
      (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ))
    have hc_int := integrable_of_continuous_of_ae_abs_le hae_t (f := fun x : ℝ ↦ |x - μ₁| ^ (2 + δ))
      ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have hadd : Integrable (fun x : ℝ ↦ |x| ^ (2 + δ) + |μ₁| ^ (2 + δ)) μtilde :=
      hr_int.add (integrable_const _)
    have hle : ∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde ≤
        4 * (∫ x, |x| ^ (2 + δ) ∂μtilde + |μ₁| ^ (2 + δ)) :=
      (integral_mono hc_int (hadd.const_mul 4)
        (fun x ↦ abs_sub_rpow_le_four_mul_add hδ0.le hδ1 x μ₁)).trans_eq
        (by rw [integral_const_mul, integral_add hr_int (integrable_const _),
          integral_const, probReal_univ, one_smul])
    have hmu1 := abs_integral_rpow_le hδ0.le hr_int
    calc (n : ℝ) * ∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde
        ≤ (n : ℝ) * (8 * ∫ x, |x| ^ (2 + δ) ∂μtilde) := by gcongr; linarith
      _ ≤ 16 * ε := by linarith
  exact ⟨hV_diff, htilde_rpow_c⟩

private lemma esscher_tilted_cdf_diff {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    {n : ℕ} {δ t ε y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 1000) (hae : ∀ᵐ x ∂μtilde, |x| ≤ y)
    (hM_diff : |(n : ℝ) * (∫ x : ℝ, x ∂μtilde) - t| ≤ 28 * ε)
    (hV_diff : |(n : ℝ) * (∫ x : ℝ, x ^ 2 ∂μtilde - (∫ x : ℝ, x ∂μtilde) ^ 2) - 1| ≤ 28 * ε)
    (hrpow_c : (n : ℝ) * ∫ x : ℝ, |x - ∫ u : ℝ, u ∂μtilde| ^ (2 + δ) ∂μtilde ≤ 16 * ε) (s : ℝ) :
    |cdf ((Measure.infinitePi fun _ : ℕ ↦ μtilde).map fun ω ↦ ∑ j ∈ Finset.range n, ω j) s -
      cdf (gaussianReal t 1) s| ≤ 6312 * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μ₁ : ℝ := ∫ x : ℝ, x ∂μtilde
  let Mtilde : ℝ := (n : ℝ) * μ₁
  let Vtilde : ℝ := (n : ℝ) * (∫ x : ℝ, x ^ 2 ∂μtilde - μ₁ ^ 2)
  have hV_lo : 1 / 2 ≤ Vtilde := by linarith [(abs_le.mp hV_diff).1]
  have hV_hi : Vtilde ≤ 2 := by linarith [(abs_le.mp hV_diff).2]
  have hV_pos : 0 < Vtilde := by linarith
  have hsqrtV_pos : 0 < √Vtilde := Real.sqrt_pos.mpr hV_pos
  have hsqrtV_ge : 1 / 2 ≤ √Vtilde :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hsqrtV_le : √Vtilde ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))
  have hinv_ge : 1 / 2 ≤ (√Vtilde)⁻¹ := (le_inv_comm₀ (by norm_num) hsqrtV_pos).mpr (by linarith)
  have hinv_le : (√Vtilde)⁻¹ ≤ 2 :=
    (inv_le_comm₀ hsqrtV_pos zero_lt_two).mpr (by simpa only [one_div] using hsqrtV_ge)
  have hinv_diff : |(√Vtilde)⁻¹ - 1| ≤ 28 * ε := by
    have hid : (√Vtilde)⁻¹ - 1 = (1 - Vtilde) / (√Vtilde * (1 + √Vtilde)) := by
      field_simp [hsqrtV_pos.ne', (by linarith : 1 + √Vtilde ≠ 0)]
      nlinarith [Real.sq_sqrt hV_pos.le]
    rw [hid, abs_div, abs_of_pos (mul_pos hsqrtV_pos (by linarith)), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (by nlinarith [Real.sq_sqrt hV_pos.le])).trans hV_diff
  let Ptilde : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μtilde
  let ξtilde : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let Wtilde : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, ξtilde j ω
  have hmp (j : ℕ) : MeasurePreserving (ξtilde j) Ptilde μtilde :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μtilde) j
  have hind : iIndepFun ξtilde Ptilde :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μtilde) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (ξtilde j) (ξtilde 0) Ptilde Ptilde :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hξt_int : Integrable (fun ω ↦ |ξtilde 0 ω| ^ (2 + δ)) Ptilde :=
    (integrable_map_measure (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
      ((hmp 0).map_eq ▸ integrable_of_continuous_of_ae_abs_le hae
        (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)))
  have hξt_mean : Ptilde[ξtilde 0] = μ₁ := by
    have h := integral_map (μ := Ptilde) (φ := ξtilde 0) (measurable_pi_apply 0).aemeasurable
      (f := id) aestronglyMeasurable_id
    rw [(hmp 0).map_eq] at h; exact h.symm
  have hξt_var_eq : Var[ξtilde 0; Ptilde] = ∫ x : ℝ, x ^ 2 ∂μtilde - μ₁ ^ 2 := by
    have hmem : MemLp (ξtilde 0) 2 Ptilde :=
      (memLp_two_iff_integrable_sq (measurable_pi_apply 0).aestronglyMeasurable).mpr <|
        (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
          (measurable_pi_apply 0).aemeasurable).mp
          ((hmp 0).map_eq ▸ integrable_of_continuous_of_ae_abs_le hae (continuous_pow 2))
    rw [variance_eq_sub hmem, hξt_mean]
    have h2 := integral_map (μ := Ptilde) (φ := ξtilde 0) (measurable_pi_apply 0).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    rw [(hmp 0).map_eq] at h2; rw [h2]; rfl
  have hξt_var_pos : 0 < Var[ξtilde 0; Ptilde] := by
    rw [hξt_var_eq]; exact pos_of_mul_pos_right hV_pos hn_pos.le
  have hsqrt_prod : √Var[ξtilde 0; Ptilde] * √(n : ℝ) = √Vtilde := by
    rw [← Real.sqrt_mul (variance_nonneg _ _), hξt_var_eq, mul_comm]
  have hξt_rpow_eq : ∫ ω, |ξtilde 0 ω - Ptilde[ξtilde 0]| ^ (2 + δ) ∂Ptilde =
      ∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde := by
    rw [hξt_mean]
    have h := integral_map (μ := Ptilde) (φ := ξtilde 0) (measurable_pi_apply 0).aemeasurable
      (f := fun x : ℝ ↦ |x - μ₁| ^ (2 + δ))
      ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
    rw [(hmp 0).map_eq] at h; exact h.symm
  have hkp_rhs_le : 96 * (∫ ω, |ξtilde 0 ω - Ptilde[ξtilde 0]| ^ (2 + δ) ∂Ptilde) /
      ((√Var[ξtilde 0; Ptilde]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) ≤ 6144 * ε := by
    have hdenom_eq : (√Var[ξtilde 0; Ptilde]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) =
        (√Vtilde) ^ (2 + δ) / (n : ℝ) := by
      rw [← hsqrt_prod, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        sqrt_nat_rpow_two_add hn_pos]; field_simp [hn_pos.ne']
    have hsqrtV_rpow_ge : 1 / 4 ≤ (√Vtilde) ^ (2 + δ) := by
      have h1 : (√Vtilde) ^ (2 + δ) = Vtilde * (√Vtilde) ^ δ := by
        rw [Real.rpow_add hsqrtV_pos, Real.rpow_two, Real.sq_sqrt hV_pos.le]
      have h2 : (1 / 2 : ℝ) ≤ (√Vtilde) ^ δ :=
        ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hδ1)).trans
          (Real.rpow_le_rpow (by norm_num) hsqrtV_ge hδ0.le)
      rw [h1]; nlinarith
    rw [hξt_rpow_eq, hdenom_eq, div_div_eq_mul_div,
      show 96 * (∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde) * (n : ℝ) =
        96 * ((n : ℝ) * ∫ x, |x - μ₁| ^ (2 + δ) ∂μtilde) by ring]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow_c (by norm_num))
      (by norm_num) hsqrtV_rpow_ge).trans_eq (by ring)
  let z : ℝ := (s - Mtilde) / √Vtilde
  have hW_meas : Measurable Wtilde := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have : IsProbabilityMeasure (Ptilde.map Wtilde) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hcdf_nu : cdf (Ptilde.map Wtilde) s =
      Ptilde.real {ω | (√Var[ξtilde 0; Ptilde] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (ξtilde j ω - Ptilde[ξtilde 0]) ≤ z} := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hW_meas measurableSet_Iic,
      ← Measure.real]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsqrt_prod, hξt_mean,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change Wtilde ω ≤ s ↔ (√Vtilde)⁻¹ * (Wtilde ω - Mtilde) ≤ (s - Mtilde) / √Vtilde
    rw [div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hsqrtV_pos)]
    constructor <;> intro h <;> linarith
  have hkp_at : |cdf (Ptilde.map Wtilde) s - cdf (gaussianReal 0 1) z| ≤ 6144 * ε := by
    rw [hcdf_nu]
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |Ptilde.real {ω | (√Var[ξtilde 0; Ptilde] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (ξtilde j ω - Ptilde[ξtilde 0]) ≤ x} -
            cdf (gaussianReal 0 1) x|) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_measureReal_sub_cdf_le_one _ _ x⟩
    exact ((le_csSup hbdd ⟨z, rfl⟩).trans
      (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
        hδ0 hδ1 hind hident hξt_int hξt_var_pos hn)).trans hkp_rhs_le
  have haff : |cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (s - t)| ≤ 168 * ε := by
    rw [show z = (√Vtilde)⁻¹ * (s - t) + (t - Mtilde) / √Vtilde by
      dsimp [z]; field_simp [hsqrtV_pos.ne']; ring]
    calc |cdf (gaussianReal 0 1) ((√Vtilde)⁻¹ * (s - t) + (t - Mtilde) / √Vtilde) -
          cdf (gaussianReal 0 1) (s - t)|
        ≤ 4 * |(√Vtilde)⁻¹ - 1| + (√Vtilde)⁻¹ * |Mtilde - t| := by
          simpa [abs_div, abs_of_pos hsqrtV_pos, abs_sub_comm, div_eq_inv_mul] using
            abs_cdf_gaussianReal_affine_sub_le hinv_ge ((t - Mtilde) / √Vtilde) (s - t)
      _ ≤ 4 * (28 * ε) + 2 * (28 * ε) := by gcongr
      _ = 168 * ε := by ring
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one t one_ne_zero s]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one]
  linarith [abs_sub_le (cdf (Ptilde.map Wtilde) s) (cdf (gaussianReal 0 1) z)
    (cdf (gaussianReal 0 1) (s - t))]

/-- Esscher-tilting non-uniform Gaussian upper-tail approximation for sums of bounded i.i.d.
random variables: if `|barξ j ω| ≤ t / 4` with `t > 4`, near-centered mean and variance
`|E[barξ 0]| ≤ γ / n`, `|E[barξ 0 ^ 2] - n⁻¹| ≤ γ / n`, `(2 + δ)`-th moment `≤ γ / n`, and
`n⁻¹ ≤ γ < 10⁻³ * exp (-(t ^ 2 / 4))`, then
`|P.real {ω | t < ∑ j < n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)| ≤
  809600 * γ / (1 + t) ^ (2 + δ)`. -/
theorem abs_measureReal_Ioi_iid_sum_sub_gaussian_tail_le_of_esscher
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {barξ : ℕ → Ω → ℝ} {n : ℕ} {δ t γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 4 < t) (hn : 1 ≤ n)
    (hind : iIndepFun barξ P) (hident : ∀ j : ℕ, IdentDistrib (barξ j) (barξ 0) P P)
    (hbd : ∀ j ω, |barξ j ω| ≤ t / 4) (hmean : |∫ ω, barξ 0 ω ∂P| ≤ γ / (n : ℝ))
    (hsq_diff : |∫ ω, barξ 0 ω ^ 2 ∂P - 1 / (n : ℝ)| ≤ γ / (n : ℝ))
    (hrpow : ∫ ω, |barξ 0 ω| ^ (2 + δ) ∂P ≤ γ / (n : ℝ))
    (hγ_pos : 0 < γ) (hγ_inv_n : (n : ℝ)⁻¹ ≤ γ)
    (hγ_lt : γ < (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4))) :
    |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)| ≤
      809600 * γ / (1 + t) ^ (2 + δ) := by
  have ht_pos : 0 < t := by linarith
  let ε : ℝ := Real.exp (t ^ 2 / 4) * γ
  obtain ⟨hε_pos, hε_lt, _, _, _, _⟩ := esscher_scale_bounds ht hn hγ_pos hγ_inv_n hγ_lt
  let μbar : Measure ℝ := P.map (barξ 0)
  have : IsProbabilityMeasure μbar :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr ‹_›
  have hae_bar : ∀ᵐ x ∂μbar, |x| ≤ t / 4 := by
    rw [MeasureTheory.ae_map_iff (hident 0).aemeasurable_fst
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact ae_of_all _ (hbd 0)
  have hbar_m1 : |∫ x : ℝ, x ∂μbar| ≤ γ / (n : ℝ) := by
    rw [integral_map (hident 0).aemeasurable_fst (f := fun x : ℝ ↦ x)
      continuous_id.aestronglyMeasurable]; exact hmean
  have hbar_m2 : |∫ x : ℝ, x ^ 2 ∂μbar - 1 / (n : ℝ)| ≤ γ / (n : ℝ) := by
    rw [integral_map (hident 0).aemeasurable_fst (continuous_pow 2).aestronglyMeasurable]
    exact hsq_diff
  have hbar_mr : ∫ x : ℝ, |x| ^ (2 + δ) ∂μbar ≤ γ / (n : ℝ) := by
    rw [integral_map (hident 0).aemeasurable_fst
      (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)).aestronglyMeasurable]
    exact hrpow
  let m₀ : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μbar
  obtain ⟨hm0_sub1, hm0_sub1_8, hm0_ge, hm0_pow_diff, hm0_pow_le⟩ :=
    esscher_m0_bounds hδ0 hδ1 ht hn hae_bar hbar_m1 hbar_m2 hbar_mr hγ_pos hγ_inv_n hγ_lt
  have hm0_pos : 0 < m₀ := by linarith
  let μtilde : Measure ℝ := μbar.withDensity fun x ↦ ENNReal.ofReal (Real.exp (t * x) / m₀)
  have : IsProbabilityMeasure μtilde := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_of_ae_abs_le hae_bar (f := fun x ↦ Real.exp (t * x) / m₀)
          (by fun_prop)) (ae_of_all _ fun _ ↦ by positivity),
      integral_div, div_self hm0_pos.ne', ENNReal.ofReal_one]
  have hM_diff := esscher_tilted_mean hδ0 hδ1 ht hn hae_bar hbar_m1 hbar_m2 hbar_mr hγ_pos
    hγ_inv_n hγ_lt hm0_sub1 hm0_ge
  obtain ⟨hV_diff, hrpow_c⟩ := esscher_tilted_var_rpow hδ0 hδ1 ht hn hae_bar hbar_m2 hbar_mr
    hγ_pos hγ_inv_n hγ_lt hm0_sub1_8 hm0_ge rfl hM_diff
  let ν : Measure ℝ :=
    (Measure.infinitePi fun _ : ℕ ↦ μtilde).map fun ω ↦ ∑ j ∈ Finset.range n, ω j
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).aemeasurable).mpr inferInstance
  have hcdf_diff (s : ℝ) : |cdf ν s - cdf (gaussianReal t 1) s| ≤ 6312 * ε :=
    esscher_tilted_cdf_diff hδ0 hδ1 hn hε_pos hε_lt ((withDensity_absolutelyContinuous _ _) hae_bar)
      hM_diff hV_diff hrpow_c s
  let Iν : ℝ := ∫ s in Set.Ioi t, t * Real.exp (-t * s) * (cdf ν s - cdf ν t)
  let IG : ℝ := ∫ s in Set.Ioi t, t * Real.exp (-t * s) *
    (cdf (gaussianReal t 1) s - cdf (gaussianReal t 1) t)
  have hdiff_split : P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} -
      (1 - cdf (gaussianReal 0 1) t) =
      m₀ ^ n * (Iν - IG) +
        (m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1) * (1 - cdf (gaussianReal 0 1) t) := by
    have htilted : P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} = m₀ ^ n * Iν := by
      rw [measureReal_Ioi_sum_eq_esscher_tilted hind hident hm0_pos rfl,
        integral_Ioi_exp_neg_eq_cdf ht_pos]
    have hgauss_ibp : 1 - cdf (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) * IG := by
      rw [← exp_half_sq_mul_integral_Ioi_gaussianReal_eq t, integral_Ioi_exp_neg_eq_cdf ht_pos]
    rw [htilted, hgauss_ibp]
    have hcancel : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -m₀ ^ n * IG * hcancel
  have hε_exp : ε * Real.exp (-(t ^ 2 / 2)) ≤ 32 * γ / (1 + t) ^ (2 + δ) := by
    rw [show ε * Real.exp (-(t ^ 2 / 2)) = γ * Real.exp (-(t ^ 2 / 4)) by
      dsimp [ε]; rw [mul_comm (Real.exp (t ^ 2 / 4)), mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact (mul_le_mul_of_nonneg_left (exp_neg_quarter_le_div ht_pos.le hδ1) hγ_pos.le).trans_eq
      (by ring)
  have hI_diff : |Iν - IG| ≤ 12624 * ε * Real.exp (-(t ^ 2)) := by
    rw [show Iν - IG = ∫ s in Set.Ioi t, t * Real.exp (-t * s) *
        ((cdf ν s - cdf ν t) - (cdf (gaussianReal t 1) s - cdf (gaussianReal t 1) t)) by
      dsimp [Iν, IG]
      rw [← integral_sub (integrableOn_Ioi_exp_neg_mul_cdf_sub ν ht_pos)
        (integrableOn_Ioi_exp_neg_mul_cdf_sub (gaussianReal t 1) ht_pos)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]
    calc |∫ s in Set.Ioi t, t * Real.exp (-t * s) * ((cdf ν s - cdf ν t) -
          (cdf (gaussianReal t 1) s - cdf (gaussianReal t 1) t))|
        ≤ ∫ s in Set.Ioi t, (12624 * ε) * (t * Real.exp (-t * s)) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le
            ((integrableOn_Ioi_mul_exp_neg ht_pos t).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * Real.exp (-t * s))]
          have htri : |(cdf ν s - cdf ν t) -
              (cdf (gaussianReal t 1) s - cdf (gaussianReal t 1) t)| ≤ 12624 * ε := by
            rw [show (cdf ν s - cdf ν t) - (cdf (gaussianReal t 1) s - cdf (gaussianReal t 1) t) =
              (cdf ν s - cdf (gaussianReal t 1) s) - (cdf ν t - cdf (gaussianReal t 1) t) by ring]
            linarith [abs_sub (cdf ν s - cdf (gaussianReal t 1) s)
              (cdf ν t - cdf (gaussianReal t 1) t), hcdf_diff s, hcdf_diff t]
          exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
      _ = 12624 * ε * Real.exp (-(t ^ 2)) := by
          rw [integral_const_mul, integral_Ioi_mul_exp_neg ht_pos t]; congr 2; ring
  have hterm1 : |m₀ ^ n * (Iν - IG)| ≤ 807936 * γ / (1 + t) ^ (2 + δ) := by
    rw [abs_mul, abs_of_pos (pow_pos hm0_pos n)]
    calc m₀ ^ n * |Iν - IG|
        ≤ (2 * Real.exp (t ^ 2 / 2)) * (12624 * ε * Real.exp (-(t ^ 2))) := by gcongr
      _ = 25248 * (ε * Real.exp (-(t ^ 2 / 2))) := by
          have hexp : Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2)) = Real.exp (-(t ^ 2 / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination 25248 * ε * hexp
      _ ≤ 25248 * (32 * γ / (1 + t) ^ (2 + δ)) := by gcongr
      _ = 807936 * γ / (1 + t) ^ (2 + δ) := by ring
  have hterm2 : |(m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1) * (1 - cdf (gaussianReal 0 1) t)| ≤
      1536 * γ / (1 + t) ^ (2 + δ) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _))]
    calc |m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1| * (1 - cdf (gaussianReal 0 1) t)
        ≤ 48 * (ε * Real.exp (-(t ^ 2 / 2))) :=
          (mul_le_mul hm0_pow_diff (one_sub_cdf_gaussianReal_le_exp ht_pos.le)
            (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)) (by positivity)).trans_eq (by ring)
      _ ≤ 48 * (32 * γ / (1 + t) ^ (2 + δ)) := by gcongr
      _ = 1536 * γ / (1 + t) ^ (2 + δ) := by ring
  rw [hdiff_split]
  have hsum : 807936 * γ / (1 + t) ^ (2 + δ) + 1536 * γ / (1 + t) ^ (2 + δ) ≤
      809600 * γ / (1 + t) ^ (2 + δ) := by
    rw [show 807936 * γ / (1 + t) ^ (2 + δ) + 1536 * γ / (1 + t) ^ (2 + δ) =
      809472 * γ / (1 + t) ^ (2 + δ) by ring]
    gcongr; norm_num
  linarith [abs_add_le (m₀ ^ n * (Iν - IG))
    ((m₀ ^ n * Real.exp (-(t ^ 2 / 2)) - 1) * (1 - cdf (gaussianReal 0 1) t))]

end ProbabilityTheory
