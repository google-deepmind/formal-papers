module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dyadic Lambert Series, Invariant Strip Core, and Boundary Sharpness

This module develops the complex-analytic properties of the dyadic Lambert series
$L_2(u) = \sum_{p \ge 0} \frac{u^{2^{p+1}}}{1 - u^{2^{p+1}}}$ and its exponential substitution
$H_2(w) = L_2(e^{-w})$ on the open right half-plane, including the exact $2$-adic valuation power
series expansion, local uniform summability and holomorphicity, the doubling functional equation,
non-sectorial blow-up along approaches tangential to the imaginary axis, and the scale-invariant
core $P(2w) = P(w)$ whose strip substitution $g(z) = P(e^{z \log 2})$ has exponentially decaying
Fourier coefficients.

## Main declarations

- `Combinatorics.Analytic.dyadicLambertSeries`,
  `Combinatorics.Analytic.dyadicLambertSeries_def`,
  `Combinatorics.Analytic.dyadicLambertSeries_zero`,
  `Combinatorics.Analytic.dyadicHarmonicSum`,
  `Combinatorics.Analytic.dyadicHarmonicSum_def`,
  `Combinatorics.Analytic.dyadicHarmonicSum_zero`.
- `Combinatorics.Analytic.norm_dyadicLambertTerm_le`,
  `Combinatorics.Analytic.summable_dyadicLambertTerm`,
  `Combinatorics.Analytic.hasSum_multiplicity_dyadicLambertSeries`,
  `Combinatorics.Analytic.differentiableOn_dyadicLambertSeries`,
  `Combinatorics.Analytic.differentiableOn_dyadicHarmonicSum`,
  `Combinatorics.Analytic.dyadicHarmonicSum_sub_two_mul`.
- `Combinatorics.Analytic.not_sectorial_bound_along_imaginary_approach`.
- `Combinatorics.Analytic.dyadicRemainderTail`,
  `Combinatorics.Analytic.norm_dyadicRemainderTail_le`,
  `Combinatorics.Analytic.differentiableOn_dyadicRemainderTail`,
  `Combinatorics.Analytic.dyadicPeriodicCore`,
  `Combinatorics.Analytic.dyadicPeriodicCore_def`,
  `Combinatorics.Analytic.differentiableOn_dyadicPeriodicCore`,
  `Combinatorics.Analytic.dyadicPeriodicCore_two_mul`,
  `Combinatorics.Analytic.dyadicStripFunc`,
  `Combinatorics.Analytic.dyadicStripFunc_def`,
  `Combinatorics.Analytic.differentiableOn_dyadicStripFunc`,
  `Combinatorics.Analytic.dyadicStripFunc_add_one`,
  `Combinatorics.Analytic.dyadicStripFourierCoeff`,
  `Combinatorics.Analytic.dyadicStripFourierCoeff_def`,
  `Combinatorics.Analytic.norm_dyadicStripFourierCoeff_le`.

## References

* Helmut Prodinger, *Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
  structures*, arXiv:2106.14782 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real Interval

namespace Combinatorics.Analytic

/-! ### Dyadic Lambert series, 2-adic valuation expansion, and functional equation -/

/-- Dyadic Lambert series $L_2(u) = \sum_{p=0}^{\infty} \frac{u^{2^{p+1}}}{1 - u^{2^{p+1}}}$. -/
noncomputable def dyadicLambertSeries (u : ℂ) : ℂ :=
  ∑' p : ℕ, u ^ (2 ^ (p + 1)) / (1 - u ^ (2 ^ (p + 1)))

/-- Definitional expansion of `dyadicLambertSeries`. -/
theorem dyadicLambertSeries_def (u : ℂ) :
    dyadicLambertSeries u = ∑' p : ℕ, u ^ (2 ^ (p + 1)) / (1 - u ^ (2 ^ (p + 1))) := by
  rfl

/-- Evaluation of `dyadicLambertSeries` at the origin. -/
@[simp]
theorem dyadicLambertSeries_zero : dyadicLambertSeries 0 = 0 := by
  rw [dyadicLambertSeries_def]
  simp [zero_pow (pow_ne_zero _ two_ne_zero)]

/-- Dyadic exponential harmonic sum $H_2(w) = L_2(e^{-w})$. -/
noncomputable def dyadicHarmonicSum (w : ℂ) : ℂ :=
  dyadicLambertSeries (Complex.exp (-w))

/-- Definitional expansion of `dyadicHarmonicSum`. -/
theorem dyadicHarmonicSum_def (w : ℂ) :
    dyadicHarmonicSum w = dyadicLambertSeries (Complex.exp (-w)) := by
  rfl

/-- Evaluation of `dyadicHarmonicSum` at `0` in terms of `dyadicLambertSeries 1`. -/
@[simp]
theorem dyadicHarmonicSum_zero : dyadicHarmonicSum 0 = dyadicLambertSeries 1 := by
  rw [dyadicHarmonicSum_def, neg_zero, Complex.exp_zero]

private lemma two_pow_succ_ge_add_two (p : ℕ) : p + 2 ≤ 2 ^ (p + 1) := by
  have h : p + 1 < 2 ^ (p + 1) := Nat.lt_two_pow_self
  omega

/-- Geometric upper bound on individual summands of `dyadicLambertSeries` on closed subdisks
`‖u‖ ≤ r < 1`. -/
theorem norm_dyadicLambertTerm_le {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ r) (p : ℕ) :
    ‖u ^ (2 ^ (p + 1)) / (1 - u ^ (2 ^ (p + 1)))‖ ≤ r ^ (p + 1) / (1 - r) := by
  have hpow_le : ‖u‖ ^ (2 ^ (p + 1)) ≤ r ^ (p + 1) := by
    calc ‖u‖ ^ (2 ^ (p + 1))
      _ ≤ r ^ (2 ^ (p + 1)) := pow_le_pow_left₀ (norm_nonneg u) hu _
      _ ≤ r ^ (p + 1) :=
          pow_le_pow_of_le_one hr0 hr1.le (by have := two_pow_succ_ge_add_two p; omega)
  have hr_pow_le : r ^ (p + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero p)
  have hden : 1 - r ≤ ‖1 - u ^ (2 ^ (p + 1))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (u ^ (2 ^ (p + 1)))
    rw [norm_one, norm_pow] at htri
    linarith
  rw [norm_div, norm_pow]
  exact div_le_div₀ (pow_nonneg hr0 _) hpow_le (by linarith) hden

/-- Summability of the defining series of `dyadicLambertSeries u` on `‖u‖ < 1`. -/
theorem summable_dyadicLambertTerm {u : ℂ} (hu : ‖u‖ < 1) :
    Summable fun p : ℕ ↦ u ^ (2 ^ (p + 1)) / (1 - u ^ (2 ^ (p + 1))) := by
  refine .of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left ‖u‖).div_const (1 - ‖u‖))
    fun p ↦ ?_
  simpa [pow_succ', mul_div_assoc] using
    norm_dyadicLambertTerm_le (norm_nonneg u) hu le_rfl p

/-- Holomorphicity of `dyadicLambertSeries` on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_dyadicLambertSeries :
    DifferentiableOn ℂ dyadicLambertSeries (Metric.ball 0 1) := by
  intro u₀ hu₀
  rw [Metric.mem_ball, dist_zero_right] at hu₀
  set r := (‖u₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hu₀_in : u₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hball_diff : DifferentiableOn ℂ dyadicLambertSeries (Metric.ball 0 r) := by
    have hmaj : Summable fun p : ℕ ↦ r ^ (p + 1) / (1 - r) :=
      (((summable_geometric_of_lt_one hr0 hr1).mul_left r).div_const (1 - r)).congr
        fun p ↦ by rw [pow_succ', mul_div_assoc]
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun p ↦ ?_) Metric.isOpen_ball (fun p u hu ↦ ?_)
    · refine DifferentiableOn.div (differentiableOn_id.pow _)
        (differentiableOn_const (1 : ℂ) |>.sub (differentiableOn_id.pow _)) fun u hu ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hu
      intro hsub
      have h1 : (1 : ℝ) = ‖u ^ (2 ^ (p + 1))‖ := by
        rw [← norm_one (α := ℂ), sub_eq_zero.mp hsub]
      rw [norm_pow] at h1
      have hlt : ‖u‖ ^ (2 ^ (p + 1)) < 1 :=
        pow_lt_one₀ (norm_nonneg u) (hu.trans hr1) (by positivity)
      linarith
    · rw [Metric.mem_ball, dist_zero_right] at hu
      exact norm_dyadicLambertTerm_le hr0 hr1 hu.le p
  exact (hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu₀_in)).differentiableWithinAt

/-- Holomorphicity of `dyadicHarmonicSum` on the open right half-plane `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_dyadicHarmonicSum :
    DifferentiableOn ℂ dyadicHarmonicSum {w : ℂ | 0 < w.re} := by
  refine differentiableOn_dyadicLambertSeries.comp
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
  have hw' : 0 < w.re := hw
  linarith

private def dyadicFiberEquiv : (Σ m : ℕ, Fin (multiplicity 2 (m + 1))) ≃ ℕ × ℕ where
  toFun x := (x.2.val, (x.1 + 1) / 2 ^ (x.2.val + 1) - 1)
  invFun y :=
    ⟨(y.2 + 1) * 2 ^ (y.1 + 1) - 1,
      ⟨y.1, by
        let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hpos : 0 < (y.2 + 1) * 2 ^ (y.1 + 1) := by positivity
        rw [Nat.sub_add_cancel hpos]
        have hle : y.1 + 1 ≤ multiplicity 2 ((y.2 + 1) * 2 ^ (y.1 + 1)) :=
          (multiplicity_dvd_iff_le hpos.ne').mp (dvd_mul_left _ _)
        omega⟩⟩
  left_inv := by
    rintro ⟨m, ⟨p, hp⟩⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ^ (p + 1) ∣ m + 1 :=
      (multiplicity_dvd_iff_le (Nat.add_one_ne_zero m)).mpr (by omega)
    have hq_pos : 0 < (m + 1) / 2 ^ (p + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) (by positivity)
    have hmul : ((m + 1) / 2 ^ (p + 1) - 1 + 1) * 2 ^ (p + 1) = m + 1 := by
      rw [Nat.sub_add_cancel hq_pos]
      exact Nat.div_mul_cancel hdvd
    have hm : ((m + 1) / 2 ^ (p + 1) - 1 + 1) * 2 ^ (p + 1) - 1 = m := by omega
    dsimp
    generalize_proofs pf
    revert pf
    rw [hm]
    intro _
    rfl
  right_inv := by
    rintro ⟨p, k⟩
    have hpos : 0 < (k + 1) * 2 ^ (p + 1) := by positivity
    ext
    · rfl
    · dsimp
      rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ (by positivity)]
      omega

/-- Power series expansion of `dyadicLambertSeries` in terms of the `2`-adic valuation:
for `‖u‖ < 1`, $\sum_{m=0}^{\infty} \nu_2(m + 1)\, u^{m + 1} = L_2(u)$. -/
theorem hasSum_multiplicity_dyadicLambertSeries {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun m : ℕ ↦ (multiplicity 2 (m + 1) : ℂ) * u ^ (m + 1)) (dyadicLambertSeries u) := by
  let f : ℕ × ℕ → ℂ := fun pk ↦ u ^ ((pk.2 + 1) * 2 ^ (pk.1 + 1))
  have hf_bound : ∀ pk : ℕ × ℕ, ‖f pk‖ ≤ ‖u‖ ^ pk.1 * ‖u‖ ^ pk.2 := by
    rintro ⟨p, k⟩
    have hexp : p + k ≤ (k + 1) * 2 ^ (p + 1) := by
      have h2 := two_pow_succ_ge_add_two p; nlinarith
    rw [← pow_add]
    simpa [f, norm_pow] using pow_le_pow_of_le_one (norm_nonneg u) hu.le hexp
  have hmaj : Summable fun pk : ℕ × ℕ ↦ ‖u‖ ^ pk.1 * ‖u‖ ^ pk.2 :=
    (summable_geometric_of_lt_one (norm_nonneg u) hu).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg u) hu)
      (fun _ ↦ pow_nonneg (norm_nonneg u) _) (fun _ ↦ pow_nonneg (norm_nonneg u) _)
  have hf_sum : Summable f := .of_norm_bounded hmaj hf_bound
  have htsum_prod : (∑' pk : ℕ × ℕ, f pk) = dyadicLambertSeries u := by
    rw [hf_sum.tsum_prod, dyadicLambertSeries]
    refine tsum_congr fun p ↦ ?_
    have hup : ‖u ^ (2 ^ (p + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu (by positivity)
    have hgeom := (hasSum_geometric_of_norm_lt_one hup).mul_left (u ^ (2 ^ (p + 1)))
    rw [div_eq_mul_inv, ← hgeom.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hcomp_sum : Summable fun x : Σ m : ℕ, Fin (multiplicity 2 (m + 1)) ↦
      f (dyadicFiberEquiv x) :=
    hf_sum.comp_injective dyadicFiberEquiv.injective
  have hfiber : ∀ x : Σ m : ℕ, Fin (multiplicity 2 (m + 1)),
      f (dyadicFiberEquiv x) = u ^ (x.1 + 1) := by
    rintro ⟨m, ⟨p, hp⟩⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ^ (p + 1) ∣ m + 1 :=
      (multiplicity_dvd_iff_le (Nat.add_one_ne_zero m)).mpr (by omega)
    have hq_pos : 0 < (m + 1) / 2 ^ (p + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) (by positivity)
    dsimp [f, dyadicFiberEquiv]
    rw [Nat.sub_add_cancel hq_pos, Nat.div_mul_cancel hdvd]
  have hsigma_eq : ∀ m : ℕ,
      (∑' j : Fin (multiplicity 2 (m + 1)), f (dyadicFiberEquiv ⟨m, j⟩)) =
        (multiplicity 2 (m + 1) : ℂ) * u ^ (m + 1) := by
    intro m; simp_rw [hfiber]; rw [tsum_fintype]; simp
  have hm_sum : Summable fun m : ℕ ↦
      ∑' j : Fin (multiplicity 2 (m + 1)), f (dyadicFiberEquiv ⟨m, j⟩) :=
    hcomp_sum.sigma
  have htsum_eq : (∑' m : ℕ, ∑' j : Fin (multiplicity 2 (m + 1)), f (dyadicFiberEquiv ⟨m, j⟩)) =
      dyadicLambertSeries u := by
    rw [← hcomp_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable),
      dyadicFiberEquiv.tsum_eq, htsum_prod]
  exact (htsum_eq ▸ hm_sum.hasSum).congr_fun fun m ↦ (hsigma_eq m).symm

/-- Exact doubling functional equation $H_2(w) - H_2(2w) = \frac{1}{e^{2w} - 1}$ for
$\mathrm{Re}(w) > 0$. -/
theorem dyadicHarmonicSum_sub_two_mul {w : ℂ} (hw : 0 < w.re) :
    dyadicHarmonicSum w - dyadicHarmonicSum (2 * w) = 1 / (Complex.exp (2 * w) - 1) := by
  have hu : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
  have hsum := summable_dyadicLambertTerm hu
  rw [dyadicHarmonicSum, dyadicHarmonicSum, dyadicLambertSeries, dyadicLambertSeries,
    hsum.tsum_eq_zero_add]
  have htail : (∑' p : ℕ,
      Complex.exp (-w) ^ (2 ^ (p + 1 + 1)) / (1 - Complex.exp (-w) ^ (2 ^ (p + 1 + 1)))) =
      ∑' p : ℕ,
        Complex.exp (-(2 * w)) ^ (2 ^ (p + 1)) / (1 - Complex.exp (-(2 * w)) ^ (2 ^ (p + 1))) := by
    refine tsum_congr fun p ↦ ?_
    have hexp : Complex.exp (-w) ^ (2 ^ (p + 2)) = Complex.exp (-(2 * w)) ^ (2 ^ (p + 1)) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hexp]
  rw [htail, add_sub_cancel_right]
  have h0 : Complex.exp (-w) ^ (2 ^ (0 + 1)) = Complex.exp (-(2 * w)) := by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  rw [h0, Complex.exp_neg (2 * w)]
  have hexp_ne : Complex.exp (2 * w) ≠ 0 := Complex.exp_ne_zero _
  have hexp_ne_one : Complex.exp (2 * w) - 1 ≠ 0 := by
    intro hsub
    have hnorm : ‖Complex.exp (2 * w)‖ = 1 := by rw [sub_eq_zero.mp hsub, norm_one]
    rw [Complex.norm_exp] at hnorm
    have hgt : 1 < Real.exp ((2 * w).re) := Real.one_lt_exp_iff.mpr (by simp; linarith)
    linarith
  have h1_sub : 1 - (Complex.exp (2 * w))⁻¹ ≠ 0 := by
    intro hsub
    apply hexp_ne_one
    have hmul := congrArg (Complex.exp (2 * w) * ·) hsub
    rw [mul_sub, mul_one, mul_inv_cancel₀ hexp_ne, mul_zero] at hmul
    exact hmul
  field_simp

/-! ### Non-sectorial boundary blow-up -/

private noncomputable def boundaryWitnessSeq (m : ℕ) : ℂ :=
  ⟨1 / (8 : ℝ) ^ m, 2 * Real.pi / (2 : ℝ) ^ m⟩

/-- Sectorial sharpness on the right half-plane: `‖w * dyadicHarmonicSum w‖` is unbounded on
`{w : ℂ | 0 < w.re ∧ ‖w‖ ≤ δ}` for every `δ > 0`. -/
private lemma boundaryWitness_prefix_norm_le {m : ℕ} (hm_ge : 2 ≤ m) :
    ‖∑ p ∈ Finset.range (m - 1),
      Complex.exp (-boundaryWitnessSeq m) ^ (2 ^ (p + 1)) /
        (1 - Complex.exp (-boundaryWitnessSeq m) ^ (2 ^ (p + 1)))‖ ≤
      (m : ℝ) * (2 : ℝ) ^ m := by
  set w := boundaryWitnessSeq m
  have hw_decomp : w =
      ((1 / (8 : ℝ) ^ m : ℝ) : ℂ) + ((2 * Real.pi / (2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I :=
    (Complex.re_add_im w).symm
  let term : ℕ → ℂ := fun p ↦
    Complex.exp (-w) ^ (2 ^ (p + 1)) / (1 - Complex.exp (-w) ^ (2 ^ (p + 1)))
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ p ∈ Finset.range (m - 1), ‖term p‖ ≤ (2 : ℝ) ^ (m - 1) := by
    intro p hp
    rw [Finset.mem_range] at hp
    dsimp [term]; rw [← Complex.exp_natCast_mul]
    set r := (2 : ℝ) ^ (p + 1) / (8 : ℝ) ^ m
    set θ := (2 : ℝ) ^ (p + 1) * (2 * Real.pi / (2 : ℝ) ^ m)
    have hz_eq : Complex.exp ((2 ^ (p + 1) : ℕ) * (-w)) =
        ((Real.exp (-r) : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      have harg : ((2 ^ (p + 1) : ℕ) : ℂ) * (-w) =
          ((-r : ℝ) : ℂ) + (((-θ : ℝ) : ℂ) * Complex.I) := by
        rw [hw_decomp]; dsimp [r, θ]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.ofReal_exp]
    rw [hz_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 2 := by
      dsimp [r]
      have hp_le : (2 : ℝ) ^ (p + 1) ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 : (2 : ℝ) ^ m * 2 ≤ (8 : ℝ) ^ m := by
        have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ m := by
          calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
            _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (8 : ℝ) ^ m = (2 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
      have hm1 : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hp_mul : (2 : ℝ) ^ (p + 1) * 2 ≤ (2 : ℝ) ^ (m - 1) * 2 :=
        mul_le_mul_of_nonneg_right hp_le zero_le_two
      have h2_le_8 : (2 : ℝ) ^ m ≤ (8 : ℝ) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hθ_eq : θ = 2 * Real.pi / (2 : ℝ) ^ (m - 1 - p) := by
      dsimp [θ]
      have hm_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (m - 1 - p) := by
        rw [← pow_add]; congr 1; omega
      rw [hm_split]; field_simp
    have hθ_le_pi : θ ≤ Real.pi := by
      rw [hθ_eq]
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1 - p) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ (m - 1 - p) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hθ_ge : 2 * Real.pi / (2 : ℝ) ^ (m - 1) ≤ θ := by
      rw [hθ_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hden_ge : 1 / (2 : ℝ) ^ (m - 1) ≤
        ‖(1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ := by
      have hexp_val : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
      by_cases hθ_half : θ ≤ Real.pi / 2
      · have hsin_ge : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin (by positivity) hθ_half
        have hexp_r_ge : (1 / 2 : ℝ) ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
        have him : ((1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im = Real.exp (-r) * Real.sin θ := by
          rw [hexp_val]
          simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        calc 1 / (2 : ℝ) ^ (m - 1)
          _ ≤ (1 / 2) * (2 / Real.pi * (2 * Real.pi / (2 : ℝ) ^ (m - 1))) := by
              field_simp; norm_num
          _ ≤ Real.exp (-r) * Real.sin θ :=
              mul_le_mul hexp_r_ge
                (le_trans (mul_le_mul_of_nonneg_left hθ_ge (by positivity)) hsin_ge)
                (by positivity) (Real.exp_pos _).le
          _ ≤ |((1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im| := him ▸ le_abs_self _
          _ ≤ ‖(1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      · push Not at hθ_half
        have hcos_nonpos : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ_half.le (by linarith [Real.pi_pos])
        have hre : 1 ≤ ((1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re := by
          rw [hexp_val]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          nlinarith [(Real.exp_pos (-r)).le]
        calc 1 / (2 : ℝ) ^ (m - 1)
          _ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
          _ ≤ |((1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re| := hre.trans (le_abs_self _)
          _ ≤ ‖(1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    calc Real.exp (-r) /
          ‖(1 : ℂ) - ((Real.exp (-r) : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖
      _ ≤ 1 / (1 / (2 : ℝ) ^ (m - 1)) :=
          div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) hden_ge
      _ = (2 : ℝ) ^ (m - 1) := one_div_one_div _
  calc ∑ p ∈ Finset.range (m - 1), ‖term p‖
    _ ≤ ∑ _p ∈ Finset.range (m - 1), (2 : ℝ) ^ (m - 1) := Finset.sum_le_sum hterm_le
    _ = ((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) := by simp
    _ ≤ (m : ℝ) * (2 : ℝ) ^ m := by
        have h1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
        have h2 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Sharpness of sectorial restriction**: `w * dyadicHarmonicSum w` is unbounded on
`{w : ℂ | 0 < w.re ∧ ‖w‖ ≤ δ}` for every `δ > 0`. -/
theorem not_sectorial_bound_along_imaginary_approach (M : ℝ) (hM : 0 < M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : ℂ, 0 < w.re ∧ ‖w‖ ≤ δ ∧ M < ‖w * dyadicHarmonicSum w‖ := by
  have hw_decomp : ∀ m : ℕ, boundaryWitnessSeq m =
      ((1 / (8 : ℝ) ^ m : ℝ) : ℂ) + ((2 * Real.pi / (2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I :=
    fun m ↦ (Complex.re_add_im (boundaryWitnessSeq m)).symm
  have hlim_norm : Tendsto (fun m : ℕ ↦ ‖boundaryWitnessSeq m‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hw_decomp m).symm ▸ norm_add_le _ _) ?_
    have h1 : Tendsto (fun m : ℕ ↦ ‖((1 / (8 : ℝ) ^ m : ℝ) : ℂ)‖) atTop (𝓝 0) := by
      have h1' := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 8 : ℝ) < 1)
      refine h1'.congr fun m ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_pow]
    have h2 : Tendsto
        (fun m : ℕ ↦ ‖((2 * Real.pi / (2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I‖) atTop (𝓝 0) := by
      have h2' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * Real.pi)
      rw [mul_zero] at h2'
      refine h2'.congr fun m ↦ ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), one_div_pow, div_eq_mul_inv]
      ring
    simpa using h1.add h2
  have hlim_div :
      Tendsto (fun m : ℕ ↦ 2 * Real.pi * ((2 : ℝ) ^ m / 2 - (m : ℝ))) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have hsub : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ (2 : ℝ) ^ m / 4 := by
      filter_upwards [eventually_ge_atTop 5] with m hm
      have hnat : 4 * m ≤ 2 ^ m := by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hk1 : 1 ≤ k := by omega
          calc 4 * (k + 1) = 4 * k + 4 := by ring
            _ ≤ 4 * k + 4 * k := by omega
            _ = 2 * (4 * k) := by ring
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := by ring
      have hcast : (4 * m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat
      linarith
    refine tendsto_atTop_mono' atTop
      (hsub.mono fun m hm ↦ show (2 : ℝ) ^ m / 4 ≤ (2 : ℝ) ^ m / 2 - (m : ℝ) by linarith) ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const
      (by norm_num)
  obtain ⟨m, hm_ge, hm_norm, hm_large⟩ :=
    ((eventually_ge_atTop 2).and
      ((hlim_norm.eventually (ge_mem_nhds hδ)).and (hlim_div.eventually_gt_atTop M))).exists
  refine ⟨boundaryWitnessSeq m, show 0 < (1 / (8 : ℝ) ^ m : ℝ) by positivity, hm_norm, ?_⟩
  set w := boundaryWitnessSeq m
  have hw_re : w.re = 1 / (8 : ℝ) ^ m := rfl
  have hw_im : w.im = 2 * Real.pi / (2 : ℝ) ^ m := rfl
  have hu_lt : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, hw_re, Real.exp_lt_one_iff]
    linarith [show (0 : ℝ) < 1 / (8 : ℝ) ^ m by positivity]
  let term : ℕ → ℂ := fun p ↦
    Complex.exp (-w) ^ (2 ^ (p + 1)) / (1 - Complex.exp (-w) ^ (2 ^ (p + 1)))
  have hsum : Summable term := summable_dyadicLambertTerm hu_lt
  have hsplit : dyadicHarmonicSum w =
      (∑ p ∈ Finset.range (m - 1), term p) + ∑' q : ℕ, term (q + (m - 1)) :=
    (hsum.sum_add_tsum_nat_add (m - 1)).symm
  have htail_re : (4 : ℝ) ^ m / 2 ≤ (∑' q : ℕ, term (q + (m - 1))).re := by
    have hsum_shift : Summable (fun q : ℕ ↦ term (q + (m - 1))) :=
      hsum.comp_injective (add_left_injective _)
    have hre_sum : Summable (fun q : ℕ ↦ (term (q + (m - 1))).re) :=
      Complex.reCLM.summable hsum_shift
    rw [Complex.re_tsum hsum_shift, hre_sum.tsum_eq_zero_add]
    have hterm_real : ∀ q : ℕ,
        term (q + (m - 1)) =
          ((Real.exp (-(2 ^ (q + m) / (8 : ℝ) ^ m)) /
            (1 - Real.exp (-(2 ^ (q + m) / (8 : ℝ) ^ m))) : ℝ) : ℂ) := by
      intro q
      have hidx : q + (m - 1) + 1 = q + m := by omega
      have hexp_eq : Complex.exp (-w) ^ (2 ^ (q + (m - 1) + 1)) =
          ((Real.exp (-(2 ^ (q + m) / (8 : ℝ) ^ m)) : ℝ) : ℂ) := by
        rw [hidx, ← Complex.exp_natCast_mul]
        have harg : ((2 ^ (q + m) : ℕ) : ℂ) * (-w) =
            ((-(2 ^ (q + m) / (8 : ℝ) ^ m) : ℝ) : ℂ) -
              ((2 ^ q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [show w = _ from hw_decomp m]; push_cast
          rw [pow_add (2 : ℂ) q m]
          have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
          field_simp; ring
        rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
          Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one, Complex.ofReal_exp]
      dsimp [term]; rw [hexp_eq]; push_cast; rfl
    have hnonneg : 0 ≤ ∑' q : ℕ, (term (q + 1 + (m - 1))).re := by
      refine tsum_nonneg fun q ↦ ?_
      rw [show q + 1 + (m - 1) = (q + 1) + (m - 1) by omega, hterm_real (q + 1),
        Complex.ofReal_re]
      have hr_pos : 0 < (2 : ℝ) ^ (q + 1 + m) / (8 : ℝ) ^ m := by positivity
      have hexp_lt : Real.exp (-((2 : ℝ) ^ (q + 1 + m) / (8 : ℝ) ^ m)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hzero : (4 : ℝ) ^ m / 2 ≤ (term (0 + (m - 1))).re := by
      rw [hterm_real 0, Complex.ofReal_re, zero_add]
      have hratio : (2 : ℝ) ^ m / (8 : ℝ) ^ m = 1 / (4 : ℝ) ^ m := by
        have : (8 : ℝ) ^ m = (2 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        rw [this]; field_simp
      rw [hratio]
      set x := (1 : ℝ) / (4 : ℝ) ^ m
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      have hbound_exp : Real.exp x - 1 ≤ 2 * x := by
        have h1 := Complex.norm_exp_sub_one_le (x := (x : ℂ))
          (by simpa [abs_of_pos hx_pos] using hx_le)
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.add_one_le_exp x]),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos] at h1
        exact h1
      have hrew : Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) := by
        rw [Real.exp_neg]
        have : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
        have : Real.exp x - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hx_pos]
        field_simp
      rw [hrew]
      have hinv : 1 / (2 * x) ≤ 1 / (Real.exp x - 1) :=
        one_div_le_one_div_of_le (by linarith [Real.one_lt_exp_iff.mpr hx_pos]) hbound_exp
      have hlhs : 1 / (2 * x) = (4 : ℝ) ^ m / 2 := by dsimp [x]; field_simp
      linarith
    linarith
  have hpref_norm : ‖∑ p ∈ Finset.range (m - 1), term p‖ ≤ (m : ℝ) * (2 : ℝ) ^ m :=
    boundaryWitness_prefix_norm_le hm_ge
  have hH_re : (4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m ≤ (dyadicHarmonicSum w).re := by
    rw [hsplit, Complex.add_re]
    have hpref_re : -((m : ℝ) * (2 : ℝ) ^ m) ≤ (∑ p ∈ Finset.range (m - 1), term p).re := by
      have := neg_abs_le (∑ p ∈ Finset.range (m - 1), term p).re
      have hle := (Complex.abs_re_le_norm _).trans hpref_norm
      linarith
    linarith
  have hH_norm : (4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m ≤ ‖dyadicHarmonicSum w‖ :=
    hH_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hw_norm_ge : 2 * Real.pi / (2 : ℝ) ^ m ≤ ‖w‖ := by
    calc 2 * Real.pi / (2 : ℝ) ^ m
      _ = |w.im| := by rw [hw_im, abs_of_pos (by positivity)]
      _ ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hpos_rhs : 0 ≤ (4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m := by
    have : 0 < 2 * Real.pi * ((2 : ℝ) ^ m / 2 - (m : ℝ)) := lt_trans hM hm_large
    have hfactor : (4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m / 2 - (m : ℝ)) := by
      have : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      rw [this]; ring
    rw [hfactor]
    have hinner : 0 < (2 : ℝ) ^ m / 2 - (m : ℝ) :=
      pos_of_mul_pos_right this (by positivity)
    positivity
  have hprod_eq :
      (2 * Real.pi / (2 : ℝ) ^ m) * ((4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m) =
        2 * Real.pi * ((2 : ℝ) ^ m / 2 - (m : ℝ)) := by
    have : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [this]
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp
  calc M < 2 * Real.pi * ((2 : ℝ) ^ m / 2 - (m : ℝ)) := hm_large
    _ = (2 * Real.pi / (2 : ℝ) ^ m) * ((4 : ℝ) ^ m / 2 - (m : ℝ) * (2 : ℝ) ^ m) :=
        hprod_eq.symm
    _ ≤ ‖w‖ * ‖dyadicHarmonicSum w‖ :=
        mul_le_mul hw_norm_ge hH_norm hpos_rhs (norm_nonneg w)
    _ = ‖w * dyadicHarmonicSum w‖ := (norm_mul w _).symm

/-! ### Exact dyadic invariant function and Cauchy rectangle Fourier decay -/

private noncomputable def bernoulliRemainder (z : ℂ) : ℂ :=
  1 / (Complex.exp z - 1) - 1 / z + 1 / 2

private lemma differentiableOn_bernoulliRemainder :
    DifferentiableOn ℂ bernoulliRemainder {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz_re : 0 < z.re := hz
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hexp_ne : Complex.exp z - 1 ≠ 0 := by
    intro hsub
    have h1 : ‖Complex.exp z‖ = 1 := by rw [sub_eq_zero.mp hsub, norm_one]
    rw [Complex.norm_exp] at h1
    linarith [Real.one_lt_exp_iff.mpr hz_re]
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold bernoulliRemainder
  exact (((differentiableAt_const (1 : ℂ)).div
    (Complex.differentiableAt_exp.sub (differentiableAt_const 1)) hexp_ne).sub
    ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hz_ne)).add
    (differentiableAt_const (1 / 2 : ℂ))

private lemma norm_bernoulliRemainder_le {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) :
    ‖bernoulliRemainder z‖ ≤ 6 * ‖z‖ := by
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hquad := Complex.norm_exp_sub_one_sub_id_le hz1
  have hden_ge : (1 / 2) * ‖z‖ ≤ ‖Complex.exp z - 1‖ := by
    have h := norm_sub_norm_le z (z - (Complex.exp z - 1))
    have heq1 : z - (z - (Complex.exp z - 1)) = Complex.exp z - 1 := by ring
    have heq2 : z - (Complex.exp z - 1) = -(Complex.exp z - 1 - z) := by ring
    rw [heq1, heq2, norm_neg] at h
    nlinarith [norm_nonneg z]
  have hexp_ne : Complex.exp z - 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_ge
    linarith [norm_pos_iff.mpr hz0]
  have hcub := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have hsum3 : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hcub
  have hexp_le_two : Real.exp ‖z‖ ≤ 2 := by
    have h := Complex.norm_exp_sub_one_le (x := (‖z‖ : ℂ)) (by simpa using hz1)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg z))),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at h
    linarith
  have hcub' : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 2 * ‖z‖ ^ 3 := by
    calc ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
      _ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := hcub
      _ ≤ ‖z‖ ^ 3 * 2 := mul_le_mul_of_nonneg_left hexp_le_two (by positivity)
      _ = 2 * ‖z‖ ^ 3 := by ring
  have halg : bernoulliRemainder z =
      (-(Complex.exp z - (1 + z + z ^ 2 / 2)) + (z / 2) * (Complex.exp z - 1 - z)) /
        (z * (Complex.exp z - 1)) := by
    unfold bernoulliRemainder; field_simp; ring
  rw [halg, norm_div, norm_mul]
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnum_le :
      ‖-(Complex.exp z - (1 + z + z ^ 2 / 2)) + (z / 2) * (Complex.exp z - 1 - z)‖ ≤
        (5 / 2) * ‖z‖ ^ 3 := by
    calc ‖-(Complex.exp z - (1 + z + z ^ 2 / 2)) + (z / 2) * (Complex.exp z - 1 - z)‖
      _ ≤ ‖-(Complex.exp z - (1 + z + z ^ 2 / 2))‖ + ‖(z / 2) * (Complex.exp z - 1 - z)‖ :=
          norm_add_le _ _
      _ = ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ + (‖z‖ / 2) * ‖Complex.exp z - 1 - z‖ := by
          rw [norm_neg, norm_mul, norm_div, hnorm2]
      _ ≤ 2 * ‖z‖ ^ 3 + (‖z‖ / 2) * ‖z‖ ^ 2 := by gcongr
      _ = (5 / 2) * ‖z‖ ^ 3 := by ring
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden_mul : (1 / 2) * ‖z‖ ^ 2 ≤ ‖z‖ * ‖Complex.exp z - 1‖ := by
    calc (1 / 2) * ‖z‖ ^ 2 = ‖z‖ * ((1 / 2) * ‖z‖) := by ring
      _ ≤ ‖z‖ * ‖Complex.exp z - 1‖ := mul_le_mul_of_nonneg_left hden_ge hz_pos.le
  calc ‖-(Complex.exp z - (1 + z + z ^ 2 / 2)) + (z / 2) * (Complex.exp z - 1 - z)‖ /
        (‖z‖ * ‖Complex.exp z - 1‖)
    _ ≤ ((5 / 2) * ‖z‖ ^ 3) / ((1 / 2) * ‖z‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_mul
    _ = 5 * ‖z‖ := by field_simp
    _ ≤ 6 * ‖z‖ := by linarith

/-- Dyadic Bernoulli remainder tail $T(w) = \sum_{m=0}^{\infty} \Delta(2^{-m} w)$. -/
noncomputable def dyadicRemainderTail (w : ℂ) : ℂ :=
  ∑' m : ℕ, bernoulliRemainder (w / (2 : ℂ) ^ m)

private lemma summable_dyadicRemainderTail {w : ℂ} (hw : 0 < w.re) :
    Summable fun m : ℕ ↦ bernoulliRemainder (w / (2 : ℂ) ^ m) := by
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖w‖ * (1 / 2 : ℝ) ^ M ≤ 1 / 2 := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ‖w‖
    rw [mul_zero] at hlim
    exact (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [← summable_nat_add_iff M]
  have hmaj : Summable fun m : ℕ ↦ 6 * ‖w‖ * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  refine .of_norm_bounded hmaj fun m ↦ ?_
  have hzm_ne : w / (2 : ℂ) ^ (m + M) ≠ 0 := div_ne_zero hw_ne (pow_ne_zero _ two_ne_zero)
  have hzm_norm : ‖w / (2 : ℂ) ^ (m + M)‖ = ‖w‖ * (1 / 2 : ℝ) ^ (m + M) := by
    rw [norm_div, norm_pow, hnorm2, one_div_pow, div_eq_mul_inv]; ring
  have hzm_le : ‖w / (2 : ℂ) ^ (m + M)‖ ≤ 1 / 2 := by
    rw [hzm_norm, pow_add]
    calc ‖w‖ * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ M)
      _ = (1 / 2 : ℝ) ^ m * (‖w‖ * (1 / 2 : ℝ) ^ M) := by ring
      _ ≤ 1 * (1 / 2) := mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) hM
          (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have h1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ‖bernoulliRemainder (w / (2 : ℂ) ^ (m + M))‖
    _ ≤ 6 * ‖w / (2 : ℂ) ^ (m + M)‖ := norm_bernoulliRemainder_le hzm_ne hzm_le
    _ = (6 * ‖w‖ * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ M := by rw [hzm_norm, pow_add]; ring
    _ ≤ (6 * ‖w‖ * (1 / 2 : ℝ) ^ m) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 6 * ‖w‖ * (1 / 2 : ℝ) ^ m := mul_one _

/-- Linear bound `‖dyadicRemainderTail w‖ ≤ 12 * ‖w‖` for `0 < w.re` and `‖w‖ ≤ 1 / 2`. -/
theorem norm_dyadicRemainderTail_le {w : ℂ} (hw : 0 < w.re) (hw_le : ‖w‖ ≤ 1 / 2) :
    ‖dyadicRemainderTail w‖ ≤ 12 * ‖w‖ := by
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hgeom0 := (hasSum_geometric_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (6 * ‖w‖)
  have hgeom : HasSum (fun m : ℕ ↦ 6 * ‖w‖ * (1 / 2 : ℝ) ^ m) (12 * ‖w‖) := by
    convert hgeom0 using 1
    norm_num; ring
  refine (norm_tsum_le_tsum_norm (summable_dyadicRemainderTail hw).norm).trans ?_
  rw [← hgeom.tsum_eq]
  refine (summable_dyadicRemainderTail hw).norm.tsum_le_tsum (fun m ↦ ?_) hgeom.summable
  have hzm_ne : w / (2 : ℂ) ^ m ≠ 0 := div_ne_zero hw_ne (pow_ne_zero _ two_ne_zero)
  have hzm_norm : ‖w / (2 : ℂ) ^ m‖ = ‖w‖ * (1 / 2 : ℝ) ^ m := by
    rw [norm_div, norm_pow, hnorm2, one_div_pow, div_eq_mul_inv]; ring
  have hzm_le : ‖w / (2 : ℂ) ^ m‖ ≤ 1 / 2 := by
    rw [hzm_norm]
    calc ‖w‖ * (1 / 2 : ℝ) ^ m ≤ (1 / 2) * 1 :=
        mul_le_mul hw_le (pow_le_one₀ (by positivity) (by norm_num))
          (by positivity) (by positivity)
      _ = 1 / 2 := mul_one _
  calc ‖bernoulliRemainder (w / (2 : ℂ) ^ m)‖
    _ ≤ 6 * ‖w / (2 : ℂ) ^ m‖ := norm_bernoulliRemainder_le hzm_ne hzm_le
    _ = 6 * ‖w‖ * (1 / 2 : ℝ) ^ m := by rw [hzm_norm]; ring

/-- Holomorphicity of `dyadicRemainderTail` on `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_dyadicRemainderTail :
    DifferentiableOn ℂ dyadicRemainderTail {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  have hw₀_re : 0 < w₀.re := hw₀
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  set r := w₀.re / 2
  have hr_pos : 0 < r := half_pos hw₀_re
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (‖w₀‖ + r) * (1 / 2 : ℝ) ^ M ≤ 1 / 2 := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (‖w₀‖ + r)
    rw [mul_zero] at hlim
    exact (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hball_re : ∀ w ∈ Metric.ball w₀ r, 0 < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - w₀)).trans hw.le
    rw [Complex.sub_re] at hre
    linarith [abs_le.mp hre, show r = w₀.re / 2 from rfl]
  have hterm_diff : ∀ k : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ bernoulliRemainder (w / (2 : ℂ) ^ k))
        (Metric.ball w₀ r) := by
    intro k
    refine differentiableOn_bernoulliRemainder.comp
      (differentiableOn_id.div_const ((2 : ℂ) ^ k)) fun w hw ↦ ?_
    have hw_re := hball_re w hw
    change 0 < (w / ((2 : ℝ) : ℂ) ^ k).re
    rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.re_ofReal_mul]
    positivity
  have hmaj : Summable fun m : ℕ ↦ 6 * (‖w₀‖ + r) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have htail_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' m : ℕ, bernoulliRemainder (w / (2 : ℂ) ^ (m + M))) (Metric.ball w₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun m ↦ hterm_diff (m + M)) Metric.isOpen_ball fun m w hw ↦ ?_
    have hw_re := hball_re w hw
    have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have hw_norm_le : ‖w‖ ≤ ‖w₀‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have := norm_sub_norm_le w w₀
      linarith
    have hzm_ne : w / (2 : ℂ) ^ (m + M) ≠ 0 := div_ne_zero hw_ne (pow_ne_zero _ two_ne_zero)
    have hzm_norm : ‖w / (2 : ℂ) ^ (m + M)‖ = ‖w‖ * (1 / 2 : ℝ) ^ (m + M) := by
      rw [norm_div, norm_pow, hnorm2, one_div_pow, div_eq_mul_inv]; ring
    have hzm_le : ‖w / (2 : ℂ) ^ (m + M)‖ ≤ 1 / 2 := by
      rw [hzm_norm, pow_add]
      calc ‖w‖ * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ M)
        _ ≤ (‖w₀‖ + r) * (1 * (1 / 2 : ℝ) ^ M) :=
            mul_le_mul hw_norm_le
              (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num))
                (by positivity))
              (by positivity) (by positivity)
        _ = (‖w₀‖ + r) * (1 / 2 : ℝ) ^ M := by ring
        _ ≤ 1 / 2 := hM
    have h1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc ‖bernoulliRemainder (w / (2 : ℂ) ^ (m + M))‖
      _ ≤ 6 * ‖w / (2 : ℂ) ^ (m + M)‖ := norm_bernoulliRemainder_le hzm_ne hzm_le
      _ = (6 * ‖w‖ * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ M := by rw [hzm_norm, pow_add]; ring
      _ ≤ (6 * (‖w₀‖ + r) * (1 / 2 : ℝ) ^ m) * 1 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            h1 (by positivity) (by positivity)
      _ = 6 * (‖w₀‖ + r) * (1 / 2 : ℝ) ^ m := mul_one _
  have hsum_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ (∑ k ∈ Finset.range M, bernoulliRemainder (w / (2 : ℂ) ^ k)) +
        ∑' m : ℕ, bernoulliRemainder (w / (2 : ℂ) ^ (m + M))) (Metric.ball w₀ r) :=
    (DifferentiableOn.fun_sum fun k _ ↦ hterm_diff k).add htail_diff
  have heq : EqOn dyadicRemainderTail
      (fun w : ℂ ↦ (∑ k ∈ Finset.range M, bernoulliRemainder (w / (2 : ℂ) ^ k)) +
        ∑' m : ℕ, bernoulliRemainder (w / (2 : ℂ) ^ (m + M))) (Metric.ball w₀ r) :=
    fun w hw ↦ ((summable_dyadicRemainderTail (hball_re w hw)).sum_add_tsum_nat_add M).symm
  exact ((hsum_diff.congr heq).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

private lemma dyadicRemainderTail_two_mul {w : ℂ} (hw : 0 < w.re) :
    dyadicRemainderTail (2 * w) = bernoulliRemainder (2 * w) + dyadicRemainderTail w := by
  have h2w : 0 < (2 * w).re := by simp; linarith
  rw [dyadicRemainderTail, (summable_dyadicRemainderTail h2w).tsum_eq_zero_add]
  simp only [pow_zero, div_one]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [pow_succ']; field_simp

/-- Scale-invariant dyadic core $P(w) = H_2(w) - \frac{1}{w} - \frac{\log w}{2\log 2} + T(w)$. -/
noncomputable def dyadicPeriodicCore (w : ℂ) : ℂ :=
  dyadicHarmonicSum w - 1 / w - Complex.log w / (2 * Real.log 2) + dyadicRemainderTail w

/-- Definitional expansion of `dyadicPeriodicCore`. -/
theorem dyadicPeriodicCore_def (w : ℂ) :
    dyadicPeriodicCore w =
      dyadicHarmonicSum w - 1 / w - Complex.log w / (2 * Real.log 2) + dyadicRemainderTail w := by
  rfl

/-- Holomorphicity of `dyadicPeriodicCore` on `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_dyadicPeriodicCore :
    DifferentiableOn ℂ dyadicPeriodicCore {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw_re : 0 < w.re := hw
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold dyadicPeriodicCore
  exact ((((differentiableOn_dyadicHarmonicSum.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re)).sub
    ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hw_ne)).sub
    ((Complex.hasDerivAt_log hw_slit).differentiableAt.div_const _)).add
    (differentiableOn_dyadicRemainderTail.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re)))

/-- Exact scale invariance `dyadicPeriodicCore (2 * w) = dyadicPeriodicCore w` on `0 < w.re`. -/
theorem dyadicPeriodicCore_two_mul {w : ℂ} (hw : 0 < w.re) :
    dyadicPeriodicCore (2 * w) = dyadicPeriodicCore w := by
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog_mul : Complex.log (2 * w) = (Real.log 2 : ℂ) + Complex.log w := by
    simpa using Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hw_ne
  have hdiff_H := dyadicHarmonicSum_sub_two_mul hw
  have hH2 : dyadicHarmonicSum (2 * w) = dyadicHarmonicSum w - 1 / (Complex.exp (2 * w) - 1) := by
    rw [← hdiff_H]; ring
  have hT2 := dyadicRemainderTail_two_mul hw
  have hexp_ne : Complex.exp (2 * w) - 1 ≠ 0 := by
    intro hsub
    have hnorm : ‖Complex.exp (2 * w)‖ = 1 := by rw [sub_eq_zero.mp hsub, norm_one]
    rw [Complex.norm_exp] at hnorm
    linarith [Real.one_lt_exp_iff.mpr (show 0 < (2 * w).re by simp; linarith)]
  unfold dyadicPeriodicCore
  rw [hH2, hlog_mul, hT2]
  unfold bernoulliRemainder
  field_simp; ring

/-- Strip substitution $g(z) = P(e^{z \log 2})$ of the dyadic invariant core. -/
noncomputable def dyadicStripFunc (z : ℂ) : ℂ :=
  dyadicPeriodicCore (Complex.exp (z * Real.log 2))

/-- Definitional expansion of `dyadicStripFunc`. -/
theorem dyadicStripFunc_def (z : ℂ) :
    dyadicStripFunc z = dyadicPeriodicCore (Complex.exp (z * Real.log 2)) := by
  rfl

private lemma exp_mul_log_two_re_pos {z : ℂ} (hz : |z.im| < Real.pi / (2 * Real.log 2)) :
    0 < (Complex.exp (z * Real.log 2)).re := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have him_abs : |(z * Real.log 2).im| < Real.pi / 2 := by
    have him : (z * (Real.log 2 : ℂ)).im = z.im * Real.log 2 := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [him, abs_mul, abs_of_pos hlog2]
    exact (lt_div_iff₀ hlog2).mp (by simpa [div_div] using hz)
  rw [Complex.exp_re]
  have hcos_pos : 0 < Real.cos (z * Real.log 2).im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp him_abs], (abs_lt.mp him_abs).2⟩
  positivity

/-- Holomorphicity of `dyadicStripFunc` on `{z : ℂ | |z.im| < π / (2 * log 2)}`. -/
theorem differentiableOn_dyadicStripFunc :
    DifferentiableOn ℂ dyadicStripFunc {z : ℂ | |z.im| < Real.pi / (2 * Real.log 2)} :=
  differentiableOn_dyadicPeriodicCore.comp
    (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).differentiableOn
    fun _ hz ↦ exp_mul_log_two_re_pos hz

/-- Unit periodicity `dyadicStripFunc (z + 1) = dyadicStripFunc z` on the horizontal strip. -/
theorem dyadicStripFunc_add_one {z : ℂ} (hz : |z.im| < Real.pi / (2 * Real.log 2)) :
    dyadicStripFunc (z + 1) = dyadicStripFunc z := by
  unfold dyadicStripFunc
  have hexp : Complex.exp ((z + 1) * Real.log 2) = 2 * Complex.exp (z * Real.log 2) := by
    rw [add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    push_cast; ring
  rw [hexp, dyadicPeriodicCore_two_mul (exp_mul_log_two_re_pos hz)]

/-- Fourier coefficient $\hat{g}(n) = \int_0^1 g(x)\, e^{-2\pi i n x}\, dx$ of `dyadicStripFunc`. -/
noncomputable def dyadicStripFourierCoeff (n : ℤ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1,
    dyadicStripFunc x * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * x)

/-- Definitional expansion of `dyadicStripFourierCoeff`. -/
theorem dyadicStripFourierCoeff_def (n : ℤ) :
    dyadicStripFourierCoeff n =
      ∫ x : ℝ in (0 : ℝ)..1,
        dyadicStripFunc x * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * x) := by
  rfl

/-- Cauchy rectangle bound `‖dyadicStripFourierCoeff n‖ ≤ M * exp (-2 * π * |n| * Y)` for any
`0 ≤ Y < π / (2 * log 2)`. -/
theorem norm_dyadicStripFourierCoeff_le {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : Y < Real.pi / (2 * Real.log 2)) :
    ∃ M > 0, ∀ n : ℤ,
      ‖dyadicStripFourierCoeff n‖ ≤ M * Real.exp (-2 * Real.pi * |(n : ℝ)| * Y) := by
  set K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-Y) Y
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {z : ℂ | |z.im| < Real.pi / (2 * Real.log 2)} :=
    fun z hz ↦ lt_of_le_of_lt (abs_le.mpr hz.2) hY
  have hcont : ContinuousOn dyadicStripFunc K :=
    (differentiableOn_dyadicStripFunc.mono hK_sub).continuousOn
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 1, by positivity, fun n ↦ ?_⟩
  set M := max M₀ 1
  set y₀ : ℝ := if 0 ≤ n then -Y else Y
  have hy₀_mem : ∀ y ∈ [[(0 : ℝ), y₀]], y ∈ Icc (-Y) Y := by
    intro y hy
    by_cases hn : 0 ≤ n
    · simp only [y₀, hn, ↓reduceIte] at hy
      rw [uIcc_of_ge (by linarith)] at hy
      exact ⟨hy.1, by linarith [hy.2]⟩
    · simp only [y₀, hn, ↓reduceIte] at hy
      rw [uIcc_of_le hY0] at hy
      exact ⟨by linarith [hy.1], hy.2⟩
  let F : ℂ → ℂ := fun z ↦
    dyadicStripFunc z * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * z)
  have hrect_sub : ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), y₀]]) ⊆ K := fun z hz ↦
    ⟨by simpa [uIcc_of_le zero_le_one] using hz.1, hy₀_mem z.im hz.2⟩
  have hF_diff : DifferentiableOn ℂ F ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), y₀]]) :=
    (differentiableOn_dyadicStripFunc.mono (hrect_sub.trans hK_sub)).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F 0
    (1 + y₀ * Complex.I) (by simpa using hF_diff)
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
    add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add] at hrect
  have hvert : (∫ y : ℝ in (0 : ℝ)..y₀, F (((1 : ℝ) : ℂ) + y * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..y₀, F (((0 : ℝ) : ℂ) + y * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy_im : |(0 + (y : ℂ) * Complex.I).im| < Real.pi / (2 * Real.log 2) := by
      have hy_in := hy₀_mem y hy
      simp only [zero_add, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact lt_of_le_of_lt (abs_le.mpr hy_in) hY
    have h1 : (1 : ℂ) + y * Complex.I = (0 + (y : ℂ) * Complex.I) + 1 := by ring
    dsimp [F]
    rw [h1, dyadicStripFunc_add_one hy_im]
    congr 1
    have hexp1 : -2 * Real.pi * Complex.I * (n : ℂ) * ((0 + (y : ℂ) * Complex.I) + 1) =
        -2 * Real.pi * Complex.I * (n : ℂ) * (0 + (y : ℂ) * Complex.I) +
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hvert, add_sub_cancel_right, sub_eq_zero] at hrect
  have hcoeff_eq : dyadicStripFourierCoeff n =
      ∫ x : ℝ in (0 : ℝ)..1, F (x + y₀ * Complex.I) := by
    simpa [dyadicStripFourierCoeff, F] using hrect
  rw [hcoeff_eq]
  have hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖F (x + y₀ * Complex.I)‖ ≤ M * Real.exp (-2 * Real.pi * |(n : ℝ)| * Y) := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hz_in : (x : ℂ) + y₀ * Complex.I ∈ K :=
      ⟨by simpa using Ioc_subset_Icc_self hx, by simpa using hy₀_mem y₀ right_mem_uIcc⟩
    dsimp [F]
    rw [norm_mul, Complex.norm_exp]
    have hre_exp : (-2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + y₀ * Complex.I)).re =
        -2 * Real.pi * |(n : ℝ)| * Y := by
      have hmul : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + y₀ * Complex.I) =
          ((2 * Real.pi * (n : ℝ) * y₀ : ℝ) : ℂ) +
            ((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        linear_combination (-2 * (Real.pi : ℂ) * (n : ℂ) * (y₀ : ℂ)) * Complex.I_sq
      rw [hmul]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero]
      by_cases hn : 0 ≤ n
      · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp only [y₀, hn, ↓reduceIte, abs_of_nonneg hn']; ring
      · have hn' : (n : ℝ) < 0 := by exact_mod_cast not_le.mp hn
        simp only [y₀, hn, ↓reduceIte, abs_of_neg hn']; ring
    rw [hre_exp]
    exact mul_le_mul_of_nonneg_right ((hM₀ _ hz_in).trans (le_max_left M₀ 1)) (Real.exp_pos _).le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbound

end Combinatorics.Analytic
