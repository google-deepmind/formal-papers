module

public import PaperLib.Probability.Distributions.MarcumQ
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.SpecialFunctions.GammaNeuman

/-!
# Series Representation, Measurability, and Small-Argument Asymptotics of Marcum's Q-Function

This module supplements `PaperLib.Probability.Distributions.MarcumQ` with:
1. The Poisson-Gamma series expansion of `1 - marcumQ ν a b` for `ν > 0` and `b ≥ 0`.
2. Borel measurability of `a ↦ marcumQ ν a b` and `a ↦ 1 - marcumQ ν a b` for all `ν > 0` and
   `b ∈ ℝ`.
3. Non-asymptotic two-sided global sandwich bounds comparing `1 - marcumQ ν a b` with its leading
   monomial term `((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2)`.
4. Small-argument asymptotic equivalence as `b → 0⁺` for both real order `ν > 0` and natural
   integer order `m ≥ 1`.

## Main declarations

* `ProbabilityTheory.one_sub_marcumQ_eq_cdf`, `ProbabilityTheory.one_sub_marcumQ_eq_tsum`,
  `ProbabilityTheory.one_sub_marcumQ_zero_left`: CDF identification, Poisson-Gamma series
  representation, and zero-noncentrality reduction of `1 - marcumQ ν a b` for `0 ≤ b`.
* `ProbabilityTheory.one_sub_marcumQ_nonneg`, `ProbabilityTheory.one_sub_marcumQ_le_one`: unit
  interval bounds for `0 ≤ ν`.
* `ProbabilityTheory.noncentralChiSquaredPDFReal_marcumQ_eq_besselI`: modified Bessel-$I$ density
  formula for the underlying noncentral chi-squared distribution.
* `ProbabilityTheory.measurable_one_sub_marcumQ_left`, `ProbabilityTheory.measurable_marcumQ_left`:
  measurability in the noncentrality amplitude `a`.
* `ProbabilityTheory.exp_neg_mul_le_one_sub_marcumQ`,
  `ProbabilityTheory.one_sub_marcumQ_le_exp_mul`: global non-asymptotic lower and upper sandwich
  bounds for `1 - marcumQ ν a b` when `0 < ν` and `0 ≤ b`.
* `ProbabilityTheory.tendsto_one_sub_marcumQ_div_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_one_sub_marcumQ_natCast_div_nhdsGT_zero`: small-argument asymptotic
  equivalences as `b → 0⁺`.
* `ProbabilityTheory.one_sub_marcumQ_witness`, `ProbabilityTheory.not_one_sub_marcumQ_eq_tsum_neg`:
  interior positivity witness and threshold-nonnegativity sharpness counterexample.

## References

* José David Vega-Sánchez, Luis Urquiza-Aguiar, Martha Cecilia Paredes Paredes, Diana Pamela
  Moya Osorio, *A Simple Method for the Performance Analysis of Fluid Antenna Systems under
  Correlated Nakagami-$m$ Fading*, arXiv:2309.08423 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

private lemma regularizedGamma_le_rpow_div_Gamma_add_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma s x ≤ x ^ s / Real.Gamma (s + 1) := by
  have hneuman := Real.lowerIncompleteGamma_le_neuman hs hx
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hbrack : 1 + s * Real.exp (-x) ≤ s + 1 := by
    linarith [mul_le_of_le_one_right hs.le hexp_le]
  have hs1 : 0 < s + 1 := by positivity
  have hGamma : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hlow : TauCeti.lowerIncompleteGamma s x ≤ x ^ s / s := by
    refine hneuman.trans ?_
    calc
      (x ^ s / (s * (s + 1))) * (1 + s * Real.exp (-x))
        ≤ (x ^ s / (s * (s + 1))) * (s + 1) :=
          mul_le_mul_of_nonneg_left hbrack (div_nonneg (Real.rpow_nonneg hx s) (by positivity))
      _ = x ^ s / s := by field_simp
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hs.ne',
    div_le_iff₀ (Real.Gamma_pos_of_pos hs)]
  refine hlow.trans_eq ?_
  field_simp

private lemma exp_neg_mul_rpow_div_Gamma_add_one_le_regularizedGamma {s x : ℝ} (hs : 0 < s)
    (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ s / Real.Gamma (s + 1)) ≤ TauCeti.regularizedGamma s x := by
  have hneuman := Real.neuman_le_lowerIncompleteGamma hs hx
  have hexp_le : Real.exp (-x) ≤ Real.exp (-s * x / (s + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hs1 : 0 < s + 1 := by positivity
    rw [le_div_iff₀ hs1]
    nlinarith
  have hlow : Real.exp (-x) * (x ^ s / s) ≤ TauCeti.lowerIncompleteGamma s x := by
    refine le_trans ?_ hneuman
    rw [mul_comm (Real.exp (-x))]
    exact mul_le_mul_of_nonneg_left hexp_le (div_nonneg (Real.rpow_nonneg hx s) hs.le)
  have hGamma : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hs.ne',
    le_div_iff₀ (Real.Gamma_pos_of_pos hs)]
  refine le_trans ?_ hlow
  refine le_of_eq ?_
  field_simp

private lemma pow_mul_Gamma_add_one_le_Gamma_add_nat_add_one {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ν ^ n * Real.Gamma (ν + 1) ≤ Real.Gamma (ν + (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hνk : 0 < ν + (k : ℝ) + 1 := by positivity
    have hshift : ν + ((k + 1 : ℕ) : ℝ) + 1 = (ν + (k : ℝ) + 1) + 1 := by
      push_cast
      ring
    rw [hshift, Real.Gamma_add_one hνk.ne', pow_succ']
    calc
      ν * ν ^ k * Real.Gamma (ν + 1) = ν * (ν ^ k * Real.Gamma (ν + 1)) := by ring
      _ ≤ (ν + (k : ℝ) + 1) * Real.Gamma (ν + (k : ℝ) + 1) := by
        refine mul_le_mul ?_ ih (by positivity) hνk.le
        linarith [k.cast_nonneg (α := ℝ)]

/-! ### CDF Identification, Series Representation, and Unit Bounds -/

/-- For nonnegative threshold `b ≥ 0`, the complementary Marcum $Q$-function `1 - marcumQ ν a b`
is the noncentral chi-squared cumulative distribution function at `b ^ 2`. -/
theorem one_sub_marcumQ_eq_cdf (ν a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQ ν a b =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2)))
        (b ^ 2) := by
  rw [marcumQ_of_nonneg ν a hb, sub_sub_cancel]

/-- Unit-interval lower bound `0 ≤ 1 - marcumQ ν a b` for `ν ≥ 0`. -/
theorem one_sub_marcumQ_nonneg {ν : ℝ} (hν : 0 ≤ ν) (a b : ℝ) :
    0 ≤ 1 - marcumQ ν a b :=
  sub_nonneg.mpr (marcumQ_le_one hν a b)

/-- Unit-interval upper bound `1 - marcumQ ν a b ≤ 1` for `ν ≥ 0`. -/
theorem one_sub_marcumQ_le_one {ν : ℝ} (hν : 0 ≤ ν) (a b : ℝ) :
    1 - marcumQ ν a b ≤ 1 := by
  linarith [marcumQ_nonneg hν a b]

/-- Poisson-Gamma series representation of `1 - marcumQ ν a b` for `ν > 0` and `b ≥ 0`:
$$1 - Q_\nu(a, b) = \sum_{n=0}^\infty \frac{e^{-a^2 / 2} (a^2 / 2)^n}{n!}
  P\!\left(\nu + n, \frac{b^2}{2}\right).$$ -/
theorem one_sub_marcumQ_eq_tsum {ν : ℝ} (hν : 0 < ν) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQ ν a b =
      ∑' n : ℕ,
        (Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
          TauCeti.regularizedGamma (ν + (n : ℝ)) (b ^ 2 / 2) := by
  have h2ν : 0 < 2 * ν := by positivity
  rw [one_sub_marcumQ_eq_cdf ν a hb, TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq h2ν]
  refine tsum_congr fun n ↦ ?_
  have hshape : (2 * ν + 2 * (n : ℝ)) / 2 = ν + (n : ℝ) := by ring
  rw [hshape, Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]

/-- At zero noncentrality `a = 0` and `b ≥ 0`, `1 - marcumQ ν 0 b = P(ν, b^2 / 2)`. -/
theorem one_sub_marcumQ_zero_left {ν : ℝ} (hν : 0 < ν) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQ ν 0 b = TauCeti.regularizedGamma ν (b ^ 2 / 2) := by
  rw [one_sub_marcumQ_eq_tsum hν 0 hb, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Modified Bessel-$I_{\nu - 1}$ density formula for the noncentral chi-squared distribution
underlying `marcumQ ν a b`: for `ν > 0`, `a > 0`, and `u > 0`,
`noncentralChiSquaredPDFReal (2 * ν) (a^2) u` equals
`(1 / 2) * exp(-(u + a^2) / 2) * (u / a^2)^((ν - 1) / 2) * I_{ν - 1}(a * √u)`. -/
theorem noncentralChiSquaredPDFReal_marcumQ_eq_besselI {ν a u : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hu : 0 < u) :
    TauCeti.Probability.noncentralChiSquaredPDFReal (2 * ν) (Real.toNNReal (a ^ 2)) u =
      (1 / 2 : ℝ) * Real.exp (-(u + a ^ 2) / 2) * (u / a ^ 2) ^ ((ν - 1) / 2) *
        Real.besselI (ν - 1) (a * Real.sqrt u) := by
  have h2ν : 0 ≤ 2 * ν := by positivity
  have hl : (0 : ℝ≥0) < Real.toNNReal (a ^ 2) := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI h2ν hl hu]
  have h1 : (2 * ν) / 4 - 1 / 2 = (ν - 1) / 2 := by ring
  have h2 : (2 * ν) / 2 - 1 = ν - 1 := by ring
  rw [h1, h2, Real.coe_toNNReal (a ^ 2) (sq_nonneg a), Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le]

/-! ### Measurability in the Noncentrality Amplitude -/

/-- For `ν > 0` and any `b ∈ ℝ`, `a ↦ 1 - marcumQ ν a b` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_one_sub_marcumQ_left {ν : ℝ} (hν : 0 < ν) (b : ℝ) :
    Measurable (fun a : ℝ ↦ 1 - marcumQ ν a b) := by
  by_cases hb : 0 ≤ b
  · have hfun :
        (fun a : ℝ ↦ 1 - marcumQ ν a b) =
          fun a : ℝ ↦
            ∑' n : ℕ,
              (Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
                TauCeti.regularizedGamma (ν + (n : ℝ)) (b ^ 2 / 2) := by
      ext a
      exact one_sub_marcumQ_eq_tsum hν a hb
    rw [hfun]
    exact Measurable.tsum fun n ↦ by fun_prop
  · have hfun : (fun a : ℝ ↦ 1 - marcumQ ν a b) = 0 := by
      ext a
      rw [Pi.zero_apply, marcumQ_of_neg ν a (not_le.mp hb), sub_self]
    rw [hfun]
    exact measurable_zero

/-- For `ν > 0` and any `b ∈ ℝ`, `a ↦ marcumQ ν a b` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_marcumQ_left {ν : ℝ} (hν : 0 < ν) (b : ℝ) :
    Measurable (fun a : ℝ ↦ marcumQ ν a b) := by
  have hfun : (fun a : ℝ ↦ marcumQ ν a b) = fun a : ℝ ↦ 1 - (1 - marcumQ ν a b) := by
    ext a
    ring
  rw [hfun]
  exact measurable_const.sub (measurable_one_sub_marcumQ_left hν b)

/-! ### Non-Asymptotic Two-Sided Bounds and Small-Argument Asymptotics -/

/-- Global non-asymptotic lower bound for `1 - marcumQ ν a b` (`ν > 0`, `b ≥ 0`):
$$e^{-b^2 / 2} \frac{(b^2 / 2)^\nu}{\Gamma(\nu + 1)} e^{-a^2 / 2} \le 1 - Q_\nu(a, b).$$ -/
theorem exp_neg_mul_le_one_sub_marcumQ {ν : ℝ} (hν : 0 < ν) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-(b ^ 2 / 2)) * (((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2)) ≤
      1 - marcumQ ν a b := by
  have h2ν : 0 ≤ 2 * ν := by positivity
  have hsum := TauCeti.Probability.hasSum_cdf_noncentralChiSquaredMeasure
    h2ν (Real.toNNReal (a ^ 2)) (b ^ 2)
  have hnonneg : ∀ n : ℕ,
      0 ≤ (Real.exp (-(Real.toNNReal (a ^ 2) : ℝ) / 2) *
            ((Real.toNNReal (a ^ 2) : ℝ) / 2) ^ n / (n.factorial : ℝ)) *
        cdf (TauCeti.Probability.chiSquaredMeasure (2 * ν + 2 * (n : ℝ))) (b ^ 2) := by
    intro n
    exact mul_nonneg (by positivity) (cdf_nonneg _ _)
  have h0 := le_hasSum hsum 0 (fun n _ ↦ hnonneg n)
  rw [one_sub_marcumQ_eq_cdf ν a hb]
  refine le_trans ?_ h0
  simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, TauCeti.Probability.cdf_chiSquaredMeasure_eq (by positivity : 0 < 2 * ν),
    Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
  have hshape : (2 * ν) / 2 = ν := by ring
  rw [hshape]
  have hle := exp_neg_mul_rpow_div_Gamma_add_one_le_regularizedGamma hν
    (by positivity : 0 ≤ b ^ 2 / 2)
  calc
    Real.exp (-(b ^ 2 / 2)) * (((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2))
      = Real.exp (-a ^ 2 / 2) *
          (Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1))) := by
      ring
    _ ≤ Real.exp (-a ^ 2 / 2) * TauCeti.regularizedGamma ν (b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Global non-asymptotic upper bound for `1 - marcumQ ν a b` (`ν > 0`, `b ≥ 0`):
$$1 - Q_\nu(a, b) \le \exp\!\left(\frac{a^2 b^2}{4 \nu}\right)
  \frac{(b^2 / 2)^\nu}{\Gamma(\nu + 1)} e^{-a^2 / 2}.$$ -/
theorem one_sub_marcumQ_le_exp_mul {ν : ℝ} (hν : 0 < ν) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQ ν a b ≤
      Real.exp (a ^ 2 * b ^ 2 / (4 * ν)) *
        (((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2)) := by
  have h2ν : 0 ≤ 2 * ν := by positivity
  have hsum := TauCeti.Probability.hasSum_cdf_noncentralChiSquaredMeasure
    h2ν (Real.toNNReal (a ^ 2)) (b ^ 2)
  let y : ℝ := b ^ 2 / 2
  have hy : 0 ≤ y := by positivity
  let C : ℝ := Real.exp (-a ^ 2 / 2) * (y ^ ν / Real.Gamma (ν + 1))
  let z : ℝ := a ^ 2 * y / (2 * ν)
  have hexp_sum : HasSum (fun n : ℕ ↦ C * (z ^ n / (n.factorial : ℝ))) (C * Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z).mul_left C
  have hterm_le : ∀ n : ℕ,
      (Real.exp (-(Real.toNNReal (a ^ 2) : ℝ) / 2) *
        ((Real.toNNReal (a ^ 2) : ℝ) / 2) ^ n / (n.factorial : ℝ)) *
        cdf (TauCeti.Probability.chiSquaredMeasure (2 * ν + 2 * (n : ℝ))) (b ^ 2) ≤
      C * (z ^ n / (n.factorial : ℝ)) := by
    intro n
    have hdeg : 0 < 2 * ν + 2 * (n : ℝ) := by positivity
    rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hdeg, Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
    have hshape : (2 * ν + 2 * (n : ℝ)) / 2 = ν + (n : ℝ) := by ring
    rw [hshape]
    have hνn : 0 < ν + (n : ℝ) := by positivity
    have hP_le : TauCeti.regularizedGamma (ν + (n : ℝ)) y ≤
        y ^ ν / Real.Gamma (ν + 1) * (y / ν) ^ n := by
      calc
        TauCeti.regularizedGamma (ν + (n : ℝ)) y ≤
            y ^ (ν + (n : ℝ)) / Real.Gamma (ν + (n : ℝ) + 1) :=
          regularizedGamma_le_rpow_div_Gamma_add_one hνn hy
        _ ≤ y ^ (ν + (n : ℝ)) / (ν ^ n * Real.Gamma (ν + 1)) := by
          refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy _)
            (mul_pos (pow_pos hν n) (Real.Gamma_pos_of_pos (by positivity)))
            (pow_mul_Gamma_add_one_le_Gamma_add_nat_add_one hν n)
        _ = y ^ ν / Real.Gamma (ν + 1) * (y / ν) ^ n := by
          rcases hy.eq_or_lt with hy0 | hy_pos
          · rw [← hy0]
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · simp [Real.zero_rpow hνn.ne', zero_pow hn.ne']
          · rw [Real.rpow_add hy_pos, Real.rpow_natCast, div_pow (a := y)]
            ring
    have hweight_nonneg :
        0 ≤ Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ) := by positivity
    calc
      (Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
          TauCeti.regularizedGamma (ν + (n : ℝ)) y
        ≤ (Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
            (y ^ ν / Real.Gamma (ν + 1) * (y / ν) ^ n) :=
        mul_le_mul_of_nonneg_left hP_le hweight_nonneg
      _ = C * (z ^ n / (n.factorial : ℝ)) := by
        have hpow : (a ^ 2 / 2) ^ n * (y / ν) ^ n = z ^ n := by
          rw [← mul_pow]
          congr 1
          dsimp [z]
          ring
        calc
          Real.exp (-a ^ 2 / 2) * (a ^ 2 / 2) ^ n / (n.factorial : ℝ) *
              (y ^ ν / Real.Gamma (ν + 1) * (y / ν) ^ n)
            = C * ((a ^ 2 / 2) ^ n * (y / ν) ^ n / (n.factorial : ℝ)) := by
              dsimp [C]
              ring
          _ = C * (z ^ n / (n.factorial : ℝ)) := by rw [hpow]
  rw [one_sub_marcumQ_eq_cdf ν a hb]
  have hle := hasSum_le hterm_le hsum hexp_sum
  refine hle.trans_eq ?_
  dsimp [C, z, y]
  have harg : a ^ 2 * (b ^ 2 / 2) / (2 * ν) = a ^ 2 * b ^ 2 / (4 * ν) := by ring
  rw [harg]
  ring

/-- Small-argument asymptotic equivalence for `1 - marcumQ ν a b`: for every `ν > 0` and
`a ∈ ℝ`,
$$\lim_{b \to 0^+} \frac{1 - Q_\nu(a, b)}{\frac{(b^2 / 2)^\nu}{\Gamma(\nu + 1)} e^{-a^2 / 2}}
  = 1.$$ -/
theorem tendsto_one_sub_marcumQ_div_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    Tendsto
      (fun b : ℝ ↦
        (1 - marcumQ ν a b) / (((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlow : Tendsto (fun b : ℝ ↦ Real.exp (-(b ^ 2 / 2))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun b : ℝ ↦ Real.exp (-(b ^ 2 / 2)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hhigh : Tendsto (fun b : ℝ ↦ Real.exp (a ^ 2 * b ^ 2 / (4 * ν))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun b : ℝ ↦ Real.exp (a ^ 2 * b ^ 2 / (4 * ν)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    have hlead_pos : 0 < ((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2) := by
      have hb2 : 0 < b ^ 2 / 2 := by positivity
      have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hb2 ν) hG) (Real.exp_pos _)
    exact (le_div_iff₀ hlead_pos).mpr (exp_neg_mul_le_one_sub_marcumQ hν a hb.le)
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    have hlead_pos : 0 < ((b ^ 2 / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp (-a ^ 2 / 2) := by
      have hb2 : 0 < b ^ 2 / 2 := by positivity
      have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hb2 ν) hG) (Real.exp_pos _)
    exact (div_le_iff₀ hlead_pos).mpr (one_sub_marcumQ_le_exp_mul hν a hb.le)

/-- Natural-order factorial form of `tendsto_one_sub_marcumQ_div_nhdsGT_zero`: for `m ≥ 1` and
`a ∈ ℝ`,
$$\lim_{b \to 0^+} \frac{1 - Q_m(a, b)}{\frac{(b^2 / 2)^m}{m!} e^{-a^2 / 2}} = 1.$$ -/
theorem tendsto_one_sub_marcumQ_natCast_div_nhdsGT_zero {m : ℕ} (hm : 0 < m) (a : ℝ) :
    Tendsto
      (fun b : ℝ ↦
        (1 - marcumQ (m : ℝ) a b) /
          (((b ^ 2 / 2) ^ m / (m.factorial : ℝ)) * Real.exp (-a ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 1) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine (tendsto_one_sub_marcumQ_div_nhdsGT_zero hm_real a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b _
  have hGamma : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial m
  rw [Real.rpow_natCast, hGamma]

/-! ### Positive and Sharpness Witnesses -/

/-- Interior positivity witness: `0 < 1 - marcumQ 1 1 1 ∧ 1 - marcumQ 1 1 1 < 1`. -/
theorem one_sub_marcumQ_witness :
    0 < 1 - marcumQ 1 1 1 ∧ 1 - marcumQ 1 1 1 < 1 := by
  refine ⟨?_, ?_⟩
  · have hlow := exp_neg_mul_le_one_sub_marcumQ (ν := 1) one_pos 1 zero_le_one
    have hpos :
        0 < Real.exp (-(1 ^ 2 / 2)) *
          (((1 ^ 2 / 2) ^ (1 : ℝ) / Real.Gamma ((1 : ℝ) + 1)) * Real.exp (-1 ^ 2 / 2)) := by
      have hG : 0 < Real.Gamma ((1 : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    exact hpos.trans_le hlow
  · linarith [marcumQ_pos (ν := 1) one_pos 1 1]

/-- Threshold-nonnegativity sharpness witness: at `b = -1 < 0`, `1 - marcumQ 1 0 (-1) = 0` whereas
the Poisson-Gamma series at `(-1)^2 / 2` is strictly positive (`1 - exp(-1/2) > 0`). -/
theorem not_one_sub_marcumQ_eq_tsum_neg :
    1 - marcumQ 1 0 (-1) ≠
      ∑' n : ℕ,
        (Real.exp (-(0 : ℝ) ^ 2 / 2) * ((0 : ℝ) ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
          TauCeti.regularizedGamma (1 + (n : ℝ)) ((-1 : ℝ) ^ 2 / 2) := by
  have hlhs : 1 - marcumQ 1 0 (-1) = 0 := by
    rw [marcumQ_of_neg 1 0 (by norm_num : (-1 : ℝ) < 0), sub_self]
  have hrhs :
      (∑' n : ℕ,
        (Real.exp (-(0 : ℝ) ^ 2 / 2) * ((0 : ℝ) ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
          TauCeti.regularizedGamma (1 + (n : ℝ)) ((-1 : ℝ) ^ 2 / 2)) =
      TauCeti.regularizedGamma 1 (1 / 2) := by
    rw [tsum_eq_single 0]
    · norm_num
    · intro n hn
      simp [zero_pow hn]
  rw [hlhs, hrhs, TauCeti.regularizedGamma_one (by norm_num)]
  have hexp : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ProbabilityTheory
