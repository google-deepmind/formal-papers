module

public import Mathlib.Probability.CDF
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.NoncentralChi.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution

/-!
# Marcum Q-Function

Reusable foundations in Lean with standard Lean axioms for the first-order Marcum $Q$-function
$Q_1(a, b)$, defined as the upper-tail probability of a noncentral $\chi^2$ random variable with
$2$ degrees of freedom and noncentrality parameter $a^2$ above $b^2$ (and $1$ for $b < 0$):
$$
  Q_1(a, b) =
  \begin{cases}
    1 - F_{\chi^2_2(a^2)}(b^2), & b \ge 0, \\
    1, & b < 0.
  \end{cases}
$$

## Main declarations

* `ProbabilityTheory.marcumQ1`: the first-order Marcum $Q$-function $Q_1(a, b)$.
* `ProbabilityTheory.marcumQ1_def`, `ProbabilityTheory.marcumQ1_of_nonneg`,
  `ProbabilityTheory.marcumQ1_of_neg`, `ProbabilityTheory.marcumQ1_eq_measureReal_Ioi`:
  defining cases and upper-tail measure representation.
* `ProbabilityTheory.marcumQ1_nonneg`, `ProbabilityTheory.marcumQ1_le_one`:
  unit-interval bounds $0 \le Q_1(a, b) \le 1$.
* `ProbabilityTheory.marcumQ1_zero_right`, `ProbabilityTheory.marcumQ1_zero_left`:
  boundary values $Q_1(a, 0) = 1$ and $Q_1(0, b) = \exp(-b^2 / 2)$ for $b \ge 0$.
* `ProbabilityTheory.hasSum_marcumQ1`, `ProbabilityTheory.marcumQ1_eq_tsum`:
  Poisson–Erlang series representation for $b \ge 0$.
* `ProbabilityTheory.marcumQ1_eq_integral_besselI0_of_nonneg`,
  `ProbabilityTheory.marcumQ1_eq_integral_besselI0`:
  modified Bessel integral representation on $(b, \infty)$ for $a \ge 0$ and $b \ge 0$.
* `ProbabilityTheory.continuous_marcumQ1_right`, `ProbabilityTheory.measurable_marcumQ1`,
  `ProbabilityTheory.measurable_marcumQ1_left`, `ProbabilityTheory.measurable_marcumQ1_right`,
  `ProbabilityTheory.strictAntiOn_marcumQ1_right`,
  `ProbabilityTheory.strictMonoOn_marcumQ1_left`:
  continuity in $b$, joint and marginal measurability, and strict monotonicity in each argument.
* `ProbabilityTheory.marcumQ1_zero_sqrt_two_mul_log_two`,
  `ProbabilityTheory.exp_neg_sq_div_two_lt_marcumQ1`:
  concrete evaluation and strict lower bound witnesses.

## References

* Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, Zhiwei Xu, *CFAR based NOMP for Line Spectral
  Estimation and Detection*, arXiv:2210.10302 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### 1. Definition and Basic Measure Identities -/

/-- The first-order Marcum $Q$-function $Q_1(a, b)$, defined for $b \ge 0$ as the upper-tail
probability $1 - F_{\chi^2_2(a^2)}(b^2)$ of a noncentral $\chi^2$ distribution with $2$ degrees of
freedom and noncentrality $a^2$, and extended by $1$ for $b < 0$. -/
noncomputable def marcumQ1 (a b : ℝ) : ℝ :=
  if 0 ≤ b then
    1 - cdf
      (TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))) (b ^ 2)
  else 1

/-- Unfolding lemma for `ProbabilityTheory.marcumQ1`. -/
theorem marcumQ1_def (a b : ℝ) :
    marcumQ1 a b =
      if 0 ≤ b then
        1 - cdf
          (TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))) (b ^ 2)
      else 1 :=
  rfl

/-- Evaluation of `ProbabilityTheory.marcumQ1` on the nonnegative half-line $b \ge 0$. -/
theorem marcumQ1_of_nonneg {a b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 a b =
      1 - cdf
        (TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))) (b ^ 2) := by
  rw [marcumQ1, ite_eq_left hb]

/-- Evaluation of `ProbabilityTheory.marcumQ1` on the negative half-line $b < 0$. -/
theorem marcumQ1_of_neg {a b : ℝ} (hb : b < 0) : marcumQ1 a b = 1 := by
  rw [marcumQ1, ite_eq_right (not_le.mpr hb)]

/-- Symmetry of `ProbabilityTheory.marcumQ1` under sign flip in the first parameter. -/
@[simp]
theorem marcumQ1_neg_left (a b : ℝ) : marcumQ1 (-a) b = marcumQ1 a b := by
  simp [marcumQ1_def]

/-- For $b \ge 0$, $Q_1(a, b)$ equals the real measure of $(b^2, \infty)$ under the noncentral
$\chi^2_2(a^2)$ law. -/
theorem marcumQ1_eq_measureReal_Ioi {a b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 a b =
      (TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))).real
        (Set.Ioi (b ^ 2)) := by
  have := isProbabilityMeasure_noncentralChiSquaredMeasure
    (by norm_num : (0 : ℝ) ≤ 2) (Real.toNNReal (a ^ 2))
  rw [marcumQ1_of_nonneg hb, cdf_eq_real, ← compl_Ioi,
    measureReal_compl measurableSet_Ioi]
  simp [measureReal_def]

/-! ### 2. Unit-Interval Bounds and Boundary Values -/

/-- `ProbabilityTheory.marcumQ1` is everywhere nonnegative. -/
theorem marcumQ1_nonneg (a b : ℝ) : 0 ≤ marcumQ1 a b := by
  by_cases hb : 0 ≤ b
  · rw [marcumQ1_of_nonneg hb]
    exact sub_nonneg.mpr (cdf_le_one _ _)
  · rw [marcumQ1_of_neg (not_le.mp hb)]
    exact zero_le_one

/-- `ProbabilityTheory.marcumQ1` is everywhere bounded above by $1$. -/
theorem marcumQ1_le_one (a b : ℝ) : marcumQ1 a b ≤ 1 := by
  by_cases hb : 0 ≤ b
  · rw [marcumQ1_of_nonneg hb]
    exact sub_le_self 1 (cdf_nonneg _ _)
  · rw [marcumQ1_of_neg (not_le.mp hb)]

/-- At $b = 0$, $Q_1(a, 0) = 1$ for every $a \in \mathbb{R}$. -/
@[simp]
theorem marcumQ1_zero_right (a : ℝ) : marcumQ1 a 0 = 1 := by
  rw [marcumQ1_of_nonneg le_rfl, zero_pow two_ne_zero,
    cdf_noncentralChiSquaredMeasure_zero (by norm_num)]
  simp

/-- At $a = 0$ and $b \ge 0$, $Q_1(0, b) = \exp(-b^2 / 2)$. -/
theorem marcumQ1_zero_left {b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 0 b = Real.exp (-(b ^ 2 / 2)) := by
  rw [marcumQ1_of_nonneg hb, show Real.toNNReal ((0 : ℝ) ^ 2) = 0 by simp,
    noncentralChiSquaredMeasure_zero_noncentrality,
    cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 2), div_self two_ne_zero,
    TauCeti.regularizedGamma_one (by positivity), sub_sub_cancel]

/-! ### 3. Poisson–Erlang Series Representation -/

/-- The Poisson–Erlang series converges to $Q_1(a, b)$ for all $a \in \mathbb{R}$ and $b \ge 0$. -/
theorem hasSum_marcumQ1 (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n !) *
        (Real.exp (-(b ^ 2 / 2)) *
          ∑ k ∈ Finset.range (n + 1), (b ^ 2 / 2) ^ k / k !))
      (marcumQ1 a b) := by
  let l : ℝ≥0 := Real.toNNReal (a ^ 2)
  have hl : (l : ℝ) = a ^ 2 := Real.coe_toNNReal _ (sq_nonneg a)
  have hpois : HasSum (fun n : ℕ ↦ Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n !) 1 := by
    have hexp_sum : HasSum (fun n : ℕ ↦ (a ^ 2 / 2) ^ n / (n ! : ℝ)) (Real.exp (a ^ 2 / 2)) := by
      simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_summable (a ^ 2 / 2)).hasSum
    have h := hexp_sum.mul_left (Real.exp (-(a ^ 2 / 2)))
    have hexp : Real.exp (-(a ^ 2 / 2)) * Real.exp (a ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hexp] at h
    refine h.congr_fun fun n ↦ ?_
    ring
  have hcdf : HasSum (fun n : ℕ ↦
      (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n !) *
        (1 - Real.exp (-(b ^ 2 / 2)) *
          ∑ k ∈ Finset.range (n + 1), (b ^ 2 / 2) ^ k / k !))
      (cdf (noncentralChiSquaredMeasure 2 l) (b ^ 2)) := by
    refine (hasSum_cdf_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2) l (b ^ 2)).congr_fun
      fun n ↦ ?_
    have hdeg : (0 : ℝ) < 2 + 2 * n := by positivity
    have hhalf : (2 + 2 * (n : ℝ)) / 2 = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [cdf_chiSquaredMeasure_eq hdeg, hhalf,
      TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero n) (by positivity), hl, neg_div]
  rw [marcumQ1_of_nonneg hb]
  refine (hpois.sub hcdf).congr_fun fun n ↦ ?_
  ring

/-- For $a \in \mathbb{R}$ and $b \ge 0$, $Q_1(a, b)$ equals the infinite sum of its Poisson–Erlang
series. -/
theorem marcumQ1_eq_tsum (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 a b = ∑' n : ℕ,
      (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n !) *
        (Real.exp (-(b ^ 2 / 2)) *
          ∑ k ∈ Finset.range (n + 1), (b ^ 2 / 2) ^ k / k !) :=
  (hasSum_marcumQ1 a hb).tsum_eq.symm

/-! ### 4. Modified Bessel Integral Representation -/

/-- For $a \ge 0$ and $b \ge 0$, $Q_1(a, b)$ admits the Rice / modified Bessel integral
representation over $(b, \infty)$, including the Rayleigh boundary $a = 0$. -/
theorem marcumQ1_eq_integral_besselI0_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    marcumQ1 a b =
      ∫ y in Set.Ioi b, y * Real.exp (-((y ^ 2 + a ^ 2) / 2)) * Real.besselI 0 (a * y) := by
  let ν : ℝ≥0 := ⟨a, ha⟩
  have hν_sq : ν ^ 2 = Real.toNNReal (a ^ 2) := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg a)]
    rfl
  let μ : Measure ℝ := noncentralChiMeasure 2 ν 1
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_noncentralChiMeasure (by norm_num : (0 : ℝ) ≤ 2) one_pos
  have hcdf_eq : cdf μ b =
      cdf (noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))) (b ^ 2) := by
    rw [cdf_noncentralChiMeasure_eq one_pos b, ite_eq_right (not_lt.mpr hb), div_one, hν_sq]
  have hq_meas : marcumQ1 a b = (μ (Set.Ioi b)).toReal := by
    rw [marcumQ1_of_nonneg hb, ← hcdf_eq, cdf_eq_real, ← compl_Ioi,
      measureReal_compl measurableSet_Ioi]
    simp [measureReal_def]
  have hdens : μ = volume.withDensity (noncentralChiPDF 2 ν 1) :=
    noncentralChiMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 2) one_pos
  have hlint :
      ∫⁻ y in Set.Ioi b, ENNReal.ofReal (noncentralChiPDFReal 2 ν 1 y) = μ (Set.Ioi b) := by
    simp_rw [← noncentralChiPDF_eq_ofReal]
    rw [hdens, withDensity_apply _ measurableSet_Ioi]
  have hint_pdf : ∫ y in Set.Ioi b, noncentralChiPDFReal 2 ν 1 y = marcumQ1 a b := by
    rw [hq_meas, ← hlint, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ noncentralChiPDFReal_nonneg 2 ν 1 y)
      (measurable_noncentralChiPDFReal 2 ν 1).aestronglyMeasurable.restrict]
  rw [← hint_pdf]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : b < y) ↦ ?_
  have hy_pos : 0 < y := hb.trans_lt hy
  have hscale : ν / (1 : ℝ).toNNReal = ν := by
    ext
    simp
  have hpdf := noncentralChiPDFReal_two_div_scale_eq_besselI ν one_pos hy_pos
  rw [hscale] at hpdf
  rw [hpdf]
  have ha_eq : (ν : ℝ) = a := rfl
  rw [ha_eq]
  ring_nf

/-- For $a > 0$ and $b \ge 0$, $Q_1(a, b)$ admits the Rice / modified Bessel integral
representation over $(b, \infty)$. -/
theorem marcumQ1_eq_integral_besselI0 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    marcumQ1 a b =
      ∫ y in Set.Ioi b, y * Real.exp (-((y ^ 2 + a ^ 2) / 2)) * Real.besselI 0 (a * y) :=
  marcumQ1_eq_integral_besselI0_of_nonneg ha.le hb

/-! ### 5. Continuity, Measurability, and Strict Monotonicity -/

/-- For every fixed $a \in \mathbb{R}$, $b \mapsto Q_1(a, b)$ is continuous on $\mathbb{R}$. -/
theorem continuous_marcumQ1_right (a : ℝ) : Continuous (marcumQ1 a) := by
  have hcdf : Continuous (cdf (noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2)))) :=
    continuous_cdf_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) < 2) _
  let g : ℝ → ℝ := fun b ↦
    1 - cdf (noncentralChiSquaredMeasure 2 (Real.toNNReal (a ^ 2))) (b ^ 2)
  have hg : Continuous g := continuous_const.sub (hcdf.comp (continuous_pow 2))
  have hleft : ContinuousOn (marcumQ1 a) (Set.Iic 0) := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun b (hb : b ≤ 0) ↦ ?_
    rcases hb.eq_or_lt with rfl | hb_neg
    · exact marcumQ1_zero_right a
    · exact marcumQ1_of_neg hb_neg
  have hright : ContinuousOn (marcumQ1 a) (Set.Ici 0) :=
    hg.continuousOn.congr fun b (hb : 0 ≤ b) ↦ marcumQ1_of_nonneg hb
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

/-- `ProbabilityTheory.marcumQ1` is jointly Borel measurable in $(a, b) \in \mathbb{R} \times
\mathbb{R}$. -/
@[fun_prop]
theorem measurable_marcumQ1 : Measurable fun p : ℝ × ℝ ↦ marcumQ1 p.1 p.2 := by
  have hseries : Measurable fun p : ℝ × ℝ ↦ ∑' n : ℕ,
      (Real.exp (-(p.1 ^ 2 / 2)) * (p.1 ^ 2 / 2) ^ n / (n ! : ℝ)) *
        (Real.exp (-(p.2 ^ 2 / 2)) *
          ∑ k ∈ Finset.range (n + 1), (p.2 ^ 2 / 2) ^ k / (k ! : ℝ)) := by
    refine Measurable.tsum fun n ↦ Measurable.mul (by fun_prop) ?_
    refine Measurable.mul (by fun_prop) ?_
    exact Finset.measurable_sum _ fun k _ ↦ by fun_prop
  have heq : (fun p : ℝ × ℝ ↦ marcumQ1 p.1 p.2) = fun p : ℝ × ℝ ↦ if 0 ≤ p.2 then
      ∑' n : ℕ, (Real.exp (-(p.1 ^ 2 / 2)) * (p.1 ^ 2 / 2) ^ n / (n ! : ℝ)) *
        (Real.exp (-(p.2 ^ 2 / 2)) *
          ∑ k ∈ Finset.range (n + 1), (p.2 ^ 2 / 2) ^ k / (k ! : ℝ)) else 1 := by
    ext p
    by_cases hp : 0 ≤ p.2
    · rw [ite_eq_left hp, marcumQ1_eq_tsum p.1 hp]
    · rw [ite_eq_right hp, marcumQ1_of_neg (not_le.mp hp)]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) hseries measurable_const

/-- For every fixed $b \in \mathbb{R}$, $a \mapsto Q_1(a, b)$ is Borel measurable. -/
@[fun_prop]
theorem measurable_marcumQ1_left (b : ℝ) : Measurable (fun a ↦ marcumQ1 a b) :=
  measurable_marcumQ1.comp (measurable_id.prodMk measurable_const)

/-- For every fixed $a \in \mathbb{R}$, $b \mapsto Q_1(a, b)$ is Borel measurable. -/
@[fun_prop]
theorem measurable_marcumQ1_right (a : ℝ) : Measurable (marcumQ1 a) :=
  (continuous_marcumQ1_right a).measurable

/-- For every $a \in \mathbb{R}$, $b \mapsto Q_1(a, b)$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_marcumQ1_right (a : ℝ) : StrictAntiOn (marcumQ1 a) (Set.Ici 0) := by
  intro b₁ (hb₁ : 0 ≤ b₁) b₂ (hb₂ : 0 ≤ b₂) hb
  rw [marcumQ1_of_nonneg hb₁, marcumQ1_of_nonneg hb₂, sub_lt_sub_iff_left]
  exact strictMonoOn_cdf_noncentralChiSquaredMeasure
    (by norm_num : (0 : ℝ) ≤ 2) (Or.inl (by norm_num))
    (sq_nonneg b₁) (sq_nonneg b₂) (pow_lt_pow_left₀ hb hb₁ two_ne_zero)

/-- For every $b > 0$, $a \mapsto Q_1(a, b)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_marcumQ1_left {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ marcumQ1 a b) (Set.Ici 0) := by
  intro a₁ (ha₁ : 0 ≤ a₁) a₂ (ha₂ : 0 ≤ a₂) ha
  dsimp only
  rw [marcumQ1_of_nonneg hb.le, marcumQ1_of_nonneg hb.le, sub_lt_sub_iff_left]
  let l₁ : ℝ≥0 := Real.toNNReal (a₁ ^ 2)
  let l₂ : ℝ≥0 := Real.toNNReal (a₂ ^ 2)
  have hl : l₁ < l₂ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sq_nonneg a₁),
      Real.coe_toNNReal _ (sq_nonneg a₂)]
    exact pow_lt_pow_left₀ ha ha₁ two_ne_zero
  let δ : ℝ≥0 := l₂ - l₁
  have hδ_pos : 0 < δ := tsub_pos_of_lt hl
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hl_add : l₁ + δ = l₂ := add_tsub_cancel_of_le hl.le
  let μ₁ : Measure ℝ := noncentralChiSquaredMeasure 2 l₁
  let ν : Measure ℝ := noncentralChiSquaredMeasure 0 δ
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2) l₁
  have hprob₂ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 0) δ
  have hconv : noncentralChiSquaredMeasure 2 l₂ = μ₁ ∗ ν := by
    rw [noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
      (by norm_num : (0 : ℝ) ≤ 2) le_rfl l₁ δ, add_zero, hl_add]
  let x : ℝ := b ^ 2
  have hx_pos : 0 < x := sq_pos_of_pos hb
  let P : Measure (ℝ × ℝ) := μ₁.prod ν
  let A : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' Set.Iic x
  let B : Set (ℝ × ℝ) := Set.Iic x ×ˢ Set.univ
  let R : Set (ℝ × ℝ) := Set.Ioc (x / 2) x ×ˢ Set.Ioi (x / 2)
  have hA_meas : MeasurableSet A := measurableSet_Iic.preimage (by fun_prop)
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioi
  have hdisj : Disjoint A R := by
    refine Set.disjoint_left.2 fun z hzA hzR ↦ ?_
    simp only [A, mem_preimage, mem_Iic, R, mem_prod, mem_Ioc, mem_Ioi] at hzA hzR
    linarith
  have hAB : A ≤ᵐ[P] B := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_nonneg_noncentralChiSquaredMeasure 0 δ)] with z hz hzA
    exact ⟨le_trans (le_add_of_nonneg_right hz) hzA, mem_univ _⟩
  have hunion : A ∪ R ≤ᵐ[P] B := by
    filter_upwards [hAB] with z hz hzu
    rcases hzu with hzA | hzR
    · exact hz hzA
    · exact ⟨hzR.1.2, mem_univ _⟩
  have hcdf_conv : cdf (μ₁ ∗ ν) x = P.real A := by
    rw [cdf_eq_real, measureReal_def, Measure.conv,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hcdf_fst : cdf μ₁ x = P.real B := by
    rw [cdf_eq_real, measureReal_def, measureReal_def]
    dsimp only [P, B]
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hP_union : P.real A + P.real R ≤ P.real B := by
    rw [← measureReal_union hdisj hR_meas]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hunion)
  have hR_pos : 0 < P.real R := by
    have hR_eq : P.real R = μ₁.real (Set.Ioc (x / 2) x) * ν.real (Set.Ioi (x / 2)) := by
      rw [measureReal_def, measureReal_def, measureReal_def]
      dsimp only [P, R]
      rw [Measure.prod_prod, ENNReal.toReal_mul]
    have hμ₁_pos : 0 < μ₁.real (Set.Ioc (x / 2) x) := by
      have hcdf_lt : cdf μ₁ (x / 2) < cdf μ₁ x :=
        strictMonoOn_cdf_noncentralChiSquaredMeasure
          (by norm_num : (0 : ℝ) ≤ 2) (Or.inl (by norm_num))
          (half_pos hx_pos).le hx_pos.le (half_lt_self hx_pos)
      rw [cdf_eq_real, cdf_eq_real] at hcdf_lt
      have hdiff : Set.Iic x \ Set.Iic (x / 2) = Set.Ioc (x / 2) x := by
        ext y
        simp [and_comm]
      rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.2 (half_le_self hx_pos.le))
        measurableSet_Iic]
      exact sub_pos.mpr hcdf_lt
    have hν_pos : 0 < ν.real (Set.Ioi (x / 2)) := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic]
      have hsub : 1 - cdf ν (x / 2) > 0 := sub_pos.mpr (cdf_noncentralChiSquaredMeasure_lt_one
        (by norm_num : (0 : ℝ) ≤ 0) (Or.inr hδ_ne) (x / 2))
      simpa [measureReal_def, cdf_eq_real] using hsub
    rw [hR_eq]
    exact mul_pos hμ₁_pos hν_pos
  rw [hconv]
  change cdf (μ₁ ∗ ν) x < cdf μ₁ x
  linarith

/-! ### 6. Concrete Evaluation and Lower-Bound Witnesses -/

/-- Exact median witness at zero noncentrality: $Q_1(0, \sqrt{2 \ln 2}) = 1 / 2$. -/
theorem marcumQ1_zero_sqrt_two_mul_log_two :
    marcumQ1 0 (Real.sqrt (2 * Real.log 2)) = 1 / 2 := by
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  rw [marcumQ1_zero_left (Real.sqrt_nonneg _), Real.sq_sqrt hlog]
  have hdiv : -(2 * Real.log 2 / 2) = -Real.log 2 := by ring
  rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Strict lower bound $e^{-b^2 / 2} < Q_1(a, b)$ for all positive $a > 0$ and $b > 0$. -/
theorem exp_neg_sq_div_two_lt_marcumQ1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(b ^ 2 / 2)) < marcumQ1 a b := by
  simpa only [marcumQ1_zero_left hb.le] using
    strictMonoOn_marcumQ1_left hb le_rfl ha.le ha

end ProbabilityTheory

end
