module

public import PaperLib.Probability.Distributions.ExponentialPerturbation
public import PaperLib.Probability.Renewal.DefectiveRenewal.Kernel
public import PaperLib.Probability.Renewal.LordenExcess
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Quantitative Exponential Approximation for Geometric Convolutions

This module establishes Mark Brown's quantitative Rényi theorem (*Ann. Probab.* **18**(3) (1990),
1388–1402, Theorem 2.1(ii)), bounding the Kolmogorov–Smirnov distance between a normalized
compound geometric sum of nonnegative independent and identically distributed random variables
with finite second moment and the unit-rate exponential distribution
`ProbabilityTheory.expMeasure 1`:

1. **Geometric convolution of a measure (`MeasureTheory.Measure.geometricConvolution`)**:
   defines $G_0 = \sum_{k = 0}^\infty p (1 - p)^k F^{*k}$, proves it is a probability measure for
   $p \in (0, 1]$, establishes pushforward compatibility along additive monoid homomorphisms, and
   computes its mean $\frac{1 - p}{p}\,\mu_1(F)$ for $p \in (0, 1)$.
2. **Time-domain excess decomposition and measure-level Brown bounds**:
   expresses the survival error $e^{-t / \mu_U} - G_0((t, \infty))$ as the difference of two
   nonnegative convolutions of $G_0$ with the normalized integrated excess tail $f_e$ and its
   exponentially smoothed counterpart $g_e$, and combines Lorden's integrated-tail series bound
   with the second-moment tail identity to obtain
   $$D_{\mathrm{KS}}\!\left(\bigl(u \mapsto u / \mu_U\bigr)_\# G_0,\, \mathrm{Exp}(1)\right)
     \le p \max\!\left(\rho_2,\, \frac{\rho_2}{2(1 - p)}\right), \qquad
     \rho_2 \coloneqq \frac{\mu_2(F)}{\mu_1(F)^2}.$$
3. **Compound geometric random sums**: proves the random-variable form of Brown's Theorem 2.1(ii)
   and its corollary $\le \rho_2 p$ for $p \le 1 / 2$ when $N \sim \mathrm{Geom}(p)$ is
   independent of i.i.d. nonnegative steps $(X_i)_{i \in \mathbb{N}}$.
4. **Sharpness and non-vacuity benchmarks**: proves that $X_i \sim \mathrm{Exp}(1)$ attains exact
   Kolmogorov–Smirnov distance $p > 0$ (rate optimality of $\Theta(p)$) and that degenerate steps
   $X_i \equiv 0$ give distance $1$ (necessity of $\mathbb{P}(X_0 = 0) < 1$).

## Main declarations

- `MeasureTheory.Measure.geometricConvolution`,
  `MeasureTheory.Measure.isProbabilityMeasure_geometricConvolution`,
  `MeasureTheory.Measure.integrable_and_integral_coe_geometricConvolution`.
- `MeasureTheory.Measure.abs_exp_sub_geometricConvolution_real_Ioi_le`,
  `MeasureTheory.Measure.kolmogorovSmirnovDist_map_div_geometricConvolution_le`,
  `MeasureTheory.Measure.kolmogorovSmirnovDist_map_div_geometricConvolution_le_of_le_half`.
- `ProbabilityTheory.integral_sum_range_geometricMeasure`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_range_geometricMeasure_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_range_geometricMeasure_le_of_le_half`,
  `ProbabilityTheory.kolmogorovSmirnovDist_compoundRandomSum_geometricMeasure_le`.
- `ProbabilityTheory.geometricConvolution_nnrealExpMeasure_one_real_Ioi`,
  `ProbabilityTheory.kolmogorovSmirnovDist_geometricConvolution_nnrealExpMeasure_one`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dirac_zero_expMeasure_one`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_range_zero_eq_one`.

## References

* Sichen Wang, Zhipeng Lu, *On Completion Times under Memoryless Catastrophe*, arXiv:2609.16566
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### 1. Geometric Convolution of a Measure -/

section GeometricConvolutionDef

/-- The *geometric convolution* `F.geometricConvolution p` of a measure `F` on an additive monoid
`α` at parameter `p : ℝ`, defined as the mixture
`∑_{k = 0}^∞ p (1 - p)^k F^{∗k}` of convolution powers of `F`. -/
def geometricConvolution {α : Type*} [MeasurableSpace α] [AddMonoid α]
    (F : Measure α) (p : ℝ) : Measure α :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ k) • F.convolutionPower k

/-- Definitional equation for `MeasureTheory.Measure.geometricConvolution`. -/
theorem geometricConvolution_def {α : Type*} [MeasurableSpace α] [AddMonoid α]
    (F : Measure α) (p : ℝ) :
    F.geometricConvolution p =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ k) • F.convolutionPower k :=
  (rfl)

/-- Evaluation of `F.geometricConvolution p` on a measurable set `s`. -/
@[simp, grind =]
theorem geometricConvolution_apply {α : Type*} [MeasurableSpace α] [AddMonoid α]
    (F : Measure α) (p : ℝ) {s : Set α} (hs : MeasurableSet s) :
    F.geometricConvolution p s =
      ∑' k : ℕ, ENNReal.ofReal (p * (1 - p) ^ k) * F.convolutionPower k s := by
  rw [geometricConvolution_def, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]

private lemma hasSum_geometric_weights {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  have hgeom := hasSum_geometric_of_lt_one hq0 hq1
  have hmul := hgeom.mul_left p
  rwa [sub_sub_cancel, mul_inv_cancel₀ hp0.ne'] at hmul

/-- For `p ∈ (0, 1]` and any probability measure `F` on an additive monoid `α`,
`F.geometricConvolution p` is a probability measure. -/
theorem isProbabilityMeasure_geometricConvolution {α : Type*} [MeasurableSpace α] [AddMonoid α]
    (F : Measure α) [IsProbabilityMeasure F] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (F.geometricConvolution p) := by
  refine ⟨?_⟩
  rw [geometricConvolution_apply F p MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  have hnn (k : ℕ) : 0 ≤ p * (1 - p) ^ k :=
    mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1) k)
  have hsum := hasSum_geometric_weights hp0 hp1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Real-valued evaluation of `F.geometricConvolution p` on a measurable set `s` when
`F` is a probability measure and `p ∈ (0, 1]`. -/
theorem geometricConvolution_real_apply {α : Type*} [MeasurableSpace α] [AddMonoid α]
    (F : Measure α) [IsProbabilityMeasure F] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {s : Set α} (hs : MeasurableSet s) :
    (F.geometricConvolution p).real s =
      ∑' k : ℕ, p * (1 - p) ^ k * (F.convolutionPower k).real s := by
  rw [measureReal_def, geometricConvolution_apply F p hs]
  have hnn (k : ℕ) : 0 ≤ p * (1 - p) ^ k :=
    mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1) k)
  have hne (k : ℕ) :
      ENNReal.ofReal (p * (1 - p) ^ k) * F.convolutionPower k s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn k), measureReal_def]

/-- The geometric convolution of `Measure.dirac 0` at `p ∈ (0, 1]` is `Measure.dirac 0`. -/
theorem geometricConvolution_dirac_zero {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (Measure.dirac (0 : α)).geometricConvolution p = Measure.dirac 0 := by
  ext s hs
  rw [geometricConvolution_apply _ p hs]
  simp only [convolutionPower_dirac_zero]
  rw [ENNReal.tsum_mul_right]
  have hnn (k : ℕ) : 0 ≤ p * (1 - p) ^ k :=
    mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1) k)
  have hsum := hasSum_geometric_weights hp0 hp1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one,
    one_mul]

/-- Pushing `F.geometricConvolution p` forward along a measurable additive monoid homomorphism
equals the geometric convolution of the pushforward measure. -/
theorem map_geometricConvolution {α β : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] [MeasurableSpace β] [AddMonoid β] [MeasurableAdd₂ β]
    (F : Measure α) [SFinite F] (f : α →+ β) (hf : Measurable f) (p : ℝ) :
    (F.geometricConvolution p).map f = (F.map f).geometricConvolution p := by
  ext s hs
  rw [Measure.map_apply hf hs, geometricConvolution_apply _ p (hf hs),
    geometricConvolution_apply _ p hs]
  refine tsum_congr fun k ↦ ?_
  rw [← F.map_convolutionPower f hf k, Measure.map_apply hf hs]

end GeometricConvolutionDef

/-! ### 2. Time-Domain Excess Decomposition and Measure-Level Brown Bounds -/

section MeasureLevelBrown

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private def brownExp (μU : ℝ) (u : ℝ≥0) : ℝ :=
  Real.exp (-(u : ℝ) / μU)

private def normExcess (F : Measure ℝ≥0) (u : ℝ≥0) : ℝ :=
  F.excessTailIntegral u / F.renewalMean

private def smoothedExcess (F : Measure ℝ≥0) (μU : ℝ) (u : ℝ≥0) : ℝ :=
  ∫ v in (0 : ℝ)..(u : ℝ),
    (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v)

private lemma intervalIntegral_exp_excess_sub {μU : ℝ} (hμU : 0 < μU) (x u : ℝ≥0) :
    ∫ v in (0 : ℝ)..(u : ℝ),
        (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * ((x - Real.toNNReal v : ℝ≥0) : ℝ) =
      ((x - u : ℝ≥0) : ℝ) - ((x : ℝ) + μU) * brownExp μU u +
        μU * (if u < x then 1 else brownExp μU (u - x)) := by
  let c : ℝ≥0 := min u x
  let φ : ℝ → ℝ := fun v ↦
    (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * ((x - Real.toNNReal v : ℝ≥0) : ℝ)
  have hφ_cont : Continuous φ := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hφ_cont.intervalIntegrable (μ := volume) 0 (c : ℝ))
    (hφ_cont.intervalIntegrable (μ := volume) (c : ℝ) (u : ℝ))).symm
  dsimp only [φ] at hsplit
  rw [hsplit]
  have htail : ∫ v in (c : ℝ)..(u : ℝ), φ v = 0 := by
    have hcu : (c : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr (min_le_left u x)
    rcases le_or_gt u x with hux | hxu
    · have hceq : (c : ℝ) = (u : ℝ) := congrArg NNReal.toReal (min_eq_left hux)
      rw [hceq, intervalIntegral.integral_same]
    · have hceq : c = x := min_eq_right hxu.le
      have hzero : ∀ v ∈ Set.uIcc (c : ℝ) (u : ℝ), φ v = 0 := by
        intro v hv
        rw [Set.uIcc_of_le hcu] at hv
        have hxv : x ≤ Real.toNNReal v := by
          rw [Real.le_toNNReal_iff_coe_le (c.coe_nonneg.trans hv.1)]
          simpa only [hceq] using hv.1
        simp [φ, tsub_eq_zero_of_le hxv]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  dsimp only [φ] at htail
  rw [htail, add_zero]
  let H : ℝ → ℝ := fun v ↦ Real.exp (-((u : ℝ) - v) / μU) * ((x : ℝ) - v + μU)
  have hcongr : ∀ v ∈ Set.uIcc (0 : ℝ) (c : ℝ),
      φ v = (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * ((x : ℝ) - v) := by
    intro v hv
    rw [Set.uIcc_of_le c.coe_nonneg] at hv
    have hvx : (v : ℝ) ≤ (x : ℝ) := hv.2.trans (NNReal.coe_le_coe.mpr (min_le_right u x))
    have hvx' : Real.toNNReal v ≤ x := (Real.toNNReal_le_iff_le_coe).mpr hvx
    dsimp only [φ]
    rw [NNReal.coe_sub hvx', Real.coe_toNNReal v hv.1]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (c : ℝ),
      HasDerivAt H ((1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * ((x : ℝ) - v)) v := by
    intro v _
    have hd1 : HasDerivAt (fun w : ℝ ↦ -((u : ℝ) - w) / μU) (1 / μU) v := by
      have h0 : HasDerivAt (fun w : ℝ ↦ (w - (u : ℝ)) * μU⁻¹) (1 * μU⁻¹) v :=
        ((hasDerivAt_id v).sub_const (u : ℝ)).mul_const μU⁻¹
      convert h0 using 1
      · ext w; ring
      · ring
    have hd2 : HasDerivAt (fun w : ℝ ↦ Real.exp (-((u : ℝ) - w) / μU))
        (Real.exp (-((u : ℝ) - v) / μU) * (1 / μU)) v := hd1.exp
    have hd3 : HasDerivAt (fun w : ℝ ↦ (x : ℝ) - w + μU) (-1) v := by
      have h0 : HasDerivAt (fun w : ℝ ↦ ((x : ℝ) + μU) - id w) (0 - 1) v :=
        (hasDerivAt_const v ((x : ℝ) + μU)).sub (hasDerivAt_id v)
      convert h0 using 1
      · ext w; simp [sub_eq_add_neg, add_assoc, add_comm]
      · ring
    convert hd2.mul hd3 using 1
    field_simp [hμU.ne']
    ring
  have hint : IntervalIntegrable
      (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * ((x : ℝ) - v))
      volume 0 (c : ℝ) := Continuous.intervalIntegrable (by fun_prop) 0 (c : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H, brownExp]
  by_cases hux : u < x
  · have hceq : c = u := min_eq_left hux.le
    rw [hceq, ite_eq_left hux, NNReal.coe_sub hux.le]
    simp only [sub_self, zero_div, neg_zero, Real.exp_zero, one_mul, sub_zero]
    ring
  · have hxu : x ≤ u := le_of_not_gt hux
    have hceq : c = x := min_eq_right hxu
    rw [hceq, ite_eq_right hux, tsub_eq_zero_of_le hxu, NNReal.coe_zero, NNReal.coe_sub hxu]
    simp only [sub_self, zero_add, sub_zero]
    ring

private lemma excess_sub_smoothedExcess_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ≥0) :
    let μU := (1 - p) / p * F.renewalMean
    normExcess F u - smoothedExcess F μU u =
      (1 / p) * (brownExp μU u - (1 - p) * TauCeti.Probability.renewalConv (brownExp μU) F u) -
        ((1 - p) / p) * F.real (Set.Ioi u) := by
  intro μU
  have hμ1 : 0 < F.renewalMean := F.renewalMean_pos hF hm1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hμU : 0 < μU := mul_pos (div_pos hq0 hp0) hμ1
  let νu : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))
  have : IsFiniteMeasure νu := ⟨by simp [νu]⟩
  let Φ : ℝ × ℝ≥0 → ℝ := fun q ↦
    (1 / μU) * min 1 (Real.exp (-((u : ℝ) - q.1) / μU)) *
      ((q.2 - Real.toNNReal q.1 : ℝ≥0) : ℝ)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hdom_int : Integrable (fun q : ℝ × ℝ≥0 ↦ (1 / μU) * (q.2 : ℝ)) (νu.prod F) :=
    (integrable_const (1 / μU)).mul_prod hm1
  have hΦ_int : Integrable Φ (νu.prod F) := by
    refine hdom_int.mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hmin0 : 0 ≤ min 1 (Real.exp (-((u : ℝ) - q.1) / μU)) :=
      le_min zero_le_one (Real.exp_pos _).le
    have hmin1 : min 1 (Real.exp (-((u : ℝ) - q.1) / μU)) ≤ 1 := min_le_left _ _
    have hnn : 0 ≤ Φ q := mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμU.le) hmin0)
      (q.2 - Real.toNNReal q.1).coe_nonneg
    rw [Real.norm_of_nonneg hnn]
    calc Φ q
        ≤ (1 / μU) * 1 * ((q.2 - Real.toNNReal q.1 : ℝ≥0) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin1 (one_div_nonneg.mpr hμU.le))
            (q.2 - Real.toNNReal q.1).coe_nonneg
      _ ≤ (1 / μU) * (q.2 : ℝ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self)
            (one_div_nonneg.mpr hμU.le)
  have hswap := integral_prod_symm Φ hΦ_int
  rw [integral_prod Φ hΦ_int] at hswap
  have hlhs : (∫ v, ∫ x, Φ (v, x) ∂F ∂νu) = F.renewalMean * smoothedExcess F μU u := by
    have hcongr : ∀ v ∈ Set.Ioc (0 : ℝ) (u : ℝ),
        (∫ x, Φ (v, x) ∂F) = F.renewalMean *
          ((1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v)) := by
      intro v hv
      have hexp_le : Real.exp (-((u : ℝ) - v) / μU) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr hv.2)) hμU.le)
      have hmin_eq : min 1 (Real.exp (-((u : ℝ) - v) / μU)) =
          Real.exp (-((u : ℝ) - v) / μU) := min_eq_right hexp_le
      dsimp only [Φ, normExcess]
      simp_rw [hmin_eq]
      rw [integral_const_mul, ← F.excessTailIntegral_eq_integral_sub]
      field_simp [hμ1.ne']
    dsimp only [smoothedExcess, νu]
    rw [intervalIntegral.integral_of_le u.coe_nonneg,
      setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
  have hrhs_pt (x : ℝ≥0) :
      (∫ v, Φ (v, x) ∂νu) = ((x - u : ℝ≥0) : ℝ) - ((x : ℝ) + μU) * brownExp μU u +
        μU * (if u < x then 1 else brownExp μU (u - x)) := by
    have hcongr : ∀ v ∈ Set.Ioc (0 : ℝ) (u : ℝ),
        Φ (v, x) = (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) *
          ((x - Real.toNNReal v : ℝ≥0) : ℝ) := by
      intro v hv
      have hexp_le : Real.exp (-((u : ℝ) - v) / μU) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr hv.2)) hμU.le)
      dsimp only [Φ]
      rw [min_eq_right hexp_le]
    dsimp only [νu]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le u.coe_nonneg]
    exact intervalIntegral_exp_excess_sub hμU x u
  have hite_eq : (fun x : ℝ≥0 ↦ if u < x then (1 : ℝ) else brownExp μU (u - x)) =
      (Set.Ioi u).indicator (fun _ ↦ (1 : ℝ)) +
        (Set.Iic u).indicator (fun x ↦ brownExp μU (u - x)) := by
    ext x
    by_cases hux : u < x
    · rw [ite_eq_left hux, Pi.add_apply, Set.indicator_of_mem hux,
        Set.indicator_of_notMem (not_le_of_gt hux), add_zero]
    · rw [ite_eq_right hux, Pi.add_apply, Set.indicator_of_notMem hux,
        Set.indicator_of_mem (le_of_not_gt hux), zero_add]
  have hbh_meas : Measurable (brownExp μU) := by
    unfold brownExp; fun_prop
  have hbh_bd : ∀ s ≤ u, |brownExp μU s| ≤ 1 := fun s _ ↦ by
    dsimp only [brownExp]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr s.coe_nonneg) hμU.le)
  have hind1 : Integrable ((Set.Ioi u).indicator (fun _ : ℝ≥0 ↦ (1 : ℝ))) F :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hind2 : Integrable ((Set.Iic u).indicator (fun x : ℝ≥0 ↦ brownExp μU (u - x))) F :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      (TauCeti.Probability.integrableOn_Iic_sub hbh_meas hbh_bd (measure_ne_top F _))
  have hite_int : Integrable (fun x : ℝ≥0 ↦ if u < x then (1 : ℝ) else brownExp μU (u - x)) F :=
    hite_eq ▸ hind1.add hind2
  have hite_eval : (∫ x, (if u < x then (1 : ℝ) else brownExp μU (u - x)) ∂F) =
      F.real (Set.Ioi u) + TauCeti.Probability.renewalConv (brownExp μU) F u := by
    have hpt (x : ℝ≥0) : (if u < x then (1 : ℝ) else brownExp μU (u - x)) =
        (Set.Ioi u).indicator (fun _ ↦ (1 : ℝ)) x +
          (Set.Iic u).indicator (fun y ↦ brownExp μU (u - y)) x :=
      congrFun hite_eq x
    simp_rw [hpt]
    rw [integral_add hind1 hind2, integral_indicator measurableSet_Ioi,
      setIntegral_const, smul_eq_mul, mul_one, integral_indicator measurableSet_Iic,
      ← TauCeti.Probability.renewalConv_def]
  have hsub_int : Integrable (fun x : ℝ≥0 ↦ ((x - u : ℝ≥0) : ℝ)) F :=
    hm1.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (x - u).coe_nonneg]
      exact NNReal.coe_le_coe.mpr tsub_le_self)
  have hlin_int : Integrable (fun x : ℝ≥0 ↦ ((x : ℝ) + μU) * brownExp μU u) F :=
    (hm1.add (integrable_const μU)).mul_const _
  have hdiff_int :
      Integrable (fun x : ℝ≥0 ↦ ((x - u : ℝ≥0) : ℝ) - ((x : ℝ) + μU) * brownExp μU u) F :=
    hsub_int.sub hlin_int
  have hrhs : (∫ x, ∫ v, Φ (v, x) ∂νu ∂F) =
      F.excessTailIntegral u - (F.renewalMean + μU) * brownExp μU u +
        μU * (F.real (Set.Ioi u) + TauCeti.Probability.renewalConv (brownExp μU) F u) := by
    simp_rw [hrhs_pt]
    rw [integral_add hdiff_int (hite_int.const_mul μU),
      integral_sub hsub_int hlin_int, ← F.excessTailIntegral_eq_integral_sub,
      integral_mul_const, integral_add hm1 (integrable_const μU), ← F.renewalMean_apply,
      integral_const, probReal_univ, one_smul, integral_const_mul, hite_eval]
  have heq : F.renewalMean * (normExcess F u - smoothedExcess F μU u) =
      (F.renewalMean + μU) * brownExp μU u -
        μU * (F.real (Set.Ioi u) + TauCeti.Probability.renewalConv (brownExp μU) F u) := by
    have hne : F.excessTailIntegral u = F.renewalMean * normExcess F u := by
      dsimp only [normExcess]; field_simp [hμ1.ne']
    linarith [hswap, hlhs, hrhs, hne]
  have htarget : F.renewalMean * (normExcess F u - smoothedExcess F μU u) =
      F.renewalMean *
        ((1 / p) * (brownExp μU u -
            (1 - p) * TauCeti.Probability.renewalConv (brownExp μU) F u) -
          ((1 - p) / p) * F.real (Set.Ioi u)) := by
    rw [heq]
    dsimp only [μU]
    field_simp [hp0.ne']
    ring
  exact mul_left_cancel₀ hμ1.ne' htarget

private lemma renewalConv_geometricConvolution {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ψ : ℝ≥0 → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hC : ∀ s, |ψ s| ≤ C) (t : ℝ≥0) :
    TauCeti.Probability.renewalConv ψ (F.geometricConvolution p) t =
      ∑' k : ℕ, p * (1 - p) ^ k * TauCeti.Probability.renewalConv ψ (F.convolutionPower k) t := by
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hint : IntegrableOn (fun s ↦ ψ (t - s)) (Set.Iic t) (F.geometricConvolution p) :=
    TauCeti.Probability.integrableOn_Iic_sub hψ (fun s _ ↦ hC s) (measure_ne_top _ _)
  rw [TauCeti.Probability.renewalConv_def, geometricConvolution_def,
    Measure.restrict_sum _ measurableSet_Iic]
  rw [IntegrableOn, geometricConvolution_def, Measure.restrict_sum _ measurableSet_Iic] at hint
  rw [integral_sum_measure hint]
  refine tsum_congr fun k ↦ ?_
  have hnn : 0 ≤ p * (1 - p) ^ k := mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) k)
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hnn, smul_eq_mul,
    ← TauCeti.Probability.renewalConv_def]

private lemma renewalConv_measureReal_Ioi_convolutionPower (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (k : ℕ) (t : ℝ≥0) :
    TauCeti.Probability.renewalConv (fun u ↦ F.real (Set.Ioi u)) (F.convolutionPower k) t =
      (F.convolutionPower k).real (Set.Iic t) -
        (F.convolutionPower (k + 1)).real (Set.Iic t) := by
  have htail : (fun u : ℝ≥0 ↦ F.real (Set.Ioi u)) =
      (fun _ ↦ (1 : ℝ)) - TauCeti.Probability.renewalConv (fun _ ↦ (1 : ℝ)) F := by
    funext u
    simp [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hbd : ∀ s ≤ t, |TauCeti.Probability.renewalConv (fun _ ↦ (1 : ℝ)) F s| ≤ 1 := fun s _ ↦ by
    simp [abs_of_nonneg measureReal_nonneg]
  rw [htail, TauCeti.Probability.renewalConv_sub
    (TauCeti.Probability.integrableOn_Iic_sub measurable_const (C := 1) (by simp)
      (measure_ne_top _ _))
    (TauCeti.Probability.integrableOn_Iic_sub
      (TauCeti.Probability.measurable_renewalConv measurable_const F) hbd (measure_ne_top _ _)),
    TauCeti.Probability.renewalConv_renewalConv measurable_const (C := 1) (by simp)
      (measure_ne_top _ _) (measure_ne_top _ _),
    ← F.convolutionPower_succ' k]
  simp only [Measure.renewalConv_const_one]

private lemma summable_and_tsum_geometric_renewalConv_sub (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : ℝ≥0 → ℝ}
    (hφ_bd : ∀ s, |φ s| ≤ 1) (t : ℝ≥0) :
    Summable (fun k : ℕ ↦
        (1 - p) ^ k * TauCeti.Probability.renewalConv φ (F.convolutionPower k) t -
          (1 - p) ^ (k + 1) * TauCeti.Probability.renewalConv φ (F.convolutionPower (k + 1)) t) ∧
      (∑' k : ℕ, ((1 - p) ^ k * TauCeti.Probability.renewalConv φ (F.convolutionPower k) t -
        (1 - p) ^ (k + 1) * TauCeti.Probability.renewalConv φ (F.convolutionPower (k + 1)) t)) =
        φ t := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hgeom : Summable fun k : ℕ ↦ (1 - p) ^ k :=
    summable_geometric_of_lt_one hq0.le (sub_lt_self 1 hp0)
  let a : ℕ → ℝ := fun k ↦
    (1 - p) ^ k * TauCeti.Probability.renewalConv φ (F.convolutionPower k) t
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0.le k)]
    have h1 := TauCeti.Probability.abs_renewalConv_le (μ := F.convolutionPower k)
      (T := t) (t := t) (fun s _ ↦ hφ_bd s) (measure_ne_top _ _) le_rfl
    exact mul_le_of_le_one_right (pow_nonneg hq0.le k)
      (h1.trans (by rw [one_mul]; exact measureReal_le_one_of_prob _ _))
  have ha_succ : Summable fun k : ℕ ↦ a (k + 1) := ha_sum.comp_injective Nat.succ_injective
  refine ⟨ha_sum.sub ha_succ, ?_⟩
  change (∑' k : ℕ, (a k - a (k + 1))) = φ t
  rw [ha_sum.tsum_sub ha_succ, ha_sum.tsum_eq_zero_add]
  have ha0 : a 0 = φ t := by
    dsimp only [a]
    rw [pow_zero, one_mul, F.convolutionPower_zero, TauCeti.Probability.renewalConv_dirac_zero]
  linarith

private lemma summable_and_tsum_geometric_convolutionPower_Iic_sub (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0) :
    Summable (fun k : ℕ ↦ (1 - p) ^ (k + 1) *
        ((F.convolutionPower k).real (Set.Iic t) -
          (F.convolutionPower (k + 1)).real (Set.Iic t))) ∧
      (∑' k : ℕ, (1 - p) ^ (k + 1) *
        ((F.convolutionPower k).real (Set.Iic t) -
          (F.convolutionPower (k + 1)).real (Set.Iic t))) =
        (F.geometricConvolution p).real (Set.Ioi t) := by
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hgeom : Summable fun k : ℕ ↦ (1 - p) ^ k :=
    summable_geometric_of_lt_one hq0.le (sub_lt_self 1 hp0)
  let c : ℕ → ℝ := fun k ↦ (F.convolutionPower k).real (Set.Iic t)
  have hc_sum : Summable fun k : ℕ ↦ (1 - p) ^ k * c k := by
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0.le k),
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (pow_nonneg hq0.le k) (measureReal_le_one_of_prob _ _)
  have hc1 : Summable fun k : ℕ ↦ (1 - p) ^ (k + 1) * c k :=
    (hc_sum.mul_left (1 - p)).congr fun k ↦ by ring
  have hc2 : Summable fun k : ℕ ↦ (1 - p) ^ (k + 1) * c (k + 1) :=
    hc_sum.comp_injective Nat.succ_injective
  have hsub_eq : (fun k : ℕ ↦ (1 - p) ^ (k + 1) * (c k - c (k + 1))) =
      fun k : ℕ ↦ (1 - p) ^ (k + 1) * c k - (1 - p) ^ (k + 1) * c (k + 1) := by
    ext k; ring
  refine ⟨by rw [hsub_eq]; exact hc1.sub hc2, ?_⟩
  change (∑' k : ℕ, (1 - p) ^ (k + 1) * (c k - c (k + 1))) = _
  rw [hsub_eq, hc1.tsum_sub hc2, hc1.tsum_eq_zero_add]
  have hc0 : c 0 = 1 := by dsimp only [c]; rw [F.convolutionPower_zero]; simp
  have hshift : (∑' k : ℕ, (1 - p) ^ (k + 1 + 1) * c (k + 1)) =
      (1 - p) * ∑' k : ℕ, (1 - p) ^ (k + 1) * c (k + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have hG_Iic : (F.geometricConvolution p).real (Set.Iic t) =
      p + p * ∑' k : ℕ, (1 - p) ^ (k + 1) * c (k + 1) := by
    have hp_sum : Summable fun k : ℕ ↦ p * (1 - p) ^ k * c k :=
      (hc_sum.mul_left p).congr fun k ↦ by ring
    rw [F.geometricConvolution_real_apply hp0 hp1.le measurableSet_Iic]
    change (∑' k : ℕ, p * (1 - p) ^ k * c k) = _
    rw [hp_sum.tsum_eq_zero_add, pow_zero, mul_one, hc0, mul_one]
    congr 1
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have hcompl : (F.geometricConvolution p).real (Set.Ioi t) =
      1 - (F.geometricConvolution p).real (Set.Iic t) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [zero_add, pow_one, hc0, mul_one, hshift, hcompl, hG_Iic]
  ring

private lemma exp_sub_geometricConvolution_real_Ioi_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0) :
    let μU := (1 - p) / p * F.renewalMean
    Real.exp (-(t : ℝ) / μU) - (F.geometricConvolution p).real (Set.Ioi t) =
      TauCeti.Probability.renewalConv (normExcess F) (F.geometricConvolution p) t -
        TauCeti.Probability.renewalConv (smoothedExcess F μU) (F.geometricConvolution p) t := by
  intro μU
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hμ1 : 0 < F.renewalMean := F.renewalMean_pos hF hm1
  have hμU : 0 < μU := mul_pos (div_pos (sub_pos.mpr hp1) hp0) hμ1
  have hfe_meas : Measurable (normExcess F) :=
    (F.measurable_excessTailIntegral hm1).div_const _
  have hfe_bd : ∀ s, |normExcess F s| ≤ 1 := fun s ↦ by
    dsimp only [normExcess]
    rw [abs_of_nonneg (div_nonneg (F.excessTailIntegral_nonneg s) hμ1.le)]
    exact (div_le_one hμ1).mpr (F.excessTailIntegral_le_renewalMean hm1 s)
  have hbh_meas : Measurable (brownExp μU) := by unfold brownExp; fun_prop
  have hbh_bd : ∀ s, |brownExp μU s| ≤ 1 := fun s ↦ by
    dsimp only [brownExp]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr s.coe_nonneg) hμU.le)
  have htail_meas : Measurable (fun u : ℝ≥0 ↦ F.real (Set.Ioi u)) :=
    (Antitone.measurable fun a b hab ↦
      measureReal_mono (Set.Ioi_subset_Ioi hab) (measure_ne_top F _))
  have hdiff_eq : normExcess F - smoothedExcess F μU = fun u ↦
      (1 / p) * (brownExp μU u - (1 - p) * TauCeti.Probability.renewalConv (brownExp μU) F u) -
        ((1 - p) / p) * F.real (Set.Ioi u) := by
    ext u; exact excess_sub_smoothedExcess_eq hF hm1 hp0 hp1 u
  have hdiff_meas : Measurable (normExcess F - smoothedExcess F μU) := by
    rw [hdiff_eq]
    exact (((hbh_meas.sub ((TauCeti.Probability.measurable_renewalConv hbh_meas F).const_mul
      (1 - p))).const_mul (1 / p)).sub (htail_meas.const_mul ((1 - p) / p)))
  have hge_meas : Measurable (smoothedExcess F μU) := by
    have heq : smoothedExcess F μU = normExcess F - (normExcess F - smoothedExcess F μU) := by
      ext u; simp
    exact heq ▸ hfe_meas.sub hdiff_meas
  have hge_nn : ∀ u, 0 ≤ smoothedExcess F μU u := fun u ↦ by
    dsimp only [smoothedExcess]
    refine intervalIntegral.integral_nonneg u.coe_nonneg fun v _ ↦ ?_
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμU.le) (Real.exp_pos _).le)
      (div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le)
  have hge_bd : ∀ u, |smoothedExcess F μU u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (hge_nn u)]
    dsimp only [smoothedExcess]
    have hcont_k : Continuous (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU)) := by
      fun_prop
    have hint_k : IntervalIntegrable
        (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU)) volume 0 (u : ℝ) :=
      hcont_k.intervalIntegrable 0 (u : ℝ)
    have hmeas_prod : AEStronglyMeasurable
        (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v))
        volume :=
      (hcont_k.measurable.mul
        (hfe_meas.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable
    have hpt_bound : ∀ v : ℝ,
        ‖(1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v)‖ ≤
          (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) := fun v ↦ by
      have hpos_k : 0 ≤ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) :=
        mul_nonneg (one_div_nonneg.mpr hμU.le) (Real.exp_pos _).le
      dsimp only [normExcess]
      rw [Real.norm_of_nonneg (mul_nonneg hpos_k
        (div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le))]
      exact mul_le_of_le_one_right hpos_k
        ((div_le_one hμ1).mpr (F.excessTailIntegral_le_renewalMean hm1 _))
    have hint_f : IntervalIntegrable
        (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v))
        volume 0 (u : ℝ) :=
      ⟨hint_k.1.mono' hmeas_prod.restrict (ae_of_all _ hpt_bound),
       hint_k.2.mono' hmeas_prod.restrict (ae_of_all _ hpt_bound)⟩
    have hle1 : ∫ v in (0 : ℝ)..(u : ℝ),
        (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v) ≤
        ∫ v in (0 : ℝ)..(u : ℝ), (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) := by
      refine intervalIntegral.integral_mono_on u.coe_nonneg hint_f hint_k fun v _ ↦ ?_
      exact mul_le_of_le_one_right
        (mul_nonneg (one_div_nonneg.mpr hμU.le) (Real.exp_pos _).le)
        ((div_le_one hμ1).mpr (F.excessTailIntegral_le_renewalMean hm1 _))
    have heval : ∫ v in (0 : ℝ)..(u : ℝ), (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) =
        1 - Real.exp (-(u : ℝ) / μU) := by
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (u : ℝ),
          HasDerivAt (fun w : ℝ ↦ Real.exp (-((u : ℝ) - w) / μU))
            ((1 / μU) * Real.exp (-((u : ℝ) - v) / μU)) v := by
        intro v _
        have hd1 : HasDerivAt (fun w : ℝ ↦ -((u : ℝ) - w) / μU) (1 / μU) v := by
          have h0 : HasDerivAt (fun w : ℝ ↦ (w - (u : ℝ)) * μU⁻¹) (1 * μU⁻¹) v :=
            ((hasDerivAt_id v).sub_const (u : ℝ)).mul_const μU⁻¹
          convert h0 using 1
          · ext w; ring
          · ring
        convert hd1.exp using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_k]
      simp only [sub_self, zero_div, neg_zero, Real.exp_zero, sub_zero]
    linarith [Real.exp_pos (-(u : ℝ) / μU)]
  have hdiff_bd : ∀ u, |(normExcess F - smoothedExcess F μU) u| ≤ 2 := fun u ↦
    (abs_sub _ _).trans (by linarith [hfe_bd u, hge_bd u])
  rw [← TauCeti.Probability.renewalConv_sub
    (TauCeti.Probability.integrableOn_Iic_sub hfe_meas (fun s _ ↦ hfe_bd s) (measure_ne_top _ _))
    (TauCeti.Probability.integrableOn_Iic_sub hge_meas (fun s _ ↦ hge_bd s) (measure_ne_top _ _)),
    renewalConv_geometricConvolution hp0 hp1 hdiff_meas hdiff_bd t]
  have hterm (k : ℕ) :
      p * (1 - p) ^ k * TauCeti.Probability.renewalConv
          (normExcess F - smoothedExcess F μU) (F.convolutionPower k) t =
        ((1 - p) ^ k * TauCeti.Probability.renewalConv (brownExp μU) (F.convolutionPower k) t -
          (1 - p) ^ (k + 1) *
            TauCeti.Probability.renewalConv (brownExp μU) (F.convolutionPower (k + 1)) t) -
        (1 - p) ^ (k + 1) * ((F.convolutionPower k).real (Set.Iic t) -
          (F.convolutionPower (k + 1)).real (Set.Iic t)) := by
    let fk : Measure ℝ≥0 := F.convolutionPower k
    have hi_bh : IntegrableOn (fun s ↦ brownExp μU (t - s)) (Set.Iic t) fk :=
      TauCeti.Probability.integrableOn_Iic_sub hbh_meas (fun s _ ↦ hbh_bd s) (measure_ne_top _ _)
    have hrc_bh_bd : ∀ s ≤ t, |TauCeti.Probability.renewalConv (brownExp μU) F s| ≤ 1 :=
      fun s _ ↦ (TauCeti.Probability.abs_renewalConv_le (μ := F) (T := s) (t := s)
        (fun w _ ↦ hbh_bd w) (measure_ne_top _ _) le_rfl).trans
        (by rw [one_mul]; exact measureReal_le_one_of_prob F _)
    have hi_rc : IntegrableOn
        (fun s ↦ TauCeti.Probability.renewalConv (brownExp μU) F (t - s)) (Set.Iic t) fk :=
      TauCeti.Probability.integrableOn_Iic_sub
        (TauCeti.Probability.measurable_renewalConv hbh_meas F) hrc_bh_bd (measure_ne_top _ _)
    have hi_tail : IntegrableOn (fun s ↦ F.real (Set.Ioi (t - s))) (Set.Iic t) fk :=
      TauCeti.Probability.integrableOn_Iic_sub htail_meas
        (fun s _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one_of_prob F _)
        (measure_ne_top _ _)
    have hlin : TauCeti.Probability.renewalConv
        (normExcess F - smoothedExcess F μU) fk t =
        (1 / p) * (TauCeti.Probability.renewalConv (brownExp μU) fk t -
          (1 - p) * TauCeti.Probability.renewalConv
            (TauCeti.Probability.renewalConv (brownExp μU) F) fk t) -
        ((1 - p) / p) * TauCeti.Probability.renewalConv (fun u ↦ F.real (Set.Ioi u)) fk t := by
      have hi1 : Integrable (fun s ↦ (1 / p) * (brownExp μU (t - s) -
          (1 - p) * TauCeti.Probability.renewalConv (brownExp μU) F (t - s)))
          (fk.restrict (Set.Iic t)) :=
        Integrable.const_mul (Integrable.sub hi_bh (Integrable.const_mul hi_rc (1 - p))) (1 / p)
      have hi2 : Integrable (fun s ↦ ((1 - p) / p) * F.real (Set.Ioi (t - s)))
          (fk.restrict (Set.Iic t)) :=
        Integrable.const_mul hi_tail ((1 - p) / p)
      rw [hdiff_eq, TauCeti.Probability.renewalConv_def, integral_sub hi1 hi2,
        integral_const_mul, integral_sub hi_bh (Integrable.const_mul hi_rc (1 - p)),
        integral_const_mul, integral_const_mul]
      simp only [← TauCeti.Probability.renewalConv_def]
      rw [TauCeti.Probability.renewalConv_def (fun u ↦ F.real (Set.Ioi u))]
    rw [hlin, TauCeti.Probability.renewalConv_renewalConv hbh_meas (fun s _ ↦ hbh_bd s)
      (measure_ne_top _ _) (measure_ne_top _ _), ← F.convolutionPower_succ' k,
      renewalConv_measureReal_Ioi_convolutionPower F k t]
    dsimp only [fk]
    field_simp [hp0.ne']
    ring
  simp_rw [hterm]
  obtain ⟨ha_sum, ha_eq⟩ := summable_and_tsum_geometric_renewalConv_sub F hp0 hp1 hbh_bd t
  obtain ⟨hc_sum, hc_eq⟩ := summable_and_tsum_geometric_convolutionPower_Iic_sub F hp0 hp1 t
  rw [ha_sum.tsum_sub hc_sum, ha_eq, hc_eq]
  rfl

/-- **Brown's survival-tail error bound for geometric convolutions.** For any probability measure
`F` on `ℝ≥0` with `F {0} < 1`, finite second moment, and `p ∈ (0, 1)`, the geometric convolution
`F.geometricConvolution p` has survival error at every `t : ℝ≥0` bounded by
`p * max (F.renewalSecondMoment / F.renewalMean ^ 2)`
`  ((F.renewalSecondMoment / F.renewalMean ^ 2) / (2 * (1 - p)))`. -/
theorem abs_exp_sub_geometricConvolution_real_Ioi_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0) :
    |Real.exp (-(t : ℝ) / ((1 - p) / p * F.renewalMean)) -
        (F.geometricConvolution p).real (Set.Ioi t)| ≤
      p * max (F.renewalSecondMoment / F.renewalMean ^ 2)
        ((F.renewalSecondMoment / F.renewalMean ^ 2) / (2 * (1 - p))) := by
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hμ1 : 0 < F.renewalMean := F.renewalMean_pos hF hm1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  let μU : ℝ := (1 - p) / p * F.renewalMean
  have hμU : 0 < μU := mul_pos (div_pos hq0 hp0) hμ1
  let ρ₂ : ℝ := F.renewalSecondMoment / F.renewalMean ^ 2
  rw [exp_sub_geometricConvolution_real_Ioi_eq hF hm1 hp0 hp1 t]
  let At : ℝ := TauCeti.Probability.renewalConv (normExcess F) (F.geometricConvolution p) t
  let Bt : ℝ := TauCeti.Probability.renewalConv (smoothedExcess F μU) (F.geometricConvolution p) t
  have hrc_fe_nn (ν : Measure ℝ≥0) :
      0 ≤ TauCeti.Probability.renewalConv (normExcess F) ν t := by
    rw [TauCeti.Probability.renewalConv_def]
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦
      div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le
  have hA_nn : 0 ≤ At := hrc_fe_nn _
  have hge_nn : ∀ u, 0 ≤ smoothedExcess F μU u := fun u ↦ by
    dsimp only [smoothedExcess, normExcess]
    exact intervalIntegral.integral_nonneg u.coe_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμU.le) (Real.exp_pos _).le)
        (div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le)
  have hB_nn : 0 ≤ Bt := by
    dsimp only [Bt]
    rw [TauCeti.Probability.renewalConv_def]
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦ hge_nn _
  have hfe_meas : Measurable (normExcess F) :=
    (F.measurable_excessTailIntegral hm1).div_const _
  have hfe_bd : ∀ s, |normExcess F s| ≤ 1 := fun s ↦ by
    dsimp only [normExcess]
    rw [abs_of_nonneg (div_nonneg (F.excessTailIntegral_nonneg s) hμ1.le)]
    exact (div_le_one hμ1).mpr (F.excessTailIntegral_le_renewalMean hm1 s)
  have hA_le : At ≤ p * ρ₂ := by
    dsimp only [At]
    rw [renewalConv_geometricConvolution hp0 hp1 hfe_meas hfe_bd t]
    have hdom_sum : Summable fun k : ℕ ↦
        p * TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t := by
      refine ((F.summable_setIntegral_Iic_excessTailIntegral_div hF hm1 t).mul_left p).congr
        fun k ↦ ?_
      rw [TauCeti.Probability.renewalConv_def]
      rfl
    have hterm_le (k : ℕ) :
        p * (1 - p) ^ k *
          TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t ≤
        p * TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t := by
      have hrc_nn := hrc_fe_nn (F.convolutionPower k)
      have hpow_le : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0.le (sub_lt_self 1 hp0).le
      calc p * (1 - p) ^ k *
            TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t
          ≤ p * 1 * TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hp0.le) hrc_nn
        _ = p * TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t := by ring
    have hsub_sum : Summable fun k : ℕ ↦
        p * (1 - p) ^ k *
          TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg hp0.le (pow_nonneg hq0.le k)) (hrc_fe_nn _))
        hterm_le hdom_sum
    refine (hsub_sum.tsum_le_tsum hterm_le hdom_sum).trans ?_
    rw [tsum_mul_left]
    have hconv_eq : (fun k : ℕ ↦
          TauCeti.Probability.renewalConv (normExcess F) (F.convolutionPower k) t) =
        fun k : ℕ ↦ ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean)
          ∂(F.convolutionPower k) := by
      ext k
      rw [TauCeti.Probability.renewalConv_def]
      rfl
    rw [hconv_eq]
    exact mul_le_mul_of_nonneg_left
      (F.tsum_setIntegral_excessTailIntegral_div_renewalMean_le hF hm2 t) hp0.le
  have hge_le (u : ℝ≥0) : smoothedExcess F μU u ≤ p * (ρ₂ / (2 * (1 - p))) := by
    dsimp only [smoothedExcess]
    rw [intervalIntegral.integral_of_le u.coe_nonneg]
    have hIoi_int : IntegrableOn
        (fun v : ℝ ↦ (1 / μU) * normExcess F (Real.toNNReal v)) (Set.Ioi 0) volume :=
      ((F.integrableOn_Ioi_excessTailIntegral hm2).div_const F.renewalMean).const_mul (1 / μU)
    have hpt_le : ∀ v ∈ Set.Ioc 0 (u : ℝ),
        (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v) ≤
          (1 / μU) * normExcess F (Real.toNNReal v) := fun v hv ↦ by
      have hexp_le : Real.exp (-((u : ℝ) - v) / μU) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr hv.2)) hμU.le)
      have hfe0 : 0 ≤ normExcess F (Real.toNNReal v) :=
        div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (one_div_nonneg.mpr hμU.le)) hfe0).trans_eq (by ring)
    have hIoc_int : IntegrableOn
        (fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v))
        (Set.Ioc 0 (u : ℝ)) volume := by
      refine (hIoi_int.mono_set Set.Ioc_subset_Ioi_self).mono'
        (((by fun_prop : Measurable fun v : ℝ ↦ (1 / μU) * Real.exp (-((u : ℝ) - v) / μU)).mul
          (hfe_meas.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_)
      have hfe0 : 0 ≤ normExcess F (Real.toNNReal v) :=
        div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμU.le)
        (Real.exp_pos _).le) hfe0)]
      exact hpt_le v hv
    have hstep1 : ∫ v in Set.Ioc (0 : ℝ) (u : ℝ),
        (1 / μU) * Real.exp (-((u : ℝ) - v) / μU) * normExcess F (Real.toNNReal v) ≤
        ∫ v in Set.Ioc (0 : ℝ) (u : ℝ), (1 / μU) * normExcess F (Real.toNNReal v) :=
      setIntegral_mono_on hIoc_int (hIoi_int.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc hpt_le
    have hstep2 : ∫ v in Set.Ioc (0 : ℝ) (u : ℝ), (1 / μU) * normExcess F (Real.toNNReal v) ≤
        ∫ v in Set.Ioi (0 : ℝ), (1 / μU) * normExcess F (Real.toNNReal v) :=
      setIntegral_mono_set hIoi_int
        (ae_of_all _ fun v ↦ mul_nonneg (one_div_nonneg.mpr hμU.le)
          (div_nonneg (F.excessTailIntegral_nonneg _) hμ1.le))
        Set.Ioc_subset_Ioi_self.eventuallySubset
    have heval : ∫ v in Set.Ioi (0 : ℝ), (1 / μU) * normExcess F (Real.toNNReal v) =
        p * (ρ₂ / (2 * (1 - p))) := by
      dsimp only [normExcess, μU, ρ₂]
      rw [integral_const_mul, integral_div, F.setIntegral_Ioi_excessTailIntegral hm2]
      field_simp [hμ1.ne', hp0.ne', hq0.ne']
    exact (hstep1.trans hstep2).trans_eq heval
  have hB_le : Bt ≤ p * (ρ₂ / (2 * (1 - p))) := by
    let M : ℝ := p * (ρ₂ / (2 * (1 - p)))
    have hM_nn : 0 ≤ M := by
      dsimp only [M, ρ₂]
      exact mul_nonneg hp0.le (div_nonneg (div_nonneg F.renewalSecondMoment_nonneg
        (sq_nonneg _)) (mul_nonneg zero_le_two hq0.le))
    have h1 := TauCeti.Probability.abs_renewalConv_le (h := smoothedExcess F μU)
      (μ := F.geometricConvolution p) (T := t) (t := t) (C := M)
      (fun s _ ↦ by rw [abs_of_nonneg (hge_nn s)]; exact hge_le s)
      (measure_ne_top _ _) le_rfl
    rw [abs_of_nonneg hB_nn] at h1
    exact h1.trans (mul_le_of_le_one_right hM_nn
      (measureReal_le_one_of_prob (F.geometricConvolution p) _))
  rw [mul_max_of_nonneg _ _ hp0.le]
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [hB_nn, hA_le.trans (le_max_left (p * ρ₂) (p * (ρ₂ / (2 * (1 - p)))))]
  · linarith [hA_nn, hB_le.trans (le_max_right (p * ρ₂) (p * (ρ₂ / (2 * (1 - p)))))]

/-- **Brown's quantitative Rényi theorem (measure level).** For any probability measure `F` on
`ℝ≥0` with `F {0} < 1`, finite second moment, and `p ∈ (0, 1)`, normalizing
`F.geometricConvolution p` by its mean `μ_U = (1 - p) / p * F.renewalMean` gives
Kolmogorov–Smirnov distance from `expMeasure 1` at most `p * max ρ₂ (ρ₂ / (2 * (1 - p)))`,
where `ρ₂ = F.renewalSecondMoment / F.renewalMean ^ 2`. -/
theorem kolmogorovSmirnovDist_map_div_geometricConvolution_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    kolmogorovSmirnovDist
        ((F.geometricConvolution p).map
          (fun u : ℝ≥0 ↦ (u : ℝ) / ((1 - p) / p * F.renewalMean)))
        (expMeasure 1) ≤
      p * max (F.renewalSecondMoment / F.renewalMean ^ 2)
        ((F.renewalSecondMoment / F.renewalMean ^ 2) / (2 * (1 - p))) := by
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hμ1 : 0 < F.renewalMean := F.renewalMean_pos hF hm1
  let μU : ℝ := (1 - p) / p * F.renewalMean
  have hμU : 0 < μU := mul_pos (div_pos (sub_pos.mpr hp1) hp0) hμ1
  let scale : ℝ≥0 → ℝ := fun u ↦ (u : ℝ) / μU
  have hscale_meas : Measurable scale := by unfold scale; fun_prop
  rw [kolmogorovSmirnovDist_le_iff]
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · have hempty : scale ⁻¹' Set.Iic x = ∅ := by
      ext u
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (div_nonneg u.coe_nonneg hμU.le)
    rw [Measure.cdf_map (F.geometricConvolution p) scale hscale_meas.aemeasurable x,
      hempty, measureReal_empty, cdf_expMeasure_eq one_pos x, ite_eq_right (not_le_of_gt hx),
      sub_self, abs_zero]
    exact mul_nonneg hp0.le (le_max_of_le_left
      (div_nonneg F.renewalSecondMoment_nonneg (sq_nonneg _)))
  · let t : ℝ≥0 := Real.toNNReal (x * μU)
    have hxt : (t : ℝ) = x * μU := Real.coe_toNNReal _ (mul_nonneg hx hμU.le)
    have hpre : scale ⁻¹' Set.Iic x = Set.Iic t := by
      ext u
      simp only [scale, mem_preimage, mem_Iic]
      rw [div_le_iff₀ hμU, ← hxt, NNReal.coe_le_coe]
    have hcdf_G : cdf ((F.geometricConvolution p).map scale) x =
        1 - (F.geometricConvolution p).real (Set.Ioi t) := by
      rw [Measure.cdf_map (F.geometricConvolution p) scale hscale_meas.aemeasurable x, hpre]
      have hcompl : (F.geometricConvolution p).real (Set.Ioi t) =
          1 - (F.geometricConvolution p).real (Set.Iic t) := by
        rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      linarith
    have hcdf_E : cdf (expMeasure 1) x = 1 - Real.exp (-(t : ℝ) / μU) := by
      rw [cdf_expMeasure_eq one_pos x, ite_eq_left hx, one_mul, hxt]
      congr 2
      field_simp [hμU.ne']
    rw [hcdf_G, hcdf_E,
      show (1 - (F.geometricConvolution p).real (Set.Ioi t)) - (1 - Real.exp (-(t : ℝ) / μU)) =
        Real.exp (-(t : ℝ) / μU) - (F.geometricConvolution p).real (Set.Ioi t) by ring]
    exact F.abs_exp_sub_geometricConvolution_real_Ioi_le hF hm2 hp0 hp1 t

/-- **Measure-level Brown bound for `p ≤ 1 / 2`.** When `0 < p ≤ 1 / 2`, `2 * (1 - p) ≥ 1`, so the
Kolmogorov–Smirnov distance from `expMeasure 1` is at most
`(F.renewalSecondMoment / F.renewalMean ^ 2) * p`. -/
theorem kolmogorovSmirnovDist_map_div_geometricConvolution_le_of_le_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    kolmogorovSmirnovDist
        ((F.geometricConvolution p).map
          (fun u : ℝ≥0 ↦ (u : ℝ) / ((1 - p) / p * F.renewalMean)))
        (expMeasure 1) ≤
      (F.renewalSecondMoment / F.renewalMean ^ 2) * p := by
  have hp1 : p < 1 := by linarith
  have hρ_nn : 0 ≤ F.renewalSecondMoment / F.renewalMean ^ 2 :=
    div_nonneg F.renewalSecondMoment_nonneg (sq_nonneg _)
  have hdiv_le : (F.renewalSecondMoment / F.renewalMean ^ 2) / (2 * (1 - p)) ≤
      F.renewalSecondMoment / F.renewalMean ^ 2 :=
    div_le_self hρ_nn (by linarith)
  refine (F.kolmogorovSmirnovDist_map_div_geometricConvolution_le hF hm2 hp0 hp1).trans ?_
  rw [max_eq_left hdiv_le, mul_comm]

private lemma lintegral_coe_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F] (k : ℕ) :
    ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂(F.convolutionPower k) = (k : ℝ≥0∞) * ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂F := by
  induction k with
  | zero =>
    rw [F.convolutionPower_zero, lintegral_dirac' _ measurable_coe_nnreal_ennreal]
    simp
  | succ k ih =>
    rw [F.lintegral_convolutionPower_succ k (fun u : ℝ≥0 ↦ (u : ℝ≥0∞))
      measurable_coe_nnreal_ennreal]
    have hinner (x : ℝ≥0) :
        (∫⁻ y : ℝ≥0, ((x + y : ℝ≥0) : ℝ≥0∞) ∂F) =
          (x : ℝ≥0∞) + ∫⁻ y : ℝ≥0, (y : ℝ≥0∞) ∂F := by
      simp_rw [ENNReal.coe_add]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- If `F` is a probability measure on `ℝ≥0` with integrable first moment and `p ∈ (0, 1)`, then
`u ↦ (u : ℝ)` is integrable against `F.geometricConvolution p` with mean
`(1 - p) / p * F.renewalMean`. -/
theorem integrable_and_integral_coe_geometricConvolution (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (F.geometricConvolution p) ∧
      ∫ u : ℝ≥0, (u : ℝ) ∂(F.geometricConvolution p) = (1 - p) / p * F.renewalMean := by
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hnorm_q : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hp1.le)]
    exact sub_lt_self 1 hp0
  have hhas_geom : HasSum (fun k : ℕ ↦ p * (1 - p) ^ k * (k : ℝ)) ((1 - p) / p) := by
    have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_q).mul_left p
    have hval : p * ((1 - p) / (1 - (1 - p)) ^ 2) = (1 - p) / p := by
      field_simp [hp0.ne']
      ring
    rw [hval] at h0
    exact h0.congr_fun fun k ↦ by ring
  have hgeom_sum : Summable fun k : ℕ ↦ p * (1 - p) ^ k * (k : ℝ) := hhas_geom.summable
  have htsum_geom : (∑' k : ℕ, p * (1 - p) ^ k * (k : ℝ)) = (1 - p) / p := hhas_geom.tsum_eq
  have hm1_lin : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂F) = ENNReal.ofReal F.renewalMean := by
    rw [F.renewalMean_apply,
      ofReal_integral_eq_lintegral_ofReal hm1 (ae_of_all _ fun u ↦ u.coe_nonneg)]
    exact lintegral_congr fun u ↦ ENNReal.ofReal_coe_nnreal.symm
  have hlin : (∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂(F.geometricConvolution p)) =
      ENNReal.ofReal ((1 - p) / p * F.renewalMean) := by
    have hcoe : (fun u : ℝ≥0 ↦ ENNReal.ofReal (u : ℝ)) = fun u : ℝ≥0 ↦ (u : ℝ≥0∞) := by
      ext u; exact ENNReal.ofReal_coe_nnreal
    rw [hcoe, geometricConvolution_def, lintegral_sum_measure]
    have hterm (k : ℕ) :
        (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂(ENNReal.ofReal (p * (1 - p) ^ k) • F.convolutionPower k)) =
          ENNReal.ofReal ((p * (1 - p) ^ k * (k : ℝ)) * F.renewalMean) := by
      have hpk_nn : 0 ≤ p * (1 - p) ^ k :=
        mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) k)
      rw [lintegral_smul_measure, smul_eq_mul, F.lintegral_coe_convolutionPower k, hm1_lin,
        ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← ENNReal.ofReal_mul hpk_nn]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg hp0.le
        (pow_nonneg (sub_nonneg.mpr hp1.le) k)) (Nat.cast_nonneg k)) F.renewalMean_nonneg)
      (hgeom_sum.mul_right F.renewalMean),
      tsum_mul_right, htsum_geom]
  have hint : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (F.geometricConvolution p) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable measurable_coe_nnreal_real.aestronglyMeasurable
      (ae_of_all _ fun u ↦ u.coe_nonneg), hlin]
    exact ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ u : ℝ≥0, (u : ℝ) ∂(F.geometricConvolution p)) =
      ENNReal.ofReal ((1 - p) / p * F.renewalMean) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ u.coe_nonneg), hlin]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun u ↦ u.coe_nonneg)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hp1.le) hp0.le) F.renewalMean_nonneg)).mp hofReal

end MeasureLevelBrown

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 3. Compound Geometric Random Sums and Brown's Theorem 2.1(ii) -/

section CompoundGeometricRandomVariables

private lemma hasLaw_sum_range_geometricMeasure_nnreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hid : ∀ i, IdentDistrib (T i) (T 0) P P)
    {N : Ω → ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hN : HasLaw N (geometricMeasure p) P) (hNT : IndepFun N (fun ω i ↦ T i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (N ω), T i ω)
      ((P.map (T 0)).geometricConvolution (p : ℝ)) P := by
  let N' : Ω → ℕ := hN.aemeasurable.mk N
  have hN'_meas : Measurable N' := hN.aemeasurable.measurable_mk
  have hN_ae : N =ᵐ[P] N' := hN.aemeasurable.ae_eq_mk
  have hN'_law : HasLaw N' (geometricMeasure p) P := hN.congr hN_ae.symm
  have hN'T : IndepFun N' (fun ω i ↦ T i ω) P := hNT.congr hN_ae EventuallyEq.rfl
  let S' : Ω → ℝ≥0 := fun ω ↦ ∑ i ∈ Finset.range (N' ω), T i ω
  have hS'_meas : Measurable S' :=
    (measurable_pi_iff.mpr fun k ↦
      Finset.measurable_sum _ fun i _ ↦ hT i).eval_index hN'_meas
  have hS_ae : (fun ω ↦ ∑ i ∈ Finset.range (N ω), T i ω) =ᵐ[P] S' :=
    hN_ae.mono fun ω hω ↦ by dsimp only [S']; rw [hω]
  have hS'_law : HasLaw S' ((P.map (T 0)).geometricConvolution (p : ℝ)) P := by
    refine ⟨hS'_meas.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hS'_meas hs, Measure.geometricConvolution_apply _ _ hs]
    have hpart : S' ⁻¹' s =
        ⋃ k : ℕ, ({ω | N' ω = k} ∩ {ω | TauCeti.Probability.arrival T k ω ∈ s}) := by
      ext ω
      constructor
      · intro h
        refine mem_iUnion.mpr ⟨N' ω, rfl, ?_⟩
        simpa [S', TauCeti.Probability.arrival_def] using h
      · intro h
        obtain ⟨k, hk, hmem⟩ := mem_iUnion.mp h
        have hk' : N' ω = k := hk
        simpa [S', TauCeti.Probability.arrival_def, hk'] using hmem
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
        {ω | N' ω = k} ∩ {ω | TauCeti.Probability.arrival T k ω ∈ s}) :=
      fun _ _ hmn ↦ disjoint_left.mpr fun _ h1 h2 ↦ hmn (h1.1.symm.trans h2.1)
    have hmeas (k : ℕ) :
        MeasurableSet ({ω | N' ω = k} ∩ {ω | TauCeti.Probability.arrival T k ω ∈ s}) :=
      (hN'_meas (measurableSet_singleton k)).inter
        (TauCeti.Probability.measurable_arrival hT k hs)
    rw [hpart, measure_iUnion hdisj hmeas]
    refine tsum_congr fun k ↦ ?_
    have hind_k : IndepFun N' (TauCeti.Probability.arrival T k) P := by
      have heq_arr : TauCeti.Probability.arrival T k =
          (fun f : ℕ → ℝ≥0 ↦ ∑ i ∈ Finset.range k, f i) ∘ (fun ω i ↦ T i ω) := by
        ext ω; simp [TauCeti.Probability.arrival_def]
      rw [heq_arr]
      exact hN'T.comp measurable_id (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    have hmul : P ({ω | N' ω = k} ∩ {ω | TauCeti.Probability.arrival T k ω ∈ s}) =
        P {ω | N' ω = k} * P {ω | TauCeti.Probability.arrival T k ω ∈ s} := by
      simpa [preimage] using (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_k)
        {k} s (measurableSet_singleton k) hs
    have hgeom_k : P {ω | N' ω = k} = ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ k) := by
      have hp_ne : p ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
      have hpre_k : {ω | N' ω = k} = N' ⁻¹' ({k} : Set ℕ) := rfl
      rw [hpre_k, ← Measure.map_apply hN'_meas (measurableSet_singleton k), hN'_law.map_eq,
        geometricMeasure_singleton hp_ne k, mul_comm]
    have harr_k : P {ω | TauCeti.Probability.arrival T k ω ∈ s} =
        (P.map (T 0)).convolutionPower k s := by
      have hpre_s : {ω | TauCeti.Probability.arrival T k ω ∈ s} =
          TauCeti.Probability.arrival T k ⁻¹' s := rfl
      rw [hpre_s, ← Measure.map_apply (TauCeti.Probability.measurable_arrival hT k) hs,
        (TauCeti.Probability.hasLaw_arrival hindep hid k).map_eq]
    rw [hmul, hgeom_k, harr_k]
  exact hS'_law.congr hS_ae

private lemma ae_all_nonneg_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0_nn : 0 ≤ᵐ[P] X 0) : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ X i ω := by
  rw [ae_all_iff]
  intro i
  have hnull0 : P {ω | X 0 ω < 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hX0_nn.mono fun _ hω hlt ↦ not_le_of_gt hlt hω)
  have hnulli : P {ω | X i ω < 0} = 0 :=
    ((hid i).measure_mem_eq measurableSet_Iio).trans hnull0
  exact ae_iff.mpr (by simpa [not_le] using hnulli)

private lemma bridge_real_to_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0_nn : 0 ≤ᵐ[P] X 0) (hzero : P {ω | X 0 ω = 0} < 1)
    {N : Ω → ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hN : HasLaw N (geometricMeasure p) P) (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    let T : ℕ → Ω → ℝ≥0 := fun i ω ↦ Real.toNNReal (X i ω)
    let F : Measure ℝ≥0 := P.map (T 0)
    Measurable (T 0) ∧ F {0} < 1 ∧ ((fun ω ↦ ((T 0 ω : ℝ≥0) : ℝ)) =ᵐ[P] X 0) ∧
      F.renewalMean = (∫ ω, X 0 ω ∂P) ∧
      HasLaw (fun ω ↦ ∑ i ∈ Finset.range (N ω), T i ω) (F.geometricConvolution (p : ℝ)) P ∧
      ((fun ω ↦ ∑ i ∈ Finset.range (N ω), X i ω) =ᵐ[P]
        fun ω ↦ ((∑ i ∈ Finset.range (N ω), T i ω : ℝ≥0) : ℝ)) := by
  intro T F
  have hT : ∀ i, Measurable (T i) := fun i ↦ continuous_real_toNNReal.measurable.comp (hX i)
  have hindep_T : iIndepFun T P :=
    hindep.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ continuous_real_toNNReal.measurable)
  have hid_T : ∀ i, IdentDistrib (T i) (T 0) P P :=
    fun i ↦ (hid i).comp continuous_real_toNNReal.measurable
  have hF0 : F {0} < 1 := by
    rw [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
    have hae_set : (T 0 ⁻¹' ({0} : Set ℝ≥0) : Set Ω) =ᵐ[P] {ω | X 0 ω = 0} := by
      filter_upwards [hX0_nn] with ω hω
      exact Real.toNNReal_eq_zero.trans ⟨fun hle ↦ le_antisymm hle hω, fun heq ↦ heq.le⟩
    rwa [measure_congr hae_set]
  have hcoe_ae : (fun ω ↦ ((T 0 ω : ℝ≥0) : ℝ)) =ᵐ[P] X 0 :=
    hX0_nn.mono fun ω hω ↦ Real.coe_toNNReal (X 0 ω) hω
  have hmean_eq : F.renewalMean = ∫ ω, X 0 ω ∂P := by
    rw [F.renewalMean_apply, integral_map (hT 0).aemeasurable
      measurable_coe_nnreal_real.aestronglyMeasurable]
    exact integral_congr_ae hcoe_ae
  have hNT : IndepFun N (fun ω i ↦ T i ω) P :=
    hNX.comp measurable_id (measurable_pi_iff.mpr fun i ↦
      continuous_real_toNNReal.measurable.comp (measurable_pi_apply i))
  have hlaw_S := hasLaw_sum_range_geometricMeasure_nnreal hT hindep_T hid_T hp0 hN hNT
  have hae_sum : (fun ω ↦ ∑ i ∈ Finset.range (N ω), X i ω) =ᵐ[P]
      fun ω ↦ ((∑ i ∈ Finset.range (N ω), T i ω : ℝ≥0) : ℝ) := by
    filter_upwards [ae_all_nonneg_of_identDistrib hid hX0_nn] with ω hω
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.coe_toNNReal (X i ω) (hω i)).symm
  exact ⟨hT 0, hF0, hcoe_ae, hmean_eq, hlaw_S, hae_sum⟩

/-- **Mean and positivity of a compound geometric sum.** Let `X : ℕ → Ω → ℝ` be measurable i.i.d.
almost-everywhere nonnegative random variables with `P {ω | X 0 ω = 0} < 1` and `X 0` integrable,
and let `N : Ω → ℕ` have law `geometricMeasure p` (`0 < p < 1`) independent of `X`. Then
`U ω = ∑ i ∈ Finset.range (N ω), X i ω` is integrable, its mean equals
`μ_U = (1 - p) / p * ∫ ω, X 0 ω ∂P`, and `0 < μ_U`. -/
theorem integral_sum_range_geometricMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0_nn : 0 ≤ᵐ[P] X 0) (hzero : P {ω | X 0 ω = 0} < 1) (hX1 : Integrable (X 0) P)
    {N : Ω → ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hN : HasLaw N (geometricMeasure p) P) (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range (N ω), X i ω) P ∧
      (∫ ω, (∑ i ∈ Finset.range (N ω), X i ω) ∂P =
        (1 - (p : ℝ)) / (p : ℝ) * ∫ ω, X 0 ω ∂P) ∧
      0 < (1 - (p : ℝ)) / (p : ℝ) * ∫ ω, X 0 ω ∂P := by
  let T : ℕ → Ω → ℝ≥0 := fun i ω ↦ Real.toNNReal (X i ω)
  let F : Measure ℝ≥0 := P.map (T 0)
  obtain ⟨hT0, hF0, hcoe_ae, hmean_eq, hlaw_S, hae_sum⟩ :=
    bridge_real_to_nnreal hX hindep hid hX0_nn hzero hp0 hN hNX
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    (integrable_map_measure measurable_coe_nnreal_real.aestronglyMeasurable
      hT0.aemeasurable).mpr (hX1.congr hcoe_ae.symm)
  obtain ⟨hint_G, hint_val⟩ := F.integrable_and_integral_coe_geometricConvolution hm1 hp0 hp1
  have hint_coe : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (N ω), T i ω : ℝ≥0) : ℝ)) P := by
    rw [← hlaw_S.map_eq] at hint_G
    exact (integrable_map_measure measurable_coe_nnreal_real.aestronglyMeasurable
      hlaw_S.aemeasurable).mp hint_G
  refine ⟨hint_coe.congr hae_sum.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae_sum,
      ← integral_map hlaw_S.aemeasurable measurable_coe_nnreal_real.aestronglyMeasurable,
      hlaw_S.map_eq, hint_val, hmean_eq]
  · rw [← hmean_eq]
    exact mul_pos (div_pos (sub_pos.mpr hp1) hp0) (F.renewalMean_pos hF0 hm1)

/-- **Brown's quantitative Rényi theorem (Mark Brown 1990, Theorem 2.1(ii)).** Let `X : ℕ → Ω → ℝ`
be measurable i.i.d. almost-everywhere nonnegative random variables with `P {ω | X 0 ω = 0} < 1`
and finite second moment `Integrable (fun ω ↦ (X 0 ω) ^ 2) P`, and let `N : Ω → ℕ` have law
`geometricMeasure p` (`0 < p < 1`) independent of `X`. For
`U ω = ∑ i ∈ Finset.range (N ω), X i ω` and `μ_U = (1 - p) / p * ∫ ω, X 0 ω ∂P`,
the Kolmogorov–Smirnov distance between `U / μ_U` and `expMeasure 1` is at most
`p * max ρ₂ (ρ₂ / (2 * (1 - p)))`, where `ρ₂ = (∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2`. -/
theorem kolmogorovSmirnovDist_sum_range_geometricMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0_nn : 0 ≤ᵐ[P] X 0) (hzero : P {ω | X 0 ω = 0} < 1)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) {N : Ω → ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hN : HasLaw N (geometricMeasure p) P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) /
          ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)))
        (expMeasure 1) ≤
      (p : ℝ) * max ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2)
        (((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) / (2 * (1 - (p : ℝ)))) := by
  let T : ℕ → Ω → ℝ≥0 := fun i ω ↦ Real.toNNReal (X i ω)
  let F : Measure ℝ≥0 := P.map (T 0)
  obtain ⟨hT0, hF0, hcoe_ae, hmean_eq, hlaw_S, hae_sum⟩ :=
    bridge_real_to_nnreal hX hindep hid hX0_nn hzero hp0 hN hNX
  have hsq_ae : (fun ω ↦ ((T 0 ω : ℝ≥0) : ℝ) ^ 2) =ᵐ[P] fun ω ↦ (X 0 ω) ^ 2 :=
    hcoe_ae.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
  have hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F :=
    (integrable_map_measure (measurable_coe_nnreal_real.pow_const 2).aestronglyMeasurable
      hT0.aemeasurable).mpr (hX2.congr hsq_ae.symm)
  have hm2_eq : F.renewalSecondMoment = ∫ ω, (X 0 ω) ^ 2 ∂P := by
    rw [F.renewalSecondMoment_apply, integral_map hT0.aemeasurable
      (measurable_coe_nnreal_real.pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae hsq_ae
  let μU : ℝ := (1 - (p : ℝ)) / (p : ℝ) * F.renewalMean
  have hae_div : (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) /
        ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)) =ᵐ[P]
      (fun u : ℝ≥0 ↦ (u : ℝ) / μU) ∘ (fun ω ↦ ∑ i ∈ Finset.range (N ω), T i ω) :=
    hae_sum.mono fun ω hω ↦ by dsimp only [Function.comp_apply, μU] at hω ⊢; rw [hmean_eq, hω]
  have hmap_eq : P.map (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) /
        ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)) =
      (F.geometricConvolution (p : ℝ)).map (fun u : ℝ≥0 ↦ (u : ℝ) / μU) := by
    rw [Measure.map_congr hae_div,
      ← AEMeasurable.map_map_of_aemeasurable
        (measurable_coe_nnreal_real.div_const μU).aemeasurable hlaw_S.aemeasurable,
      hlaw_S.map_eq]
  rw [hmap_eq, ← hmean_eq, ← hm2_eq]
  exact F.kolmogorovSmirnovDist_map_div_geometricConvolution_le hF0 hm2 hp0 hp1

/-- **Brown's quantitative Rényi corollary for `p ≤ 1 / 2`.** Under the hypotheses of
`kolmogorovSmirnovDist_sum_range_geometricMeasure_le`, if `(p : ℝ) ≤ 1 / 2`, then
`kolmogorovSmirnovDist (P.map (fun ω ↦ U ω / μ_U)) (expMeasure 1) ≤`
`((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) * p`. -/
theorem kolmogorovSmirnovDist_sum_range_geometricMeasure_le_of_le_half {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0_nn : 0 ≤ᵐ[P] X 0)
    (hzero : P {ω | X 0 ω = 0} < 1) (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P)
    {N : Ω → ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) ≤ 1 / 2)
    (hN : HasLaw N (geometricMeasure p) P) (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) /
          ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)))
        (expMeasure 1) ≤
      ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) * (p : ℝ) := by
  have hp1 : (p : ℝ) < 1 := by linarith
  have hρ_nn : 0 ≤ (∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 :=
    div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg _)
  have hdiv_le : ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) / (2 * (1 - (p : ℝ))) ≤
      (∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 :=
    div_le_self hρ_nn (by linarith)
  refine (kolmogorovSmirnovDist_sum_range_geometricMeasure_le hX hindep hid hX0_nn hzero hX2
    hp0 hp1 hN hNX).trans ?_
  rw [max_eq_left hdiv_le, mul_comm]

/-- `ProbabilityTheory.compoundRandomSum` formulation of
`kolmogorovSmirnovDist_sum_range_geometricMeasure_le`. -/
theorem kolmogorovSmirnovDist_compoundRandomSum_geometricMeasure_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0_nn : 0 ≤ᵐ[P] X 0)
    (hzero : P {ω | X 0 ω = 0} < 1) (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P)
    {N : Ω → ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hN : HasLaw N (geometricMeasure p) P) (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ compoundRandomSum X N ω /
          ((1 - (p : ℝ)) / (p : ℝ) * ∫ ω', X 0 ω' ∂P)))
        (expMeasure 1) ≤
      (p : ℝ) * max ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2)
        (((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) / (2 * (1 - (p : ℝ)))) := by
  simp_rw [compoundRandomSum_apply]
  exact kolmogorovSmirnovDist_sum_range_geometricMeasure_le hX hindep hid hX0_nn hzero hX2
    hp0 hp1 hN hNX

end CompoundGeometricRandomVariables

/-! ### 4. Concrete Sharpness and Non-Vacuity Benchmarks -/

section SharpnessBenchmarks

private lemma nnrealExpMeasure_one_real_Ioi (u : ℝ≥0) :
    (TauCeti.Probability.nnrealExpMeasure 1).real (Set.Ioi u) = Real.exp (-(u : ℝ)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    map_measureReal_apply continuous_real_toNNReal.measurable measurableSet_Ioi]
  have hpre : Real.toNNReal ⁻¹' Set.Ioi u = Set.Ioi (u : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    exact Real.lt_toNNReal_iff_coe_lt
  rw [hpre, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (u : ℝ),
    ite_eq_left u.coe_nonneg, one_mul]

private lemma renewalConv_exp_nnrealExpMeasure_one {p : ℝ} (u : ℝ≥0) :
    TauCeti.Probability.renewalConv (fun y : ℝ≥0 ↦ (1 - p) * Real.exp (-p * (y : ℝ)))
        (TauCeti.Probability.nnrealExpMeasure 1) u =
      Real.exp (-p * (u : ℝ)) - Real.exp (-(u : ℝ)) := by
  let g : ℝ≥0 → ℝ := fun y ↦ (1 - p) * Real.exp (-p * (y : ℝ))
  have hg_meas : Measurable g := by unfold g; fun_prop
  let f_ind : ℝ≥0 → ℝ := (Set.Iic u).indicator fun s ↦ g (u - s)
  have hf_ind : Measurable f_ind :=
    (hg_meas.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iic
  rw [TauCeti.Probability.renewalConv_eq_integral_indicator,
    TauCeti.Probability.nnrealExpMeasure_def,
    integral_map continuous_real_toNNReal.measurable.aemeasurable hf_ind.aestronglyMeasurable,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • f_ind (Real.toNNReal x))
      ((Set.Iic (u : ℝ)).indicator fun x : ℝ ↦
        (1 - p) * Real.exp (-p * (u : ℝ) - (1 - p) * x))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    simp only [f_ind, smul_eq_mul, one_mul]
    by_cases hxu : x ≤ (u : ℝ)
    · have hxu' : Real.toNNReal x ≤ u := (Real.toNNReal_le_iff_le_coe).mpr hxu
      rw [Set.indicator_of_mem hxu', Set.indicator_of_mem hxu]
      dsimp only [g]
      rw [NNReal.coe_sub hxu', Real.coe_toNNReal x hx.le, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    · have hxu' : ¬ Real.toNNReal x ≤ u := by rwa [Real.toNNReal_le_iff_le_coe]
      rw [Set.indicator_of_notMem hxu', Set.indicator_of_notMem hxu, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le u.coe_nonneg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (u : ℝ),
      HasDerivAt (fun w : ℝ ↦ -Real.exp (-p * (u : ℝ) - (1 - p) * w))
        ((1 - p) * Real.exp (-p * (u : ℝ) - (1 - p) * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun w : ℝ ↦ -p * (u : ℝ) - (1 - p) * w) (-((1 - p) * 1)) x :=
      ((hasDerivAt_id x).const_mul (1 - p)).const_sub (-p * (u : ℝ))
    convert hd1.exp.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (u : ℝ))]
  have harg : -p * (u : ℝ) - (1 - p) * (u : ℝ) = -(u : ℝ) := by ring
  rw [harg, mul_zero, sub_zero]
  ring

/-- Exact survival tail of the geometric convolution of `nnrealExpMeasure 1`: for `p ∈ (0, 1)` and
every `t : ℝ≥0`,
`((nnrealExpMeasure 1).geometricConvolution p).real (Set.Ioi t) = (1 - p) * exp (-p * t)`. -/
theorem geometricConvolution_nnrealExpMeasure_one_real_Ioi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ≥0) :
    ((TauCeti.Probability.nnrealExpMeasure 1).geometricConvolution p).real (Set.Ioi t) =
      (1 - p) * Real.exp (-p * (t : ℝ)) := by
  let F : Measure ℝ≥0 := TauCeti.Probability.nnrealExpMeasure 1
  have : IsProbabilityMeasure F :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  let φ : ℝ≥0 → ℝ := fun u ↦ (1 - p) * Real.exp (-p * (u : ℝ))
  have hφ_meas : Measurable φ := by unfold φ; fun_prop
  have hφ_bd : ∀ s, |φ s| ≤ 1 := fun s ↦ by
    dsimp only [φ]
    rw [abs_of_nonneg (mul_nonneg hq0.le (Real.exp_pos _).le)]
    have hexp1 : Real.exp (-p * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0.le) s.coe_nonneg)
    exact (mul_le_of_le_one_right hq0.le hexp1).trans hq1.le
  have hstep (k : ℕ) :
      (1 - p) ^ k * TauCeti.Probability.renewalConv φ (F.convolutionPower k) t -
        (1 - p) ^ (k + 1) * TauCeti.Probability.renewalConv φ (F.convolutionPower (k + 1)) t =
      (1 - p) ^ (k + 1) * ((F.convolutionPower k).real (Set.Iic t) -
        (F.convolutionPower (k + 1)).real (Set.Iic t)) := by
    let fk : Measure ℝ≥0 := F.convolutionPower k
    have hi_φ : IntegrableOn (fun s ↦ φ (t - s)) (Set.Iic t) fk :=
      TauCeti.Probability.integrableOn_Iic_sub hφ_meas (fun s _ ↦ hφ_bd s) (measure_ne_top _ _)
    have hrc_bd : ∀ s ≤ t, |TauCeti.Probability.renewalConv φ F s| ≤ 1 := fun s _ ↦ by
      have h1 := TauCeti.Probability.abs_renewalConv_le (μ := F) (T := s) (t := s)
        (fun w _ ↦ hφ_bd w) (measure_ne_top _ _) le_rfl
      exact h1.trans (by rw [one_mul]; exact Measure.measureReal_le_one_of_prob F _)
    have hi_rc : IntegrableOn (fun s ↦ TauCeti.Probability.renewalConv φ F (t - s))
        (Set.Iic t) fk :=
      TauCeti.Probability.integrableOn_Iic_sub
        (TauCeti.Probability.measurable_renewalConv hφ_meas F) hrc_bd (measure_ne_top _ _)
    have hpt (u : ℝ≥0) :
        φ u - (1 - p) * TauCeti.Probability.renewalConv φ F u =
          (1 - p) * F.real (Set.Ioi u) := by
      dsimp only [φ, F]
      rw [renewalConv_exp_nnrealExpMeasure_one u, nnrealExpMeasure_one_real_Ioi u]
      ring
    have heq_conv :
        TauCeti.Probability.renewalConv φ fk t -
          (1 - p) * TauCeti.Probability.renewalConv (TauCeti.Probability.renewalConv φ F) fk t =
        (1 - p) * TauCeti.Probability.renewalConv (fun u ↦ F.real (Set.Ioi u)) fk t := by
      rw [TauCeti.Probability.renewalConv_def, TauCeti.Probability.renewalConv_def,
        TauCeti.Probability.renewalConv_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub hi_φ (Integrable.const_mul hi_rc (1 - p))]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hpt (t - s)
    rw [TauCeti.Probability.renewalConv_renewalConv hφ_meas (fun s _ ↦ hφ_bd s)
      (measure_ne_top _ _) (measure_ne_top _ _),
      ← F.convolutionPower_succ' k,
      Measure.renewalConv_measureReal_Ioi_convolutionPower F k t] at heq_conv
    dsimp only [fk] at heq_conv
    calc (1 - p) ^ k * TauCeti.Probability.renewalConv φ (F.convolutionPower k) t -
          (1 - p) ^ (k + 1) * TauCeti.Probability.renewalConv φ (F.convolutionPower (k + 1)) t
        = (1 - p) ^ k * (TauCeti.Probability.renewalConv φ (F.convolutionPower k) t -
            (1 - p) * TauCeti.Probability.renewalConv φ (F.convolutionPower (k + 1)) t) := by ring
      _ = (1 - p) ^ k * ((1 - p) * ((F.convolutionPower k).real (Set.Iic t) -
            (F.convolutionPower (k + 1)).real (Set.Iic t))) := by rw [heq_conv]
      _ = (1 - p) ^ (k + 1) * ((F.convolutionPower k).real (Set.Iic t) -
            (F.convolutionPower (k + 1)).real (Set.Iic t)) := by ring
  obtain ⟨_, ha_eq⟩ := Measure.summable_and_tsum_geometric_renewalConv_sub F hp0 hp1 hφ_bd t
  obtain ⟨_, hc_eq⟩ := Measure.summable_and_tsum_geometric_convolutionPower_Iic_sub F hp0 hp1 t
  rw [← hc_eq, ← tsum_congr hstep, ha_eq]

/-- **Rate-optimality benchmark (`X_i ~ Exp(1)`).** For unit-rate exponential increments
(`nnrealExpMeasure 1`, mean `1`), normalizing the geometric convolution at `p ∈ (0, 1)` by its
mean `μ_U = (1 - p) / p` produces a distribution with atom `p` at `0`, survival tail
`(1 - p) exp (-(1 - p) x)` for `x ≥ 0`, and exact Kolmogorov–Smirnov distance `p > 0` from
`expMeasure 1`, proving that the linear `Θ(p)` rate in Brown's theorem is optimal. -/
theorem kolmogorovSmirnovDist_geometricConvolution_nnrealExpMeasure_one {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    let ν := ((TauCeti.Probability.nnrealExpMeasure 1).geometricConvolution p).map
      (fun u : ℝ≥0 ↦ (u : ℝ) / ((1 - p) / p))
    cdf ν 0 = p ∧ kolmogorovSmirnovDist ν (expMeasure 1) = p := by
  intro ν
  let F : Measure ℝ≥0 := TauCeti.Probability.nnrealExpMeasure 1
  have : IsProbabilityMeasure F :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure (F.geometricConvolution p) :=
    F.isProbabilityMeasure_geometricConvolution hp0 hp1.le
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  let μU : ℝ := (1 - p) / p
  have hμU : 0 < μU := div_pos hq0 hp0
  let scale : ℝ≥0 → ℝ := fun u ↦ (u : ℝ) / μU
  have hscale_meas : Measurable scale := by unfold scale; fun_prop
  have hcdf_nonneg {x : ℝ} (hx : 0 ≤ x) :
      cdf ν x = 1 - (1 - p) * Real.exp (-(1 - p) * x) := by
    let t : ℝ≥0 := Real.toNNReal (x * μU)
    have hxt : (t : ℝ) = x * μU := Real.coe_toNNReal _ (mul_nonneg hx hμU.le)
    have hpre : scale ⁻¹' Set.Iic x = Set.Iic t := by
      ext u; simp only [scale, mem_preimage, mem_Iic]
      rw [div_le_iff₀ hμU, ← hxt, NNReal.coe_le_coe]
    dsimp only [ν]
    rw [Measure.cdf_map (F.geometricConvolution p) scale hscale_meas.aemeasurable x, hpre]
    have hcompl : (F.geometricConvolution p).real (Set.Ioi t) =
        1 - (F.geometricConvolution p).real (Set.Iic t) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    have htail := geometricConvolution_nnrealExpMeasure_one_real_Ioi hp0 hp1 t
    have harg : -p * (t : ℝ) = -(1 - p) * x := by
      rw [hxt]; dsimp only [μU]; field_simp [hp0.ne']
    rw [harg] at htail; dsimp only [F] at hcompl; linarith
  have hcdf0 : cdf ν 0 = p := by rw [hcdf_nonneg le_rfl, mul_zero, Real.exp_zero, mul_one]; ring
  refine ⟨hcdf0, le_antisymm ?_ ?_⟩
  · rw [kolmogorovSmirnovDist_le_iff]; intro x
    rcases lt_or_ge x 0 with hx | hx
    · have hempty : scale ⁻¹' Set.Iic x = ∅ := by
        ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hx.trans_le (div_nonneg u.coe_nonneg hμU.le)
      dsimp only [ν]
      rw [Measure.cdf_map (F.geometricConvolution p) scale hscale_meas.aemeasurable x,
        hempty, measureReal_empty, cdf_expMeasure_eq one_pos x, ite_eq_right (not_le_of_gt hx),
        sub_self, abs_zero]; exact hp0.le
    · rw [hcdf_nonneg hx, cdf_expMeasure_eq one_pos x, ite_eq_left hx, one_mul,
        show (1 - (1 - p) * Real.exp (-(1 - p) * x)) - (1 - Real.exp (-x)) =
          Real.exp (-x) - (1 - p) * Real.exp (-(1 - p) * x) by ring,
        abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · have hexp_ge : Real.exp (-x) ≤ Real.exp (-(1 - p) * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      · have hconv := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (0 : ℝ))
          hq0.le hp0.le (by ring : (1 - p) + p = 1)
        have harg : (1 - p) • (-x) + p • (0 : ℝ) = -(1 - p) * x := by
          simp only [smul_eq_mul, mul_zero, add_zero]; ring
        rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
        have h1 : (1 - p) * Real.exp (-(1 - p) * x) ≤ Real.exp (-(1 - p) * x) :=
          mul_le_of_le_one_left (Real.exp_pos _).le (sub_lt_self 1 hp0).le
        have h2 : (1 - p) * Real.exp (-x) ≤ Real.exp (-x) :=
          mul_le_of_le_one_left (Real.exp_pos _).le (sub_lt_self 1 hp0).le
        linarith
  · have hle := abs_cdf_sub_le_kolmogorovSmirnovDist ν (expMeasure 1) 0
    rw [hcdf0, cdf_expMeasure_eq one_pos 0, ite_eq_left le_rfl, mul_zero, neg_zero,
      Real.exp_zero, sub_self, sub_zero, abs_of_pos hp0] at hle
    exact hle

/-- **Degeneracy sharpness (`X_i ≡ 0`, `P(X_0 = 0) = 1`).** The Kolmogorov–Smirnov distance
between `Measure.dirac 0` and `expMeasure 1` equals `1`; consequently, when `X : ℕ → Ω → ℝ`
vanishes identically (`P {ω | X 0 ω = 0} = 1`), `U ω = ∑ i ∈ Finset.range (N ω), X i ω` is
identically `0` and `kolmogorovSmirnovDist (P.map (fun ω ↦ U ω / μ_U)) (expMeasure 1) = 1`,
showing that `P {ω | X 0 ω = 0} < 1` cannot be omitted in Brown's theorem. -/
theorem kolmogorovSmirnovDist_dirac_zero_expMeasure_one :
    kolmogorovSmirnovDist (Measure.dirac (0 : ℝ)) (expMeasure 1) = 1 := by
  refine le_antisymm (kolmogorovSmirnovDist_le_one _ _) ?_
  have hle := abs_cdf_sub_le_kolmogorovSmirnovDist (Measure.dirac (0 : ℝ)) (expMeasure 1) 0
  have hdirac : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by rw [cdf_eq_real]; simp
  rw [hdirac, cdf_expMeasure_eq one_pos 0, ite_eq_left le_rfl, mul_zero, neg_zero,
    Real.exp_zero, sub_self, sub_zero, abs_one] at hle
  exact hle

/-- Degenerate compound-sum sharpness witness: for `X i ≡ 0` on any probability space `(Ω, P)` and
any count variable `N : Ω → ℕ`, `P {ω | X 0 ω = 0} = 1` and the normalized compound sum has
Kolmogorov–Smirnov distance `1` from `expMeasure 1`. -/
theorem kolmogorovSmirnovDist_sum_range_zero_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℕ) (p : unitInterval) :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 0
    let μU : ℝ := (1 - (p : ℝ)) / (p : ℝ) * ∫ ω, X 0 ω ∂P
    P {ω | X 0 ω = 0} = 1 ∧
      kolmogorovSmirnovDist
        (P.map (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) / μU))
        (expMeasure 1) = 1 := by
  dsimp only
  have huniv : {ω : Ω | (0 : ℝ) = 0} = Set.univ := Set.ext fun _ ↦ by simp
  rw [huniv, measure_univ]
  refine ⟨rfl, ?_⟩
  simp only [Finset.sum_const_zero, zero_div]
  rw [Measure.map_const, measure_univ, one_smul]
  exact kolmogorovSmirnovDist_dirac_zero_expMeasure_one

end SharpnessBenchmarks

end ProbabilityTheory

end
