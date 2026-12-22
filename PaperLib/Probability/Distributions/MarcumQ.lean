module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# The Generalized Marcum Q-Function

This module defines the generalized Marcum Q-function `ProbabilityTheory.marcumQ` of real order
$\nu$, noncentrality amplitude $a$, and threshold $b$ via the upper tail probability of the
noncentral chi-squared distribution with $2\nu$ degrees of freedom and noncentrality parameter
$a^2$, and establishes its fundamental analytical and asymptotic properties.

## Main declarations

- `ProbabilityTheory.marcumQ`, `ProbabilityTheory.marcumQ_def`,
  `ProbabilityTheory.marcumQ_of_nonneg`, `ProbabilityTheory.marcumQ_of_neg`: definition of
  $Q_\nu(a, b) = 1 - F_{\chi^2_{2\nu}(a^2)}(b^2)$ for $b \ge 0$ and $Q_\nu(a, b) = 1$ for
  $b < 0$.
- `ProbabilityTheory.marcumQ_zero_right`, `ProbabilityTheory.marcumQ_zero_left`,
  `ProbabilityTheory.marcumQ_nonneg`, `ProbabilityTheory.marcumQ_le_one`,
  `ProbabilityTheory.marcumQ_pos`, `ProbabilityTheory.antitone_marcumQ_right`,
  `ProbabilityTheory.strictAntiOn_marcumQ_right`: boundary values, unit-interval bounds, strict
  positivity, and monotonicity in the threshold parameter.
- `ProbabilityTheory.marcumQ_eq_integral_noncentralChiSquaredPDFReal`,
  `ProbabilityTheory.marcumQ_eq_integral_besselI`: improper integral representations in terms
  of the noncentral chi-squared density and the modified Bessel function of the first kind
  $I_{\nu - 1}$.
- `ProbabilityTheory.measureReal_norm_gt_multivariateGaussian_eq_marcumQ`: tail probability
  $\mathbb{P}(\|X\| > r) = Q_{d/2}(\|m\|, r)$ for an identity-covariance Gaussian vector
  $X \sim \mathcal{N}(m, I_d)$ in $\mathbb{R}^d$.
- `ProbabilityTheory.tendsto_marcumQ_atTop`: large-order and large-argument Gaussian limit
  $\lim_{M \to \infty} Q_{a M}(M - \epsilon, M) = Q(\epsilon - a)$ for $a > 0$ and
  $\epsilon \in \mathbb{R}$.

## References

* Ralf Müller, *Soft Interference Cancellation for Random Coding in Massive Gaussian
  Multiple-Access*, arXiv:2005.03364 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

private lemma one_sub_cdf_eq_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    1 - cdf μ x = μ.real (Set.Ioi x) := by
  have hunion : μ.real (Set.Iic x ∪ Set.Ioi x) = μ.real (Set.Iic x) + μ.real (Set.Ioi x) :=
    measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  rw [Set.Iic_union_Ioi, probReal_univ] at hunion
  rw [cdf_eq_real]
  linarith

/-! ### Definition and basic properties -/

/-- The generalized Marcum Q-function $Q_\nu(a, b)$ of order $\nu \in \mathbb{R}$, noncentrality
amplitude $a \in \mathbb{R}$, and threshold $b \in \mathbb{R}$, defined for $b \ge 0$ by the upper
tail probability $1 - F_{\chi^2_{2\nu}(a^2)}(b^2)$ of the noncentral chi-squared law with $2\nu$
degrees of freedom and noncentrality parameter $a^2$, and equal to $1$ for $b < 0$. -/
def marcumQ (ν a b : ℝ) : ℝ :=
  if 0 ≤ b then
    1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2)))
      (b ^ 2)
  else
    1

/-- Defining piecewise formula for `ProbabilityTheory.marcumQ`. -/
theorem marcumQ_def (ν a b : ℝ) :
    marcumQ ν a b = if 0 ≤ b then
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2)))
        (b ^ 2)
    else 1 := by
  unfold marcumQ
  rfl

/-- Evaluation of `ProbabilityTheory.marcumQ` at a nonnegative threshold $b \ge 0$. -/
theorem marcumQ_of_nonneg (ν a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQ ν a b =
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2)))
        (b ^ 2) := by
  simp only [marcumQ_def, hb, ↓reduceIte]

/-- Evaluation of `ProbabilityTheory.marcumQ` at a negative threshold $b < 0$. -/
@[simp]
theorem marcumQ_of_neg (ν a : ℝ) {b : ℝ} (hb : b < 0) :
    marcumQ ν a b = 1 := by
  simp only [marcumQ_def, not_le.mpr hb, ↓reduceIte]

/-- At threshold $b = 0$ and positive order $\nu > 0$, $Q_\nu(a, 0) = 1$. -/
@[simp]
theorem marcumQ_zero_right {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    marcumQ ν a 0 = 1 := by
  rw [marcumQ_of_nonneg ν a le_rfl, zero_pow two_ne_zero,
    TauCeti.Probability.cdf_noncentralChiSquaredMeasure_zero (by linarith) _]
  simp [hν.ne']

/-- At zero noncentrality $a = 0$ and $b \ge 0$, the generalized Marcum Q-function reduces to
the central chi-squared upper tail $1 - F_{\chi^2_{2\nu}}(b^2)$. -/
theorem marcumQ_zero_left (ν : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQ ν 0 b = 1 - cdf (TauCeti.Probability.chiSquaredMeasure (2 * ν)) (b ^ 2) := by
  rw [marcumQ_of_nonneg ν 0 hb, zero_pow two_ne_zero, Real.toNNReal_zero,
    TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality]

/-- Nonnegativity $0 \le Q_\nu(a, b)$ for all $\nu \ge 0$ and $a, b \in \mathbb{R}$. -/
theorem marcumQ_nonneg {ν : ℝ} (hν : 0 ≤ ν) (a b : ℝ) :
    0 ≤ marcumQ ν a b := by
  by_cases hb : 0 ≤ b
  · rw [marcumQ_of_nonneg ν a hb]
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by linarith : 0 ≤ 2 * ν) (Real.toNNReal (a ^ 2))
    linarith [cdf_le_one
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2))) (b ^ 2)]
  · rw [marcumQ_of_neg ν a (not_le.mp hb)]
    exact zero_le_one

/-- Upper bound $Q_\nu(a, b) \le 1$ for all $\nu \ge 0$ and $a, b \in \mathbb{R}$. -/
theorem marcumQ_le_one {ν : ℝ} (hν : 0 ≤ ν) (a b : ℝ) :
    marcumQ ν a b ≤ 1 := by
  by_cases hb : 0 ≤ b
  · rw [marcumQ_of_nonneg ν a hb]
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by linarith : 0 ≤ 2 * ν) (Real.toNNReal (a ^ 2))
    linarith [cdf_nonneg
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2))) (b ^ 2)]
  · rw [marcumQ_of_neg ν a (not_le.mp hb)]

/-- Strict positivity $0 < Q_\nu(a, b)$ for every positive order $\nu > 0$ and
$a, b \in \mathbb{R}$. -/
theorem marcumQ_pos {ν : ℝ} (hν : 0 < ν) (a b : ℝ) :
    0 < marcumQ ν a b := by
  by_cases hb : 0 ≤ b
  · rw [marcumQ_of_nonneg ν a hb]
    have hlt := TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one
      (l := Real.toNNReal (a ^ 2)) (by linarith : 0 ≤ 2 * ν) (Or.inl (by linarith)) (b ^ 2)
    linarith
  · rw [marcumQ_of_neg ν a (not_le.mp hb)]
    exact zero_lt_one

/-- For $\nu \ge 0$ and $a \in \mathbb{R}$, $b \mapsto Q_\nu(a, b)$ is antitone on $\mathbb{R}$. -/
theorem antitone_marcumQ_right {ν : ℝ} (hν : 0 ≤ ν) (a : ℝ) :
    Antitone (marcumQ ν a) := by
  intro b₁ b₂ hb₁₂
  by_cases hb₁ : 0 ≤ b₁
  · have hb₂ : 0 ≤ b₂ := hb₁.trans hb₁₂
    rw [marcumQ_of_nonneg ν a hb₁, marcumQ_of_nonneg ν a hb₂]
    have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := by nlinarith
    linarith [monotone_cdf
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ν) (Real.toNNReal (a ^ 2))) hsq]
  · rw [marcumQ_of_neg ν a (not_le.mp hb₁)]
    exact marcumQ_le_one hν a b₂

/-- For $\nu > 0$ and $a \in \mathbb{R}$, $b \mapsto Q_\nu(a, b)$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_marcumQ_right {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    StrictAntiOn (marcumQ ν a) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hb₁₂
  rw [marcumQ_of_nonneg ν a hb₁, marcumQ_of_nonneg ν a hb₂]
  have hsq : b₁ ^ 2 < b₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hb₁]
  have hlt := TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure
    (l := Real.toNNReal (a ^ 2)) (by linarith : 0 ≤ 2 * ν) (Or.inl (by linarith))
    (Set.mem_Ici.mpr (sq_nonneg b₁)) (Set.mem_Ici.mpr (sq_nonneg b₂)) hsq
  linarith

/-! ### Integral representations -/

/-- Density integral representation of `ProbabilityTheory.marcumQ` for $\nu > 0$ and $b \ge 0$:
$Q_\nu(a, b) = \int_{b^2}^\infty f_{\chi^2_{2\nu}(a^2)}(u)\,\mathrm{d}u$. -/
theorem marcumQ_eq_integral_noncentralChiSquaredPDFReal {ν a b : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) :
    marcumQ ν a b = ∫ u in Set.Ioi (b ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal (2 * ν) (Real.toNNReal (a ^ 2)) u := by
  let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
    (by linarith : 0 ≤ 2 * ν) (Real.toNNReal (a ^ 2))
  have hdens := TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity
    (by linarith : 0 < 2 * ν) (Real.toNNReal (a ^ 2))
  rw [marcumQ_of_nonneg ν a hb, one_sub_cdf_eq_measureReal_Ioi, hdens, measureReal_def,
    withDensity_apply _ measurableSet_Ioi]
  have hnonneg : ∀ᵐ u ∂volume.restrict (Set.Ioi (b ^ 2)),
      0 ≤ TauCeti.Probability.noncentralChiSquaredPDFReal (2 * ν) (Real.toNNReal (a ^ 2)) u :=
    ae_of_all _ fun u ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg (2 * ν) (Real.toNNReal (a ^ 2)) u
  have hint : IntegrableOn
      (TauCeti.Probability.noncentralChiSquaredPDFReal (2 * ν) (Real.toNNReal (a ^ 2)))
      (Set.Ioi (b ^ 2)) :=
    (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal
      (2 * ν) (Real.toNNReal (a ^ 2))).integrableOn
  simp_rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg (2 * ν) (Real.toNNReal (a ^ 2)) u)]

/-- Bessel integral representation of `ProbabilityTheory.marcumQ` for $\nu > 0$, $a > 0$, and
$b \ge 0$:
$Q_\nu(a, b) = \int_b^\infty x (x / a)^{\nu - 1} e^{-(x^2 + a^2) / 2}
  I_{\nu - 1}(a x)\,\mathrm{d}x$.
-/
theorem marcumQ_eq_integral_besselI {ν a b : ℝ} (hν : 0 < ν) (ha : 0 < a) (hb : 0 ≤ b) :
    marcumQ ν a b = ∫ x in Set.Ioi b,
      x * (x / a) ^ (ν - 1) * Real.exp (-(x ^ 2 + a ^ 2) / 2) *
        Real.besselI (ν - 1) (a * x) := by
  rw [marcumQ_eq_integral_noncentralChiSquaredPDFReal hν hb]
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi b = Set.Ioi (b ^ 2) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      nlinarith
    · intro hu
      refine ⟨Real.sqrt u, ?_, Real.sq_sqrt (by linarith [sq_nonneg b])⟩
      rw [Real.lt_sqrt hb]
      exact hu
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi b) := by
    intro x₁ hx₁ x₂ hx₂ h
    have hx₁_pos : 0 < x₁ := hb.trans_lt hx₁
    have hx₂_pos : 0 < x₂ := hb.trans_lt hx₂
    nlinarith
  have hderiv : ∀ x ∈ Set.Ioi b, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * x) (Set.Ioi b) x :=
    fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hb.trans_lt hx
  have hl_pos : 0 < Real.toNNReal (a ^ 2) := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * x),
    TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by linarith : 0 ≤ 2 * ν)
      hl_pos (sq_pos_of_pos hx_pos),
    Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
  have hsqrt : Real.sqrt (a ^ 2 * x ^ 2) = a * x := by
    rw [show a ^ 2 * x ^ 2 = (a * x) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg ha.le hx_pos.le)]
  have hrpow : (x ^ 2 / a ^ 2) ^ ((2 * ν) / 4 - 1 / 2) = (x / a) ^ (ν - 1) := by
    rw [show x ^ 2 / a ^ 2 = (x / a) ^ 2 by ring, ← Real.rpow_natCast (x / a) 2,
      ← Real.rpow_mul (div_nonneg hx_pos.le ha.le)]
    congr 1
    push_cast
    ring
  have hord : (2 * ν) / 2 - 1 = ν - 1 := by ring
  rw [hsqrt, hrpow, hord]
  ring

/-! ### Connection to identity-covariance Gaussian vectors -/

/-- For an identity-covariance Gaussian vector $X \sim \mathcal{N}(m, I_d)$ on a finite
index type $\iota$ of cardinality $d = |\iota|$ and every $r \ge 0$, the tail probability
$\mathbb{P}(\|X\| > r)$ equals $Q_{d/2}(\|m\|, r)$. -/
theorem measureReal_norm_gt_multivariateGaussian_eq_marcumQ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian m (1 : Matrix ι ι ℝ)) P)
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < ‖X ω‖} = marcumQ ((Fintype.card ι : ℝ) / 2) ‖m‖ r := by
  have hsq : HasLaw (fun ω ↦ ‖X ω‖ ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure (Fintype.card ι) (‖m‖₊ ^ 2)) P :=
    hX.norm_sq_multivariateGaussian
  have hset : {ω | r < ‖X ω‖} = (fun ω ↦ ‖X ω‖ ^ 2) ⁻¹' Set.Ioi (r ^ 2) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith [norm_nonneg (X ω)]
  have hdeg : 2 * ((Fintype.card ι : ℝ) / 2) = Fintype.card ι := by ring
  have hnc : Real.toNNReal (‖m‖ ^ 2) = ‖m‖₊ ^ 2 := by
    ext
    simp
  have hmeas_sq : AEMeasurable (fun ω ↦ ‖X ω‖ ^ 2) P := hsq.aemeasurable
  let _ : IsProbabilityMeasure (P.map fun ω ↦ ‖X ω‖ ^ 2) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmeas_sq MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hmeas_sq measurableSet_Ioi,
    ← measureReal_def, ← one_sub_cdf_eq_measureReal_Ioi,
    hsq.map_eq, marcumQ_of_nonneg _ _ hr, hdeg, hnc]

/-! ### Large-order and large-argument Gaussian limit -/

private lemma tendsto_cdf_comp_of_tendsto {ι : Type*} {L : Filter ι}
    {μ : ι → Measure ℝ} {ν : Measure ℝ}
    (hcont : Continuous (cdf ν))
    (hpt : ∀ x : ℝ, Tendsto (fun i ↦ cdf (μ i) x) L (nhds (cdf ν x)))
    {z : ι → ℝ} {z₀ : ℝ} (hz : Tendsto z L (nhds z₀)) :
    Tendsto (fun i ↦ cdf (μ i) (z i)) L (nhds (cdf ν z₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hcont0 : ContinuousAt (cdf ν) z₀ := hcont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨η, hη, hη_ball⟩ := hcont0 (δ / 3) (by linarith)
  have hz_mem : ∀ᶠ i in L, z i ∈ Set.Ioo (z₀ - η / 2) (z₀ + η / 2) := by
    filter_upwards [Metric.tendsto_nhds.mp hz (η / 2) (by linarith)] with i hi
    rw [Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hleft : ∀ᶠ i in L, |cdf (μ i) (z₀ - η / 2) - cdf ν (z₀ - η / 2)| < δ / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp (hpt (z₀ - η / 2)) (δ / 3) (by linarith)] with i hi
    rwa [Real.dist_eq] at hi
  have hright : ∀ᶠ i in L, |cdf (μ i) (z₀ + η / 2) - cdf ν (z₀ + η / 2)| < δ / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp (hpt (z₀ + η / 2)) (δ / 3) (by linarith)] with i hi
    rwa [Real.dist_eq] at hi
  have hν_left : |cdf ν (z₀ - η / 2) - cdf ν z₀| < δ / 3 := by
    have hdist : dist (z₀ - η / 2) z₀ < η := by
      rw [Real.dist_eq]
      simp [abs_of_pos (by linarith : 0 < η / 2)]
      linarith
    have := hη_ball hdist
    rwa [Real.dist_eq] at this
  have hν_right : |cdf ν (z₀ + η / 2) - cdf ν z₀| < δ / 3 := by
    have hdist : dist (z₀ + η / 2) z₀ < η := by
      rw [Real.dist_eq]
      simp [abs_of_pos (by linarith : 0 < η / 2)]
      linarith
    have := hη_ball hdist
    rwa [Real.dist_eq] at this
  filter_upwards [hz_mem, hleft, hright] with i hzi hli hri
  have hmono1 : cdf (μ i) (z₀ - η / 2) ≤ cdf (μ i) (z i) := monotone_cdf (μ i) hzi.1.le
  have hmono2 : cdf (μ i) (z i) ≤ cdf (μ i) (z₀ + η / 2) := monotone_cdf (μ i) hzi.2.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hli).1, (abs_lt.mp hν_left).1]
  · linarith [(abs_lt.mp hri).2, (abs_lt.mp hν_right).2]

private lemma tendsto_marcumQ_standard_arg (a ε : ℝ) :
    Tendsto
      (fun M : ℝ ↦
        (M ^ 2 - (2 * a * M + (M - ε) ^ 2)) / Real.sqrt (4 * a * M + 4 * (M - ε) ^ 2))
      atTop (nhds (ε - a)) := by
  have hden_eq : ∀ᶠ M : ℝ in atTop,
      Real.sqrt (4 * a * M + 4 * (M - ε) ^ 2) =
        2 * M * Real.sqrt (1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2) := by
    filter_upwards [eventually_gt_atTop (max 1 (|a - 2 * ε| + 1))] with M hM
    have hM1 : 1 < M := (le_max_left _ _).trans_lt hM
    have hM_pos : 0 < M := zero_lt_one.trans hM1
    have hrad : 0 ≤ 1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2 := by
      have h1 : -1 < (a - 2 * ε) / M := by
        rw [lt_div_iff₀ hM_pos, neg_one_mul]
        have habs : |a - 2 * ε| < M := by linarith [(le_max_right _ _).trans_lt hM]
        linarith [(abs_lt.mp habs).1]
      have h2 : 0 ≤ ε ^ 2 / M ^ 2 := by positivity
      linarith
    have hmul : 4 * a * M + 4 * (M - ε) ^ 2 =
        (2 * M) ^ 2 * (1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2) := by
      field_simp [hM_pos.ne']
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg (2 * M)), Real.sqrt_sq (by positivity)]
  have hquot_eq : ∀ᶠ M : ℝ in atTop,
      (M ^ 2 - (2 * a * M + (M - ε) ^ 2)) / Real.sqrt (4 * a * M + 4 * (M - ε) ^ 2) =
        ((ε - a) - ε ^ 2 / (2 * M)) / Real.sqrt (1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2) := by
    filter_upwards [hden_eq, eventually_gt_atTop (1 : ℝ)] with M hden hM1
    have hM_pos : 0 < M := zero_lt_one.trans hM1
    rw [show M ^ 2 - (2 * a * M + (M - ε) ^ 2) = 2 * (ε - a) * M - ε ^ 2 by ring, hden]
    field_simp [hM_pos.ne']
  refine Tendsto.congr' (hquot_eq.mono fun _ h ↦ h.symm) ?_
  have ht_eps2 : Tendsto (fun M : ℝ ↦ ε ^ 2 / (2 * M)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have ht_num : Tendsto (fun M : ℝ ↦ (ε - a) - ε ^ 2 / (2 * M)) atTop (nhds (ε - a)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := ε - a)).sub ht_eps2
  have ht_r1 : Tendsto (fun M : ℝ ↦ (a - 2 * ε) / M) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht_r2 : Tendsto (fun M : ℝ ↦ ε ^ 2 / M ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have ht_rad : Tendsto (fun M : ℝ ↦ Real.sqrt (1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2))
      atTop (nhds 1) := by
    have hsum : Tendsto (fun M : ℝ ↦ 1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2) atTop (nhds 1) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add ht_r1).add ht_r2
    simpa only [Real.sqrt_one] using hsum.sqrt
  have hdiv : Tendsto
      (fun M : ℝ ↦ ((ε - a) - ε ^ 2 / (2 * M)) / Real.sqrt (1 + (a - 2 * ε) / M + ε ^ 2 / M ^ 2))
      atTop (nhds ((ε - a) / 1)) :=
    ht_num.div ht_rad one_ne_zero
  simpa only [div_one] using hdiv

private lemma tendsto_marcumQ_sigma_atTop {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Tendsto (fun M : ℝ ↦ Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (max 0 (2 * |ε| + 1))] with M hM
  have hM_pos : 0 < M := (le_max_left _ _).trans_lt hM
  have hεM : 2 * |ε| + 1 < M := (le_max_right _ _).trans_lt hM
  have hsub : M ≤ 2 * (M - ε) := by
    linarith [(abs_lt.mp (by linarith : |ε| < M / 2)).1,
      (abs_lt.mp (by linarith : |ε| < M / 2)).2]
  have h1 : 0 ≤ 2 * (2 * a * M) := by positivity
  have h2 : M ^ 2 ≤ 4 * (M - ε) ^ 2 := by nlinarith
  dsimp only [id]
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma tendsto_marcumQ_log_rem {a : ℝ} (ha : 0 < a) (ε t : ℝ) :
    Tendsto
      (fun M : ℝ ↦
        (-(2 * a * M : ℂ) / 2) *
          (Complex.log (1 - 2 * Complex.I *
              ((t / Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2) : ℝ) : ℂ)) +
            2 * Complex.I *
              ((t / Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2) : ℝ) : ℂ)))
      atTop (nhds 0) := by
  let σ : ℝ → ℝ := fun M ↦ Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2)
  have hu_tendsto : Tendsto (fun M : ℝ ↦ t / σ M) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_marcumQ_sigma_atTop ha ε)
  have hku_bdd : ∀ᶠ M : ℝ in atTop, |(2 * a * M) * (t / σ M)| ≤ 2 * a * |t| := by
    filter_upwards [eventually_gt_atTop (max 1 (2 * |ε| + 1))] with M hM
    have hM1 : 1 < M := (le_max_left _ _).trans_lt hM
    have hM_pos : 0 < M := zero_lt_one.trans hM1
    have hεM : 2 * |ε| + 1 < M := (le_max_right _ _).trans_lt hM
    have hsub : M ≤ 2 * (M - ε) := by
      linarith [(abs_lt.mp (by linarith : |ε| < M / 2)).1,
        (abs_lt.mp (by linarith : |ε| < M / 2)).2]
    have h1 : 0 ≤ 2 * (2 * a * M) := by positivity
    have h2 : M ^ 2 ≤ 4 * (M - ε) ^ 2 := by nlinarith
    have hσ_ge : M ≤ σ M := Real.le_sqrt_of_sq_le (by linarith)
    have hσ_p : 0 < σ M := hM_pos.trans_le hσ_ge
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * a * M), abs_of_pos hσ_p]
    calc
      2 * a * M * (|t| / σ M) ≤ 2 * a * M * (|t| / M) := by gcongr
      _ = 2 * a * |t| := by field_simp [hM_pos.ne']
  have hderiv_log : HasDerivAt Complex.log 1 1 := by
    have hslit : (1 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    simpa only [inv_one] using Complex.hasDerivAt_log hslit
  have hslope := hderiv_log.tendsto_slope_zero
  have hw_tendsto : Tendsto (fun M : ℝ ↦ -2 * Complex.I * ((t / σ M : ℝ) : ℂ)) atTop (nhds 0) := by
    have hc : Tendsto (fun M : ℝ ↦ ((t / σ M : ℝ) : ℂ)) atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hu_tendsto
    simpa only [mul_zero] using hc.const_mul (-2 * Complex.I)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hC_pos : 0 < 2 * a * |t| + 1 := by positivity
  obtain ⟨r, hr, hr_ball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope (δ / (2 * a * |t| + 1)) (div_pos hδ hC_pos)
  filter_upwards [hku_bdd, Metric.tendsto_nhds.mp hw_tendsto r hr] with M hCM hM_ball
  set u : ℂ := ((t / σ M : ℝ) : ℂ)
  set w : ℂ := -2 * Complex.I * u
  rw [dist_zero_right]
  by_cases hw : w = 0
  · have hu0 : u = 0 := by
      have hprod : (-2 * Complex.I) * u = 0 := hw
      exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
    change ‖(-(2 * a * M : ℂ) / 2) *
        (Complex.log (1 - 2 * Complex.I * u) + 2 * Complex.I * u)‖ < δ
    rw [hu0]
    simp [hδ]
  · have hu_ne : u ≠ 0 := right_ne_zero_of_mul hw
    have h1 : 1 - 2 * Complex.I * u = 1 + w := by dsimp only [w]; ring
    have h2 : Complex.log (1 - 2 * Complex.I * u) + 2 * Complex.I * u =
        Complex.log (1 + w) - w := by
      rw [h1]; dsimp only [w]; ring
    have hdecomp : (-(2 * a * M : ℂ) / 2) *
        (Complex.log (1 - 2 * Complex.I * u) + 2 * Complex.I * u) =
        (((2 * a * M : ℝ) : ℂ) * u) * Complex.I * ((Complex.log (1 + w) - w) / w) := by
      rw [h2]
      dsimp only [w]
      push_cast
      field_simp [hu_ne, hw]
    have hrem_lt : ‖(Complex.log (1 + w) - w) / w‖ < δ / (2 * a * |t| + 1) := by
      have h0 := hr_ball (Set.mem_compl_singleton_iff.mpr hw) hM_ball
      simp only [smul_eq_mul, Complex.log_one, sub_zero, dist_eq_norm] at h0
      have heq : (Complex.log (1 + w) - w) / w = w⁻¹ * Complex.log (1 + w) - 1 := by
        field_simp [hw]
      rw [heq]
      exact h0
    change ‖(-(2 * a * M : ℂ) / 2) *
        (Complex.log (1 - 2 * Complex.I * u) + 2 * Complex.I * u)‖ < δ
    rw [hdecomp, norm_mul, norm_mul, Complex.norm_I, mul_one]
    have hku_norm : ‖(((2 * a * M : ℝ) : ℂ) * u)‖ ≤ 2 * a * |t| := by
      dsimp only [u]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hCM
    calc
      ‖(((2 * a * M : ℝ) : ℂ) * u)‖ * ‖(Complex.log (1 + w) - w) / w‖ ≤
          (2 * a * |t|) * (δ / (2 * a * |t| + 1)) :=
        mul_le_mul hku_norm hrem_lt.le (norm_nonneg _) (by positivity)
      _ < (2 * a * |t| + 1) * (δ / (2 * a * |t| + 1)) := by
        gcongr
        linarith
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'

private def marcumQStdMeasure (a ε M : ℝ) : Measure ℝ :=
  let k := 2 * a * M
  let l := Real.toNNReal ((M - ε) ^ 2)
  let μ := k + (l : ℝ)
  let σ := Real.sqrt (2 * k + 4 * (l : ℝ))
  (TauCeti.Probability.noncentralChiSquaredMeasure k l).map (fun y ↦ (y - μ) / σ)

private def marcumQCharFunArg (a ε t M : ℝ) : ℂ :=
  let k := 2 * a * M;
  let l := (M - ε) ^ 2;
  let μ := k + l;
  let σ := Real.sqrt (2 * k + 4 * l);
  let u : ℂ := ((t / σ : ℝ) : ℂ);
  -((t : ℂ) * Complex.I * ((μ / σ : ℝ) : ℂ)) +
    Complex.log (1 - 2 * Complex.I * u) * (-(k : ℂ) / 2) +
    (l : ℂ) * Complex.I * u / (1 - 2 * Complex.I * u)

private lemma tendsto_marcumQ_charFun {a : ℝ} (ha : 0 < a) (ε t : ℝ) :
    Tendsto (fun M : ℝ ↦ charFun (marcumQStdMeasure a ε M) t)
      atTop (nhds (charFun (gaussianReal 0 1) t)) := by
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, zero_sub]
  let k : ℝ → ℝ := fun M ↦ 2 * a * M
  let l : ℝ → ℝ≥0 := fun M ↦ Real.toNNReal ((M - ε) ^ 2)
  let μ : ℝ → ℝ := fun M ↦ k M + (l M : ℝ)
  let σ : ℝ → ℝ := fun M ↦ Real.sqrt (2 * k M + 4 * (l M : ℝ))
  have hl_coe : ∀ M : ℝ, (l M : ℝ) = (M - ε) ^ 2 := fun M ↦
    Real.coe_toNNReal ((M - ε) ^ 2) (sq_nonneg (M - ε))
  have hσ_eq : ∀ M : ℝ, σ M = Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2) := fun M ↦ by
    dsimp only [σ, k]
    rw [hl_coe M]
  have hσ_pos : ∀ᶠ M : ℝ in atTop, 0 < σ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [hσ_eq M]
    exact Real.sqrt_pos.mpr (by positivity)
  have hu_tendsto : Tendsto (fun M : ℝ ↦ t / σ M) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ t / Real.sqrt (2 * (2 * a * M) + 4 * (M - ε) ^ 2))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_marcumQ_sigma_atTop ha ε)
    exact h1.congr fun M ↦ by rw [← hσ_eq M]
  have hlu2_tendsto : Tendsto (fun M : ℝ ↦ (l M : ℝ) * (t / σ M) ^ 2) atTop (nhds (t ^ 2 / 4)) := by
    have hquot : Tendsto (fun M : ℝ ↦ (l M : ℝ) / (σ M) ^ 2) atTop (nhds (1 / 4)) := by
      have hsq : ∀ᶠ M : ℝ in atTop,
          (l M : ℝ) / (σ M) ^ 2 = (1 - ε / M) ^ 2 / (4 * a / M + 4 * (1 - ε / M) ^ 2) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM1
        have hM_pos : 0 < M := zero_lt_one.trans hM1
        have hσ_sq : (σ M) ^ 2 = 2 * k M + 4 * (l M : ℝ) :=
          Real.sq_sqrt (by dsimp only [k]; positivity)
        rw [hσ_sq, hl_coe M]
        dsimp only [k]
        field_simp [hM_pos.ne']
        ring
      refine Tendsto.congr' (hsq.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun M : ℝ ↦ 1 - ε / M) atTop (nhds 1) := by
        have hdiv : Tendsto (fun M : ℝ ↦ ε / M) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have h2 : Tendsto (fun M : ℝ ↦ 4 * a / M) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hden : Tendsto (fun M : ℝ ↦ 4 * a / M + 4 * (1 - ε / M) ^ 2) atTop (nhds 4) := by
        simpa using h2.add ((h1.pow 2).const_mul 4)
      have hdiv : Tendsto (fun M : ℝ ↦ (1 - ε / M) ^ 2 / (4 * a / M + 4 * (1 - ε / M) ^ 2))
          atTop (nhds (1 ^ 2 / 4)) :=
        (h1.pow 2).div hden four_ne_zero
      simpa using hdiv
    have heq : ∀ᶠ M : ℝ in atTop, (l M : ℝ) * (t / σ M) ^ 2 = ((l M : ℝ) / (σ M) ^ 2) * t ^ 2 := by
      filter_upwards [hσ_pos] with M hσ
      field_simp [hσ.ne']
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    simpa only [one_div, inv_mul_eq_div, div_mul_eq_mul_div, one_mul] using
      hquot.mul_const (t ^ 2)
  have hchar_eq : ∀ᶠ M : ℝ in atTop,
      charFun (marcumQStdMeasure a ε M) t = Complex.exp (marcumQCharFunArg a ε t M) := by
    filter_upwards [hσ_pos, eventually_gt_atTop (0 : ℝ)] with M hσ hM
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by dsimp only [k]; positivity : 0 ≤ k M) (l M)
    have hcf := TauCeti.Probability.charFun_noncentralChiSquaredMeasure
      (by dsimp only [k]; positivity : 0 ≤ k M) (l M) (t / σ M)
    have hmap : charFun (marcumQStdMeasure a ε M) t =
        Complex.exp (-((t : ℂ) * Complex.I * ((μ M / σ M : ℝ) : ℂ))) *
          charFun (TauCeti.Probability.noncentralChiSquaredMeasure (k M) (l M)) (t / σ M) := by
      dsimp only [marcumQStdMeasure]
      change charFun ((TauCeti.Probability.noncentralChiSquaredMeasure (k M) (l M)).map
        (fun y ↦ (y - μ M) / σ M)) t = _
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hσ.ne']
      ring
    have hne : (1 : ℂ) - 2 * Complex.I * ((t / σ M : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [hmap, hcf, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold marcumQCharFunArg
    dsimp only
    rw [← hσ_eq M, ← hl_coe M]
    ring
  have hE_tendsto : Tendsto (marcumQCharFunArg a ε t) atTop (nhds (-((t : ℂ) ^ 2 / 2))) := by
    have hE_id : ∀ᶠ M : ℝ in atTop,
        marcumQCharFunArg a ε t M =
          (-(2 * a * M : ℂ) / 2) *
            (Complex.log (1 - 2 * Complex.I * ((t / σ M : ℝ) : ℂ)) +
              2 * Complex.I * ((t / σ M : ℝ) : ℂ)) -
          2 * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ) -
          4 * Complex.I * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ) *
            ((t / σ M : ℝ) : ℂ) / (1 - 2 * Complex.I * ((t / σ M : ℝ) : ℂ)) := by
      filter_upwards [hσ_pos] with M hσ
      have hne : (1 : ℂ) - 2 * Complex.I * ((t / σ M : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      unfold marcumQCharFunArg
      dsimp only
      rw [← hσ_eq M, ← hl_coe M]
      have hσ_c : ((σ M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      have hne2 : ((σ M : ℝ) : ℂ) - (t : ℂ) * Complex.I * 2 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp [hσ.ne'] at hre
      push_cast
      apply mul_right_cancel₀ hne2
      field_simp [hne, hσ_c, hne2]
      ring_nf
      simp only [Complex.I_sq]
      ring
    refine Tendsto.congr' (hE_id.mono fun _ h ↦ h.symm) ?_
    have hlog_eq : Tendsto
        (fun M : ℝ ↦
          (-(2 * a * M : ℂ) / 2) *
            (Complex.log (1 - 2 * Complex.I * ((t / σ M : ℝ) : ℂ)) +
              2 * Complex.I * ((t / σ M : ℝ) : ℂ)))
        atTop (nhds 0) :=
      (tendsto_marcumQ_log_rem ha ε t).congr fun M ↦ by rw [← hσ_eq M]
    have h2 : Tendsto (fun M : ℝ ↦ 2 * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ))
        atTop (nhds (((t : ℂ) ^ 2 / 2))) := by
      have hc : Tendsto (fun M : ℝ ↦ (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ))
          atTop (nhds (((t ^ 2 / 4 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto (t ^ 2 / 4)).comp hlu2_tendsto
      have hm := hc.const_mul (2 : ℂ)
      have heq2 : (2 : ℂ) * ((t ^ 2 / 4 : ℝ) : ℂ) = (t : ℂ) ^ 2 / 2 := by
        push_cast
        ring
      rwa [heq2] at hm
    have huC : Tendsto (fun M : ℝ ↦ ((t / σ M : ℝ) : ℂ)) atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hu_tendsto
    have hlu2C : Tendsto (fun M : ℝ ↦ (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ))
        atTop (nhds (((t ^ 2 / 4 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto (t ^ 2 / 4)).comp hlu2_tendsto
    have h3 : Tendsto
        (fun M : ℝ ↦
          4 * Complex.I * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ) *
            ((t / σ M : ℝ) : ℂ) / (1 - 2 * Complex.I * ((t / σ M : ℝ) : ℂ)))
        atTop (nhds 0) := by
      have hnum : Tendsto
          (fun M : ℝ ↦
            4 * Complex.I * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ) * ((t / σ M : ℝ) : ℂ))
          atTop (nhds 0) := by
        simpa only [mul_zero] using ((hlu2C.const_mul (4 * Complex.I)).mul huC)
      have hden : Tendsto (fun M : ℝ ↦ (1 : ℂ) - 2 * Complex.I * ((t / σ M : ℝ) : ℂ))
          atTop (nhds 1) := by
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (huC.const_mul (2 * Complex.I))
      have hdiv : Tendsto
          (fun M : ℝ ↦
            4 * Complex.I * (((l M : ℝ) * (t / σ M) ^ 2 : ℝ) : ℂ) * ((t / σ M : ℝ) : ℂ) /
              (1 - 2 * Complex.I * ((t / σ M : ℝ) : ℂ)))
          atTop (nhds ((0 : ℂ) / 1)) :=
        hnum.div hden one_ne_zero
      simpa only [zero_div] using hdiv
    have htot := (hlog_eq.sub h2).sub h3
    have hlim : (0 : ℂ) - (t : ℂ) ^ 2 / 2 - 0 = -((t : ℂ) ^ 2 / 2) := by ring
    rwa [hlim] at htot
  refine Tendsto.congr' (hchar_eq.mono fun _ h ↦ h.symm) ?_
  have hexp := (Complex.continuous_exp.tendsto (-((t : ℂ) ^ 2 / 2))).comp hE_tendsto
  have heq1 : Complex.exp (-((t : ℂ) ^ 2 / 2)) = Complex.exp (-(1 * (t : ℂ) ^ 2 / 2)) := by
    ring_nf
  rwa [heq1] at hexp

/-- **Large-order and large-argument Gaussian limit of the generalized Marcum Q-function**:
for every $a > 0$ and $\epsilon \in \mathbb{R}$,
$\lim_{M \to \infty} Q_{a M}(M - \epsilon, M) = Q(\epsilon - a)$,
where $Q$ is `ProbabilityTheory.gaussianQ`. -/
theorem tendsto_marcumQ_atTop {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Tendsto (fun M : ℝ ↦ marcumQ (a * M) (M - ε) M) atTop (nhds (gaussianQ (ε - a))) := by
  have hprobG : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have hprobStd : ∀ {M : ℝ}, 0 < M → IsProbabilityMeasure (marcumQStdMeasure a ε M) := by
    intro M hM
    dsimp only [marcumQStdMeasure]
    let k := 2 * a * M
    let l := Real.toNNReal ((M - ε) ^ 2)
    let μ := k + (l : ℝ)
    let σ := Real.sqrt (2 * k + 4 * (l : ℝ))
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by dsimp only [k]; positivity : 0 ≤ k) l
    exact ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ (y - μ) / σ)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Zfull : ℝ → Measure ℝ := fun M ↦ if 0 < M then marcumQStdMeasure a ε M else gaussianReal 0 1
  have hprobFull : ∀ M : ℝ, IsProbabilityMeasure (Zfull M) := by
    intro M
    dsimp only [Zfull]
    split_ifs with hM
    · exact hprobStd hM
    · exact hprobG
  have hcdf_pt : ∀ x : ℝ, Tendsto (fun M : ℝ ↦ cdf (Zfull M) x) atTop
      (nhds (cdf (gaussianReal 0 1) x)) := by
    intro x
    refine tendsto_of_seq_tendsto fun u hu ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hu.eventually (eventually_gt_atTop (0 : ℝ)))
    let v : ℕ → ℝ := fun n ↦ u (n + N₀)
    have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hv_atTop : Tendsto v atTop atTop :=
      hu.comp (tendsto_add_atTop_nat N₀)
    let Zn : ℕ → ProbabilityMeasure ℝ := fun n ↦
      ⟨marcumQStdMeasure a ε (v n), hprobStd (hv_pos n)⟩
    have hweak_seq : Tendsto Zn atTop (nhds (gaussianReal 0 1).toProbabilityMeasure) :=
      ProbabilityMeasure.tendsto_of_tendsto_charFun
        (E := ℝ) (μ₀ := (gaussianReal 0 1).toProbabilityMeasure) fun t ↦
          (tendsto_marcumQ_charFun ha ε t).comp hv_atTop
    have hnull : gaussianReal 0 1 (frontier (Set.Iic x)) = 0 := by
      rw [frontier_Iic, gaussianReal_apply 0 one_ne_zero]
      exact setLIntegral_measure_zero _ _ Real.volume_singleton
    have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak_seq hnull
    have hreal :=
      (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic x))).comp hmeas
    have hlim_eq : ((gaussianReal 0 1) (Set.Iic x)).toReal = cdf (gaussianReal 0 1) x := by
      rw [cdf_eq_real, measureReal_def]
    rw [hlim_eq] at hreal
    have hshift : Tendsto (fun n : ℕ ↦ cdf (Zfull (u (n + N₀))) x) atTop
        (nhds (cdf (gaussianReal 0 1) x)) := by
      refine hreal.congr fun n ↦ ?_
      let _ := hprobStd (hv_pos n)
      change ((marcumQStdMeasure a ε (v n)) (Set.Iic x)).toReal = cdf (Zfull (v n)) x
      simp only [Zfull, hv_pos n, ↓reduceIte, cdf_eq_real, measureReal_def]
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  have hcdf_comp := tendsto_cdf_comp_of_tendsto
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous hcdf_pt
    (tendsto_marcumQ_standard_arg a ε)
  have hrel : ∀ᶠ M : ℝ in atTop,
      marcumQ (a * M) (M - ε) M =
        1 - cdf (Zfull M) ((M ^ 2 - (2 * a * M + (M - ε) ^ 2)) /
          Real.sqrt (4 * a * M + 4 * (M - ε) ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    let k := 2 * a * M
    let l := Real.toNNReal ((M - ε) ^ 2)
    let μ := k + (l : ℝ)
    let σ := Real.sqrt (2 * k + 4 * (l : ℝ))
    have hl_coe : (l : ℝ) = (M - ε) ^ 2 := Real.coe_toNNReal ((M - ε) ^ 2) (sq_nonneg (M - ε))
    have hσ_p : 0 < σ := Real.sqrt_pos.mpr (by dsimp only [σ, k]; positivity)
    have hmeas : Measurable (fun y : ℝ ↦ (y - μ) / σ) := by fun_prop
    have hpre : (fun y : ℝ ↦ (y - μ) / σ) ⁻¹'
        Set.Iic ((M ^ 2 - μ) / σ) = Set.Iic (M ^ 2) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [div_le_div_iff_of_pos_right hσ_p]
      constructor <;> intro h <;> linarith
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by dsimp only [k]; positivity : 0 ≤ k) l
    let _ := hprobFull M
    rw [marcumQ_of_nonneg _ _ hM.le, show 2 * (a * M) = k by dsimp only [k]; ring,
      cdf_eq_real, cdf_eq_real]
    congr 1
    simp only [Zfull, hM, ↓reduceIte]
    dsimp only [marcumQStdMeasure]
    have harg :
        (M ^ 2 - (2 * a * M + (M - ε) ^ 2)) / Real.sqrt (4 * a * M + 4 * (M - ε) ^ 2) =
          (M ^ 2 - μ) / σ := by
      dsimp only [μ, σ, k]
      rw [hl_coe]
      ring_nf
    rw [measureReal_def, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, harg, hpre]
  refine Tendsto.congr' (hrel.mono fun _ h ↦ h.symm) ?_
  rw [gaussianQ_eq_one_sub_cdf]
  exact tendsto_const_nhds.sub hcdf_comp

end ProbabilityTheory
