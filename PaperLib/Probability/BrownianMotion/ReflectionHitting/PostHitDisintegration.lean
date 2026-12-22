module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.Persistence
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.SignChanges
public import PaperLib.Probability.GaussianTail.SzarekWerner

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Levy.Cdf
import TauCeti.Probability.Process.Version

/-!
# Post-Hit Disintegration and First-Passage Interval Bounds

This module bridges continuous-time Brownian motion (`IsBrownianReal`) to finite-grid post-hitting
disintegration integrals and establishes quantitative analytic bounds and stochastic-dominance
monotonicity for conditional first-passage interval weights:

1. **Conditional hitting-time density, normalized kernel, and guarded interval weights**:
   `levyHittingDensity`, `condHittingDensity`, `condHittingKernel`, `hittingIntervalWeight` (with
   explicit boundary guard at nonpositive endpoints), integral representation, telescoping sum,
   exact Mills'-ratio factorization, and two-sided kernel enclosures.
2. **Mean value enclosures and single-crossing threshold monotonicity**:
   mean value representation on `(u, v] ⊆ (0, 1]`, explicit Birnbaum upper and Szarek–Werner lower
   bounds, monotone likelihood ratio, unique density crossing point `tStar ∈ (0, 1)`, discrete
   single-crossing of interval weights, and threshold monotonicity of weighted sums.
3. **Post-hit residual probabilities and bias enclosures**:
   `postHitResidualProb`, `postHitUpperTerm`, `postHitBiasIntegral`, `postHitUpperBound`,
   `postHitLowerBound`, global antitonicity, measurability, and two-sided integrated bounds.
4. **Strong Markov post-hit disintegration directly on `IsBrownianReal`**:
   exact first-passage interval probability and missed-grid disintegration identity on arbitrary
   continuous-path Brownian motions `IsBrownianReal B P`, with direct upper/lower enclosures and a
   domain-authentic Wiener-space witness on `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.levyHittingDensity`, `ProbabilityTheory.condHittingDensity`,
  `ProbabilityTheory.condHittingKernel`, `ProbabilityTheory.hittingIntervalWeight`,
  `ProbabilityTheory.hittingIntervalWeight_eq_integral`,
  `ProbabilityTheory.sum_hittingIntervalWeight_eq_one`,
  `ProbabilityTheory.condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel`,
  `ProbabilityTheory.half_mul_condHittingKernel_lt_condHittingDensity`,
  `ProbabilityTheory.condHittingDensity_lt_condHittingKernel`.
* `ProbabilityTheory.exists_hittingIntervalWeight_eq_mul_condHittingDensity`,
  `ProbabilityTheory.hittingIntervalWeight_le_birnbaum`,
  `ProbabilityTheory.szarekWerner_le_hittingIntervalWeight`,
  `ProbabilityTheory.exists_unique_condHittingDensity_crossing`,
  `ProbabilityTheory.exists_single_crossing_hittingIntervalWeight`,
  `ProbabilityTheory.monotoneOn_sum_mul_hittingIntervalWeight`,
  `ProbabilityTheory.strictMonoOn_sum_mul_hittingIntervalWeight`.
* `ProbabilityTheory.postHitResidualProb`, `ProbabilityTheory.postHitBiasIntegral`,
  `ProbabilityTheory.postHitUpperTerm`, `ProbabilityTheory.postHitUpperBound`,
  `ProbabilityTheory.postHitLowerBound`,
  `ProbabilityTheory.postHitLowerBound_le_postHitBiasIntegral`,
  `ProbabilityTheory.postHitBiasIntegral_le_postHitUpperBound`,
  `ProbabilityTheory.half_mul_hittingIntervalWeight_last_le_postHitLowerBound`.
* `ProbabilityTheory.IsBrownianReal.probReal_levelPassageTime_Ioc_div_eq_hittingIntervalWeight`,
  `ProbabilityTheory.IsBrownianReal.prob_missed_grid_given_hit_eq_postHitBiasIntegral`,
  `ProbabilityTheory.IsBrownianReal.postHitLowerBound_le_prob_missed_grid_given_hit`,
  `ProbabilityTheory.IsBrownianReal.prob_missed_grid_given_hit_le_postHitUpperBound`.
* `ProbabilityTheory.exists_gluedWiener_postHitDisintegration_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conditional Hitting-Time Density, Kernel, and Interval Weights -/

section DensityAndWeights

/-- **Lévy hitting-time density** $g_b(s)$ of the Brownian first-passage time $\tau_b$ at level
$b$. -/
def levyHittingDensity (b s : ℝ) : ℝ := TauCeti.Probability.levyPDFReal 0 (b ^ 2) s

theorem levyHittingDensity_def (b s : ℝ) :
    levyHittingDensity b s = TauCeti.Probability.levyPDFReal 0 (b ^ 2) s := rfl

/-- Closed form of `levyHittingDensity b s` for `0 < b` and `0 < s`:
$g_b(s) = \frac{b}{\sqrt{2\pi}} s^{-3/2} e^{-b^2 / (2s)}$. -/
theorem levyHittingDensity_eq_of_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    levyHittingDensity b s = (b / √(2 * π)) * s ^ (-(3 / 2 : ℝ)) * exp (-b ^ 2 / (2 * s)) := by
  rw [levyHittingDensity_def, levyPDFReal_of_lt hs, sub_zero, sqrt_div (sq_nonneg b),
    sqrt_sq hb.le]

@[simp]
theorem levyHittingDensity_of_nonpos (b : ℝ) {s : ℝ} (hs : s ≤ 0) :
    levyHittingDensity b s = 0 := levyPDFReal_of_le hs (b ^ 2)

/-- Nonnegativity of `levyHittingDensity b s`. -/
theorem levyHittingDensity_nonneg (b s : ℝ) : 0 ≤ levyHittingDensity b s :=
  levyPDFReal_nonneg 0 (b ^ 2) s

/-- Strict positivity of `levyHittingDensity b s` for `0 < b` and `0 < s`. -/
theorem levyHittingDensity_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 < levyHittingDensity b s := by rw [levyHittingDensity_eq_of_pos hb hs]; positivity

@[fun_prop]
theorem measurable_levyHittingDensity (b : ℝ) : Measurable (levyHittingDensity b) :=
  measurable_levyPDFReal 0 (b ^ 2)

/-- **Conditional hitting-time density** $f_b(s) = g_b(s) / (2 Q(b))$ of $\tau_b$ given
$\tau_b \le 1$. -/
def condHittingDensity (b s : ℝ) : ℝ := levyHittingDensity b s / (2 * gaussianQ b)

theorem condHittingDensity_def (b s : ℝ) :
    condHittingDensity b s = levyHittingDensity b s / (2 * gaussianQ b) := rfl

@[simp]
theorem condHittingDensity_of_nonpos (b : ℝ) {s : ℝ} (hs : s ≤ 0) :
    condHittingDensity b s = 0 := by
  rw [condHittingDensity_def, levyHittingDensity_of_nonpos b hs, zero_div]

/-- Nonnegativity of `condHittingDensity b s`. -/
theorem condHittingDensity_nonneg (b s : ℝ) : 0 ≤ condHittingDensity b s :=
  div_nonneg (levyHittingDensity_nonneg b s) (mul_nonneg zero_le_two (gaussianQ_nonneg b))

/-- Strict positivity of `condHittingDensity b s` for `0 < b` and `0 < s`. -/
theorem condHittingDensity_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 < condHittingDensity b s :=
  div_pos (levyHittingDensity_pos hb hs) (mul_pos two_pos (gaussianQ_pos b))

@[fun_prop]
theorem measurable_condHittingDensity (b : ℝ) : Measurable (condHittingDensity b) :=
  (measurable_levyHittingDensity b).div_const _

/-- Gaussian-density representation of `condHittingDensity b s` (`0 < b`, `0 < s`):
$f_b(s) = \frac{b}{2 Q(b)} s^{-3/2} \phi(b / \sqrt{s})$. -/
theorem condHittingDensity_eq_gaussianPDFReal {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    condHittingDensity b s =
      (b / (2 * gaussianQ b)) * s ^ (-(3 / 2 : ℝ)) * gaussianPDFReal 0 1 (b / √s) := by
  rw [condHittingDensity_def, levyHittingDensity_eq_of_pos hb hs,
    TauCeti.Probability.gaussianPDFReal_zero_one, div_pow, sq_sqrt hs.le,
    show -(b ^ 2 / s / 2) = -b ^ 2 / (2 * s) by ring]
  ring

/-- **Normalized hitting-time kernel** $K_b(s) = b^2 s^{-3/2} e^{-(b^2/2)(1/s - 1)}$. -/
def condHittingKernel (b s : ℝ) : ℝ :=
  b ^ 2 * s ^ (-(3 / 2 : ℝ)) * exp (-(b ^ 2 / 2) * (s⁻¹ - 1))

theorem condHittingKernel_def (b s : ℝ) :
    condHittingKernel b s = b ^ 2 * s ^ (-(3 / 2 : ℝ)) * exp (-(b ^ 2 / 2) * (s⁻¹ - 1)) := rfl

/-- Strict positivity of `condHittingKernel b s` for `0 < b` and `0 < s`. -/
theorem condHittingKernel_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 < condHittingKernel b s := by rw [condHittingKernel_def]; positivity

/-- **Exact Mills'-ratio factorization of the conditional hitting-time density**: for `0 < b` and
`0 < s`, `condHittingDensity b s = (2 * b * millsRatio b)⁻¹ * condHittingKernel b s`. -/
theorem condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel {b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) :
    condHittingDensity b s = (2 * b * millsRatio b)⁻¹ * condHittingKernel b s := by
  rw [condHittingDensity_def, levyHittingDensity_eq_of_pos hb hs, condHittingKernel_def,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : exp (-b ^ 2 / (2 * s)) = exp (-(b ^ 2 / 2) * (s⁻¹ - 1)) * exp (-(b ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; field_simp [hs.ne']; ring
  rw [hexp]
  field_simp [hb.ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne',
    millsRatio_ne_zero b, (exp_pos _).ne']

/-- **Sharp lower density bound (all `b > 0`)**:
`(1 / 2) * condHittingKernel b s < condHittingDensity b s` for `0 < b` and `0 < s`. -/
theorem half_mul_condHittingKernel_lt_condHittingDensity {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (1 / 2 : ℝ) * condHittingKernel b s < condHittingDensity b s := by
  rw [condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel hb hs]
  refine mul_lt_mul_of_pos_right ?_ (condHittingKernel_pos hb hs)
  have h2bm : 0 < 2 * b * millsRatio b := mul_pos (mul_pos two_pos hb) (millsRatio_pos b)
  rw [one_div, inv_lt_inv₀ two_pos h2bm]
  linarith [mul_millsRatio_lt_one b]

/-- **Sharp upper density bound (all `b > 0`)**:
`condHittingDensity b s < ((b ^ 2 + 1) / (2 * b ^ 2)) * condHittingKernel b s` for `0 < b`,
`0 < s`. -/
theorem condHittingDensity_lt_mul_condHittingKernel {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    condHittingDensity b s < ((b ^ 2 + 1) / (2 * b ^ 2)) * condHittingKernel b s := by
  rw [condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel hb hs]
  refine mul_lt_mul_of_pos_right ?_ (condHittingKernel_pos hb hs)
  have hbm : b ^ 2 / (b ^ 2 + 1) < b * millsRatio b := by
    have h := mul_lt_mul_of_pos_left (div_add_one_lt_millsRatio b) hb
    rwa [← mul_div_assoc, ← sq] at h
  have hpos : 0 < 2 * b * millsRatio b := mul_pos (mul_pos two_pos hb) (millsRatio_pos b)
  rw [inv_lt_comm₀ hpos (by positivity), inv_div]
  have := mul_lt_mul_of_pos_left hbm two_pos
  linarith [show 2 * (b ^ 2 / (b ^ 2 + 1)) = 2 * b ^ 2 / (b ^ 2 + 1) by ring]

/-- **Unit-factor upper density bound (`1 ≤ b`)**:
`condHittingDensity b s < condHittingKernel b s` for `1 ≤ b` and `0 < s`. -/
theorem condHittingDensity_lt_condHittingKernel {b s : ℝ} (hb : 1 ≤ b) (hs : 0 < s) :
    condHittingDensity b s < condHittingKernel b s := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  refine (condHittingDensity_lt_mul_condHittingKernel hb_pos hs).trans_le ?_
  have hcoef : (b ^ 2 + 1) / (2 * b ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (condHittingKernel_pos hb_pos hs).le

/-- **Conditional first-passage interval weight**
$w_b(u, v) = P(\tau_b \in (u, v] \mid \tau_b \le 1)$, guarded explicitly at nonpositive endpoints
so that $u = 0$ evaluates cleanly to $Q(b / \sqrt{v}) / Q(b)$ without division-by-zero artifacts. -/
def hittingIntervalWeight (b u v : ℝ) : ℝ :=
  ((if 0 < v then gaussianQ (b / √v) else 0) -
    (if 0 < u then gaussianQ (b / √u) else 0)) / gaussianQ b

theorem hittingIntervalWeight_def (b u v : ℝ) :
    hittingIntervalWeight b u v =
      ((if 0 < v then gaussianQ (b / √v) else 0) -
        (if 0 < u then gaussianQ (b / √u) else 0)) / gaussianQ b := rfl

/-- Evaluation of `hittingIntervalWeight b u v` for `0 < u` and `0 < v`. -/
theorem hittingIntervalWeight_of_pos {b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    hittingIntervalWeight b u v = (gaussianQ (b / √v) - gaussianQ (b / √u)) / gaussianQ b := by
  simp [hittingIntervalWeight_def, hu, hv]

/-- Evaluation of `hittingIntervalWeight b 0 v` for `0 < v`. -/
theorem hittingIntervalWeight_zero_left {b v : ℝ} (hv : 0 < v) :
    hittingIntervalWeight b 0 v = gaussianQ (b / √v) / gaussianQ b := by
  simp [hittingIntervalWeight_def, hv]

/-- On the full unit interval `(0, 1]`, `hittingIntervalWeight b 0 1 = 1`. -/
@[simp, grind =]
theorem hittingIntervalWeight_zero_one (b : ℝ) : hittingIntervalWeight b 0 1 = 1 := by
  simp [hittingIntervalWeight_def, div_self (gaussianQ_ne_zero b)]

/-- On a degenerate interval `[u, u]`, `hittingIntervalWeight b u u = 0`. -/
@[simp, grind =]
theorem hittingIntervalWeight_self (b u : ℝ) : hittingIntervalWeight b u u = 0 := by
  simp [hittingIntervalWeight_def]

/-- Additivity of `hittingIntervalWeight b` across adjacent intervals. -/
theorem hittingIntervalWeight_add (b u v w : ℝ) :
    hittingIntervalWeight b u v + hittingIntervalWeight b v w = hittingIntervalWeight b u w := by
  simp only [hittingIntervalWeight_def]; ring

/-- Nonnegativity of `hittingIntervalWeight b u v` for `0 < b` and `u ≤ v`. -/
theorem hittingIntervalWeight_nonneg {b u v : ℝ} (hb : 0 < b) (huv : u ≤ v) :
    0 ≤ hittingIntervalWeight b u v := by
  rw [hittingIntervalWeight_def]
  refine div_nonneg ?_ (gaussianQ_nonneg b)
  by_cases hu : 0 < u
  · have hv : 0 < v := lt_of_lt_of_le hu huv
    simp only [hu, hv, ↓reduceIte, sub_nonneg]
    exact antitone_gaussianQ (div_le_div_of_nonneg_left hb.le (sqrt_pos.mpr hu) (sqrt_le_sqrt huv))
  · by_cases hv : 0 < v
    · simp only [hu, hv, ↓reduceIte, sub_zero]; exact gaussianQ_nonneg _
    · simp [hu, hv]

/-- Strict positivity of `hittingIntervalWeight b u v` for `0 < b`, `0 ≤ u`, and `u < v`. -/
theorem hittingIntervalWeight_pos {b u v : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (huv : u < v) :
    0 < hittingIntervalWeight b u v := by
  have hv : 0 < v := lt_of_le_of_lt hu huv
  rw [hittingIntervalWeight_def]
  refine div_pos ?_ (gaussianQ_pos b)
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [hv, lt_self_iff_false, ↓reduceIte, sub_zero]; exact gaussianQ_pos _
  · simp only [hu_pos, hv, ↓reduceIte, sub_pos]
    exact strictAnti_gaussianQ
      (div_lt_div_of_pos_left hb (sqrt_pos.mpr hu_pos) (sqrt_lt_sqrt hu_pos.le huv))

/-- Upper bound `hittingIntervalWeight b u v ≤ 1` for `0 < b` and `v ≤ 1`. -/
theorem hittingIntervalWeight_le_one {b u v : ℝ} (hb : 0 < b) (hv1 : v ≤ 1) :
    hittingIntervalWeight b u v ≤ 1 := by
  rw [hittingIntervalWeight_def, div_le_one (gaussianQ_pos b)]
  have h1 : (if 0 < v then gaussianQ (b / √v) else 0) ≤ gaussianQ b := by
    by_cases hv : 0 < v
    · simp only [hv, ↓reduceIte]
      have hsq : √v ≤ 1 := by simpa using sqrt_le_sqrt hv1
      exact antitone_gaussianQ ((le_div_iff₀ (sqrt_pos.mpr hv)).mpr (by nlinarith))
    · simp only [hv, ↓reduceIte]; exact gaussianQ_nonneg b
  have h2 : 0 ≤ if 0 < u then gaussianQ (b / √u) else 0 := by
    split_ifs <;> [exact gaussianQ_nonneg _; exact le_rfl]
  linarith

private lemma fin_sum_sub_telescoping {n : ℕ} (F : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (F j.succ - F j.castSucc) = F (Fin.last n) - F 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin m, (F i.castSucc.succ - F i.castSucc.castSucc)) =
        ∑ i : Fin m, (F i.succ.castSucc - F i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih (fun k ↦ F k.castSucc), Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Telescoping sum of `hittingIntervalWeight b` along any partition `t 0 = 0`, `t (Fin.last n) = 1`
equals `1`. -/
theorem sum_hittingIntervalWeight_eq_one {n : ℕ} (t : Fin (n + 1) → ℝ)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (b : ℝ) :
    ∑ j : Fin n, hittingIntervalWeight b (t j.castSucc) (t j.succ) = 1 := by
  let F : Fin (n + 1) → ℝ := fun k ↦ (if 0 < t k then gaussianQ (b / √(t k)) else 0) / gaussianQ b
  have hterm (j : Fin n) :
      hittingIntervalWeight b (t j.castSucc) (t j.succ) = F j.succ - F j.castSucc := by
    simp only [hittingIntervalWeight_def, F, sub_div]
  simp_rw [hterm]
  rw [fin_sum_sub_telescoping]
  simp only [F, ht0, ht1, lt_self_iff_false, ↓reduceIte, zero_lt_one, sqrt_one, div_one, zero_div,
    sub_zero, div_self (gaussianQ_ne_zero b)]

/-- Exact evaluation of `levyMeasure 0 (b ^ 2)` on `Iic u` in terms of `gaussianQ`. -/
theorem levyMeasure_Iic_eq_two_mul_gaussianQ {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (levyMeasure 0 (b ^ 2)).real (Iic u) = if 0 < u then 2 * gaussianQ (b / √u) else 0 := by
  let _ := isProbabilityMeasure_levyMeasure (pow_pos hb 2) 0
  rw [← cdf_eq_real, cdf_levyMeasure_eq (pow_pos hb 2) 0 u]
  by_cases hu : 0 < u
  · rw [ite_eq_right (not_le.mpr hu), ite_eq_left hu, sub_zero, gaussianQ_eq_erfc_div_two,
      show √(b ^ 2 / (2 * u)) = b / √u / √2 by
        rw [sqrt_div (sq_nonneg b), sqrt_sq hb.le, sqrt_mul zero_le_two, div_div, mul_comm (√u)]]
    ring
  · rw [ite_eq_left (not_lt.mp hu), ite_eq_right hu]

/-- Exact evaluation of `levyMeasure 0 (b ^ 2)` on `Ioc u v` (`u ≤ v`) as
`(2 * gaussianQ b) * hittingIntervalWeight b u v`. -/
theorem levyMeasure_Ioc_eq_mul_hittingIntervalWeight {b u v : ℝ} (hb : 0 < b) (huv : u ≤ v) :
    (levyMeasure 0 (b ^ 2)).real (Ioc u v) = 2 * gaussianQ b * hittingIntervalWeight b u v := by
  let _ := isProbabilityMeasure_levyMeasure (pow_pos hb 2) 0
  have hdiff : Ioc u v = Iic v \ Iic u := by
    ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
  rw [hdiff, measureReal_sdiff (Iic_subset_Iic.mpr huv) measurableSet_Iic,
    levyMeasure_Iic_eq_two_mul_gaussianQ hb v, levyMeasure_Iic_eq_two_mul_gaussianQ hb u,
    hittingIntervalWeight_def]
  have hQb : gaussianQ b ≠ 0 := gaussianQ_ne_zero b
  split_ifs <;> field_simp [hQb] <;> ring

/-- Integrability of `levyHittingDensity b` over `ℝ` for `0 < b`. -/
theorem integrable_levyHittingDensity {b : ℝ} (hb : 0 < b) :
    Integrable (levyHittingDensity b) volume := by
  refine ⟨(measurable_levyHittingDensity b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun x ↦ ‖levyHittingDensity b x‖ₑ) = levyPDF 0 (b ^ 2) from
    funext fun x ↦ by
      rw [levyPDF_eq_ofReal, Real.eNorm_eq_ofReal (levyHittingDensity_nonneg b x),
        levyHittingDensity_def],
    lintegral_levyPDF_eq_one (pow_pos hb 2) 0]
  exact ENNReal.one_lt_top

/-- Integrability of `condHittingDensity b` over `ℝ` for `0 < b`. -/
theorem integrable_condHittingDensity {b : ℝ} (hb : 0 < b) :
    Integrable (condHittingDensity b) volume :=
  (integrable_levyHittingDensity hb).div_const _

/-- Exact integral representation of `hittingIntervalWeight b u v` for `0 < b` and `u ≤ v`:
`hittingIntervalWeight b u v = ∫ s in Ioc u v, condHittingDensity b s`. -/
theorem hittingIntervalWeight_eq_integral {b u v : ℝ} (hb : 0 < b) (huv : u ≤ v) :
    hittingIntervalWeight b u v = ∫ s in Ioc u v, condHittingDensity b s := by
  have hmeas : (levyMeasure 0 (b ^ 2)).real (Ioc u v) = ∫ s in Ioc u v, levyHittingDensity b s := by
    rw [measureReal_def, levyMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioc,
      show levyPDF 0 (b ^ 2) = fun x ↦ ENNReal.ofReal (levyHittingDensity b x) from
        funext fun x ↦ by rw [levyPDF_eq_ofReal, levyHittingDensity_def],
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (levyHittingDensity_nonneg b))
        (measurable_levyHittingDensity b).aestronglyMeasurable]
  rw [show (fun s ↦ condHittingDensity b s) = fun s ↦ levyHittingDensity b s / (2 * gaussianQ b)
    from rfl, integral_div, ← hmeas, levyMeasure_Ioc_eq_mul_hittingIntervalWeight hb huv]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (gaussianQ_ne_zero b))).symm

/-- Normalization of `condHittingDensity b` over `(0, 1]`:
`∫ s in Ioc 0 1, condHittingDensity b s = 1` for `0 < b`. -/
theorem integral_Ioc_condHittingDensity_eq_one {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioc 0 1, condHittingDensity b s = 1 := by
  rw [← hittingIntervalWeight_eq_integral hb zero_le_one, hittingIntervalWeight_zero_one]

/-- Derivative of `s ↦ gaussianQ (b / √s) / gaussianQ b` on `(0, ∞)` is `condHittingDensity b s`. -/
theorem hasDerivAt_gaussianQ_div_sqrt_div {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (fun x ↦ gaussianQ (b / √x) / gaussianQ b) (condHittingDensity b s) s := by
  have hdiv : HasDerivAt (fun x ↦ b / √x) (-b / (2 * s * √s)) s := by
    refine ((hasDerivAt_const s b).fun_div (Real.hasDerivAt_sqrt hs.ne')
      (sqrt_pos.mpr hs).ne').congr_deriv ?_
    rw [zero_mul, zero_sub, sq_sqrt hs.le]
    field_simp [(sqrt_pos.mpr hs).ne', hs.ne']
  refine (((hasDerivAt_gaussianQ (b / √s)).comp s hdiv).div_const (gaussianQ b)).congr_deriv ?_
  rw [condHittingDensity_eq_gaussianPDFReal hb hs,
    show s ^ (-(3 / 2 : ℝ)) = (s * √s)⁻¹ by
      rw [rpow_neg hs.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hs, rpow_one,
        ← sqrt_eq_rpow]]
  field_simp [(gaussianQ_pos b).ne', hs.ne', (sqrt_pos.mpr hs).ne']

end DensityAndWeights

/-! ### 2. Mean Value Enclosures and Single-Crossing Threshold Monotonicity -/

section MeanValueAndSingleCrossing

/-- **Mean value theorem for conditional hitting-time weights**: for `0 < b` and `0 < u < v`,
there exists `ξ ∈ Ioo u v` such that
`hittingIntervalWeight b u v = (v - u) * condHittingDensity b ξ`. -/
theorem exists_hittingIntervalWeight_eq_mul_condHittingDensity {b u v : ℝ}
    (hb : 0 < b) (hu : 0 < u) (huv : u < v) :
    ∃ ξ ∈ Ioo u v, hittingIntervalWeight b u v = (v - u) * condHittingDensity b ξ := by
  let F : ℝ → ℝ := fun x ↦ gaussianQ (b / √x) / gaussianQ b
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope F (condHittingDensity b) huv
    (fun x hx ↦ (hasDerivAt_gaussianQ_div_sqrt_div hb (lt_of_lt_of_le hu hx.1)).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_gaussianQ_div_sqrt_div hb (lt_trans hu hx.1))
  refine ⟨ξ, hξ, ?_⟩
  have hF : F v - F u = hittingIntervalWeight b u v := by
    rw [hittingIntervalWeight_of_pos hu (lt_trans hu huv)]; simp only [F, sub_div]
  rw [eq_div_iff (sub_ne_zero.mpr huv.ne'), hF] at hEq
  linarith

/-- **Birnbaum upper enclosure for conditional hitting-time interval weights**: for `0 < b` and
`0 < u < v`, `hittingIntervalWeight b u v` is bounded above by
`(v - u) * (b * (√(b ^ 2 + 4) + b) / 4) * u ^ (-3 / 2) * exp (-(b ^ 2 / 2) * (v⁻¹ - 1))`. -/
theorem hittingIntervalWeight_le_birnbaum {b u v : ℝ} (hb : 0 < b) (hu : 0 < u) (huv : u < v) :
    hittingIntervalWeight b u v ≤
      (v - u) * (b * (√(b ^ 2 + 4) + b) / 4) * u ^ (-(3 / 2 : ℝ)) *
        exp (-(b ^ 2 / 2) * (v⁻¹ - 1)) := by
  obtain ⟨ξ, hξ, hEq⟩ := exists_hittingIntervalWeight_eq_mul_condHittingDensity hb hu huv
  have hξ_pos : 0 < ξ := lt_trans hu hξ.1
  have h2bm : 0 < 2 * b * millsRatio b := mul_pos (mul_pos two_pos hb) (millsRatio_pos b)
  rw [hEq, condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel hb hξ_pos, condHittingKernel_def]
  have hbirn : (2 * b * millsRatio b)⁻¹ * b ^ 2 ≤ b * (√(b ^ 2 + 4) + b) / 4 := by
    have hmul : 4 * b / (√(b ^ 2 + 4) + b) < 2 * b * millsRatio b := by
      have := mul_lt_mul_of_pos_left (two_div_sqrt_add_lt_millsRatio b) (mul_pos two_pos hb)
      linarith [show 2 * b * (2 / (√(b ^ 2 + 4) + b)) = 4 * b / (√(b ^ 2 + 4) + b) by ring]
    have hinv : (2 * b * millsRatio b)⁻¹ < (√(b ^ 2 + 4) + b) / (4 * b) := by
      rw [inv_lt_comm₀ h2bm (by positivity), inv_div]; exact hmul
    have h := mul_le_mul_of_nonneg_right hinv.le (sq_nonneg b)
    have hs : (√(b ^ 2 + 4) + b) / (4 * b) * b ^ 2 = b * (√(b ^ 2 + 4) + b) / 4 := by
      field_simp [hb.ne']
    linarith
  have hpow : ξ ^ (-(3 / 2 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos hu hξ.1.le (by norm_num)
  have hexp : exp (-(b ^ 2 / 2) * (ξ⁻¹ - 1)) ≤ exp (-(b ^ 2 / 2) * (v⁻¹ - 1)) :=
    exp_le_exp.mpr (by nlinarith [inv_anti₀ hξ_pos hξ.2.le, sq_nonneg b])
  have hprod := mul_le_mul hbirn (mul_le_mul hpow hexp (exp_nonneg _) (by positivity))
    (by positivity) (by positivity)
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv.le
  nlinarith

/-- **Szarek–Werner lower enclosure for conditional hitting-time interval weights**: for `0 < b`
and `0 < u < v`, `hittingIntervalWeight b u v` is bounded below by
`(v - u) * (b * (3 * b + √(b ^ 2 + 8)) / 8) * v ^ (-3 / 2) * exp (-(b ^ 2 / 2) * (u⁻¹ - 1))`. -/
theorem szarekWerner_le_hittingIntervalWeight {b u v : ℝ} (hb : 0 < b) (hu : 0 < u) (huv : u < v) :
    (v - u) * (b * (3 * b + √(b ^ 2 + 8)) / 8) * v ^ (-(3 / 2 : ℝ)) *
        exp (-(b ^ 2 / 2) * (u⁻¹ - 1)) ≤
      hittingIntervalWeight b u v := by
  obtain ⟨ξ, hξ, hEq⟩ := exists_hittingIntervalWeight_eq_mul_condHittingDensity hb hu huv
  have hξ_pos : 0 < ξ := lt_trans hu hξ.1
  have h2bm : 0 < 2 * b * millsRatio b := mul_pos (mul_pos two_pos hb) (millsRatio_pos b)
  rw [hEq, condHittingDensity_eq_inv_two_mul_millsRatio_mul_kernel hb hξ_pos, condHittingKernel_def]
  have hsw : b * (3 * b + √(b ^ 2 + 8)) / 8 ≤ (2 * b * millsRatio b)⁻¹ * b ^ 2 := by
    have hmul : 2 * b * millsRatio b < 8 * b / (3 * b + √(b ^ 2 + 8)) := by
      have := mul_lt_mul_of_pos_left (millsRatio_lt_szarekWerner (by linarith : (-1 : ℝ) < b))
        (mul_pos two_pos hb)
      linarith [show 2 * b * (4 / (3 * b + √(b ^ 2 + 8))) = 8 * b / (3 * b + √(b ^ 2 + 8)) by ring]
    have hinv : (3 * b + √(b ^ 2 + 8)) / (8 * b) < (2 * b * millsRatio b)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) h2bm, inv_div]; exact hmul
    have h := mul_le_mul_of_nonneg_right hinv.le (sq_nonneg b)
    have hs : (3 * b + √(b ^ 2 + 8)) / (8 * b) * b ^ 2 = b * (3 * b + √(b ^ 2 + 8)) / 8 := by
      field_simp [hb.ne']
    linarith
  have hpow : v ^ (-(3 / 2 : ℝ)) ≤ ξ ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by norm_num)
  have hexp : exp (-(b ^ 2 / 2) * (u⁻¹ - 1)) ≤ exp (-(b ^ 2 / 2) * (ξ⁻¹ - 1)) :=
    exp_le_exp.mpr (by nlinarith [inv_anti₀ hu hξ.1.le, sq_nonneg b])
  have hprod := mul_le_mul hsw (mul_le_mul hpow hexp (exp_nonneg _) (by positivity))
    (mul_nonneg (rpow_nonneg (lt_trans hu huv).le _) (exp_nonneg _))
    (mul_nonneg (inv_nonneg.mpr h2bm.le) (sq_nonneg b))
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv.le
  nlinarith

/-- **Monotone likelihood ratio** of the conditional hitting-time density: for `0 < b₁ < b₂` and
`0 < s`, `condHittingDensity b₂ s / condHittingDensity b₁ s` equals a positive constant times
`exp (-(b₂ ^ 2 - b₁ ^ 2) / (2 * s))`. -/
theorem condHittingDensity_div_eq {b₁ b₂ s : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hs : 0 < s) :
    condHittingDensity b₂ s / condHittingDensity b₁ s =
      (b₂ * gaussianQ b₁ / (b₁ * gaussianQ b₂)) * exp (-(b₂ ^ 2 - b₁ ^ 2) / (2 * s)) := by
  rw [condHittingDensity_def, condHittingDensity_def, levyHittingDensity_eq_of_pos hb₂ hs,
    levyHittingDensity_eq_of_pos hb₁ hs]
  have hexp : exp (-b₂ ^ 2 / (2 * s)) / exp (-b₁ ^ 2 / (2 * s)) =
      exp (-(b₂ ^ 2 - b₁ ^ 2) / (2 * s)) := by rw [← exp_sub]; congr 1; ring
  rw [← hexp]
  field_simp [hb₁.ne', hb₂.ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne',
    (rpow_pos_of_pos hs _).ne', gaussianQ_ne_zero b₁, gaussianQ_ne_zero b₂, (exp_pos _).ne']

/-- **Unique single-crossing point for conditional hitting-time densities**: for `0 < b₁ < b₂`,
there exists a point `tStar ∈ Ioo 0 1` such that
`condHittingDensity b₂ s < condHittingDensity b₁ s` for `s ∈ Ioo 0 tStar` and
`condHittingDensity b₁ s < condHittingDensity b₂ s` for `s ∈ Ioc tStar 1`. -/
theorem exists_unique_condHittingDensity_crossing {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    ∃ tStar ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 tStar, condHittingDensity b₂ s < condHittingDensity b₁ s) ∧
      (∀ s ∈ Ioc tStar 1, condHittingDensity b₁ s < condHittingDensity b₂ s) := by
  have hb₂ : 0 < b₂ := lt_trans hb₁ hb
  have hdiff_pos : 0 < b₂ ^ 2 - b₁ ^ 2 := by nlinarith
  set C : ℝ := b₂ * gaussianQ b₁ / (b₁ * gaussianQ b₂)
  have hC_pos : 0 < C :=
    div_pos (mul_pos hb₂ (gaussianQ_pos b₁)) (mul_pos hb₁ (gaussianQ_pos b₂))
  have hC_eq : C = (b₂ * millsRatio b₁ / (b₁ * millsRatio b₂)) * exp ((b₂ ^ 2 - b₁ ^ 2) / 2) := by
    dsimp only [C]
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal b₁,
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal b₂,
      TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    rw [← show exp (-(b₁ ^ 2 / 2)) / exp (-(b₂ ^ 2 / 2)) = exp ((b₂ ^ 2 - b₁ ^ 2) / 2) by
      rw [← exp_sub]; congr 1; ring]
    field_simp [hb₁.ne', hb₂.ne', (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne',
      millsRatio_ne_zero b₁, millsRatio_ne_zero b₂, (exp_pos _).ne']
  have hR_gt : 1 < b₂ * millsRatio b₁ / (b₁ * millsRatio b₂) := by
    rw [one_lt_div (mul_pos hb₁ (millsRatio_pos b₂))]
    nlinarith [strictAnti_millsRatio hb, millsRatio_pos b₁, millsRatio_pos b₂]
  have hlogC_gt : (b₂ ^ 2 - b₁ ^ 2) / 2 < Real.log C := by
    have hC_gt : exp ((b₂ ^ 2 - b₁ ^ 2) / 2) < C := by
      rw [hC_eq]; simpa only [one_mul] using mul_lt_mul_of_pos_right hR_gt (exp_pos _)
    simpa only [Real.log_exp] using Real.log_lt_log (exp_pos _) hC_gt
  have hlogC_pos : 0 < Real.log C := lt_trans (by positivity) hlogC_gt
  let tStar : ℝ := (b₂ ^ 2 - b₁ ^ 2) / (2 * Real.log C)
  have hmul_exp (s : ℝ) :
      C * exp (-(b₂ ^ 2 - b₁ ^ 2) / (2 * s)) = exp (Real.log C - (b₂ ^ 2 - b₁ ^ 2) / (2 * s)) := by
    rw [← exp_log hC_pos, ← exp_add, Real.log_exp, neg_div, ← sub_eq_add_neg]
  refine ⟨tStar, ⟨div_pos hdiff_pos (mul_pos two_pos hlogC_pos),
    (div_lt_one (mul_pos two_pos hlogC_pos)).mpr (by linarith)⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← div_lt_one (condHittingDensity_pos hb₁ hs.1), condHittingDensity_div_eq hb₁ hb₂ hs.1,
      hmul_exp, exp_lt_one_iff, sub_neg, lt_div_iff₀ (mul_pos two_pos hs.1),
      show Real.log C * (2 * s) = (2 * Real.log C) * s by ring,
      ← lt_div_iff₀' (mul_pos two_pos hlogC_pos)]
    exact hs.2
  · have hs_pos : 0 < s := lt_trans (div_pos hdiff_pos (mul_pos two_pos hlogC_pos)) hs.1
    rw [← one_lt_div (condHittingDensity_pos hb₁ hs_pos), condHittingDensity_div_eq hb₁ hb₂ hs_pos,
      hmul_exp, one_lt_exp_iff, sub_pos, div_lt_iff₀ (mul_pos two_pos hs_pos),
      show Real.log C * (2 * s) = (2 * Real.log C) * s by ring,
      ← div_lt_iff₀' (mul_pos two_pos hlogC_pos)]
    exact hs.1

private lemma hittingIntervalWeight_lt_of_density_lt {b₁ b₂ u v : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (huv : u < v)
    (hden : ∀ s ∈ Ioo u v, condHittingDensity b₂ s < condHittingDensity b₁ s) :
    hittingIntervalWeight b₂ u v < hittingIntervalWeight b₁ u v := by
  rw [hittingIntervalWeight_eq_integral hb₂ huv.le, hittingIntervalWeight_eq_integral hb₁ huv.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hint₁ := (integrable_condHittingDensity hb₁).integrableOn (s := Ioo u v)
  have hint₂ := (integrable_condHittingDensity hb₂).integrableOn (s := Ioo u v)
  have hsub_pos : 0 < ∫ s in Ioo u v, (condHittingDensity b₁ s - condHittingDensity b₂ s) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ sub_nonneg.mpr (hden s hs).le)
      (hint₁.sub hint₂)]
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv))
      (measure_mono fun s hs ↦ ⟨Function.mem_support.mpr (sub_pos.mpr (hden s hs)).ne', hs⟩)
  rw [integral_sub hint₁ hint₂] at hsub_pos
  linarith

/-- **Discrete single-crossing of conditional hitting-time interval weights**: for any strictly
increasing partition `0 = t 0 < t 1 < ... < t n = 1` (`n ≥ 2`) and thresholds `0 < b₁ < b₂`,
there exists a crossing index `k : Fin n` with `k.1 + 1 < n` such that
`hittingIntervalWeight b₂ (t j) (t j.succ) ≤ hittingIntervalWeight b₁ (t j) (t j.succ)` for all
`j ≤ k` and `hittingIntervalWeight b₁ (t j) (t j.succ) ≤ hittingIntervalWeight b₂ (t j) (t j.succ)`
for all `k < j`, with strictly positive total mass shift above `k`. -/
theorem exists_single_crossing_hittingIntervalWeight {n : ℕ} (hn : 2 ≤ n)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    ∃ k : Fin n, k.val + 1 < n ∧
      (∀ j : Fin n, j ≤ k →
        hittingIntervalWeight b₂ (t j.castSucc) (t j.succ) ≤
          hittingIntervalWeight b₁ (t j.castSucc) (t j.succ)) ∧
      (∀ j : Fin n, k < j →
        hittingIntervalWeight b₁ (t j.castSucc) (t j.succ) ≤
          hittingIntervalWeight b₂ (t j.castSucc) (t j.succ)) ∧
      0 < ∑ j : Fin n, if k < j then
          hittingIntervalWeight b₂ (t j.castSucc) (t j.succ) -
            hittingIntervalWeight b₁ (t j.castSucc) (t j.succ)
        else 0 := by
  have hb₂ : 0 < b₂ := lt_trans hb₁ hb
  obtain ⟨tStar, ⟨_, htStar1⟩, hlt_star, hgt_star⟩ :=
    exists_unique_condHittingDensity_crossing hb₁ hb
  let w : ℝ → Fin n → ℝ := fun b j ↦ hittingIntervalWeight b (t j.castSucc) (t j.succ)
  have hw_lt (j : Fin n) (hj : t j.succ ≤ tStar) : w b₂ j < w b₁ j :=
    hittingIntervalWeight_lt_of_density_lt hb₁ hb₂ (ht j.castSucc_lt_succ)
      fun s hs ↦ hlt_star s ⟨lt_of_le_of_lt (ht0 ▸ ht.monotone (Fin.zero_le _)) hs.1,
        lt_of_lt_of_le hs.2 hj⟩
  have hw_gt (j : Fin n) (hj : tStar ≤ t j.castSucc) : w b₁ j < w b₂ j :=
    hittingIntervalWeight_lt_of_density_lt hb₂ hb₁ (ht j.castSucc_lt_succ)
      fun s hs ↦ hgt_star s ⟨lt_of_le_of_lt hj hs.1,
        hs.2.le.trans (ht1 ▸ ht.monotone (Fin.le_last _))⟩
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ tStar ≤ t j.succ
  have hS_ne : S.Nonempty := ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from Fin.ext (by simp; omega), ht1]
    exact htStar1.le⟩⟩
  let jStar : Fin n := S.min' hS_ne
  have hbefore (j : Fin n) (hj : j < jStar) : w b₂ j < w b₁ j := hw_lt j <| by
    by_contra hge
    exact (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hge |>.le⟩)).not_gt hj
  have hafter (j : Fin n) (hj : jStar < j) : w b₁ j < w b₂ j :=
    hw_gt j ((Finset.mem_filter.mp (S.min'_mem hS_ne)).2.trans
      (ht.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hj))))
  have hsum_zero : ∑ j : Fin n, (w b₂ j - w b₁ j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_hittingIntervalWeight_eq_one t ht0 ht1 b₂,
      sum_hittingIntervalWeight_eq_one t ht0 ht1 b₁, sub_self]
  by_cases hcase : w b₂ jStar ≤ w b₁ jStar
  · have hjStar_lt : jStar.val + 1 < n := by
      by_contra hge
      have hpos : 0 < ∑ j : Fin n, (w b₁ j - w b₂ j) :=
        Finset.sum_pos' (fun j _ ↦ sub_nonneg.mpr <|
          (eq_or_lt_of_le (Fin.le_def.mpr (by omega : j.val ≤ jStar.val))).elim
            (fun h ↦ h ▸ hcase) fun h ↦ (hbefore j h).le)
          ⟨⟨0, by omega⟩, Finset.mem_univ _,
            sub_pos.mpr (hbefore _ (Fin.lt_def.mpr (by simp; omega)))⟩
      have hneg : ∑ j : Fin n, (w b₁ j - w b₂ j) = -∑ j : Fin n, (w b₂ j - w b₁ j) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    refine ⟨jStar, hjStar_lt,
      fun j hj ↦ (eq_or_lt_of_le hj).elim (· ▸ hcase) fun h ↦ (hbefore j h).le,
      fun j hj ↦ (hafter j hj).le, Finset.sum_pos' (fun j _ ↦ by
        split_ifs with hj
        · exact sub_nonneg.mpr (hafter j hj).le
        · exact le_rfl)
      ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by
        have hgt : jStar < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
        rw [ite_eq_left hgt]; exact sub_pos.mpr (hafter _ hgt)⟩⟩
  · push Not at hcase
    have hjStar_pos : 0 < jStar.val := by
      by_contra h0
      have hpos : 0 < ∑ j : Fin n, (w b₂ j - w b₁ j) :=
        Finset.sum_pos' (fun j _ ↦ sub_nonneg.mpr <|
          (eq_or_lt_of_le (Fin.le_def.mpr (by omega : jStar.val ≤ j.val))).elim
            (fun h ↦ h ▸ hcase.le) fun h ↦ (hafter j h).le)
          ⟨jStar, Finset.mem_univ _, sub_pos.mpr hcase⟩
      linarith
    let k : Fin n := ⟨jStar.val - 1, by omega⟩
    have hk_lt_jStar : k < jStar := Fin.lt_def.mpr (by dsimp [k]; omega)
    have hkj (j : Fin n) (hj : k < j) : jStar ≤ j :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp hj; dsimp [k] at this; omega)
    refine ⟨k, by dsimp [k]; omega, fun j hj ↦ (hbefore j (lt_of_le_of_lt hj hk_lt_jStar)).le,
      fun j hj ↦ (eq_or_lt_of_le (hkj j hj)).elim (· ▸ hcase.le) fun h ↦ (hafter j h).le,
      Finset.sum_pos' (fun j _ ↦ by
        split_ifs with hj
        · exact (eq_or_lt_of_le (hkj j hj)).elim (fun h ↦ sub_nonneg.mpr (h ▸ hcase.le))
            fun h ↦ sub_nonneg.mpr (hafter j h).le
        · exact le_rfl)
      ⟨jStar, Finset.mem_univ _, by rw [ite_eq_left hk_lt_jStar]; exact sub_pos.mpr hcase⟩⟩

/-- **Strict threshold monotonicity of weighted conditional hitting-time sums**: for any strictly
increasing partition `0 = t 0 < t 1 < ... < t n = 1` (`n ≥ 2`) and any strictly increasing
coefficient sequence `a : Fin n → ℝ`, the weighted sum
`b ↦ ∑ j : Fin n, a j * hittingIntervalWeight b (t j.castSucc) (t j.succ)` is strictly increasing
on `(0, ∞)`. -/
theorem strictMonoOn_sum_mul_hittingIntervalWeight {n : ℕ} (hn : 2 ≤ n)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t)
    {a : Fin n → ℝ} (ha : StrictMono a) :
    StrictMonoOn (fun b ↦ ∑ j : Fin n, a j * hittingIntervalWeight b (t j.castSucc) (t j.succ))
      (Ioi 0) := by
  intro b₁ hb₁ b₂ _ hb
  obtain ⟨k, hk_lt, hle, hge, hpos⟩ :=
    exists_single_crossing_hittingIntervalWeight hn ht0 ht1 ht hb₁ hb
  let d : Fin n → ℝ := fun j ↦
    hittingIntervalWeight b₂ (t j.castSucc) (t j.succ) -
      hittingIntervalWeight b₁ (t j.castSucc) (t j.succ)
  let k1 : Fin n := ⟨k.val + 1, hk_lt⟩
  have hsum_d : ∑ j : Fin n, d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, sum_hittingIntervalWeight_eq_one t ht0 ht1 b₂,
      sum_hittingIntervalWeight_eq_one t ht0 ht1 b₁, sub_self]
  have hsplit (f : Fin n → ℝ) :
      ∑ j : Fin n, f j = (∑ j : Fin n, if k < j then f j else 0) +
        (∑ j : Fin n, if j ≤ k then f j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : k < j <;> simp [hj, not_le]
  have hupper : a k1 * (∑ j : Fin n, if k < j then d j else 0) ≤
      ∑ j : Fin n, if k < j then a j * d j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact mul_le_mul_of_nonneg_right (ha.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hj)))
        (sub_nonneg.mpr (hge j hj))
    · simp
  have hlower : a k * (∑ j : Fin n, if j ≤ k then d j else 0) ≤
      ∑ j : Fin n, if j ≤ k then a j * d j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · nlinarith [sub_nonpos.mpr (hle j hj), ha.monotone hj]
    · simp
  have hdiff_eq : (∑ j : Fin n, a j * hittingIntervalWeight b₂ (t j.castSucc) (t j.succ)) -
      (∑ j : Fin n, a j * hittingIntervalWeight b₁ (t j.castSucc) (t j.succ)) =
      ∑ j : Fin n, a j * d j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [d]; ring
  have hpos_diff : 0 < (a k1 - a k) * ∑ j : Fin n, if k < j then d j else 0 :=
    mul_pos (sub_pos.mpr (ha (Fin.lt_def.mpr (Nat.lt_succ_self k.val)))) hpos
  have hsum_neg : ∑ j : Fin n, (if j ≤ k then d j else 0) =
      -(∑ j : Fin n, if k < j then d j else 0) := by linarith [hsplit d]
  have hcomb : a k1 * (∑ j : Fin n, if k < j then d j else 0) +
      a k * (∑ j : Fin n, if j ≤ k then d j else 0) =
      (a k1 - a k) * ∑ j : Fin n, if k < j then d j else 0 := by rw [hsum_neg]; ring
  change (∑ j : Fin n, a j * hittingIntervalWeight b₁ (t j.castSucc) (t j.succ)) <
      ∑ j : Fin n, a j * hittingIntervalWeight b₂ (t j.castSucc) (t j.succ)
  linarith [hsplit (fun j ↦ a j * d j)]

/-- **Threshold monotonicity of weighted conditional hitting-time sums (all `n ≥ 1`)**: for any
strictly increasing partition `0 = t 0 < t 1 < ... < t n = 1` (`1 ≤ n`) and any strictly
increasing sequence `a : Fin n → ℝ`, the weighted sum
`b ↦ ∑ j : Fin n, a j * hittingIntervalWeight b (t j.castSucc) (t j.succ)` is monotone on
`(0, ∞)`. -/
theorem monotoneOn_sum_mul_hittingIntervalWeight {n : ℕ} (hn : 1 ≤ n)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t)
    {a : Fin n → ℝ} (ha : StrictMono a) :
    MonotoneOn (fun b ↦ ∑ j : Fin n, a j * hittingIntervalWeight b (t j.castSucc) (t j.succ))
      (Ioi 0) := by
  by_cases hn2 : 2 ≤ n
  · exact (strictMonoOn_sum_mul_hittingIntervalWeight hn2 ht0 ht1 ht ha).monotoneOn
  · have hn1 : n = 1 := by omega
    subst hn1
    intro b₁ _ b₂ _ _
    simp only [Fin.sum_univ_one]
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h0, h1, ht0, ht1, hittingIntervalWeight_zero_one, hittingIntervalWeight_zero_one]

end MeanValueAndSingleCrossing

/-! ### 3. Post-Hit Residual Probabilities and Bias Enclosures -/

section PostHitDefinitions

/-- **Post-hit residual non-exceedance probability** for a finite grid `t : Fin (n + 1) → ℝ≥0`,
interval index `j : Fin n`, and hitting time `s : ℝ`: the probability that a standard Brownian
motion started at `0` stays strictly below `0` at the remaining offsets
`(t_{j+1} - s, ..., t_n - s)`. -/
def postHitResidualProb {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) (s : ℝ) : ℝ :=
  posGridProb (fun i : Fin (n - j.val) ↦ Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s))

/-- Definitional unfolding of `ProbabilityTheory.postHitResidualProb`. -/
theorem postHitResidualProb_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) (s : ℝ) :
    postHitResidualProb t j s =
      posGridProb (fun i : Fin (n - j.val) ↦
        Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s)) := rfl

/-- `postHitResidualProb t j s` is nonnegative. -/
theorem postHitResidualProb_nonneg {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) (s : ℝ) :
    0 ≤ postHitResidualProb t j s :=
  posGridProb_nonneg _

/-- `postHitResidualProb t j s` is at most `1`. -/
theorem postHitResidualProb_le_one {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) (s : ℝ) :
    postHitResidualProb t j s ≤ 1 :=
  posGridProb_le_one _

/-- **Global antitonicity of `postHitResidualProb t j` on `ℝ`** for monotone `t`. -/
theorem antitone_postHitResidualProb {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (j : Fin n) :
    Antitone (postHitResidualProb t j) := by
  intro s₁ s₂ hle
  by_cases hs₂ : s₂ ≤ (t j.succ : ℝ)
  · rw [postHitResidualProb_def, postHitResidualProb_def]
    have hshift :
        (fun i : Fin (n - j.val) ↦ Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s₁)) =
        fun i : Fin (n - j.val) ↦
          Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s₂) + Real.toNNReal (s₂ - s₁) := by
      ext i
      have hi_ge : (t j.succ : ℝ) ≤ (t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) :=
        NNReal.coe_le_coe.mpr (ht (Fin.le_def.mpr (by simp)))
      rw [← Real.toNNReal_add (sub_nonneg.mpr (hs₂.trans hi_ge)) (sub_nonneg.mpr hle),
        sub_add_sub_cancel]
    rw [hshift]
    exact posGridProb_le_add_const _ _
  · push Not at hs₂
    have hzero : postHitResidualProb t j s₂ = 0 := by
      rw [postHitResidualProb_def]
      refine posGridProb_eq_zero_of_exists_zero ⟨⟨0, by omega⟩, ?_⟩
      rw [show (⟨j.val + 1 + 0, by omega⟩ : Fin (n + 1)) = j.succ from Fin.ext (by simp)]
      exact Real.toNNReal_of_nonpos (sub_nonpos.mpr hs₂.le)
    rw [hzero]
    exact postHitResidualProb_nonneg t j s₁

/-- Antitonicity of `postHitResidualProb t j` on `(-∞, t j.succ]`. -/
theorem antitoneOn_postHitResidualProb {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (j : Fin n) :
    AntitoneOn (postHitResidualProb t j) (Iic (t j.succ : ℝ)) :=
  (antitone_postHitResidualProb ht j).antitoneOn _

/-- Borel measurability of `postHitResidualProb t j` on `ℝ` for monotone `t`. -/
@[fun_prop]
theorem measurable_postHitResidualProb {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (j : Fin n) :
    Measurable (postHitResidualProb t j) :=
  (antitone_postHitResidualProb ht j).measurable

/-- **Post-hit upper persistence coefficient** $a_{j+1}$ for grid `t : Fin (n + 1) → ℝ≥0` and
index `j : Fin n`: `posGridProb (t_{j+1} - t_j, ..., t_n - t_j)`. -/
def postHitUpperTerm {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) : ℝ :=
  posGridProb (fun i : Fin (n - j.val) ↦ t ⟨j.val + 1 + i.val, by omega⟩ - t j.castSucc)

/-- Definitional unfolding of `ProbabilityTheory.postHitUpperTerm`. -/
theorem postHitUpperTerm_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) :
    postHitUpperTerm t j =
      posGridProb (fun i : Fin (n - j.val) ↦ t ⟨j.val + 1 + i.val, by omega⟩ - t j.castSucc) := rfl

/-- `postHitUpperTerm t j` equals `postHitResidualProb t j (t j.castSucc)` on any monotone grid. -/
theorem postHitUpperTerm_eq_postHitResidualProb {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (j : Fin n) :
    postHitUpperTerm t j = postHitResidualProb t j (t j.castSucc : ℝ) := by
  rw [postHitUpperTerm_def, postHitResidualProb_def]
  refine congrArg posGridProb (funext fun i ↦ ?_)
  have hle : t j.castSucc ≤ t ⟨j.val + 1 + i.val, by omega⟩ := ht (Fin.le_def.mpr (by simp; omega))
  rw [← NNReal.coe_sub hle, Real.toNNReal_coe]

/-- `postHitUpperTerm t j` is nonnegative. -/
theorem postHitUpperTerm_nonneg {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (j : Fin n) :
    0 ≤ postHitUpperTerm t j :=
  posGridProb_nonneg _

/-- At the last index `j = n - 1` of a strictly increasing grid,
`postHitUpperTerm t ⟨n - 1, _⟩ = 1 / 2`. -/
theorem postHitUpperTerm_last {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t) :
    postHitUpperTerm t ⟨n - 1, by omega⟩ = 1 / 2 := by
  rw [postHitUpperTerm_def]
  let j : Fin n := ⟨n - 1, by omega⟩
  have hpos : 0 < t (Fin.last n) - t j.castSucc :=
    tsub_pos_of_lt (ht (Fin.lt_def.mpr (by dsimp [j]; omega)))
  have heq : (fun i : Fin (n - j.val) ↦ t ⟨j.val + 1 + i.val, by omega⟩ - t j.castSucc) =
      fun _ : Fin (n - j.val) ↦ t (Fin.last n) - t j.castSucc := funext fun i ↦ by
    rw [show (⟨j.val + 1 + i.val, by omega⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (by dsimp [j]; omega)]
  rw [heq]
  exact posGridProb_const_pos (by dsimp [j]; omega) hpos

/-- Pointwise upper bound `postHitResidualProb t j s ≤ postHitUpperTerm t j` for
`s ∈ Icc (t j.castSucc : ℝ) (t j.succ : ℝ)`. -/
theorem postHitResidualProb_le_postHitUpperTerm {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (j : Fin n) {s : ℝ} (hs : s ∈ Icc (t j.castSucc : ℝ) (t j.succ : ℝ)) :
    postHitResidualProb t j s ≤ postHitUpperTerm t j := by
  rw [postHitUpperTerm_eq_postHitResidualProb ht j]
  exact antitone_postHitResidualProb ht j hs.1

/-- Pointwise lower bound on `postHitResidualProb t j s` for `s < t j.succ` via the half-tail
Brownian persistence inequality (`half_mul_posGridProb_tail_le`). -/
theorem half_mul_postHitUpperTerm_succ_le_postHitResidualProb {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (j : Fin n) {s : ℝ} (hs : s < (t j.succ : ℝ)) :
    (1 / 2 : ℝ) * (if h : j.val + 1 < n then postHitUpperTerm t ⟨j.val + 1, h⟩ else 1) ≤
      postHitResidualProb t j s := by
  let m : ℕ := n - j.val - 1
  let u : Fin (m + 1) → ℝ≥0 := fun k ↦ Real.toNNReal ((t ⟨j.val + 1 + k.val, by omega⟩ : ℝ) - s)
  have hu0_pos : 0 < u 0 := by
    dsimp only [u]
    rw [show (⟨j.val + 1 + (0 : Fin (m + 1)).val, by omega⟩ : Fin (n + 1)) = j.succ from
      Fin.ext (by simp)]
    exact Real.toNNReal_pos.mpr (sub_pos.mpr hs)
  have hu_mono : Monotone u := fun a b hab ↦
    Real.toNNReal_le_toNNReal (sub_le_sub_right
      (NNReal.coe_le_coe.mpr (ht (Fin.le_def.mpr (by simp; omega)))) s)
  have hres_eq : postHitResidualProb t j s = posGridProb u := by
    rw [postHitResidualProb_def]
    exact le_antisymm
      (posGridProb_le_of_range_subset fun x ⟨k, hk⟩ ↦ ⟨⟨k.val, by omega⟩, by simpa [u] using hk⟩)
      (posGridProb_le_of_range_subset fun x ⟨k, hk⟩ ↦ ⟨⟨k.val, by omega⟩, by simpa [u] using hk⟩)
  rw [hres_eq]
  have hhalf := half_mul_posGridProb_tail_le hu0_pos hu_mono
  by_cases hjn : j.val + 1 < n
  · rw [dite_eq_left hjn]
    have hterm (i : Fin m) : u i.succ - u 0 =
        t ⟨j.val + 1 + 1 + i.val, by omega⟩ - t (⟨j.val + 1, hjn⟩ : Fin n).castSucc := by
      apply NNReal.coe_injective
      have hcast : (⟨j.val + 1, hjn⟩ : Fin n).castSucc = j.succ := Fin.ext (by simp)
      have hle_t : t j.succ ≤ t ⟨j.val + 1 + 1 + i.val, by omega⟩ :=
        ht (Fin.le_def.mpr (by simp; omega))
      rw [NNReal.coe_sub (hu_mono (Fin.zero_le i.succ)), NNReal.coe_sub (hcast.symm ▸ hle_t), hcast]
      dsimp only [u]
      rw [show (⟨j.val + 1 + (0 : Fin (m + 1)).val, by omega⟩ : Fin (n + 1)) = j.succ from
            Fin.ext (by simp),
        show (⟨j.val + 1 + i.succ.val, by omega⟩ : Fin (n + 1)) =
            ⟨j.val + 1 + 1 + i.val, by omega⟩ from
            Fin.ext (by simp; omega),
        Real.coe_toNNReal _ (sub_nonneg.mpr (hs.le.trans (NNReal.coe_le_coe.mpr hle_t))),
        Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
      ring
    have hm_eq : m = n - (⟨j.val + 1, hjn⟩ : Fin n).val := by dsimp [m]; omega
    have htail_eq :
        posGridProb (fun i : Fin m ↦ u i.succ - u 0) = postHitUpperTerm t ⟨j.val + 1, hjn⟩ := by
      rw [postHitUpperTerm_def]
      refine le_antisymm
        (posGridProb_le_of_range_subset fun x ⟨i, hi⟩ ↦
          ⟨Fin.cast hm_eq.symm i, (hterm (Fin.cast hm_eq.symm i)).trans hi⟩)
        (posGridProb_le_of_range_subset fun x ⟨i, hi⟩ ↦
          ⟨Fin.cast hm_eq i, (hterm i).symm.trans hi⟩)
    rwa [htail_eq] at hhalf
  · rw [dite_eq_right hjn]
    have h1 : posGridProb (fun i : Fin m ↦ u i.succ - u 0) = 1 := by
      rw [posGridProb_def, show {ω : ℝ≥0 → ℝ | ∀ i : Fin m, 0 < ω (u i.succ - u 0)} = Set.univ by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun i ↦ absurd i.isLt
            (by omega),
        measureReal_def]
      simp
    simpa only [h1] using hhalf

/-- **Post-hit disintegration bias integral**: for a finite grid `t : Fin (n + 1) → ℝ≥0` and
threshold `b : ℝ`,
$\sum_{j=0}^{n-1} \int_{t_j}^{t_{j+1}} p(t_{j+1}-s, \dots, t_n-s)\,f_b(s)\,\mathrm{d}s$. -/
def postHitBiasIntegral {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) : ℝ :=
  ∑ j : Fin n, ∫ s in Ioc (t j.castSucc : ℝ) (t j.succ : ℝ),
    postHitResidualProb t j s * condHittingDensity b s

/-- Definitional unfolding of `ProbabilityTheory.postHitBiasIntegral`. -/
theorem postHitBiasIntegral_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) :
    postHitBiasIntegral t b =
      ∑ j : Fin n, ∫ s in Ioc (t j.castSucc : ℝ) (t j.succ : ℝ),
        postHitResidualProb t j s * condHittingDensity b s := rfl

/-- **Post-hit upper bias bound**:
$\bar{\beta}_T(b) = \sum_{j=0}^{n-1} a_{j+1}\,w_b(t_j, t_{j+1})$. -/
def postHitUpperBound {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) : ℝ :=
  ∑ j : Fin n, postHitUpperTerm t j * hittingIntervalWeight b (t j.castSucc) (t j.succ)

/-- Definitional unfolding of `ProbabilityTheory.postHitUpperBound`. -/
theorem postHitUpperBound_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) :
    postHitUpperBound t b =
      ∑ j : Fin n, postHitUpperTerm t j * hittingIntervalWeight b (t j.castSucc) (t j.succ) := rfl

/-- **Post-hit lower bias bound**:
$\underline{\beta}_T(b) = \frac{1}{2} \sum_{j=0}^{n-2} a_{j+2}\,w_b(t_j, t_{j+1}) +
\frac{1}{2} w_b(t_{n-1}, t_n)$. -/
def postHitLowerBound {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin n,
    (if h : j.val + 1 < n then postHitUpperTerm t ⟨j.val + 1, h⟩ else 1) *
      hittingIntervalWeight b (t j.castSucc) (t j.succ)

/-- Definitional unfolding of `ProbabilityTheory.postHitLowerBound`. -/
theorem postHitLowerBound_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (b : ℝ) :
    postHitLowerBound t b =
      (1 / 2 : ℝ) * ∑ j : Fin n,
        (if h : j.val + 1 < n then postHitUpperTerm t ⟨j.val + 1, h⟩ else 1) *
          hittingIntervalWeight b (t j.castSucc) (t j.succ) := rfl

/-- Elementary last-interval lower bound on `postHitLowerBound t b`:
`(1 / 2) * hittingIntervalWeight b (t ⟨n - 1, _⟩.castSucc) (t ⟨n - 1, _⟩.succ) ≤
postHitLowerBound t b`. -/
theorem half_mul_hittingIntervalWeight_last_le_postHitLowerBound {n : ℕ} (hn : 1 ≤ n)
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) {b : ℝ} (hb : 0 < b) :
    (1 / 2 : ℝ) * hittingIntervalWeight b (t (⟨n - 1, by omega⟩ : Fin n).castSucc)
        (t (⟨n - 1, by omega⟩ : Fin n).succ) ≤
      postHitLowerBound t b := by
  rw [postHitLowerBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hnn (j : Fin n) : 0 ≤ (if h : j.val + 1 < n then postHitUpperTerm t ⟨j.val + 1, h⟩ else 1) *
      hittingIntervalWeight b (t j.castSucc) (t j.succ) := by
    refine mul_nonneg ?_
      (hittingIntervalWeight_nonneg hb (NNReal.coe_le_coe.mpr (ht j.castSucc_le_succ)))
    split_ifs
    · exact postHitUpperTerm_nonneg t _
    · exact zero_le_one
  have hle := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ jlast)
  rwa [dite_eq_right (by dsimp [jlast]; omega), one_mul] at hle

/-- Integrability of `s ↦ postHitResidualProb t j s * condHittingDensity b s` on
`Ioc (t j.castSucc) (t j.succ)`. -/
theorem integrableOn_postHitResidualProb_mul_condHittingDensity {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (j : Fin n) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s ↦ postHitResidualProb t j s * condHittingDensity b s)
      (Ioc (t j.castSucc : ℝ) (t j.succ : ℝ)) volume := by
  refine ((integrable_condHittingDensity hb).integrableOn).mono'
    ((measurable_postHitResidualProb ht j).mul
      (measurable_condHittingDensity b)).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (postHitResidualProb_nonneg t j s)
    (condHittingDensity_nonneg b s))]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (postHitResidualProb_le_one t j s) (condHittingDensity_nonneg b s)

/-- **Integrated upper enclosure**: `postHitBiasIntegral t b ≤ postHitUpperBound t b` for any
monotone grid `t` and threshold `0 < b`. -/
theorem postHitBiasIntegral_le_postHitUpperBound {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) {b : ℝ} (hb : 0 < b) :
    postHitBiasIntegral t b ≤ postHitUpperBound t b := by
  rw [postHitBiasIntegral_def, postHitUpperBound_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hittingIntervalWeight_eq_integral hb (NNReal.coe_le_coe.mpr (ht j.castSucc_le_succ)),
    ← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_postHitResidualProb_mul_condHittingDensity ht j hb)
    ((integrable_condHittingDensity hb).integrableOn.const_mul _) measurableSet_Ioc fun s hs ↦
      mul_le_mul_of_nonneg_right (postHitResidualProb_le_postHitUpperTerm ht j ⟨hs.1.le, hs.2⟩)
        (condHittingDensity_nonneg b s)

/-- **Integrated lower enclosure**: `postHitLowerBound t b ≤ postHitBiasIntegral t b` for any
monotone grid `t` and threshold `0 < b`. -/
theorem postHitLowerBound_le_postHitBiasIntegral {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) {b : ℝ} (hb : 0 < b) :
    postHitLowerBound t b ≤ postHitBiasIntegral t b := by
  rw [postHitLowerBound_def, postHitBiasIntegral_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle_t : (t j.castSucc : ℝ) ≤ (t j.succ : ℝ) := NNReal.coe_le_coe.mpr (ht j.castSucc_le_succ)
  rw [← mul_assoc, hittingIntervalWeight_eq_integral hb hle_t, ← integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_mono_on (((integrable_condHittingDensity hb).const_mul _).integrableOn)
    ((integrableOn_postHitResidualProb_mul_condHittingDensity ht j hb).mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_right (half_mul_postHitUpperTerm_succ_le_postHitResidualProb ht j hs.2)
        (condHittingDensity_nonneg b s)

end PostHitDefinitions

/-! ### 4. Strong Markov Post-Hit Disintegration Directly on `IsBrownianReal` -/

section StrongMarkovDisintegration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma levyMeasure_singleton_zero (b x : ℝ) : levyMeasure 0 (b ^ 2) {x} = 0 := by
  rw [levyMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, Real.volume_singleton, zero_smul]

/-- **Exact first-passage interval probability on `IsBrownianReal`**: for any standard Brownian
motion `hB : IsBrownianReal B P`, threshold `0 < b`, and endpoints `0 ≤ u ≤ v`,
`P.real {ω | (u : WithTop ℝ≥0) < levelPassageTime B b ω ∧
levelPassageTime B b ω ≤ (v : WithTop ℝ≥0)} / (2 * gaussianQ b) = hittingIntervalWeight b u v`. -/
theorem IsBrownianReal.probReal_levelPassageTime_Ioc_div_eq_hittingIntervalWeight
    (hB : IsBrownianReal B P) {b : ℝ} (hb : 0 < b) {u v : ℝ≥0} (huv : u ≤ v) :
    P.real {ω | (u : WithTop ℝ≥0) < levelPassageTime B b ω ∧
        levelPassageTime B b ω ≤ (v : WithTop ℝ≥0)} / (2 * gaussianQ b) =
      hittingIntervalWeight b u v := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hms, hW_cont, hW_zero, hWB⟩ := exists_stronglyMeasurable_continuous_eval_eq_indist
    (fun t ↦ (hB.aemeasurable t).aestronglyMeasurable) hB.cont 0 0 hB.eval_zero_ae_eq_zero
  have hW_bm : IsBrownianReal W P :=
    ⟨hB.toIsPreBrownianReal.congr fun t ↦ (hWB.ae_eq_eval t).symm, Eventually.of_forall hW_cont⟩
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦ (hms t).measurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  have hlaw_τ := hW_filt.hasLaw_levelPassageTime_levyMeasure hW_cont hW_zero hb
  have hτ_fin : ∀ᵐ ω ∂P, levelPassageTime W b ω < ⊤ :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_lt (measurable_levelPassageTime hW_meas hW_cont b) measurable_const)).mpr <| by
        simpa [driftedBrownian_zero_one] using
          hW_filt.prob_levelPassageTime_driftedBrownian_lt_top hW_cont hW_zero le_rfl hb
  have hτR_meas : Measurable (fun ω ↦ (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((measurable_levelPassageTime hW_meas hW_cont b).untopD 0)
  have hset_ae :
      {ω | (u : WithTop ℝ≥0) < levelPassageTime B b ω ∧
        levelPassageTime B b ω ≤ (v : WithTop ℝ≥0)} =ᵐ[P]
      (fun ω ↦ (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ)) ⁻¹' Ioc (u : ℝ) (v : ℝ) := by
    filter_upwards [hWB.symm.ae_eq, hτ_fin] with ω hω hfin
    have hhit : levelPassageTime B b ω = levelPassageTime W b ω := by
      simp only [levelPassageTime_def, hω]
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    simp only [hhit, ← hr, mem_preimage, mem_Ioc, WithTop.coe_lt_coe, WithTop.coe_le_coe,
      WithTop.untopD_coe, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [measureReal_congr hset_ae, ← map_measureReal_apply hτR_meas measurableSet_Ioc, hlaw_τ.map_eq,
    levyMeasure_Ioc_eq_mul_hittingIntervalWeight hb (NNReal.coe_le_coe.mpr huv),
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (gaussianQ_ne_zero b))]

private lemma ae_missed_grid_eq_iUnion_shifted {W : ℝ≥0 → Ω → ℝ}
    (hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω)
    (hW_cont : ∀ ω, Continuous (W · ω)) (hW_zero : ∀ ω, W 0 ω = 0)
    {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ≥0}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t) {b : ℝ} (hb : 0 < b)
    (hτ_fin : ∀ᵐ ω ∂P, levelPassageTime W b ω ≠ ⊤)
    (hτR_pos : ∀ᵐ ω ∂P, 0 < (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ))
    (hτR_ne : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
      (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ) ≠ (t i : ℝ))
    (hosc : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      {u | u ∈ Ioc 0 ε ∧ W ((levelPassageTime W b ω).untopD 0) ω <
        W (u + (levelPassageTime W b ω).untopD 0) ω}.Infinite ∧
      {u | u ∈ Ioc 0 ε ∧ W (u + (levelPassageTime W b ω).untopD 0) ω <
        W ((levelPassageTime W b ω).untopD 0) ω}.Infinite ∧
      {u | u ∈ Ioc 0 ε ∧ W (u + (levelPassageTime W b ω).untopD 0) ω =
        W ((levelPassageTime W b ω).untopD 0) ω}.Infinite) :
    {ω | (∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω} =ᵐ[P]
      ⋃ j : Fin n,
        {ω | (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ) ∈
            Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) ∧
          ∀ i : Fin (n - j.val), shiftedBrownian W (levelPassageTime W b)
            (Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) -
              (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ))) ω < 0} := by
  let τ := levelPassageTime W b
  let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
  filter_upwards [hBW, hτ_fin, hτR_pos, hτR_ne, hosc] with ω hω hfin hpos hne hsign
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hspec := levelPassageTime_spec_of_lt_top (hW_cont ω) (by rw [hW_zero ω]; exact hb.le)
    (lt_top_iff_ne_top.mpr hfin)
  have huntop : (levelPassageTime W b ω).untopD 0 = r := by rw [← hr]; rfl
  have hτR_val : (((levelPassageTime W b ω).untopD 0 : ℝ≥0) : ℝ) = (r : ℝ) := by rw [huntop]
  have hWr : W r ω = b := by rw [← huntop]; exact hspec.1
  have hhit_iff : (∃ s ∈ Icc (0 : ℝ≥0) 1, b < W s ω) ↔ (r : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · rintro ⟨s, ⟨_, hs1⟩, hbs⟩
      have hle : (r : WithTop ℝ≥0) ≤ s := hr.trans_le
        (Function.hittingAfter_le_of_mem (f := fun x ↦ W x ω) (bot_le : (0 : ℝ≥0) ≤ s)
          (mem_Ici.mpr hbs.le))
      exact ⟨hτR_val ▸ hpos, NNReal.coe_le_coe.mpr ((WithTop.coe_le_coe.mp hle).trans hs1)⟩
    · rintro ⟨_, hle1⟩
      have hne1 : (r : ℝ) ≠ 1 := by simpa only [hτR_val, ht1, NNReal.coe_one] using hne (Fin.last n)
      have hlt1 : r < 1 := NNReal.coe_lt_coe.mp (lt_of_le_of_ne hle1 hne1)
      obtain ⟨δ, ⟨⟨_, hδle⟩, hWgt⟩⟩ := (hsign (1 - r) (tsub_pos_of_lt hlt1)).1.nonempty
      refine ⟨δ + r, ⟨bot_le, (add_le_add_left hδle r).trans_eq (tsub_add_cancel_of_le hlt1.le)⟩,
        by rwa [huntop, hWr] at hWgt⟩
  have hsh (u : ℝ≥0) (hu : r ≤ u) :
      shiftedBrownian W τ (Real.toNNReal ((u : ℝ) - r)) ω < 0 ↔ W u ω < b := by
    have hadd : Real.toNNReal ((u : ℝ) - r) + r = u := NNReal.coe_injective <| by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]; ring
    rw [shiftedBrownian_apply, huntop, hadd, hWr, sub_neg]
  have hB_to_W :
      ((∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω) ↔
      ((∀ k : Fin n, W (t k.succ) ω < b) ∧ (r : ℝ) ∈ Ioc (0 : ℝ) 1) := by simp_rw [hω, hhit_iff]
  refine hB_to_W.trans ?_
  simp only [mem_iUnion, mem_ofPred_eq, hτR_val]
  constructor
  · rintro ⟨hgrid, hr01⟩
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ (r : ℝ) ≤ (t j.succ : ℝ)
    have hS_ne : S.Nonempty := ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from Fin.ext (by simp; omega), ht1]
      exact hr01.2⟩⟩
    let j : Fin n := S.min' hS_ne
    have hj_le : (r : ℝ) ≤ (t j.succ : ℝ) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hj_gt : (t j.castSucc : ℝ) < r := by
      by_cases hj0 : j.val = 0
      · rw [show j.castSucc = 0 from Fin.ext (by simp [hj0]), ht0]; exact hr01.1
      · let jp : Fin n := ⟨j.val - 1, by omega⟩
        have hnot : jp ∉ S := fun hm ↦
          (S.min'_le jp hm).not_gt (Fin.lt_def.mpr (by dsimp [jp]; omega))
        have hgt := not_le.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rwa [show jp.succ = j.castSucc from Fin.ext (by simp [jp]; omega)] at hgt
    refine ⟨j, ⟨hj_gt, hj_le⟩, fun i ↦ ?_⟩
    let k : Fin n := ⟨j.val + i.val, by omega⟩
    have hidx : (⟨j.val + 1 + i.val, by omega⟩ : Fin (n + 1)) = k.succ :=
        Fin.ext (by simp [k]; omega)
    rw [hidx, hsh (t k.succ) (NNReal.coe_le_coe.mp (hj_le.trans
      (NNReal.coe_le_coe.mpr (ht.monotone (Fin.le_def.mpr (by simp [k]))))))]
    exact hgrid k
  · rintro ⟨j, ⟨hj_gt, hj_le⟩, hpost⟩
    refine ⟨fun k ↦ ?_, ⟨lt_of_le_of_lt (NNReal.coe_nonneg _) hj_gt,
      hj_le.trans (NNReal.coe_le_coe.mpr ((ht.monotone (Fin.le_last _)).trans_eq ht1))⟩⟩
    by_cases hkj : k.val < j.val
    · have hlt_r : t k.succ < r := NNReal.coe_lt_coe.mp <|
        (NNReal.coe_le_coe.mpr (ht.monotone (Fin.le_def.mpr (by simp; omega)))).trans_lt hj_gt
      have hle_b := hspec.2 (t k.succ) (hr ▸ WithTop.coe_le_coe.mpr hlt_r.le)
      by_contra hge_b
      have hhit := Function.hittingAfter_le_of_mem (f := fun x ↦ W x ω)
        (bot_le : (0 : ℝ≥0) ≤ t k.succ)
        (mem_Ici.mpr (le_antisymm hle_b (not_lt.mp hge_b)).ge)
      exact hlt_r.not_ge (WithTop.coe_le_coe.mp (hr.trans_le hhit))
    · let i : Fin (n - j.val) := ⟨k.val - j.val, by omega⟩
      have hidx : (⟨j.val + 1 + i.val, by omega⟩ : Fin (n + 1)) = k.succ :=
        Fin.ext (by dsimp [i]; omega)
      have hp := hpost i
      rwa [hidx, hsh (t k.succ) (NNReal.coe_le_coe.mp (hj_le.trans
        (NNReal.coe_le_coe.mpr (ht.monotone (Fin.le_def.mpr (by simp; omega))))))] at hp

private lemma probReal_postHit_slice_eq_integral [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hW_filt : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (W · ω)) (hW_zero : ∀ ω, W 0 ω = 0)
    (hW_meas : ∀ s, Measurable (W s))
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht1 : t (Fin.last n) = 1) (ht : StrictMono t)
    {b : ℝ} (hb : 0 < b) (hτ_st : IsStoppingTime ℱ (levelPassageTime W b))
    (hτ_fin : ∀ᵐ ω ∂P, levelPassageTime W b ω ≠ ⊤) (j : Fin n) :
    let τ := levelPassageTime W b
    let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
    let Ej : Set Ω := {ω | τR ω ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) ∧
      ∀ i : Fin (n - j.val), shiftedBrownian W τ
        (Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - τR ω)) ω < 0}
    MeasurableSet Ej ∧
      P.real Ej = ∫ s in Ioc (t j.castSucc : ℝ) (t j.succ : ℝ),
        postHitResidualProb t j s * levyHittingDensity b s := by
  intro τ τR Ej
  let Wsh := shiftedBrownian W τ
  have hWsh_bm : IsBrownianReal Wsh P :=
    hW_filt.isBrownianReal_shiftedBrownian (Eventually.of_forall hW_cont) hτ_st hτ_fin
  have hWsh_cont (ω : Ω) : Continuous (Wsh · ω) :=
    ((hW_cont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hWsh_meas (s : ℝ≥0) : Measurable (Wsh s) :=
    measurable_shiftedBrownian hW_meas hW_cont hτ_st s
  have hτR_meas : Measurable τR :=
    NNReal.continuous_coe.measurable.comp ((measurable_levelPassageTime hW_meas hW_cont b).untopD 0)
  have hτR_law : HasLaw τR (levyMeasure 0 (b ^ 2)) P :=
    hW_filt.hasLaw_levelPassageTime_levyMeasure hW_cont hW_zero hb
  let U : Ω → C(unitInterval, ℝ) := unitIntervalRestrict Wsh hWsh_cont
  have hU_meas : Measurable U := measurable_unitIntervalRestrict hWsh_cont hWsh_meas
  have hU_law : HasLaw U stdWienerMeasure P :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hWsh_bm.toIsPreBrownianReal hWsh_cont
  have hU_comap : MeasurableSpace.comap U inferInstance ≤
      MeasurableSpace.comap (fun ω s ↦ Wsh s ω) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense (D := Set.univ) dense_univ,
      MeasurableSpace.comap_iSup]
    refine iSup_le fun s ↦ ?_
    rw [MeasurableSpace.comap_comp,
      show ((fun γ : C(unitInterval, ℝ) ↦ γ s.val) ∘ U) =
          (fun f : ℝ≥0 → ℝ ↦ f ⟨s.val.val, s.val.property.1⟩) ∘ (fun ω r ↦ Wsh r ω) from
        funext fun ω ↦ unitIntervalRestrict_apply Wsh hWsh_cont ω s.val,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hind_τU : IndepFun τR U P :=
    (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right
        (hW_filt.indep_shiftedBrownian_stoppedMeasurableSpace hW_cont hτ_st hτ_fin)
        (NNReal.continuous_coe.measurable.comp (hτ_st.measurable.untopD 0)).comap_le)
      hU_comap).symm
  have hpair_law : P.map (fun ω ↦ (τR ω, U ω)) = (levyMeasure 0 (b ^ 2)).prod stdWienerMeasure := by
    rw [hind_τU.map_prod_eq_prod_map_map hτR_meas.aemeasurable hU_meas.aemeasurable,
      hτR_law.map_eq, hU_law.map_eq]
  let toI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have htoI_cont : Continuous toI := continuous_projIcc
  let Sj : Set (ℝ × C(unitInterval, ℝ)) :=
    {p | p.1 ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) ∧
      ∀ i : Fin (n - j.val), p.2 (toI ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - p.1)) < 0}
  have hSj_meas : MeasurableSet Sj := by
    have h2 : MeasurableSet {p : ℝ × C(unitInterval, ℝ) |
        ∀ i : Fin (n - j.val), p.2 (toI ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - p.1)) < 0} := by
      rw [show {p : ℝ × C(unitInterval, ℝ) |
          ∀ i : Fin (n - j.val), p.2 (toI ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - p.1)) < 0} =
          ⋂ i : Fin (n - j.val),
            {p : ℝ × C(unitInterval, ℝ) |
              p.2 (toI ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - p.1)) < 0}
        from by ext p; simp]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_const
      exact (continuous_eval.comp (continuous_snd.prodMk
        (htoI_cont.comp (continuous_const.sub continuous_fst)))).measurable
    exact (measurableSet_Ioc.preimage measurable_fst).inter h2
  have htoI_eq (s : ℝ) (hs : s ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ)) (i : Fin (n - j.val)) :
      unitInterval.toNNReal (toI ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s)) =
        Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s) := by
    have hnn : 0 ≤ (t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s :=
      sub_nonneg.mpr (hs.2.trans (NNReal.coe_le_coe.mpr (ht.monotone (Fin.le_def.mpr (by simp)))))
    have hle1 : (t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s ≤ 1 := by
      have hti : (t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) ≤ 1 :=
        NNReal.coe_le_coe.mpr ((ht.monotone (Fin.le_last _)).trans_eq ht1)
      linarith [NNReal.coe_nonneg (t j.castSucc), hs.1]
    apply NNReal.coe_injective
    change (Set.projIcc 0 1 zero_le_one ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s) : ℝ) =
      (Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s) : ℝ)
    rw [Set.projIcc_of_mem zero_le_one ⟨hnn, hle1⟩, Real.coe_toNNReal _ hnn]
  have hEj_pre : Ej = (fun ω ↦ (τR ω, U ω)) ⁻¹' Sj := by
    ext ω
    simp only [Ej, Sj, mem_preimage, mem_ofPred_eq]
    refine and_congr_right fun hmem ↦ forall_congr' fun i ↦ ?_
    rw [unitIntervalRestrict_apply]
    exact iff_of_eq (congrArg (fun r ↦ Wsh r ω < 0) (htoI_eq (τR ω) hmem i).symm)
  refine ⟨hEj_pre ▸ (hτR_meas.prodMk hU_meas) hSj_meas, ?_⟩
  let _ := isProbabilityMeasure_levyMeasure (pow_pos hb 2) 0
  have hsec (s : ℝ) :
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) (Prod.mk s ⁻¹' Sj) =
        if s ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) then
          ENNReal.ofReal (postHitResidualProb t j s)
        else 0 := by
    by_cases hs : s ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ)
    · rw [ite_eq_left hs]
      let g : Fin (n - j.val) → ℝ≥0 :=
          fun i ↦ Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - s)
      have hpre : U ⁻¹' (Prod.mk s ⁻¹' Sj) = {ω | ∀ i : Fin (n - j.val), Wsh (g i) ω < 0} := by
        ext ω
        simp only [mem_preimage, Sj, mem_ofPred_eq, hs, true_and]
        refine forall_congr' fun i ↦ ?_
        rw [unitIntervalRestrict_apply]
        exact iff_of_eq (congrArg (fun r ↦ Wsh r ω < 0) (htoI_eq s hs i))
      rw [← hU_law.map_eq, Measure.map_apply hU_meas (hSj_meas.preimage measurable_prodMk_left),
        hpre, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact congrArg ENNReal.ofReal (hWsh_bm.toIsPreBrownianReal.finiteGridNegProb_eq_posGridProb g)
    · rw [ite_eq_right hs, show Prod.mk s ⁻¹' Sj = ∅ from by
        ext γ; simp only [mem_preimage, Sj, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h _ ↦ hs h, measure_empty]
  have hmeas_fn : Measurable fun s ↦
      if s ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) then
        ENNReal.ofReal (postHitResidualProb t j s)
      else 0 :=
    Measurable.ite measurableSet_Ioc
      (measurable_postHitResidualProb ht.monotone j).ennreal_ofReal measurable_const
  rw [measureReal_def, hEj_pre, ← Measure.map_apply (hτR_meas.prodMk hU_meas) hSj_meas, hpair_law,
    Measure.prod_apply hSj_meas]
  simp_rw [hsec]
  rw [levyMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_levyPDF 0 (b ^ 2)) hmeas_fn]
  have hfun : (fun s ↦ (levyPDF 0 (b ^ 2) * fun x ↦
        if x ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) then
          ENNReal.ofReal (postHitResidualProb t j x)
        else 0) s) =
      (Ioc (t j.castSucc : ℝ) (t j.succ : ℝ)).indicator
        (fun s ↦ ENNReal.ofReal (postHitResidualProb t j s * levyHittingDensity b s)) := by
    ext s
    simp only [Pi.mul_apply]
    by_cases hs : s ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ)
    · rw [ite_eq_left hs, indicator_of_mem hs, levyPDF_eq_ofReal, levyHittingDensity_def,
        ← ENNReal.ofReal_mul (levyPDFReal_nonneg 0 (b ^ 2) s), mul_comm]
    · rw [ite_eq_right hs, indicator_of_notMem hs, mul_zero]
  rw [hfun, lintegral_indicator measurableSet_Ioc,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun s ↦ mul_nonneg (postHitResidualProb_nonneg t j s)
        (levyHittingDensity_nonneg b s))
      ((measurable_postHitResidualProb ht.monotone j).mul
        (measurable_levyHittingDensity b)).aestronglyMeasurable]

/-- **Strong Markov post-hit disintegration on `IsBrownianReal`**: for any standard Brownian motion
`hB : IsBrownianReal B P`, grid size `1 ≤ n`, strictly increasing grid `t : Fin (n + 1) → ℝ≥0`
with `t 0 = 0` and `t (Fin.last n) = 1`, and threshold `0 < b`,
`P.real {ω | (∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω} /
(2 * gaussianQ b) = postHitBiasIntegral t b`. -/
theorem IsBrownianReal.prob_missed_grid_given_hit_eq_postHitBiasIntegral
    (hB : IsBrownianReal B P) {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ≥0}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t) {b : ℝ} (hb : 0 < b) :
    P.real {ω | (∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω} /
        (2 * gaussianQ b) =
      postHitBiasIntegral t b := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hms, hW_cont, hW_zero, hWB⟩ := exists_stronglyMeasurable_continuous_eval_eq_indist
    (fun t ↦ (hB.aemeasurable t).aestronglyMeasurable) hB.cont 0 0 hB.eval_zero_ae_eq_zero
  have hW_bm : IsBrownianReal W P :=
    ⟨hB.toIsPreBrownianReal.congr fun t ↦ (hWB.ae_eq_eval t).symm, Eventually.of_forall hW_cont⟩
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hms s).measurable
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := hWB.symm.ae_eq.mono fun _ h t ↦ congrFun h t
  let ℱ := Filtration.natural W hms
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  let τ := levelPassageTime W b
  let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hW_filt.adapted hW_cont b
  have hτ_meas : Measurable τ := measurable_levelPassageTime hW_meas hW_cont b
  have hτ_lt : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
      simpa [τ, driftedBrownian_zero_one] using
        hW_filt.prob_levelPassageTime_driftedBrownian_lt_top hW_cont hW_zero le_rfl hb
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ_lt.mono fun _ h ↦ h.ne
  have hτR_meas : Measurable τR := NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hτR_law := hW_filt.hasLaw_levelPassageTime_levyMeasure hW_cont hW_zero hb
  have hτR_pos : ∀ᵐ ω ∂P, 0 < τR ω := by
    have h := ae_lt_levyMeasure 0 (b ^ 2)
    rwa [← hτR_law.map_eq, ae_map_iff hτR_meas.aemeasurable measurableSet_Ioi] at h
  have hτR_ne : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1), τR ω ≠ (t i : ℝ) :=
    ae_all_iff.mpr fun i ↦ by
      rw [ae_iff, show {ω | ¬ τR ω ≠ (t i : ℝ)} = τR ⁻¹' {(t i : ℝ)} from by ext; simp,
        ← Measure.map_apply hτR_meas (measurableSet_singleton _), hτR_law.map_eq]
      exact levyMeasure_singleton_zero b _
  have hosc := hW_filt.ae_forall_infinite_signChanges_after_stoppingTime
    (Eventually.of_forall hW_cont) hτ_st hτ_fin
  have hEvent_ae := ae_missed_grid_eq_iUnion_shifted hBW hW_cont hW_zero hn ht0 ht1 ht hb
    hτ_fin hτR_pos hτR_ne hosc
  let Ej : Fin n → Set Ω := fun j ↦
    {ω | τR ω ∈ Ioc (t j.castSucc : ℝ) (t j.succ : ℝ) ∧
      ∀ i : Fin (n - j.val), shiftedBrownian W τ
        (Real.toNNReal ((t ⟨j.val + 1 + i.val, by omega⟩ : ℝ) - τR ω)) ω < 0}
  have hslice (j : Fin n) :=
    probReal_postHit_slice_eq_integral hW_filt hW_cont hW_zero hW_meas ht1 ht hb hτ_st hτ_fin j
  have hEj_disj : Pairwise (Function.onFun Disjoint Ej) := fun j₁ j₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j₁.succ ≤ j₂.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      linarith [h1.1.2, h2.1.1, NNReal.coe_le_coe.mpr (ht.monotone hle)]
    · have hle : j₂.succ ≤ j₁.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
      linarith [h2.1.2, h1.1.1, NNReal.coe_le_coe.mpr (ht.monotone hle)]
  have hsum_P : P.real (⋃ j : Fin n, Ej j) = ∑ j : Fin n, P.real (Ej j) := by
    rw [measureReal_def, measure_iUnion hEj_disj (fun j ↦ (hslice j).1), tsum_fintype,
      ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]
    rfl
  rw [measureReal_congr hEvent_ae, hsum_P, Finset.sum_div, postHitBiasIntegral_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hslice j).2, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    rw [condHittingDensity_def, mul_div_assoc]

/-- **Lower relative-bias enclosure directly on `IsBrownianReal`**:
`postHitLowerBound t b ≤ P.real {missed grid ∧ hit b} / (2 * gaussianQ b)`. -/
theorem IsBrownianReal.postHitLowerBound_le_prob_missed_grid_given_hit
    (hB : IsBrownianReal B P) {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ≥0}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t) {b : ℝ} (hb : 0 < b) :
    postHitLowerBound t b ≤
      P.real {ω | (∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω} /
        (2 * gaussianQ b) := by
  rw [hB.prob_missed_grid_given_hit_eq_postHitBiasIntegral hn ht0 ht1 ht hb]
  exact postHitLowerBound_le_postHitBiasIntegral ht.monotone hb

/-- **Upper relative-bias enclosure directly on `IsBrownianReal`**:
`P.real {missed grid ∧ hit b} / (2 * gaussianQ b) ≤ postHitUpperBound t b`. -/
theorem IsBrownianReal.prob_missed_grid_given_hit_le_postHitUpperBound
    (hB : IsBrownianReal B P) {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ≥0}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t) {b : ℝ} (hb : 0 < b) :
    P.real {ω | (∀ k : Fin n, B (t k.succ) ω < b) ∧ ∃ s ∈ Icc (0 : ℝ≥0) 1, b < B s ω} /
        (2 * gaussianQ b) ≤
      postHitUpperBound t b := by
  rw [hB.prob_missed_grid_given_hit_eq_postHitBiasIntegral hn ht0 ht1 ht hb]
  exact postHitBiasIntegral_le_postHitUpperBound ht.monotone hb

end StrongMarkovDisintegration

/-! ### 5. Domain-Authentic Wiener-Space Witness -/

section Witness

/-- **Domain-authentic Wiener-space witness for post-hit disintegration**: on `stdWienerInfinitePi`
with `gluedWienerProcess`, the single-interval grid `![0, 1]` and threshold `b = 1` satisfy the
exact disintegration identity and two-sided enclosure `1 / 2 ≤ ... ≤ 1 / 2`, evaluating the
conditional missed-grid probability to `1 / 2`. -/
theorem exists_gluedWiener_postHitDisintegration_witness :
    let t : Fin 2 → ℝ≥0 := ![0, 1]
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      stdWienerInfinitePi.real
        {ω | (∀ k : Fin 1, gluedWienerProcess (t k.succ) ω < 1) ∧
          ∃ s ∈ Icc (0 : ℝ≥0) 1, 1 < gluedWienerProcess s ω} / (2 * gaussianQ 1) =
        postHitBiasIntegral t 1 ∧
      postHitLowerBound t 1 = 1 / 2 ∧
      postHitUpperBound t 1 = 1 / 2 ∧
      postHitBiasIntegral t 1 = 1 / 2 := by
  intro t
  have ht0 : t 0 = 0 := rfl
  have ht1 : t (Fin.last 1) = 1 := rfl
  have ht : StrictMono t := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (lt_irrefl _) | exact zero_lt_one |
      exact absurd hab (by decide)
  have h0 : (0 : Fin 1).castSucc = 0 := rfl
  have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
  have hlo : postHitLowerBound t 1 = 1 / 2 := by
    rw [postHitLowerBound_def, Fin.sum_univ_one, h0, h1, ht0, ht1]; simp
  have hhi : postHitUpperBound t 1 = 1 / 2 := by
    have hterm : postHitUpperTerm t 0 = 1 / 2 := postHitUpperTerm_last le_rfl ht
    rw [postHitUpperBound_def, Fin.sum_univ_one, hterm, h0, h1, ht0, ht1]
    simp
  have hmid : postHitBiasIntegral t 1 = 1 / 2 := by
    linarith [postHitLowerBound_le_postHitBiasIntegral ht.monotone one_pos,
      postHitBiasIntegral_le_postHitUpperBound ht.monotone one_pos]
  exact ⟨inferInstance,
    isBrownianReal_gluedWienerProcess.prob_missed_grid_given_hit_eq_postHitBiasIntegral
      (n := 1) le_rfl ht0 ht1 ht one_pos,
    hlo, hhi, hmid⟩

end Witness

end ProbabilityTheory

end
