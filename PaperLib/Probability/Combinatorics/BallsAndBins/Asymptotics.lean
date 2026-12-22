module

public import PaperLib.Probability.Combinatorics.BallsAndBins.Concentration
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-Deviations Rate Function and Limiting Regimes for Multinomial Balls-and-Bins

This module determines the exact exponential rate function `ProbabilityTheory.ballsBinsRate`
for the cumulative multinomial occupied-bin probability `ProbabilityTheory.ballsBinsLeProb`
under linear scaling `N M / M → c > 0` and `K M / M → δ ∈ (0, 1)`, together with its positivity
threshold and large-load / low-occupancy asymptotic regimes:

1. **Implicit occupancy equation and rate function (`ProbabilityTheory.ballsBinsOccEq`,
   `ProbabilityTheory.ballsBinsRateParam`, `ProbabilityTheory.ballsBinsRate`)**:
   strict monotonicity and continuity of `x ↦ x * (1 - exp (-c / x))` on `(0, ∞)`, existence,
   uniqueness, and joint continuity of the implicit root `r = ballsBinsRateParam c δ ∈ (δ, 1]`
   solving `1 - exp (-c / r) = δ / r` for `0 < c` and `0 < δ ≤ 1 - exp (-c)`, and joint
   continuity of the rate function `ballsBinsRate c δ` on `(0, ∞) × (0, 1)`.
2. **Exact large-deviations exponential rate**: proof of
   `Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M (K M))) atTop`
   `(𝓝 (ballsBinsRate c δ))`, first for canonical floor sequences `⌊c * M⌋₊`, `⌊δ * M⌋₊` via the
   compression sandwich and McDiarmid/Markov concentration bounds, then for arbitrary sequences
   with `N M / M → c` and `K M / M → δ`.
3. **Positivity threshold and limiting regimes**: quadratic lower bound
   `(1 - exp (-c) - δ) ^ 2 / (2 * c) ≤ ballsBinsRate c δ` for `δ < 1 - exp (-c)`, positivity
   characterization `0 < ballsBinsRate c δ ↔ δ < 1 - exp (-c)`, large-load asymptotics
   `ballsBinsRate c δ - c * log (1 / δ) → -binEntropy δ` as `c → ∞`, and low-occupancy
   asymptotics `ballsBinsRate c δ - c * log (1 / δ) → 0` and `ballsBinsRate c δ → ∞` as
   `δ → 0⁺`.
4. **Non-vacuity witness**: at `c = 1` and `δ = 1 / 2`, `1 / 2 < 1 - exp (-1)` and
   `0 < ballsBinsRate 1 (1 / 2)`.

## Main declarations

- `ProbabilityTheory.ballsBinsOccEq`, `ProbabilityTheory.ballsBinsOccEq_def`,
  `ProbabilityTheory.strictMonoOn_ballsBinsOccEq`, `ProbabilityTheory.continuousOn_ballsBinsOccEq`,
  `ProbabilityTheory.existsUnique_ballsBinsRateParam`,
  `ProbabilityTheory.ballsBinsRateParam`, `ProbabilityTheory.ballsBinsRateParam_mem_Ioc`,
  `ProbabilityTheory.ballsBinsRateParam_spec`, `ProbabilityTheory.ballsBinsRateParam_eq_of_eq`,
  `ProbabilityTheory.ballsBinsRateParam_eq_one_at_threshold`,
  `ProbabilityTheory.continuousOn_ballsBinsRateParam`
- `ProbabilityTheory.ballsBinsRate`, `ProbabilityTheory.ballsBinsRate_of_le`,
  `ProbabilityTheory.ballsBinsRate_of_gt`, `ProbabilityTheory.ballsBinsRate_at_threshold`,
  `ProbabilityTheory.ballsBinsRate_nonneg`, `ProbabilityTheory.continuousOn_ballsBinsRate`,
  `ProbabilityTheory.continuousOn_ballsBinsRate_right`
- `ProbabilityTheory.tendsto_neg_div_log_ballsBinsLeProb_floor`,
  `ProbabilityTheory.tendsto_neg_div_log_ballsBinsLeProb`
- `ProbabilityTheory.ballsBinsRate_ge_sq_div`, `ProbabilityTheory.ballsBinsRate_pos_iff`,
  `ProbabilityTheory.tendsto_ballsBinsRate_sub_large_load`,
  `ProbabilityTheory.isBigO_ballsBinsRate_sub_large_load`,
  `ProbabilityTheory.tendsto_ballsBinsRate_sub_low_occ`,
  `ProbabilityTheory.tendsto_ballsBinsRate_atTop_low_occ`
- `ProbabilityTheory.ballsBinsRate_one_half_pos`

## References

* Yan Hao Ling, Jonathan Scarlett, *Exact Error Exponents of Concatenated Codes for DNA
  Storage*, arXiv:2409.01223 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped BigOperators Finset

/-! ### 1. Implicit parameter `ballsBinsRateParam` and rate function `ballsBinsRate` -/

section RateFunction

/-- The scaled occupancy function `x ↦ x * (1 - Real.exp (-c / x))` whose level set `= δ`
defines the implicit compression parameter `ballsBinsRateParam c δ`. -/
noncomputable def ballsBinsOccEq (c x : ℝ) : ℝ :=
  x * (1 - Real.exp (-c / x))

/-- Definitional unfolding of `ProbabilityTheory.ballsBinsOccEq`. -/
theorem ballsBinsOccEq_def (c x : ℝ) :
    ballsBinsOccEq c x = x * (1 - Real.exp (-c / x)) := by rfl

/-- Evaluation of `ballsBinsOccEq c` at `x = 1`. -/
@[simp, grind =]
theorem ballsBinsOccEq_one (c : ℝ) : ballsBinsOccEq c 1 = 1 - Real.exp (-c) := by
  simp [ballsBinsOccEq_def]

/-- For `0 < x`, `ballsBinsOccEq c x < x`. -/
theorem ballsBinsOccEq_lt_self {c x : ℝ} (hx : 0 < x) :
    ballsBinsOccEq c x < x := by
  rw [ballsBinsOccEq_def]; nlinarith [Real.exp_pos (-c / x)]

/-- Joint continuity of `(c, x) ↦ ballsBinsOccEq c x` on `Set.univ ×ˢ Set.Ioi 0`. -/
theorem continuousOn_ballsBinsOccEq_prod :
    ContinuousOn (Function.uncurry ballsBinsOccEq) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ -p.1 / p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ContinuousOn.div continuousOn_fst.neg continuousOn_snd fun _ hp ↦ hp.2.ne'
  exact continuousOn_snd.mul
    ((continuousOn_const (c := (1 : ℝ))).sub (Real.continuous_exp.comp_continuousOn hdiv))

/-- For fixed `c : ℝ`, `x ↦ ballsBinsOccEq c x` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_ballsBinsOccEq (c : ℝ) :
    ContinuousOn (ballsBinsOccEq c) (Set.Ioi (0 : ℝ)) :=
  continuousOn_ballsBinsOccEq_prod.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hx ↦ ⟨trivial, hx⟩

private lemma hasDerivAt_ballsBinsOccEq {c x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (ballsBinsOccEq c) (1 - Real.exp (-c / x) * (1 + c / x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -c / y) (c / x ^ 2) x := by
    have h := (hasDerivAt_inv hx).const_mul (-c)
    convert h using 1
    · funext y; ring
    · ring
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-c / y))
      (-(Real.exp (-c / x) * (c / x ^ 2))) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub h1.exp using 1
    ring
  have h3 := (hasDerivAt_id' x).mul h2
  have hfun : ((fun y : ℝ ↦ y) * fun y : ℝ ↦ 1 - Real.exp (-c / y)) = ballsBinsOccEq c := by
    funext y; simp [ballsBinsOccEq_def]
  rw [hfun] at h3
  refine h3.congr_deriv ?_
  field_simp [hx]; ring

/-- For every `0 < c`, `x ↦ ballsBinsOccEq c x` is strictly increasing on `Set.Ioi 0`. -/
theorem strictMonoOn_ballsBinsOccEq {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (ballsBinsOccEq c) (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (continuousOn_ballsBinsOccEq c) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_ballsBinsOccEq (c := c) hx.ne').deriv, neg_div, Real.exp_neg]
  have hu : 0 < c / x := div_pos hc hx
  have hexp_gt : 1 + c / x < Real.exp (c / x) := by linarith [Real.add_one_lt_exp hu.ne']
  have hprod : (Real.exp (c / x))⁻¹ * (1 + c / x) < 1 := by
    rwa [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  linarith

/-- For `0 < c`, `0 < δ`, and `δ ≤ 1 - Real.exp (-c)`, there exists a unique
`r ∈ Set.Ioc δ 1` satisfying `1 - Real.exp (-c / r) = δ / r`. -/
theorem existsUnique_ballsBinsRateParam {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) :
    ∃! r : ℝ, r ∈ Set.Ioc δ 1 ∧ 1 - Real.exp (-c / r) = δ / r := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by linarith [Real.exp_pos (-c)])
  have hcont : ContinuousOn (ballsBinsOccEq c) (Set.Icc δ 1) :=
    (continuousOn_ballsBinsOccEq c).mono fun _ hx ↦ hδ0.trans_le hx.1
  have hleft : ballsBinsOccEq c δ < δ := ballsBinsOccEq_lt_self hδ0
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc hδ1.le hcont
    ⟨hleft.le, by simpa [ballsBinsOccEq_one] using hδ⟩
  have hr_pos : 0 < r := hδ0.trans_le hr_Icc.1
  have hr_gt : δ < r := hr_Icc.1.eq_or_lt.resolve_left fun h ↦ by subst h; linarith
  have hr_div : 1 - Real.exp (-c / r) = δ / r := by
    rw [eq_div_iff hr_pos.ne', mul_comm]; simpa [ballsBinsOccEq_def] using hr_eq
  refine ⟨r, ⟨⟨hr_gt, hr_Icc.2⟩, hr_div⟩, ?_⟩
  rintro r' ⟨⟨hr'_gt, _⟩, hr'_div⟩
  have hr'_pos : 0 < r' := hδ0.trans hr'_gt
  have hr'_occ : ballsBinsOccEq c r' = δ := by
    rw [ballsBinsOccEq_def, hr'_div, mul_div_cancel₀ _ hr'_pos.ne']
  exact (strictMonoOn_ballsBinsOccEq hc).injOn hr'_pos hr_pos (hr'_occ.trans hr_eq.symm)

/-- The implicit compression parameter `r(c, δ) ∈ (δ, 1]` solving
`1 - Real.exp (-c / r) = δ / r` for `0 < c` and `0 < δ ≤ 1 - Real.exp (-c)` (and `1` outside
that domain). -/
noncomputable def ballsBinsRateParam (c δ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < δ ∧ δ ≤ 1 - Real.exp (-c) then
    Classical.choose (existsUnique_ballsBinsRateParam h.1 h.2.1 h.2.2)
  else
    1

/-- For `0 < c`, `0 < δ`, and `δ ≤ 1 - Real.exp (-c)`, `ballsBinsRateParam c δ ∈ Set.Ioc δ 1`. -/
theorem ballsBinsRateParam_mem_Ioc {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) :
    ballsBinsRateParam c δ ∈ Set.Ioc δ 1 := by
  have h : 0 < c ∧ 0 < δ ∧ δ ≤ 1 - Real.exp (-c) := ⟨hc, hδ0, hδ⟩
  rw [ballsBinsRateParam, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_ballsBinsRateParam h.1 h.2.1 h.2.2)).1.1

/-- Implicit defining equation: for `0 < c`, `0 < δ`, and `δ ≤ 1 - Real.exp (-c)`,
`1 - Real.exp (-c / ballsBinsRateParam c δ) = δ / ballsBinsRateParam c δ`. -/
theorem ballsBinsRateParam_spec {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) :
    1 - Real.exp (-c / ballsBinsRateParam c δ) = δ / ballsBinsRateParam c δ := by
  have h : 0 < c ∧ 0 < δ ∧ δ ≤ 1 - Real.exp (-c) := ⟨hc, hδ0, hδ⟩
  rw [ballsBinsRateParam, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_ballsBinsRateParam h.1 h.2.1 h.2.2)).1.2

/-- Product form of the defining equation for `ballsBinsRateParam`. -/
theorem ballsBinsOccEq_ballsBinsRateParam {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) :
    ballsBinsOccEq c (ballsBinsRateParam c δ) = δ := by
  have hr_pos : 0 < ballsBinsRateParam c δ := hδ0.trans (ballsBinsRateParam_mem_Ioc hc hδ0 hδ).1
  rw [ballsBinsOccEq_def, ballsBinsRateParam_spec hc hδ0 hδ, mul_div_cancel₀ _ hr_pos.ne']

/-- Uniqueness characterization of `ballsBinsRateParam`. -/
theorem ballsBinsRateParam_eq_of_eq {c δ r : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) (hr : r ∈ Set.Ioc δ 1)
    (heq : 1 - Real.exp (-c / r) = δ / r) :
    ballsBinsRateParam c δ = r := by
  have h : 0 < c ∧ 0 < δ ∧ δ ≤ 1 - Real.exp (-c) := ⟨hc, hδ0, hδ⟩
  rw [ballsBinsRateParam, dite_eq_left h]
  exact ((Classical.choose_spec (existsUnique_ballsBinsRateParam h.1 h.2.1 h.2.2)).2 r
    ⟨hr, heq⟩).symm

/-- At the threshold `δ = 1 - Real.exp (-c)` (`0 < c`), `ballsBinsRateParam c δ = 1`. -/
@[simp, grind =]
theorem ballsBinsRateParam_eq_one_at_threshold {c : ℝ} (hc : 0 < c) :
    ballsBinsRateParam c (1 - Real.exp (-c)) = 1 := by
  have hδ0 : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  exact ballsBinsRateParam_eq_of_eq hc hδ0 le_rfl ⟨by linarith [Real.exp_pos (-c)], le_rfl⟩
    (by simp)

/-- Joint continuity of `(c, δ) ↦ ballsBinsRateParam c δ` on the region
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 - Real.exp (-p.1)}`. -/
theorem continuousOn_ballsBinsRateParam :
    ContinuousOn (Function.uncurry ballsBinsRateParam)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 - Real.exp (-p.1)} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 - Real.exp (-p.1)}
  intro p ⟨hc, hδ0, hδ⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set r : ℝ := ballsBinsRateParam p.1 p.2
  have hr_Ioc : r ∈ Set.Ioc p.2 1 := ballsBinsRateParam_mem_Ioc hc hδ0 hδ
  have hr_pos : 0 < r := hδ0.trans hr_Ioc.1
  have hr_occ : ballsBinsOccEq p.1 r = p.2 := ballsBinsOccEq_ballsBinsRateParam hc hδ0 hδ
  let a : ℝ := max (p.2 / 2) (r - ε / 2)
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hδ0)
  have hocc_a_lt : ballsBinsOccEq p.1 a < p.2 :=
    hr_occ ▸ strictMonoOn_ballsBinsOccEq hc ha_pos hr_pos (max_lt (by linarith [hr_Ioc.1])
      (by linarith))
  have hcont_a : ContinuousAt (fun c' : ℝ ↦ ballsBinsOccEq c' a) p.1 :=
    (continuousOn_ballsBinsOccEq_prod.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, ha_pos⟩).continuousAt Filter.univ_mem
  have hA : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ballsBinsOccEq q.1 a < q.2 := by
    have hcd : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - ballsBinsOccEq q.1 a) p :=
      continuous_snd.continuousAt.sub (hcont_a.comp continuous_fst.continuousAt)
    filter_upwards [hcd.eventually (lt_mem_nhds (sub_pos.mpr hocc_a_lt))] with q hq
    linarith
  have hB : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q ∈ S → ballsBinsRateParam q.1 q.2 < r + ε := by
    rcases lt_or_ge r 1 with hr_lt1 | hr_ge1
    · let b : ℝ := min 1 (r + ε / 2)
      have hr_lt_b : r < b := lt_min hr_lt1 (by linarith)
      have hb_pos : 0 < b := hr_pos.trans hr_lt_b
      have hocc_b_gt : p.2 < ballsBinsOccEq p.1 b :=
        hr_occ ▸ strictMonoOn_ballsBinsOccEq hc hr_pos hb_pos hr_lt_b
      have hcont_b : ContinuousAt (fun c' : ℝ ↦ ballsBinsOccEq c' b) p.1 :=
        (continuousOn_ballsBinsOccEq_prod.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨trivial, hb_pos⟩).continuousAt Filter.univ_mem
      have hcd : ContinuousAt (fun q : ℝ × ℝ ↦ ballsBinsOccEq q.1 b - q.2) p :=
        (hcont_b.comp continuous_fst.continuousAt).sub continuous_snd.continuousAt
      filter_upwards [hcd.eventually (lt_mem_nhds (sub_pos.mpr hocc_b_gt))] with q hq hqS
      have hrq_pos : 0 < ballsBinsRateParam q.1 q.2 :=
        hqS.2.1.trans (ballsBinsRateParam_mem_Ioc hqS.1 hqS.2.1 hqS.2.2).1
      have hlt_b : ballsBinsRateParam q.1 q.2 < b := by
        by_contra hge
        push Not at hge
        have hmono := (strictMonoOn_ballsBinsOccEq hqS.1).monotoneOn hb_pos hrq_pos hge
        rw [ballsBinsOccEq_ballsBinsRateParam hqS.1 hqS.2.1 hqS.2.2] at hmono
        linarith
      exact lt_trans hlt_b (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    · refine Filter.Eventually.of_forall fun q hqS ↦ ?_
      linarith [(ballsBinsRateParam_mem_Ioc hqS.1 hqS.2.1 hqS.2.2).2]
  have hAB : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q ∈ S → |ballsBinsRateParam q.1 q.2 - r| < ε := by
    filter_upwards [hA, hB] with q hqa hqb hqS
    have hrq_pos : 0 < ballsBinsRateParam q.1 q.2 :=
      hqS.2.1.trans (ballsBinsRateParam_mem_Ioc hqS.1 hqS.2.1 hqS.2.2).1
    have hgt_a : a < ballsBinsRateParam q.1 q.2 := by
      by_contra hle
      push Not at hle
      have hmono := (strictMonoOn_ballsBinsOccEq hqS.1).monotoneOn hrq_pos ha_pos hle
      rw [ballsBinsOccEq_ballsBinsRateParam hqS.1 hqS.2.1 hqS.2.2] at hmono
      linarith
    have hlow : r - ε < ballsBinsRateParam q.1 q.2 := by
      linarith [le_max_right (p.2 / 2) (r - ε / 2)]
    have hhigh : ballsBinsRateParam q.1 q.2 < r + ε := hqb hqS
    rw [abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hAB
  exact ⟨η, hη, fun q hqS hdist ↦ by rw [Real.dist_eq]; exact hball hdist hqS⟩

/-- The large-deviations rate function `f(c, δ)` for the multinomial occupied-bin probability:
for `δ ≤ 1 - Real.exp (-c)`,
`ballsBinsRate c δ = -c * log r - binEntropy δ + r * binEntropy (δ / r)` where
`r = ballsBinsRateParam c δ`, and `0` for `δ > 1 - Real.exp (-c)`. -/
noncomputable def ballsBinsRate (c δ : ℝ) : ℝ :=
  if δ ≤ 1 - Real.exp (-c) then
    -c * Real.log (ballsBinsRateParam c δ) - Real.binEntropy δ +
      ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ)
  else
    0

/-- Formula for `ballsBinsRate c δ` in the sub-threshold regime `δ ≤ 1 - Real.exp (-c)`. -/
theorem ballsBinsRate_of_le {c δ : ℝ} (hδ : δ ≤ 1 - Real.exp (-c)) :
    ballsBinsRate c δ =
      -c * Real.log (ballsBinsRateParam c δ) - Real.binEntropy δ +
        ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ) := by
  rw [ballsBinsRate, ite_eq_left hδ]

/-- Formula for `ballsBinsRate c δ` in the super-threshold regime `1 - Real.exp (-c) < δ`. -/
theorem ballsBinsRate_of_gt {c δ : ℝ} (hδ : 1 - Real.exp (-c) < δ) :
    ballsBinsRate c δ = 0 := by
  rw [ballsBinsRate, ite_eq_right (not_le.mpr hδ)]

/-- At the threshold `δ = 1 - Real.exp (-c)` (`0 < c`), `ballsBinsRate c δ = 0`. -/
@[simp, grind =]
theorem ballsBinsRate_at_threshold {c : ℝ} (hc : 0 < c) :
    ballsBinsRate c (1 - Real.exp (-c)) = 0 := by
  rw [ballsBinsRate_of_le le_rfl, ballsBinsRateParam_eq_one_at_threshold hc]; simp

/-- Joint continuity of `(c, δ) ↦ ballsBinsRate c δ` on `Set.Ioi 0 ×ˢ Set.Ioo 0 1`. -/
theorem continuousOn_ballsBinsRate :
    ContinuousOn (Function.uncurry ballsBinsRate) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ 1 - Real.exp (-p.1)}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 - Real.exp (-p.1) ≤ p.2}
  let g : ℝ × ℝ → ℝ := fun p ↦
    -p.1 * Real.log (ballsBinsRateParam p.1 p.2) - Real.binEntropy p.2 +
      ballsBinsRateParam p.1 p.2 * Real.binEntropy (p.2 / ballsBinsRateParam p.1 p.2)
  have hr_cont : ContinuousOn (Function.uncurry ballsBinsRateParam) (U ∩ A) :=
    continuousOn_ballsBinsRateParam.mono fun p hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have hr_ne : ∀ p ∈ U ∩ A, ballsBinsRateParam p.1 p.2 ≠ 0 := fun p hp ↦
    (hp.1.2.1.trans (ballsBinsRateParam_mem_Ioc hp.1.1 hp.1.2.1 hp.2).1).ne'
  have hg_cont : ContinuousOn g (U ∩ A) :=
    ((continuousOn_fst.neg.mul (ContinuousOn.log hr_cont hr_ne)).sub
      (Real.binEntropy_continuous.comp continuous_snd).continuousOn).add
      (hr_cont.mul (Real.binEntropy_continuous.comp_continuousOn
        (ContinuousOn.div continuousOn_snd hr_cont hr_ne)))
  have hf_on_A : ContinuousOn (Function.uncurry ballsBinsRate) (U ∩ A) :=
    hg_cont.congr fun _ hp ↦ ballsBinsRate_of_le hp.2
  have hf_on_B : ContinuousOn (Function.uncurry ballsBinsRate) (U ∩ B) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      have hpB : 1 - Real.exp (-p.1) ≤ p.2 := hp.2
      rcases lt_or_eq_of_le hpB with hlt | heq
      · exact ballsBinsRate_of_gt hlt
      · rw [Function.uncurry, ← heq, ballsBinsRate_at_threshold hp.1.1]
  intro p hp
  rcases lt_trichotomy p.2 (1 - Real.exp (-p.1)) with hlt | heq | hgt
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 1 - Real.exp (-q.1)} :=
      isOpen_lt continuous_snd (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg))
    refine (hf_on_A p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨{q | q.2 < 1 - Real.exp (-q.1)}, hopen, hlt, fun q hq ↦ ?_⟩
    have hq1 : q.2 < 1 - Real.exp (-q.1) := hq.1
    exact ⟨hq.2, hq1.le⟩
  · have hcover : U = (U ∩ A) ∪ (U ∩ B) := by
      ext q
      simp only [Set.mem_union, Set.mem_inter_iff, A, B, Set.mem_ofPred_eq]
      exact ⟨fun hq ↦ (le_total q.2 (1 - Real.exp (-q.1))).imp (⟨hq, ·⟩) (⟨hq, ·⟩),
        by rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq⟩
    change ContinuousWithinAt (Function.uncurry ballsBinsRate) U p
    rw [hcover]
    exact (hf_on_A p ⟨hp, heq.le⟩).union (hf_on_B p ⟨hp, heq.ge⟩)
  · have hopen : IsOpen {q : ℝ × ℝ | 1 - Real.exp (-q.1) < q.2} :=
      isOpen_lt (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)) continuous_snd
    refine (hf_on_B p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨{q | 1 - Real.exp (-q.1) < q.2}, hopen, hgt, fun q hq ↦ ?_⟩
    have hq1 : 1 - Real.exp (-q.1) < q.2 := hq.1
    exact ⟨hq.2, hq1.le⟩

/-- For fixed `0 < c`, `δ ↦ ballsBinsRate c δ` is continuous on `Set.Ioo 0 1`. -/
theorem continuousOn_ballsBinsRate_right {c : ℝ} (hc : 0 < c) :
    ContinuousOn (ballsBinsRate c) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_ballsBinsRate.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hδ ↦ ⟨hc, hδ⟩

end RateFunction

/-! ### 2. Exact large-deviations exponential rate -/

section ExactExponentialRate

private lemma eventually_le_natFloor_mul {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, k ≤ ⌊a * (M : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop (Nat.ceil ((k : ℝ) / a))] with M hM
  have hceil : (k : ℝ) / a ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
  exact Nat.le_floor (by linarith [(div_le_iff₀ ha).mp hceil, mul_comm (M : ℝ) a])

private lemma tendsto_natFloor_mul_div (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun M : ℕ ↦ ((⌊a * (M : ℝ)⌋₊ : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 a) := by
  have h_inv : Tendsto (fun M : ℕ ↦ a - 1 / (M : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [le_div_iff₀ hMpos]
    calc
      (a - 1 / (M : ℝ)) * (M : ℝ) = a * (M : ℝ) - 1 := by field_simp [hMpos.ne']
      _ ≤ (⌊a * (M : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a * (M : ℝ))]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg ha hMpos.le))

private lemma tendsto_natFloor_div_natFloor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun M : ℕ ↦ ((⌊a * (M : ℝ)⌋₊ : ℕ) : ℝ) / (⌊b * (M : ℝ)⌋₊ : ℝ))
      atTop (𝓝 (a / b)) := by
  refine (Filter.Tendsto.div (tendsto_natFloor_mul_div a ha)
    (tendsto_natFloor_mul_div b hb.le) hb.ne').congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega : M ≠ 0)) _ _

private lemma tendsto_log_add_one_div (r : ℝ) (hr : 0 < r) :
    Tendsto (fun M : ℕ ↦ Real.log ((⌊r * (M : ℝ)⌋₊ : ℝ) + 1) / (M : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h3 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 1) := by
      have h : Tendsto (fun M : ℕ ↦ 1 + 1 / (M : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      field_simp [hMpos.ne']
    simpa [mul_one] using (h2.mul h3).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M _
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      field_simp [hM1.ne'])
  have hupper : Tendsto
      (fun M : ℕ ↦ (Real.log (max r 1) + Real.log ((M : ℝ) + 1)) / (M : ℝ)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun M : ℕ ↦ Real.log (max r 1) / (M : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log (max r 1))).div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using hconst.add hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊r * (M : ℝ)⌋₊]))
      (Nat.cast_pos.mpr hM).le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hmax_pos : 0 < max r 1 := lt_max_of_lt_left hr
    have hle : (⌊r * (M : ℝ)⌋₊ : ℝ) + 1 ≤ max r 1 * ((M : ℝ) + 1) := by
      nlinarith [Nat.floor_le (mul_nonneg hr.le hMpos.le), le_max_left r 1, le_max_right r 1]
    have hlog_le : Real.log ((⌊r * (M : ℝ)⌋₊ : ℝ) + 1) ≤
        Real.log (max r 1) + Real.log ((M : ℝ) + 1) := by
      rw [← Real.log_mul hmax_pos.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hle
    exact div_le_div_of_nonneg_right hlog_le hMpos.le

private lemma ballsBinsLeProb_pos_of_pos {N M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    0 < ballsBinsLeProb N M K := by
  rw [ballsBinsLeProb_eq_card_div hM]
  refine div_pos ?_ (pow_pos (Nat.cast_pos.mpr hM) N)
  have hmem : (fun _ : Fin N ↦ (⟨0, hM⟩ : Fin M)) ∈
      Finset.univ.filter (fun f : Fin N → Fin M ↦ occupiedBinCount f ≤ K) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [occupiedBinCount_def]
    have hsub : Finset.univ.image (fun _ : Fin N ↦ (⟨0, hM⟩ : Fin M)) ⊆ {⟨0, hM⟩} := by
      intro b hb
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp [hK])
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)

private lemma eventually_neg_div_log_ballsBinsLeProb_floor_ge {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      ballsBinsRate c δ - ε ≤
        -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊) := by
  set r : ℝ := ballsBinsRateParam c δ
  have hr_Ioc : r ∈ Set.Ioc δ 1 := ballsBinsRateParam_mem_Ioc hc hδ0 hδ
  have hr_pos : 0 < r := hδ0.trans hr_Ioc.1
  have hrhs_lim : Tendsto
      (fun M : ℕ ↦
        -((⌊c * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) * Real.log ((⌊r * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) -
          Real.binEntropy ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) +
          ((⌊r * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) *
            Real.binEntropy ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ)) -
          Real.log ((⌊r * (M : ℝ)⌋₊ : ℝ) + 1) / (M : ℝ))
      atTop (𝓝 (ballsBinsRate c δ)) := by
    rw [ballsBinsRate_of_le hδ]
    have h1 := ((tendsto_natFloor_mul_div c hc.le).neg).mul
      ((tendsto_natFloor_mul_div r hr_pos.le).log hr_pos.ne')
    have h2 := Real.binEntropy_continuous.continuousAt.tendsto.comp
      (tendsto_natFloor_mul_div δ hδ0.le)
    have h3 := (tendsto_natFloor_mul_div r hr_pos.le).mul
      (Real.binEntropy_continuous.continuousAt.tendsto.comp
        (tendsto_natFloor_div_natFloor hδ0.le hr_pos))
    simpa [sub_zero] using ((h1.sub h2).add h3).sub (tendsto_log_add_one_div r hr_pos)
  have hev_M : ∀ᶠ M : ℕ in atTop,
      1 ≤ ⌊δ * (M : ℝ)⌋₊ ∧ ⌊δ * (M : ℝ)⌋₊ ≤ ⌊r * (M : ℝ)⌋₊ ∧ ⌊r * (M : ℝ)⌋₊ ≤ M ∧ 1 ≤ M :=
    (eventually_le_natFloor_mul hδ0 1).and
      ((Filter.Eventually.of_forall fun M ↦
          Nat.floor_mono (mul_le_mul_of_nonneg_right hr_Ioc.1.le (Nat.cast_nonneg M))).and
        ((Filter.Eventually.of_forall fun M ↦
            Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg M) hr_Ioc.2)).and
          (eventually_ge_atTop 1)))
  filter_upwards [hev_M, hrhs_lim.eventually (Ioi_mem_nhds (sub_lt_self (ballsBinsRate c δ) hε))]
    with M ⟨hK1, hKM0, hM0M, hM1⟩ hnear
  set N_M : ℕ := ⌊c * (M : ℝ)⌋₊
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  set M₀ : ℕ := ⌊r * (M : ℝ)⌋₊
  have hM0_ge1 : 1 ≤ M₀ := hK1.trans hKM0
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM0pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM0_ge1
  have hp_pos : 0 < ballsBinsLeProb N_M M K_M := ballsBinsLeProb_pos_of_pos hM1 hK1
  have hratio_le : (M.choose K_M : ℝ) / (M₀.choose K_M : ℝ) ≤
      ((M₀ : ℝ) + 1) * Real.exp ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M) -
        (M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀)) := by
    calc
      (M.choose K_M : ℝ) / (M₀.choose K_M : ℝ)
        ≤ Real.exp ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M)) /
            (Real.exp ((M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀)) / ((M₀ : ℝ) + 1)) :=
          div_le_div₀ (Real.exp_pos _).le (Real.choose_le_exp_mul_binEntropy hM1 (hKM0.trans hM0M))
            (div_pos (Real.exp_pos _) (by positivity))
            (Real.exp_mul_binEntropy_div_le_choose hM0_ge1 hKM0)
      _ = ((M₀ : ℝ) + 1) * Real.exp ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M) -
            (M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀)) := by
          rw [div_div_eq_mul_div, mul_comm, Real.exp_sub, mul_div_assoc]
  have hpow_eq : ((M₀ : ℝ) / M) ^ N_M = Real.exp ((N_M : ℝ) * Real.log ((M₀ : ℝ) / M)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (div_pos hM0pos hMpos)]
  have hp_le : ballsBinsLeProb N_M M K_M ≤ ((M₀ : ℝ) + 1) *
      Real.exp ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M) -
        (M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀) +
        (N_M : ℝ) * Real.log ((M₀ : ℝ) / M)) := by
    calc
      ballsBinsLeProb N_M M K_M
        ≤ ((M.choose K_M : ℝ) / (M₀.choose K_M : ℝ)) * ((M₀ : ℝ) / M) ^ N_M :=
          ballsBinsLeProb_le_choose_div_choose_mul_pow_one hM0_ge1 hKM0 hM0M
      _ ≤ (((M₀ : ℝ) + 1) * Real.exp ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M) -
            (M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀))) *
            Real.exp ((N_M : ℝ) * Real.log ((M₀ : ℝ) / M)) := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_right hratio_le (pow_nonneg (by positivity) N_M)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]
  have hlog_le := Real.log_le_log hp_pos hp_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have h1 := div_le_div_of_nonneg_right hlog_le hMpos.le
  have heq : (Real.log ((M₀ : ℝ) + 1) +
        ((M : ℝ) * Real.binEntropy ((K_M : ℝ) / M) -
          (M₀ : ℝ) * Real.binEntropy ((K_M : ℝ) / M₀) +
          (N_M : ℝ) * Real.log ((M₀ : ℝ) / M))) / (M : ℝ) =
      Real.log ((M₀ : ℝ) + 1) / M + Real.binEntropy ((K_M : ℝ) / M) -
        ((M₀ : ℝ) / M) * Real.binEntropy ((K_M : ℝ) / M₀) +
        ((N_M : ℝ) / M) * Real.log ((M₀ : ℝ) / M) := by field_simp [hMpos.ne']; ring
  rw [show -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb N_M M K_M) =
    -(Real.log (ballsBinsLeProb N_M M K_M) / (M : ℝ)) by ring]
  linarith [heq ▸ h1]

private lemma eventually_interval_mass_ge {c δ ε' : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) (hε'0 : 0 < ε') (hε'δ : ε' < δ) :
    ∀ᶠ M : ℕ in atTop,
      let N_M := ⌊c * (M : ℝ)⌋₊
      let K_M := ⌊δ * (M : ℝ)⌋₊
      let K'_M := ⌊(δ - ε') * (M : ℝ)⌋₊
      let r := ballsBinsRateParam c δ
      let M₀ := ⌊r * (M : ℝ)⌋₊
      let d := ⌈2 * c / r + r / (r - δ)⌉₊
      1 ≤ K'_M ∧ K'_M ≤ K_M ∧ K_M ≤ M₀ ∧ M₀ ≤ M ∧ 1 ≤ M ∧
      (1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d ≤
        ballsBinsLeProb N_M M₀ K_M - ballsBinsLeProb N_M M₀ K'_M := by
  set r : ℝ := ballsBinsRateParam c δ
  have hr_Ioc : r ∈ Set.Ioc δ 1 := ballsBinsRateParam_mem_Ioc hc hδ0 hδ
  have hr_pos : 0 < r := hδ0.trans hr_Ioc.1
  have hr_sub : 0 < r - δ := sub_pos.mpr hr_Ioc.1
  have hspec : 1 - Real.exp (-c / r) = δ / r := ballsBinsRateParam_spec hc hδ0 hδ
  have hocc : ballsBinsOccEq c r = δ := ballsBinsOccEq_ballsBinsRateParam hc hδ0 hδ
  set d : ℕ := ⌈2 * c / r + r / (r - δ)⌉₊
  have hKM0_lim := tendsto_natFloor_div_natFloor hδ0.le hr_pos
  have hNM0_lim := tendsto_natFloor_div_natFloor hc.le hr_pos
  have hmean_lim : Tendsto
      (fun M : ℕ ↦ ((⌊r * (M : ℝ)⌋₊ : ℝ) *
        (1 - Real.exp (-((⌊c * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ)))) -
        (⌊(δ - ε') * (M : ℝ)⌋₊ : ℝ)) / (M : ℝ)) atTop (𝓝 ε') := by
    have h1 := (((tendsto_natFloor_mul_div r hr_pos.le).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_exp.continuousAt.tendsto.comp hNM0_lim.neg))).sub
      (tendsto_natFloor_mul_div (δ - ε') (sub_pos.mpr hε'δ).le))
    rw [show r * (1 - Real.exp (-(c / r))) - (δ - ε') = ε' by
      rw [← neg_div, ← ballsBinsOccEq_def, hocc]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; field_simp [hMne]
  have hgap : ∀ᶠ M : ℕ in atTop, ε' / 2 * (M : ℝ) ≤
      (⌊r * (M : ℝ)⌋₊ : ℝ) * (1 - Real.exp (-((⌊c * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ)))) -
        (⌊(δ - ε') * (M : ℝ)⌋₊ : ℝ) := by
    filter_upwards [hmean_lim.eventually (Ioi_mem_nhds (half_lt_self hε'0)),
      eventually_ge_atTop (1 : ℕ)] with M hM hM1
    exact (le_div_iff₀ (Nat.cast_pos.mpr hM1)).mp hM.le
  have hKM0_gt : ∀ᶠ M : ℕ in atTop,
      δ / (2 * r) ≤ (⌊δ * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ) := by
    have hlt : δ / (2 * r) < δ / r := by rw [div_lt_div_iff₀ (by positivity) hr_pos]; nlinarith
    filter_upwards [hKM0_lim.eventually (Ioi_mem_nhds hlt)] with _ hM using hM.le
  have hKM0_lt1 : ∀ᶠ M : ℕ in atTop, (⌊δ * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ) < 1 :=
    hKM0_lim.eventually (Iio_mem_nhds ((div_lt_one hr_pos).mpr hr_Ioc.1))
  have hexp_small : ∀ᶠ M : ℕ in atTop,
      Real.exp (-(ε' ^ 2 / (2 * c)) * (M : ℝ)) ≤
        (1 : ℝ) / (2 * ((⌊δ * (M : ℝ)⌋₊ : ℝ) + 1)) * (δ / (2 * r)) ^ d := by
    set α : ℝ := ε' ^ 2 / (2 * c)
    have hα : 0 < α := by positivity
    have hprod_lim : Tendsto
        (fun M : ℕ ↦ 2 * ((⌊δ * (M : ℝ)⌋₊ : ℝ) + 1) * Real.exp (-α * (M : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have hM_exp : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.exp (-α * (M : ℝ))) atTop (𝓝 0) := by
        have h := (h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα)).const_mul (1 / α)
        simp only [mul_zero] at h
        refine h.congr fun M ↦ ?_
        rw [Function.comp_apply, show -(α * (M : ℝ)) = -α * (M : ℝ) by ring]; field_simp [hα.ne']
      have hexp0 : Tendsto (fun M : ℕ ↦ Real.exp (-α * (M : ℝ))) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hα))).congr fun _ ↦ by
            simp [Function.comp_apply, neg_mul]
      have hdom : Tendsto (fun M : ℕ ↦ (2 * δ * (M : ℝ) + 2) * Real.exp (-α * (M : ℝ)))
          atTop (𝓝 0) := by
        simpa [add_mul, mul_assoc] using (hM_exp.const_mul (2 * δ)).add (hexp0.const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall fun M ↦ ?_)
      have hfl : (⌊δ * (M : ℝ)⌋₊ : ℝ) ≤ δ * (M : ℝ) :=
        Nat.floor_le (mul_nonneg hδ0.le (Nat.cast_nonneg M))
      nlinarith [(Real.exp_pos (-α * (M : ℝ))).le]
    have hd_pos : 0 < (δ / (2 * r)) ^ d := pow_pos (by positivity) d
    filter_upwards [hprod_lim.eventually (Iio_mem_nhds hd_pos)] with M hM
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]; exact hM.le
  have hbasic : ∀ᶠ M : ℕ in atTop,
      1 ≤ ⌊(δ - ε') * (M : ℝ)⌋₊ ∧ ⌊(δ - ε') * (M : ℝ)⌋₊ ≤ ⌊δ * (M : ℝ)⌋₊ ∧
      ⌊δ * (M : ℝ)⌋₊ ≤ ⌊r * (M : ℝ)⌋₊ ∧ 2 ≤ ⌊r * (M : ℝ)⌋₊ ∧ ⌊r * (M : ℝ)⌋₊ ≤ M ∧
      d + 1 ≤ ⌊c * (M : ℝ)⌋₊ ∧ 2 / r ≤ (M : ℝ) ∧ r / (c * (r - δ)) ≤ (M : ℝ) ∧ 1 ≤ M := by
    have h7 : ∀ᶠ M : ℕ in atTop, 2 / r ≤ (M : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 / r))] with M hM
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    have h8 : ∀ᶠ M : ℕ in atTop, r / (c * (r - δ)) ≤ (M : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (r / (c * (r - δ))))] with M hM
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    exact (eventually_le_natFloor_mul (sub_pos.mpr hε'δ) 1).and
      ((Filter.Eventually.of_forall fun M ↦
          Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M))).and
      ((Filter.Eventually.of_forall fun M ↦
          Nat.floor_mono (mul_le_mul_of_nonneg_right hr_Ioc.1.le (Nat.cast_nonneg M))).and
      ((eventually_le_natFloor_mul hr_pos 2).and
      ((Filter.Eventually.of_forall fun M ↦
          Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg M) hr_Ioc.2)).and
      ((eventually_le_natFloor_mul hc (d + 1)).and (h7.and (h8.and (eventually_ge_atTop 1))))))))
  filter_upwards [hbasic, hgap, hKM0_gt, hKM0_lt1, hexp_small]
    with M ⟨hK'1, hK'K, hKM0, hM0_2, hM0M, hNd, hM2r, hMrc, hM1⟩ hgapM hKM0_ge hKM0_lt hexp_sm
  set N_M : ℕ := ⌊c * (M : ℝ)⌋₊
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  set K'_M : ℕ := ⌊(δ - ε') * (M : ℝ)⌋₊
  set M₀ : ℕ := ⌊r * (M : ℝ)⌋₊
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM0pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N_M := Nat.cast_pos.mpr (by omega)
  have hM0_sub_pos : 0 < (M₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M₀ := by exact_mod_cast hM0_2
    linarith
  refine ⟨hK'1, hK'K, hKM0, hM0M, hM1, ?_⟩
  set N₀ : ℕ := N_M - d
  have hN0_le : N₀ ≤ N_M := Nat.sub_le N_M d
  have hN_sub_N0 : N_M - N₀ = d := Nat.sub_sub_self (by omega)
  have hK_M_ge : δ * (M : ℝ) - 1 ≤ (K_M : ℝ) := by linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]
  have hM0_le : (M₀ : ℝ) ≤ r * (M : ℝ) := Nat.floor_le (mul_nonneg hr_pos.le hMpos.le)
  have hM0_ge : r * (M : ℝ) - 1 ≤ (M₀ : ℝ) := by linarith [Nat.lt_floor_add_one (r * (M : ℝ))]
  have hKM0_lb : δ / r - 1 / (r * (M : ℝ)) ≤ (K_M : ℝ) / M₀ := by
    have h1 := div_le_div_of_nonneg_right hK_M_ge (by positivity : 0 ≤ r * (M : ℝ))
    have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg K_M) hM0pos hM0_le
    have heq : (δ * (M : ℝ) - 1) / (r * (M : ℝ)) = δ / r - 1 / (r * (M : ℝ)) := by
      field_simp [hr_pos.ne', hMpos.ne']
    linarith [heq ▸ h1.trans h2]
  have h1_sub_dr : 0 < 1 - δ / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hr_Ioc.1)
  have h1_sub_KM0 : 0 < 1 - (K_M : ℝ) / M₀ := sub_pos.mpr hKM0_lt
  have hlog_dr : -Real.log (1 - δ / r) = c / r := by
    rw [show 1 - δ / r = Real.exp (-c / r) by linarith, Real.log_exp]; ring
  have hlog_lb : c / r - 1 / ((r - δ) * (M : ℝ)) ≤ -Real.log (1 - (K_M : ℝ) / M₀) := by
    have hlu := Real.log_le_sub_one_of_pos (div_pos h1_sub_KM0 h1_sub_dr)
    rw [Real.log_div h1_sub_KM0.ne' h1_sub_dr.ne'] at hlu
    have hdiff : ((1 - (K_M : ℝ) / M₀) / (1 - δ / r) - 1) =
        (δ / r - (K_M : ℝ) / M₀) / (1 - δ / r) := by field_simp [h1_sub_dr.ne']; ring
    rw [hdiff] at hlu
    have hdiv_le := div_le_div_of_nonneg_right
      (by linarith : δ / r - (K_M : ℝ) / M₀ ≤ 1 / (r * (M : ℝ))) h1_sub_dr.le
    have hsimp : (1 / (r * (M : ℝ))) / (1 - δ / r) = 1 / ((r - δ) * (M : ℝ)) := by
      field_simp [hr_pos.ne', hMpos.ne', hr_sub.ne']
    linarith [hsimp ▸ hdiv_le]
  have hfactor2_nn : 0 ≤ c / r - 1 / ((r - δ) * (M : ℝ)) := by
    have h1 : r ≤ c * (r - δ) * (M : ℝ) := by linarith [(div_le_iff₀ (mul_pos hc hr_sub)).mp hMrc]
    have h2 : 1 / ((r - δ) * (M : ℝ)) ≤ c / r := by
      rw [div_le_div_iff₀ (mul_pos hr_sub hMpos) hr_pos]; linarith
    linarith
  have hN0_bound : (N₀ : ℝ) ≤ ((M₀ : ℝ) - 1) * (-Real.log (1 - (K_M : ℝ) / M₀)) := by
    have hNM_le : (N_M : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (mul_nonneg hc.le hMpos.le)
    have hd_ge : 2 * c / r + r / (r - δ) ≤ (d : ℝ) := Nat.le_ceil _
    have hN0_eq : (N₀ : ℝ) = (N_M : ℝ) - (d : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    have hprod_ge : (r * (M : ℝ) - 2) * (c / r - 1 / ((r - δ) * (M : ℝ))) ≤
        ((M₀ : ℝ) - 1) * (-Real.log (1 - (K_M : ℝ) / M₀)) :=
      mul_le_mul (by linarith) hlog_lb hfactor2_nn hM0_sub_pos.le
    have hexpand : (r * (M : ℝ) - 2) * (c / r - 1 / ((r - δ) * (M : ℝ))) =
        c * (M : ℝ) - (2 * c / r + r / (r - δ)) + 2 / ((r - δ) * (M : ℝ)) := by
      field_simp [hr_pos.ne', hr_sub.ne', hMpos.ne']; ring
    linarith [show 0 ≤ 2 / ((r - δ) * (M : ℝ)) by positivity]
  have hmarkov_cond : (M₀ : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / ((M₀ : ℝ) - 1))) ≤ (K_M : ℝ) := by
    have hdiv_le : (N₀ : ℝ) / ((M₀ : ℝ) - 1) ≤ -Real.log (1 - (K_M : ℝ) / M₀) :=
      (div_le_iff₀' hM0_sub_pos).mpr hN0_bound
    have hexp_ge : 1 - (K_M : ℝ) / M₀ ≤ Real.exp (-(N₀ : ℝ) / ((M₀ : ℝ) - 1)) := by
      rw [← Real.exp_log h1_sub_KM0]; exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    exact (le_div_iff₀' hM0pos).mp (by linarith)
  have hK'_cond : (K'_M : ℝ) ≤ (M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) := by
    rw [neg_div]; linarith [show 0 ≤ ε' / 2 * (M : ℝ) by positivity]
  have hsub_ge := sub_ballsBinsLeProb_ge_of_exp_le hM0_2 hN0_le hKM0 hmarkov_cond hK'_cond
  rw [hN_sub_N0] at hsub_ge
  have hterm1 : (1 : ℝ) / ((K_M : ℝ) + 1) * (δ / (2 * r)) ^ d ≤
      (1 : ℝ) / ((K_M : ℝ) + 1) * ((K_M : ℝ) / M₀) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKM0_ge d) (by positivity)
  have hterm2 :
      Real.exp (-2 * ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 / N_M) ≤
        Real.exp (-(ε' ^ 2 / (2 * c)) * (M : ℝ)) := by
    rw [Real.exp_le_exp]
    have hNM_le : (N_M : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (mul_nonneg hc.le hMpos.le)
    have hsq : (ε' / 2 * (M : ℝ)) ^ 2 ≤
        ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 := by
      rw [neg_div]; exact pow_le_pow_left₀ (by positivity) hgapM 2
    have h1 : (ε' ^ 2 / (2 * c)) * (M : ℝ) ≤
        2 * ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 / N_M := by
      rw [le_div_iff₀ hNpos]
      calc
        ε' ^ 2 / (2 * c) * (M : ℝ) * (N_M : ℝ)
          ≤ ε' ^ 2 / (2 * c) * (M : ℝ) * (c * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hNM_le (by positivity)
        _ = 2 * (ε' / 2 * (M : ℝ)) ^ 2 := by field_simp [hc.ne']
        _ ≤ 2 * ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hneg : -2 * ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 / N_M =
        -(2 * ((M₀ : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M₀)) - (K'_M : ℝ)) ^ 2 / N_M) := by ring
    linarith
  have hhalf : (1 : ℝ) / ((K_M : ℝ) + 1) * (δ / (2 * r)) ^ d -
      (1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d =
      (1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d := by
    have hKm1 : ((K_M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hKm1]; ring
  linarith

private lemma eventually_neg_div_log_ballsBinsLeProb_floor_le {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊) ≤
        ballsBinsRate c δ + ε := by
  set r : ℝ := ballsBinsRateParam c δ
  have hr_Ioc : r ∈ Set.Ioc δ 1 := ballsBinsRateParam_mem_Ioc hc hδ0 hδ
  have hr_pos : 0 < r := hδ0.trans hr_Ioc.1
  let G : ℝ → ℝ := fun s ↦ -c * Real.log r - Real.binEntropy s + r * Real.binEntropy (s / r)
  have hG_cont : Continuous G :=
    (continuous_const.sub Real.binEntropy_continuous).add
      (continuous_const.mul (Real.binEntropy_continuous.comp (continuous_id.div_const r)))
  have hG_δ : G δ = ballsBinsRate c δ := (ballsBinsRate_of_le hδ).symm
  obtain ⟨η, hη, hG_ball⟩ := Metric.eventually_nhds_iff.mp
    (hG_cont.continuousAt.eventually (Iio_mem_nhds (by linarith : G δ < ballsBinsRate c δ + ε / 2)))
  set ε' : ℝ := min (δ / 2) (η / 2)
  have hε'0 : 0 < ε' := lt_min (half_pos hδ0) (half_pos hη)
  have hε'δ : ε' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
  have hG_close : G (δ - ε') < ballsBinsRate c δ + ε / 2 := hG_ball (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε'0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη))
  set d : ℕ := ⌈2 * c / r + r / (r - δ)⌉₊
  have hlogM_lim : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 0) := by
    simpa [one_mul, Nat.floor_natCast] using tendsto_log_add_one_div 1 one_pos
  have hlogK_lim : Tendsto
      (fun M : ℕ ↦ Real.log (2 * ((⌊δ * (M : ℝ)⌋₊ : ℝ) + 1)) / (M : ℝ)) atTop (𝓝 0) := by
    have hsum := ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_log_add_one_div δ hδ0)
    rw [add_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    dsimp only; rw [Real.log_mul two_ne_zero (by positivity), add_div]
  have hconst_d_lim : Tendsto
      (fun M : ℕ ↦ (-(d : ℝ) * Real.log (δ / (2 * r))) / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := -(d : ℝ) * Real.log (δ / (2 * r)))).div_atTop
      tendsto_natCast_atTop_atTop
  have hlhs_lim : Tendsto
      (fun M : ℕ ↦
        -((⌊c * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) * Real.log ((⌊r * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) -
          Real.binEntropy ((⌊(δ - ε') * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) +
          ((⌊r * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) *
            Real.binEntropy ((⌊(δ - ε') * (M : ℝ)⌋₊ : ℝ) / (⌊r * (M : ℝ)⌋₊ : ℝ)) +
          Real.log ((M : ℝ) + 1) / (M : ℝ) +
          Real.log (2 * ((⌊δ * (M : ℝ)⌋₊ : ℝ) + 1)) / (M : ℝ) +
          (-(d : ℝ) * Real.log (δ / (2 * r))) / (M : ℝ))
      atTop (𝓝 (G (δ - ε'))) := by
    have h1 := ((tendsto_natFloor_mul_div c hc.le).neg).mul
      ((tendsto_natFloor_mul_div r hr_pos.le).log hr_pos.ne')
    have h2 := Real.binEntropy_continuous.continuousAt.tendsto.comp
      (tendsto_natFloor_mul_div (δ - ε') (sub_pos.mpr hε'δ).le)
    have h3 := (tendsto_natFloor_mul_div r hr_pos.le).mul
      (Real.binEntropy_continuous.continuousAt.tendsto.comp
        (tendsto_natFloor_div_natFloor (sub_pos.mpr hε'δ).le hr_pos))
    simpa [G, add_zero] using ((((h1.sub h2).add h3).add hlogM_lim).add hlogK_lim).add hconst_d_lim
  filter_upwards [eventually_interval_mass_ge hc hδ0 hδ hε'0 hε'δ,
    hlhs_lim.eventually (Iio_mem_nhds (by linarith : G (δ - ε') < ballsBinsRate c δ + ε))]
    with M ⟨hK'1, hK'K, hKM0, hM0M, hM1, hmass⟩ hnear
  set N_M : ℕ := ⌊c * (M : ℝ)⌋₊
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  set K'_M : ℕ := ⌊(δ - ε') * (M : ℝ)⌋₊
  set M₀ : ℕ := ⌊r * (M : ℝ)⌋₊
  have hM0_ge1 : 1 ≤ M₀ := (hK'1.trans hK'K).trans hKM0
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM0pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM0_ge1
  have hratio_ge : Real.exp ((M : ℝ) * Real.binEntropy ((K'_M : ℝ) / M) -
      (M₀ : ℝ) * Real.binEntropy ((K'_M : ℝ) / M₀)) / ((M : ℝ) + 1) ≤
      (M.choose K'_M : ℝ) / (M₀.choose K'_M : ℝ) := by
    rw [Real.exp_sub, div_right_comm]
    exact div_le_div₀ (Nat.cast_nonneg _)
      (Real.exp_mul_binEntropy_div_le_choose hM1 ((hK'K.trans hKM0).trans hM0M))
      (Nat.cast_pos.mpr (Nat.choose_pos (hK'K.trans hKM0)))
      (Real.choose_le_exp_mul_binEntropy hM0_ge1 (hK'K.trans hKM0))
  have hpow_eq : ((M₀ : ℝ) / M) ^ N_M = Real.exp ((N_M : ℝ) * Real.log ((M₀ : ℝ) / M)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (div_pos hM0pos hMpos)]
  have hconst_pos : 0 < (1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d := by positivity
  have hp_ge : Real.exp ((M : ℝ) * Real.binEntropy ((K'_M : ℝ) / M) -
      (M₀ : ℝ) * Real.binEntropy ((K'_M : ℝ) / M₀) +
      (N_M : ℝ) * Real.log ((M₀ : ℝ) / M)) / ((M : ℝ) + 1) *
      ((1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d) ≤ ballsBinsLeProb N_M M K_M := by
    calc
      _ = (Real.exp ((M : ℝ) * Real.binEntropy ((K'_M : ℝ) / M) -
            (M₀ : ℝ) * Real.binEntropy ((K'_M : ℝ) / M₀)) / ((M : ℝ) + 1) *
          ((M₀ : ℝ) / M) ^ N_M) *
          ((1 : ℝ) / (2 * ((K_M : ℝ) + 1)) * (δ / (2 * r)) ^ d) := by
        rw [hpow_eq, Real.exp_add]; ring
      _ ≤ (((M.choose K'_M : ℝ) / (M₀.choose K'_M : ℝ)) * ((M₀ : ℝ) / M) ^ N_M) *
            (ballsBinsLeProb N_M M₀ K_M - ballsBinsLeProb N_M M₀ K'_M) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hratio_ge (pow_nonneg (by positivity) N_M))
          hmass hconst_pos.le (by positivity)
      _ ≤ ballsBinsLeProb N_M M K_M :=
        choose_div_choose_mul_pow_mul_sub_le_ballsBinsLeProb hM0_ge1 hK'K hKM0 hM0M
  have hlog_ge := Real.log_le_log (by positivity) hp_ge
  rw [Real.log_mul (by positivity) hconst_pos.ne',
    Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (pow_pos (by positivity) d).ne',
    Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow] at hlog_ge
  have h1 := div_le_div_of_nonneg_right hlog_ge hMpos.le
  have heq : ((M : ℝ) * Real.binEntropy ((K'_M : ℝ) / M) -
        (M₀ : ℝ) * Real.binEntropy ((K'_M : ℝ) / M₀) +
        (N_M : ℝ) * Real.log ((M₀ : ℝ) / M) - Real.log ((M : ℝ) + 1) +
        (-Real.log (2 * ((K_M : ℝ) + 1)) + (d : ℝ) * Real.log (δ / (2 * r)))) / (M : ℝ) =
      Real.binEntropy ((K'_M : ℝ) / M) -
        ((M₀ : ℝ) / M) * Real.binEntropy ((K'_M : ℝ) / M₀) +
        ((N_M : ℝ) / M) * Real.log ((M₀ : ℝ) / M) -
        Real.log ((M : ℝ) + 1) / M -
        Real.log (2 * ((K_M : ℝ) + 1)) / M -
        (-(d : ℝ) * Real.log (δ / (2 * r))) / M := by field_simp [hMpos.ne']; ring
  rw [show -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb N_M M K_M) =
    -(Real.log (ballsBinsLeProb N_M M K_M) / (M : ℝ)) by ring]
  linarith [heq ▸ h1]

private lemma tendsto_neg_div_log_ballsBinsLeProb_floor_of_le {c δ : ℝ} (hc : 0 < c)
    (hδ0 : 0 < δ) (hle : δ ≤ 1 - Real.exp (-c)) :
    Tendsto
      (fun M : ℕ ↦
        -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊))
      atTop (𝓝 (ballsBinsRate c δ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((eventually_neg_div_log_ballsBinsLeProb_floor_ge hc hδ0 hle (half_pos hε)).and
      (eventually_neg_div_log_ballsBinsLeProb_floor_le hc hδ0 hle (half_pos hε)))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hM₀ M hM
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Exact exponential rate for canonical floor sequences `⌊c * M⌋₊` and `⌊δ * M⌋₊`:
for `0 < c` and `δ ∈ Set.Ioo 0 1`,
`-(1 / M) * Real.log (ballsBinsLeProb ⌊c * M⌋₊ M ⌊δ * M⌋₊) → ballsBinsRate c δ` as `M → ∞`. -/
theorem tendsto_neg_div_log_ballsBinsLeProb_floor {c δ : ℝ} (hc : 0 < c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun M : ℕ ↦
        -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊))
      atTop (𝓝 (ballsBinsRate c δ)) := by
  rcases le_or_gt δ (1 - Real.exp (-c)) with hle | hgt
  · exact tendsto_neg_div_log_ballsBinsLeProb_floor_of_le hc hδ.1 hle
  · rw [ballsBinsRate_of_gt hgt]
    set δ₀ : ℝ := 1 - Real.exp (-c)
    have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    have hlim₀ := ballsBinsRate_at_threshold hc ▸
      tendsto_neg_div_log_ballsBinsLeProb_floor_of_le hc hδ₀_pos le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim₀ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hlog_np := Real.log_nonpos (ballsBinsLeProb_nonneg ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊)
        (ballsBinsLeProb_le_one _ _ _)
      nlinarith [div_pos one_pos hMpos]
    · filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_le_natFloor_mul hδ₀_pos 1]
        with M hM1 hK0_pos
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      have hK_le : ⌊δ₀ * (M : ℝ)⌋₊ ≤ ⌊δ * (M : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hgt.le hMpos.le)
      have hlog_le := Real.log_le_log
        (ballsBinsLeProb_pos_of_pos (N := ⌊c * (M : ℝ)⌋₊) hM1 hK0_pos)
        (ballsBinsLeProb_mono (N := ⌊c * (M : ℝ)⌋₊) hK_le)
      nlinarith [div_pos one_pos hMpos]

/-- Exact exponential rate for arbitrary sequences `N K : ℕ → ℕ` satisfying
`N M / M → c > 0` and `K M / M → δ ∈ Set.Ioo 0 1`:
`-(1 / M) * Real.log (ballsBinsLeProb (N M) M (K M)) → ballsBinsRate c δ` as `M → ∞`. -/
theorem tendsto_neg_div_log_ballsBinsLeProb {c δ : ℝ} {N K : ℕ → ℕ} (hc : 0 < c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hK : Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M (K M)))
      atTop (𝓝 (ballsBinsRate c δ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (Function.uncurry ballsBinsRate) (c, δ) :=
    continuousOn_ballsBinsRate.continuousAt
      (prod_mem_nhds (Ioi_mem_nhds hc) (Ioo_mem_nhds hδ.1 hδ.2))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (ballsBinsRate c δ) (half_pos hε)))
  set η : ℝ := min (min (c / 2) (min (δ / 2) ((1 - δ) / 2))) (ρ / 2)
  have hη : 0 < η := lt_min (lt_min (half_pos hc) (lt_min (half_pos hδ.1)
    (half_pos (sub_pos.mpr hδ.2)))) (half_pos hρ)
  have hη_c : η < c := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hc)
  have hη_δ : η < δ := lt_of_le_of_lt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) (half_lt_self hδ.1)
  have hη_1δ : η < 1 - δ := lt_of_le_of_lt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    (half_lt_self (sub_pos.mpr hδ.2))
  have hη_ρ : η < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  have hf_low_close : ballsBinsRate c δ - ε / 2 < ballsBinsRate (c - η) (δ + η) := by
    have hdist : dist (c - η, δ + η) (c, δ) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη,
        add_sub_cancel_left, abs_of_pos hη, max_self]; exact hη_ρ
    have h : dist (ballsBinsRate (c - η) (δ + η)) (ballsBinsRate c δ) < ε / 2 := hball hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hf_high_close : ballsBinsRate (c + η) (δ - η) < ballsBinsRate c δ + ε / 2 := by
    have hdist : dist (c + η, δ - η) (c, δ) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη,
        sub_sub_cancel_left, abs_neg, abs_of_pos hη, max_self]; exact hη_ρ
    have h : dist (ballsBinsRate (c + η) (δ - η)) (ballsBinsRate c δ) < ε / 2 := hball hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hlim_low := tendsto_neg_div_log_ballsBinsLeProb_floor (c := c - η) (δ := δ + η)
    (by linarith) ⟨by linarith, by linarith⟩
  have hlim_high := tendsto_neg_div_log_ballsBinsLeProb_floor (c := c + η) (δ := δ - η)
    (by linarith) ⟨by linarith, by linarith⟩
  have hinv0 : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hev_floor_low {a b : ℝ} {S : ℕ → ℕ} (hab : b < a)
      (hS : Tendsto (fun M : ℕ ↦ (S M : ℝ) / (M : ℝ)) atTop (𝓝 a)) :
      ∀ᶠ M : ℕ in atTop, ⌊b * (M : ℝ)⌋₊ ≤ S M := by
    filter_upwards [hS.eventually (Ioi_mem_nhds hab), eventually_ge_atTop (1 : ℕ)] with M hM hM1
    exact Nat.floor_le_of_le ((lt_div_iff₀ (Nat.cast_pos.mpr hM1)).mp hM).le
  have hev_floor_high {a b : ℝ} {S : ℕ → ℕ} (hab : a < b)
      (hS : Tendsto (fun M : ℕ ↦ (S M : ℝ) / (M : ℝ)) atTop (𝓝 a)) :
      ∀ᶠ M : ℕ in atTop, S M ≤ ⌊b * (M : ℝ)⌋₊ := by
    have h1 : Tendsto (fun M : ℕ ↦ ((S M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 a) :=
      (add_zero a ▸ hS.add hinv0).congr fun M ↦ (add_div (S M : ℝ) 1 (M : ℝ)).symm
    filter_upwards [h1.eventually (Iio_mem_nhds hab), eventually_ge_atTop (1 : ℕ)] with M hM hM1
    exact Nat.le_floor (by linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hM1)).mp hM])
  have hev := (hev_floor_low (sub_lt_self c hη) hN).and
    ((hev_floor_high (lt_add_of_pos_right c hη) hN).and
    ((hev_floor_low (sub_lt_self δ hη) hK).and
    ((hev_floor_high (lt_add_of_pos_right δ hη) hK).and
    ((eventually_le_natFloor_mul (sub_pos.mpr hη_δ) 1).and ((eventually_ge_atTop 1).and
      ((hlim_low.eventually (Ioi_mem_nhds hf_low_close)).and
        (hlim_high.eventually (Iio_mem_nhds hf_high_close))))))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hNl, hNh, hKl, hKh, hK'1, hM1, hlow_lim, hhigh_lim⟩ := hM₀ M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hp_low_pos : 0 < ballsBinsLeProb ⌊(c + η) * (M : ℝ)⌋₊ M ⌊(δ - η) * (M : ℝ)⌋₊ :=
    ballsBinsLeProb_pos_of_pos hM1 hK'1
  have hp_le_upper : ballsBinsLeProb (N M) M (K M) ≤
      ballsBinsLeProb ⌊(c - η) * (M : ℝ)⌋₊ M ⌊(δ + η) * (M : ℝ)⌋₊ :=
    (ballsBinsLeProb_antitone_balls hNl).trans (ballsBinsLeProb_mono hKh)
  have hp_ge_lower : ballsBinsLeProb ⌊(c + η) * (M : ℝ)⌋₊ M ⌊(δ - η) * (M : ℝ)⌋₊ ≤
      ballsBinsLeProb (N M) M (K M) :=
    (ballsBinsLeProb_antitone_balls hNh).trans (ballsBinsLeProb_mono hKl)
  have hlog_upper := Real.log_le_log (hp_low_pos.trans_le hp_ge_lower) hp_le_upper
  have hlog_lower := Real.log_le_log hp_low_pos hp_ge_lower
  have hrate_low :
      -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊(c - η) * (M : ℝ)⌋₊ M ⌊(δ + η) * (M : ℝ)⌋₊) ≤
        -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M (K M)) := by
    nlinarith [div_pos one_pos hMpos]
  have hrate_high :
      -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M (K M)) ≤
        -(1 / (M : ℝ)) *
          Real.log (ballsBinsLeProb ⌊(c + η) * (M : ℝ)⌋₊ M ⌊(δ - η) * (M : ℝ)⌋₊) := by
    nlinarith [div_pos one_pos hMpos]
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `ballsBinsRate c δ` for `0 < c` and `δ ∈ Set.Ioo 0 1`. -/
theorem ballsBinsRate_nonneg {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ballsBinsRate c δ := by
  refine ge_of_tendsto (tendsto_neg_div_log_ballsBinsLeProb_floor hc hδ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog_np : Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊) ≤ 0 :=
    Real.log_nonpos (ballsBinsLeProb_nonneg _ _ _) (ballsBinsLeProb_le_one _ _ _)
  nlinarith [div_pos one_pos hMpos]

end ExactExponentialRate

/-! ### 3. Positivity threshold and limiting regimes -/

section Regimes

/-- Quadratic positivity lower bound: for `0 < c`, `0 < δ`, and `δ < 1 - Real.exp (-c)`,
`(1 - Real.exp (-c) - δ) ^ 2 / (2 * c) ≤ ballsBinsRate c δ`. -/
theorem ballsBinsRate_ge_sq_div {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ < 1 - Real.exp (-c)) :
    (1 - Real.exp (-c) - δ) ^ 2 / (2 * c) ≤ ballsBinsRate c δ := by
  have hδ1 : δ < 1 := hδ.trans (by linarith [Real.exp_pos (-c)])
  set η : ℝ := 1 - Real.exp (-c) - δ
  have hη : 0 < η := sub_pos.mpr hδ
  have hdiff_lim : Tendsto
      (fun M : ℕ ↦ (1 - Real.exp (-((⌊c * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)))) -
        ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)))
      atTop (𝓝 η) :=
    (tendsto_const_nhds.sub
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_natFloor_mul_div c hc.le).neg)).sub
      (tendsto_natFloor_mul_div δ hδ0.le)
  suffices h : 2 * (1 / 2) ^ 2 * η ^ 2 / c ≤ ballsBinsRate c δ by
    linarith [show 2 * (1 / 2 : ℝ) ^ 2 * η ^ 2 / c = η ^ 2 / (2 * c) by ring]
  refine ge_of_tendsto (tendsto_neg_div_log_ballsBinsLeProb_floor hc ⟨hδ0, hδ1⟩) ?_
  filter_upwards [hdiff_lim.eventually (Ioi_mem_nhds (half_lt_self hη)),
    eventually_le_natFloor_mul hc 1, eventually_le_natFloor_mul hδ0 1,
    eventually_ge_atTop (1 : ℕ)] with M hdiff hN1 hK1 hM1
  set N_M : ℕ := ⌊c * (M : ℝ)⌋₊
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hNpos : (0 : ℝ) < N_M := Nat.cast_pos.mpr hN1
  have hgap :
      (1 / 2 : ℝ) * η * (M : ℝ) ≤ (M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hdiff.le hMpos.le
    have heq : ((1 - Real.exp (-((N_M : ℝ) / (M : ℝ)))) - (K_M : ℝ) / (M : ℝ)) * (M : ℝ) =
        (M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / (M : ℝ))) - (K_M : ℝ) := by
      rw [neg_div]; field_simp [hMpos.ne']
    linarith [heq ▸ hmul]
  have hK_le : (K_M : ℝ) ≤ (M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) := by
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * η * (M : ℝ) by positivity]
  have hmcd := ballsBinsLeProb_le_exp (N := N_M) (M₀ := M) (K' := K_M) hM1 hK_le
  have hexp_le :
      Real.exp (-2 * ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 / N_M) ≤
        Real.exp (-(2 * (1 / 2) ^ 2 * η ^ 2 / c) * (M : ℝ)) := by
    rw [Real.exp_le_exp]
    have hNM_le : (N_M : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (mul_nonneg hc.le hMpos.le)
    have hsq : ((1 / 2 : ℝ) * η * (M : ℝ)) ^ 2 ≤
        ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have h1 : (2 * (1 / 2) ^ 2 * η ^ 2 / c) * (M : ℝ) ≤
        2 * ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 / N_M := by
      rw [le_div_iff₀ hNpos]
      calc
        2 * (1 / 2) ^ 2 * η ^ 2 / c * (M : ℝ) * (N_M : ℝ)
          ≤ 2 * (1 / 2) ^ 2 * η ^ 2 / c * (M : ℝ) * (c * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hNM_le (by positivity)
        _ = 2 * ((1 / 2 : ℝ) * η * (M : ℝ)) ^ 2 := by field_simp [hc.ne']
        _ ≤ 2 * ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hneg : -2 * ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 / N_M =
        -(2 * ((M : ℝ) * (1 - Real.exp (-(N_M : ℝ) / M)) - (K_M : ℝ)) ^ 2 / N_M) := by ring
    linarith
  have hlog_le := Real.log_le_log (ballsBinsLeProb_pos_of_pos hM1 hK1) (hmcd.trans hexp_le)
  rw [Real.log_exp] at hlog_le
  have hmul := mul_le_mul_of_nonpos_left hlog_le (by linarith [div_pos one_pos hMpos] :
    -(1 / (M : ℝ)) ≤ 0)
  have hrhs : -(1 / (M : ℝ)) * (-(2 * (1 / 2) ^ 2 * η ^ 2 / c) * (M : ℝ)) =
      2 * (1 / 2) ^ 2 * η ^ 2 / c := by field_simp [hMpos.ne']
  linarith

/-- Positivity threshold characterization: for `0 < c` and `δ ∈ Set.Ioo 0 1`,
`0 < ballsBinsRate c δ ↔ δ < 1 - Real.exp (-c)`. -/
theorem ballsBinsRate_pos_iff {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ballsBinsRate c δ ↔ δ < 1 - Real.exp (-c) := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ (div_pos (pow_pos (sub_pos.mpr hlt) 2) (by positivity)).trans_le
    (ballsBinsRate_ge_sq_div hc hδ.1 hlt)⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [← heq, ballsBinsRate_at_threshold hc] at hpos; exact lt_irrefl 0 hpos
  · rw [ballsBinsRate_of_gt hlt] at hpos; exact lt_irrefl 0 hpos

/-- Large-load limiting regime: for fixed `δ ∈ Set.Ioo 0 1`, as `c → ∞`,
`ballsBinsRate c δ - c * Real.log (1 / δ) → -Real.binEntropy δ`. -/
theorem tendsto_ballsBinsRate_sub_large_load {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun c : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ)) atTop
      (𝓝 (-Real.binEntropy δ)) := by
  have hc0 : ∀ᶠ c : ℝ in atTop, 0 < c ∧ δ ≤ 1 - Real.exp (-c) := by
    filter_upwards [eventually_gt_atTop (max 0 (-Real.log (1 - δ)))] with c hc
    have hexp : Real.exp (-c) < 1 - δ := by
      rw [← Real.exp_log (sub_pos.mpr hδ.2)]
      exact Real.exp_lt_exp.mpr (by linarith [lt_of_le_of_lt (le_max_right _ _) hc])
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hc, by linarith⟩
  have hr_lim : Tendsto (fun c : ℝ ↦ ballsBinsRateParam c δ) atTop (𝓝 δ) := by
    have hupper : Tendsto (fun c : ℝ ↦ δ + Real.exp (-c)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x := δ)).add
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hc0] with c ⟨hc_pos, hδc⟩
      exact (ballsBinsRateParam_mem_Ioc hc_pos hδ.1 hδc).1.le
    · filter_upwards [hc0] with c ⟨hc_pos, hδc⟩
      have hr_Ioc := ballsBinsRateParam_mem_Ioc hc_pos hδ.1 hδc
      have hr_pos : 0 < ballsBinsRateParam c δ := hδ.1.trans hr_Ioc.1
      have hocc := ballsBinsOccEq_ballsBinsRateParam hc_pos hδ.1 hδc
      rw [ballsBinsOccEq_def] at hocc
      have hexp_le : Real.exp (-c / ballsBinsRateParam c δ) ≤ Real.exp (-c) := by
        rw [Real.exp_le_exp, neg_div]
        linarith [(le_div_iff₀ hr_pos).mpr (mul_le_of_le_one_right hc_pos.le hr_Ioc.2)]
      linarith [(mul_le_of_le_one_left (Real.exp_pos _).le hr_Ioc.2).trans hexp_le]
  have hclog_lim : Tendsto (fun c : ℝ ↦ c * Real.log (δ / ballsBinsRateParam c δ)) atTop (𝓝 0) := by
    have hlow : Tendsto (fun c : ℝ ↦ c * Real.log (1 - Real.exp (-c))) atTop (𝓝 0) := by
      have hce : Tendsto (fun c : ℝ ↦ -2 * (c * Real.exp (-c))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (-2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hce tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (Real.log 2)] with c hc
        have hc_pos : 0 < c := (Real.log_pos (by norm_num)).trans hc
        have hexp_lt : Real.exp (-c) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos c) (by norm_num : (0 : ℝ) < 1 / 2),
            show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_lt_exp.mpr hc
        have h1e_pos : 0 < 1 - Real.exp (-c) := by linarith
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e_pos)
        rw [Real.log_inv] at h
        have hinv : (1 - Real.exp (-c))⁻¹ - 1 ≤ 2 * Real.exp (-c) := by
          rw [inv_eq_one_div, div_sub_one h1e_pos.ne', sub_sub_cancel, div_le_iff₀ h1e_pos]
          nlinarith [Real.exp_pos (-c)]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : -2 * Real.exp (-c) ≤
          Real.log (1 - Real.exp (-c))) hc_pos.le]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
        exact mul_nonpos_of_nonneg_of_nonpos hc.le
          (Real.log_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
            (by linarith [Real.exp_pos (-c)]))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hc0] with c ⟨hc_pos, hδc⟩
      have hr_Ioc := ballsBinsRateParam_mem_Ioc hc_pos hδ.1 hδc
      have hr_pos : 0 < ballsBinsRateParam c δ := hδ.1.trans hr_Ioc.1
      rw [← ballsBinsRateParam_spec hc_pos hδ.1 hδc]
      have hexp_le : Real.exp (-c / ballsBinsRateParam c δ) ≤ Real.exp (-c) := by
        rw [Real.exp_le_exp, neg_div]
        linarith [(le_div_iff₀ hr_pos).mpr (mul_le_of_le_one_right hc_pos.le hr_Ioc.2)]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)))
          (by linarith)) hc_pos.le
    · filter_upwards [hc0] with c ⟨hc_pos, hδc⟩
      have hr_Ioc := ballsBinsRateParam_mem_Ioc hc_pos hδ.1 hδc
      have hr_pos : 0 < ballsBinsRateParam c δ := hδ.1.trans hr_Ioc.1
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le
        (Real.log_nonpos (div_nonneg hδ.1.le hr_pos.le) ((div_le_one hr_pos).mpr hr_Ioc.1.le))
  have hent_lim : Tendsto
      (fun c : ℝ ↦ ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun c : ℝ ↦ δ / ballsBinsRateParam c δ) atTop (𝓝 1) :=
      div_self hδ.1.ne' ▸ Filter.Tendsto.div (tendsto_const_nhds (x := δ)) hr_lim hδ.1.ne'
    simpa [Real.binEntropy_one] using
      hr_lim.mul (Real.binEntropy_continuous.continuousAt.tendsto.comp hdiv)
  refine (by simpa using (hclog_lim.sub tendsto_const_nhds).add hent_lim :
    Tendsto (fun c : ℝ ↦ c * Real.log (δ / ballsBinsRateParam c δ) - Real.binEntropy δ +
      ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ))
      atTop (𝓝 (-Real.binEntropy δ))).congr' ?_
  filter_upwards [hc0] with c ⟨hc_pos, hδc⟩
  have hr_pos : 0 < ballsBinsRateParam c δ :=
    hδ.1.trans (ballsBinsRateParam_mem_Ioc hc_pos hδ.1 hδc).1
  rw [ballsBinsRate_of_le hδc, Real.log_div hδ.1.ne' hr_pos.ne',
    Real.log_div one_ne_zero hδ.1.ne', Real.log_one]; ring

/-- Big-O corollary of the large-load regime: for fixed `δ ∈ Set.Ioo 0 1`,
`ballsBinsRate c δ - c * Real.log (1 / δ) = O(1)` as `c → ∞`. -/
theorem isBigO_ballsBinsRate_sub_large_load {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun c : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (tendsto_ballsBinsRate_sub_large_load hδ).isBigO_one ℝ

/-- Low-occupancy limiting regime: for fixed `0 < c`, as `δ → 0⁺`,
`ballsBinsRate c δ - c * Real.log (1 / δ) → 0`. -/
theorem tendsto_ballsBinsRate_sub_low_occ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hthr_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hdom : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 - Real.exp (-c) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hthr_pos)]
      with δ hδ0 hδt using ⟨hδ0, hδt.le⟩
  have hr_lim : Tendsto (fun δ : ℝ ↦ ballsBinsRateParam c δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set x₀ : ℝ := min 1 (ε / 2)
    have hx₀_pos : 0 < x₀ := lt_min one_pos (half_pos hε)
    have hocc_pos : 0 < ballsBinsOccEq c x₀ := by
      rw [ballsBinsOccEq_def]
      exact mul_pos hx₀_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
        (neg_lt_zero.mpr hc) hx₀_pos)))
    refine ⟨min (1 - Real.exp (-c)) (ballsBinsOccEq c x₀), lt_min hthr_pos hocc_pos,
      fun δ hδ0 hdist ↦ ?_⟩
    rw [Set.mem_Ioi] at hδ0
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hdist
    have hδt : δ ≤ 1 - Real.exp (-c) := (lt_of_lt_of_le hdist (min_le_left _ _)).le
    have hr_pos : 0 < ballsBinsRateParam c δ :=
      hδ0.trans (ballsBinsRateParam_mem_Ioc hc hδ0 hδt).1
    have hr_lt_x0 : ballsBinsRateParam c δ < x₀ := by
      by_contra hge; push Not at hge
      have hmono := (strictMonoOn_ballsBinsOccEq hc).monotoneOn hx₀_pos hr_pos hge
      rw [ballsBinsOccEq_ballsBinsRateParam hc hδ0 hδt] at hmono
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt_x0.trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
  have hr_pos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < ballsBinsRateParam c δ := by
    filter_upwards [hdom] with δ ⟨hδ0, hδt⟩
    exact hδ0.trans (ballsBinsRateParam_mem_Ioc hc hδ0 hδt).1
  have hcr_atTop : Tendsto (fun δ : ℝ ↦ c / ballsBinsRateParam c δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim hr_pos_ev)).const_mul_atTop
      hc
  have hratio_lim : Tendsto (fun δ : ℝ ↦ δ / ballsBinsRateParam c δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hexp0 : Tendsto (fun δ : ℝ ↦ 1 - Real.exp (-(c / ballsBinsRateParam c δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hcr_atTop))
    refine hexp0.congr' ?_
    filter_upwards [hdom] with δ ⟨hδ0, hδt⟩
    rw [← neg_div]; exact ballsBinsRateParam_spec hc hδ0 hδt
  have hclog_lim : Tendsto (fun δ : ℝ ↦ c * Real.log (δ / ballsBinsRateParam c δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.log_one] using (hratio_lim.log one_ne_zero).const_mul c
  have hent1_lim : Tendsto Real.binEntropy (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto Real.binEntropy (𝓝 (0 : ℝ)) (𝓝 (Real.binEntropy 0)) :=
      Real.binEntropy_continuous.continuousAt.tendsto
    rw [Real.binEntropy_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hent2_lim : Tendsto
      (fun δ : ℝ ↦ ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.binEntropy_one] using
      hr_lim.mul (Real.binEntropy_continuous.continuousAt.tendsto.comp hratio_lim)
  refine (by simpa using (hclog_lim.sub hent1_lim).add hent2_lim :
    Tendsto (fun δ : ℝ ↦ c * Real.log (δ / ballsBinsRateParam c δ) - Real.binEntropy δ +
      ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0)).congr' ?_
  filter_upwards [hdom] with δ ⟨hδ0, hδt⟩
  have hr_pos : 0 < ballsBinsRateParam c δ :=
    hδ0.trans (ballsBinsRateParam_mem_Ioc hc hδ0 hδt).1
  rw [ballsBinsRate_of_le hδt, Real.log_div hδ0.ne' hr_pos.ne',
    Real.log_div one_ne_zero hδ0.ne', Real.log_one]; ring

/-- In the low-occupancy limit `δ → 0⁺`, `ballsBinsRate c δ` diverges to `+∞` for every `0 < c`. -/
theorem tendsto_ballsBinsRate_atTop_low_occ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ ballsBinsRate c δ) (𝓝[>] (0 : ℝ)) atTop := by
  have hinv : Tendsto (fun δ : ℝ ↦ 1 / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact (Filter.Tendsto.atTop_add ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc)
    (tendsto_ballsBinsRate_sub_low_occ hc)).congr fun _ ↦ by
      dsimp only [Function.comp_apply]; ring

end Regimes

/-! ### 4. Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness: at `c = 1` and `δ = 1 / 2`, we lie strictly below the threshold
`1 - Real.exp (-1)` and `0 < ballsBinsRate 1 (1 / 2)`. -/
theorem ballsBinsRate_one_half_pos :
    (1 / 2 : ℝ) < 1 - Real.exp (-1) ∧ 0 < ballsBinsRate 1 (1 / 2) := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) he]
  exact ⟨hlt, (ballsBinsRate_pos_iff one_pos ⟨by norm_num, by norm_num⟩).mpr hlt⟩

end Witness

end ProbabilityTheory
