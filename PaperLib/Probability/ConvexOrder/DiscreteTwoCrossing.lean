module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Moments.DenjoyCarleman

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Discrete Two-Crossing and Log-Convex Ratio Criteria for Convex Order on `ℕ`

This module develops discrete two-crossing and log-convex likelihood-ratio criteria for convex
stochastic orders on Borel probability measures supported on `ℕ` (pushed forward along
`(Nat.cast : ℕ → ℝ)`):

1. **Log-convex sequences on `ℕ`**: consecutive ratio monotonicity
   (`ProbabilityTheory.IsLogConvexSeq.div_le_div`), order-convexity of sublevel sets
   `{m : ℕ | r m < 1}` (`ProbabilityTheory.orderConvex_lt_one_of_isLogConvexSeq`), and existence
   of a `(+, -, +)` two-crossing pair `a ≤ b` for equal-mass, equal-mean positive sequences with
   log-convex ratio (`ProbabilityTheory.exists_two_crossing_of_isLogConvexSeq`).
2. **Discrete two-crossing convex-order criteria**: for probability measures `μ, ν : Measure ℕ`
   with finite equal means and `(+, -, +)` mass-difference sign pattern across `a, b : ℕ`, the
   pushforwards `μ.map (Nat.cast : ℕ → ℝ)` and `ν.map (Nat.cast : ℕ → ℝ)` satisfy
   `IsCallConvexOrder`, `ConvexOrder`, and `IsConvexOrderLe`.
3. **Log-convex likelihood-ratio convex-order criteria**: for strictly positive probability measures
   `μ, ν : Measure ℕ` with equal finite means and log-convex ratio `m ↦ ν.real {m} / μ.real {m}`,
   `μ.map (Nat.cast : ℕ → ℝ)` precedes `ν.map (Nat.cast : ℕ → ℝ)` in `IsCallConvexOrder`,
   `ConvexOrder`, and `IsConvexOrderLe`.
4. **Concrete discrete witnesses**: finite-support (`δ₁` vs `½ δ₀ + ½ δ₂`) and infinite-support
   strictly positive (`NB(2, 2/3)` vs `Geom(1/2)`) witnesses establishing strictness, non-vacuity,
   and non-reversibility.

## Main declarations

* `ProbabilityTheory.IsLogConvexSeq.div_le_div`: monotonicity of consecutive ratios for positive
  log-convex sequences on `ℕ`.
* `ProbabilityTheory.orderConvex_lt_one_of_isLogConvexSeq`: order-convexity of the sublevel set
  `{m : ℕ | r m < 1}` for a strictly positive log-convex sequence `r : ℕ → ℝ`.
* `ProbabilityTheory.exists_two_crossing_of_isLogConvexSeq`: existence of a two-crossing index pair
  `a ≤ b` for equal-mass, equal-mean positive sequences with log-convex ratio.
* `ProbabilityTheory.isCallConvexOrder_map_natCast_of_two_crossing`,
  `ProbabilityTheory.convexOrder_map_natCast_of_two_crossing`,
  `ProbabilityTheory.isConvexOrderLe_map_natCast_of_two_crossing`: discrete two-crossing criteria
  for convex orders on `ℕ`.
* `ProbabilityTheory.isCallConvexOrder_map_natCast_of_logConvex_ratio`,
  `ProbabilityTheory.convexOrder_map_natCast_of_logConvex_ratio`,
  `ProbabilityTheory.isConvexOrderLe_map_natCast_of_logConvex_ratio`: log-convex likelihood-ratio
  criteria for convex orders on `ℕ`.
* `ProbabilityTheory.convexOrder_map_natCast_dirac_one_two_point`,
  `ProbabilityTheory.not_convexOrder_map_natCast_two_point_dirac_one`,
  `ProbabilityTheory.exists_ne_convexOrder_map_natCast_logConvex_ratio`,
  `ProbabilityTheory.exists_not_convexOrder_map_natCast_rev`: concrete positive and negative
  discrete convex-order witnesses.

## References

* Madison Carlton, Ross McVinish, *Lorenz and convex ordering of parasite burden distributions
  with density-dependent deaths*, arXiv:2607.21931 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Log-convex sequences on `ℕ` and two-crossing extraction -/

section LogConvexSeq

/-- For a strictly positive log-convex sequence `r : ℕ → ℝ`, consecutive ratios
`m ↦ r (m + 1) / r m` are monotone nondecreasing. -/
theorem IsLogConvexSeq.div_le_div {r : ℕ → ℝ} (hr : IsLogConvexSeq r)
    (hpos : ∀ m, 0 < r m) {m n : ℕ} (hmn : m ≤ n) :
    r (m + 1) / r m ≤ r (n + 1) / r n := by
  have hmono : Monotone (fun k : ℕ ↦ r (k + 1) / r k) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [div_le_div_iff₀ (hpos k) (hpos (k + 1))]
    simpa only [sq, mul_comm] using hr.2 k
  exact hmono hmn

private lemma lt_succ_of_lt_of_isLogConvexSeq {r : ℕ → ℝ} (hr : IsLogConvexSeq r)
    (hpos : ∀ m, 0 < r m) : ∀ {u v : ℕ}, u < v → r u < r v → r (v - 1) < r v := by
  intro u v huv hur
  induction v with
  | zero => exact absurd huv (Nat.not_lt_zero u)
  | succ w ih =>
    simp only [Nat.succ_sub_one]
    rcases Nat.lt_succ_iff_lt_or_eq.mp huv with huw | rfl
    · by_cases hww : r w < r (w + 1)
      · exact hww
      · push Not at hww
        have hprev : r (w - 1) < r w := ih huw (hur.trans_le hww)
        have hw1 : 1 ≤ w := by omega
        have hrat := hr.div_le_div hpos (Nat.sub_le w 1)
        rw [Nat.sub_add_cancel hw1] at hrat
        have h1 : 1 < r w / r (w - 1) := (one_lt_div (hpos (w - 1))).mpr hprev
        have h2 : 1 < r (w + 1) / r w := h1.trans_le hrat
        exact False.elim (hww.not_gt ((one_lt_div (hpos w)).mp h2))
    · exact hur

private lemma le_of_lt_succ_of_isLogConvexSeq {r : ℕ → ℝ} (hr : IsLogConvexSeq r)
    (hpos : ∀ m, 0 < r m) {w : ℕ} (hw : r w < r (w + 1)) :
    ∀ {z : ℕ}, w ≤ z → r w ≤ r z := by
  intro z hwz
  induction z with
  | zero =>
    obtain rfl : w = 0 := Nat.le_zero.mp hwz
    exact le_rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hwz with hwt | rfl
    · have hrat := hr.div_le_div hpos hwt
      have h1 : 1 < r (w + 1) / r w := (one_lt_div (hpos w)).mpr hw
      have h2 : r t < r (t + 1) := (one_lt_div (hpos t)).mp (h1.trans_le hrat)
      exact (ih hwt).trans h2.le
    · exact le_rfl

/-- For a strictly positive log-convex sequence `r : ℕ → ℝ`, the sublevel set
`{m : ℕ | r m < 1}` is order-convex: if `i ≤ j ≤ k` with `r i < 1` and `r k < 1`, then
`r j < 1`. -/
theorem orderConvex_lt_one_of_isLogConvexSeq {r : ℕ → ℝ} (hr : IsLogConvexSeq r)
    (hpos : ∀ m, 0 < r m) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : r i < 1) (hk : r k < 1) : r j < 1 := by
  by_contra! hj
  have hij_lt : i < j := lt_of_le_of_ne hij (fun h ↦ by subst h; linarith)
  have hj1 : 1 ≤ j := by omega
  have hstep : r (j - 1) < r j :=
    lt_succ_of_lt_of_isLogConvexSeq hr hpos hij_lt (hi.trans_le hj)
  have hj_lt_succ : r j < r (j + 1) := by
    have hrat := hr.div_le_div hpos (Nat.sub_le j 1)
    rw [Nat.sub_add_cancel hj1] at hrat
    exact (one_lt_div (hpos j)).mp (((one_lt_div (hpos (j - 1))).mpr hstep).trans_le hrat)
  have hrjk : r j ≤ r k := le_of_lt_succ_of_isLogConvexSeq hr hpos hj_lt_succ hjk
  linarith

/-- **Two-crossing extraction for log-convex ratios**: if two strictly positive summable
sequences `p, q : ℕ → ℝ` have equal total mass, equal finite first moments, and log-convex ratio
`m ↦ q m / p m`, then there exist `a ≤ b` in `ℕ` such that `p m ≤ q m` for `m < a`,
`q m ≤ p m` for `a ≤ m < b`, and `p m ≤ q m` for `b ≤ m`. -/
theorem exists_two_crossing_of_isLogConvexSeq {p q : ℕ → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hq_pos : ∀ m, 0 < q m)
    (hp_sum : Summable p) (hq_sum : Summable q) (hsum_eq : ∑' m, p m = ∑' m, q m)
    (hp_mean : Summable (fun m : ℕ ↦ (m : ℝ) * p m))
    (hq_mean : Summable (fun m : ℕ ↦ (m : ℝ) * q m))
    (hmean_eq : ∑' m : ℕ, (m : ℝ) * p m = ∑' m : ℕ, (m : ℝ) * q m)
    (hlog : IsLogConvexSeq (fun m ↦ q m / p m)) :
    ∃ a b : ℕ, a ≤ b ∧ (∀ m < a, p m ≤ q m) ∧ (∀ m, a ≤ m → m < b → q m ≤ p m) ∧
      (∀ m, b ≤ m → p m ≤ q m) := by
  have hr_pos : ∀ m, 0 < q m / p m := fun m ↦ div_pos (hq_pos m) (hp_pos m)
  have hconv : ∀ {i j k : ℕ}, i ≤ j → j ≤ k → q i < p i → q k < p k → q j < p j :=
    fun hij hjk hi hk ↦ (div_lt_one (hp_pos _)).mp
      (orderConvex_lt_one_of_isLogConvexSeq hlog hr_pos hij hjk
        ((div_lt_one (hp_pos _)).mpr hi) ((div_lt_one (hp_pos _)).mpr hk))
  classical
  by_cases hS : ∃ m : ℕ, q m < p m
  · let a : ℕ := Nat.find hS
    have ha : q a < p a := Nat.find_spec hS
    have ha_min : ∀ m < a, p m ≤ q m := fun m hm ↦ not_lt.mp (Nat.find_min hS hm)
    have hbdd : ∃ N : ℕ, ∀ m : ℕ, q m < p m → m ≤ N := by
      by_contra! h_unbdd
      let g : ℕ → ℝ := fun m ↦ ((a : ℝ) - m) * (q m - p m)
      have hg_eq : g = fun m ↦ (a : ℝ) * (q m - p m) - ((m : ℝ) * q m - (m : ℝ) * p m) := by
        ext m; dsimp only [g]; ring
      have hg_sum : Summable g := by
        rw [hg_eq]
        exact ((hq_sum.sub hp_sum).mul_left (a : ℝ)).sub (hq_mean.sub hp_mean)
      have hg_tsum : ∑' m, g m = 0 := by
        rw [hg_eq, ((hq_sum.sub hp_sum).mul_left (a : ℝ)).tsum_sub (hq_mean.sub hp_mean),
          (hq_sum.sub hp_sum).tsum_mul_left (a : ℝ), hq_sum.tsum_sub hp_sum,
          hq_mean.tsum_sub hp_mean, hsum_eq, hmean_eq, sub_self, mul_zero, sub_self, sub_zero]
      have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
        rcases lt_or_ge m a with hma | ham
        · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hma.le)) (sub_nonneg.mpr (ha_min m hma))
        · obtain ⟨k, hk, hmk⟩ := h_unbdd m
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr ham))
            (sub_nonpos.mpr (hconv ham hmk.le ha hk).le)
      obtain ⟨k, hk, hak⟩ := h_unbdd (a + 1)
      have ha1 : q (a + 1) < p (a + 1) := hconv (Nat.le_succ a) hak.le ha hk
      have hg_pos : 0 < g (a + 1) := by dsimp only [g]; push_cast; linarith
      have hle : g (a + 1) ≤ ∑' m, g m := hg_sum.le_tsum (a + 1) (fun m _ ↦ hg_nn m)
      linarith
    obtain ⟨N, hN⟩ := hbdd
    let F : Finset ℕ := (Finset.range (N + 1)).filter (fun m ↦ q m < p m)
    have haF : a ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN a ha)), ha⟩
    let M : ℕ := F.max' ⟨a, haF⟩
    have hM : q M < p M := (Finset.mem_filter.mp (Finset.max'_mem F ⟨a, haF⟩)).2
    have haM : a ≤ M := Finset.le_max' F a haF
    have hM_max : ∀ m : ℕ, q m < p m → m ≤ M := fun m hm ↦
      Finset.le_max' F m
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN m hm)), hm⟩)
    refine ⟨a, M + 1, Nat.le_succ_of_le haM, ha_min, fun m ham hmM ↦ ?_, fun m hmM ↦ ?_⟩
    · exact (hconv ham (Nat.lt_succ_iff.mp hmM) ha hM).le
    · by_contra! hm
      exact absurd (hM_max m hm) (not_le.mpr (Nat.lt_of_succ_le hmM))
  · push Not at hS
    exact ⟨0, 0, le_rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m),
      fun m h0m hm0 ↦ absurd (h0m.trans_lt hm0) (lt_irrefl 0), fun m _ ↦ hS m⟩

end LogConvexSeq

/-! ### Discrete two-crossing and log-convex ratio criteria for convex order on `ℕ` -/

section DiscreteConvexOrder

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun m : ℕ ↦ μ.real {m}) := by
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff (fun m ↦ measure_ne_top μ {m})] at hint
  simpa only [measureReal_def, norm_one, mul_one] using hint

private lemma tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' m : ℕ, μ.real {m} = 1 := by
  have h := integral_countable (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ)
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h.symm

private lemma integrable_map_natCast_iff {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) :
    Integrable f (μ.map (Nat.cast : ℕ → ℝ)) ↔
      Summable (fun m : ℕ ↦ μ.real {m} * ‖f (m : ℝ)‖) := by
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  rw [integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable]
  nth_rw 1 [← Measure.sum_smul_dirac μ]
  rw [integrable_sum_dirac_iff (fun m ↦ measure_ne_top μ {m})]
  simp only [Function.comp_apply, measureReal_def]

private lemma integrable_id_map_natCast {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m})) :
    Integrable id (μ.map (Nat.cast : ℕ → ℝ)) := by
  rw [integrable_map_natCast_iff continuous_id]
  exact hμ.congr fun m ↦ by simp only [id_eq, Real.norm_of_nonneg (Nat.cast_nonneg m), mul_comm]

private lemma integral_map_natCast {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_sum : Summable (fun m : ℕ ↦ μ.real {m} * ‖f (m : ℝ)‖)) :
    ∫ x, f x ∂(μ.map (Nat.cast : ℕ → ℝ)) = ∑' m : ℕ, μ.real {m} * f (m : ℝ) := by
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hint : Integrable (fun m : ℕ ↦ f (m : ℝ)) μ :=
    (integrable_map_measure hf_cont.aestronglyMeasurable hmeas.aemeasurable).mp
      ((integrable_map_natCast_iff hf_cont).mpr hf_sum)
  rw [integral_map hmeas.aemeasurable hf_cont.aestronglyMeasurable, integral_countable hint]
  simp only [smul_eq_mul]

private lemma integral_id_map_natCast {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m})) :
    ∫ x, x ∂(μ.map (Nat.cast : ℕ → ℝ)) = ∑' m : ℕ, (m : ℝ) * μ.real {m} := by
  have hsum : Summable (fun m : ℕ ↦ μ.real {m} * ‖(m : ℝ)‖) :=
    hμ.congr fun m ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg m), mul_comm]
  rw [integral_map_natCast (f := fun x : ℝ ↦ x) continuous_id hsum]
  exact tsum_congr fun m ↦ mul_comm _ _

private lemma summable_mul_callPayoff {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m})) (K : ℝ) :
    Summable (fun m : ℕ ↦ μ.real {m} * callPayoff K (m : ℝ)) := by
  have hcall := (integrable_map_natCast_iff (lipschitzWith_one_callPayoff_right K).continuous).mp
    (integrable_callPayoff_of_integrable_id (integrable_id_map_natCast hμ) K)
  exact hcall.congr fun m ↦ by rw [Real.norm_of_nonneg (callPayoff_nonneg K m)]

private lemma callPriceMeasure_map_natCast {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m})) (K : ℝ) :
    callPriceMeasure (μ.map (Nat.cast : ℕ → ℝ)) K =
      ∑' m : ℕ, μ.real {m} * callPayoff K (m : ℝ) := by
  have hcall := (integrable_map_natCast_iff (lipschitzWith_one_callPayoff_right K).continuous).mp
    (integrable_callPayoff_of_integrable_id (integrable_id_map_natCast hμ) K)
  rw [callPriceMeasure_apply,
    integral_map_natCast (lipschitzWith_one_callPayoff_right K).continuous hcall]

/-- **Discrete two-crossing criterion for call-option convex order**: if probability measures
`μ, ν : Measure ℕ` have equal finite means and `ν.real {m} - μ.real {m}` changes sign with
pattern `(+, -, +)` across `a, b : ℕ` (that is, `μ.real {m} ≤ ν.real {m}` for `m < a`,
`ν.real {m} ≤ μ.real {m}` for `a ≤ m < b`, and `μ.real {m} ≤ ν.real {m}` for `b ≤ m`), then
`IsCallConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`. -/
theorem isCallConvexOrder_map_natCast_of_two_crossing {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    {a b : ℕ}
    (hleft : ∀ m < a, μ.real {m} ≤ ν.real {m})
    (hmid : ∀ m, a ≤ m → m < b → ν.real {m} ≤ μ.real {m})
    (hright : ∀ m, b ≤ m → μ.real {m} ≤ ν.real {m}) :
    IsCallConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  rw [isCallConvexOrder_iff]
  have hμ_id : Integrable id (μ.map (Nat.cast : ℕ → ℝ)) := integrable_id_map_natCast hμ_mean
  have hν_id : Integrable id (ν.map (Nat.cast : ℕ → ℝ)) := integrable_id_map_natCast hν_mean
  have hmean_map :
      ∫ x, x ∂(μ.map (Nat.cast : ℕ → ℝ)) = ∫ x, x ∂(ν.map (Nat.cast : ℕ → ℝ)) := by
    rw [integral_id_map_natCast hμ_mean, integral_id_map_natCast hν_mean, hmean]
  refine ⟨hμ_id, hν_id, hmean_map, fun K ↦ ?_⟩
  let p : ℕ → ℝ := fun m ↦ μ.real {m}
  let q : ℕ → ℝ := fun m ↦ ν.real {m}
  have hp_sum : Summable p := summable_measureReal_singleton μ
  have hq_sum : Summable q := summable_measureReal_singleton ν
  have hsum_eq : ∑' m, p m = ∑' m, q m := by
    rw [tsum_measureReal_singleton μ, tsum_measureReal_singleton ν]
  have hcall_p : Summable (fun m : ℕ ↦ p m * callPayoff K (m : ℝ)) :=
    summable_mul_callPayoff hμ_mean K
  have hcall_q : Summable (fun m : ℕ ↦ q m * callPayoff K (m : ℝ)) :=
    summable_mul_callPayoff hν_mean K
  have hsub_affine : ∀ c₀ c₁ : ℝ,
      callPriceMeasure (ν.map (Nat.cast : ℕ → ℝ)) K -
          callPriceMeasure (μ.map (Nat.cast : ℕ → ℝ)) K =
        ∑' m : ℕ, (callPayoff K (m : ℝ) - (c₀ + c₁ * (m : ℝ))) * (q m - p m) := by
    intro c₀ c₁
    rw [callPriceMeasure_map_natCast hν_mean K, callPriceMeasure_map_natCast hμ_mean K]
    have h1 : Summable (fun m : ℕ ↦ q m * callPayoff K (m : ℝ) - p m * callPayoff K (m : ℝ)) :=
      hcall_q.sub hcall_p
    have h2 : Summable (fun m : ℕ ↦
        c₀ * (q m - p m) + c₁ * ((m : ℝ) * q m - (m : ℝ) * p m)) :=
      ((hq_sum.sub hp_sum).mul_left c₀).add ((hν_mean.sub hμ_mean).mul_left c₁)
    have heq : (fun m : ℕ ↦ (callPayoff K (m : ℝ) - (c₀ + c₁ * (m : ℝ))) * (q m - p m)) =
        fun m : ℕ ↦ (q m * callPayoff K (m : ℝ) - p m * callPayoff K (m : ℝ)) -
          (c₀ * (q m - p m) + c₁ * ((m : ℝ) * q m - (m : ℝ) * p m)) := by
      ext m; ring
    rw [heq, h1.tsum_sub h2, hcall_q.tsum_sub hcall_p,
      ((hq_sum.sub hp_sum).mul_left c₀).tsum_add ((hν_mean.sub hμ_mean).mul_left c₁),
      (hq_sum.sub hp_sum).tsum_mul_left c₀, (hν_mean.sub hμ_mean).tsum_mul_left c₁,
      hq_sum.tsum_sub hp_sum, hν_mean.tsum_sub hμ_mean,
      hsum_eq, hmean, sub_self, sub_self, mul_zero, mul_zero, add_zero, sub_zero]
  suffices hexists : ∃ c₀ c₁ : ℝ,
      ∀ m : ℕ, 0 ≤ (callPayoff K (m : ℝ) - (c₀ + c₁ * (m : ℝ))) * (q m - p m) by
    obtain ⟨c₀, c₁, hnn⟩ := hexists
    have hle : 0 ≤ callPriceMeasure (ν.map (Nat.cast : ℕ → ℝ)) K -
        callPriceMeasure (μ.map (Nat.cast : ℕ → ℝ)) K := by
      rw [hsub_affine c₀ c₁]
      exact tsum_nonneg hnn
    linarith
  by_cases hKb : (b : ℝ) ≤ K
  · refine ⟨0, 0, fun m ↦ ?_⟩
    rcases le_or_gt (m : ℝ) K with hmK | hKm
    · simp only [callPayoff_of_le hmK, zero_mul, add_zero, sub_self, le_rfl]
    · have hbm : b ≤ m := Nat.cast_le.mp (hKb.trans hKm.le)
      simp only [zero_add, zero_mul, sub_zero]
      exact mul_nonneg (callPayoff_nonneg K m) (sub_nonneg.mpr (hright m hbm))
  · push Not at hKb
    by_cases hKa : K ≤ (a : ℝ)
    · refine ⟨-K, 1, fun m ↦ ?_⟩
      rcases lt_or_ge (m : ℝ) K with hmK | hKm
      · have hma : m < a := Nat.cast_lt.mp (hmK.trans_le hKa)
        rw [callPayoff_of_le hmK.le]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (hleft m hma))
      · rw [callPayoff_of_ge hKm, show (m : ℝ) - K - (-K + 1 * m) = 0 by ring, zero_mul]
    · push Not at hKa
      have hba : (0 : ℝ) < (b : ℝ) - a := by linarith
      let lam : ℝ := ((b : ℝ) - K) / ((b : ℝ) - a)
      have hlam : 0 < lam := div_pos (by linarith) hba
      have h1mlam : 0 < 1 - lam := by
        rw [show 1 - lam = (K - a) / ((b : ℝ) - a) by dsimp only [lam]; field_simp; ring]
        exact div_pos (by linarith) hba
      refine ⟨-(lam * a), lam, fun m ↦ ?_⟩
      have hsec : (m : ℝ) - K - (-(lam * a) + lam * m) = (1 - lam) * ((m : ℝ) - b) := by
        dsimp only [lam]; field_simp; ring
      rcases lt_or_ge m a with hma | ham
      · have hmK : (m : ℝ) ≤ K := (Nat.cast_lt.mpr hma).le.trans hKa.le
        rw [callPayoff_of_le hmK,
          show 0 - (-(lam * a) + lam * m) = lam * ((a : ℝ) - m) by ring]
        exact mul_nonneg
          (mul_nonneg hlam.le (sub_nonneg.mpr (Nat.cast_le.mpr hma.le)))
          (sub_nonneg.mpr (hleft m hma))
      · rcases lt_or_ge m b with hmb | hbm
        · have hnp : callPayoff K (m : ℝ) - (-(lam * a) + lam * m) ≤ 0 := by
            rcases le_or_gt (m : ℝ) K with hmK | hKm
            · rw [callPayoff_of_le hmK,
                show 0 - (-(lam * a) + lam * m) = -(lam * ((m : ℝ) - a)) by ring]
              exact neg_nonpos.mpr (mul_nonneg hlam.le (sub_nonneg.mpr (Nat.cast_le.mpr ham)))
            · rw [callPayoff_of_ge hKm.le, hsec]
              exact mul_nonpos_of_nonneg_of_nonpos h1mlam.le
                (sub_nonpos.mpr (Nat.cast_le.mpr hmb.le))
          exact mul_nonneg_of_nonpos_of_nonpos hnp (sub_nonpos.mpr (hmid m ham hmb))
        · have hKm : K ≤ (m : ℝ) := hKb.le.trans (Nat.cast_le.mpr hbm)
          rw [callPayoff_of_ge hKm, hsec]
          exact mul_nonneg
            (mul_nonneg h1mlam.le (sub_nonneg.mpr (Nat.cast_le.mpr hbm)))
            (sub_nonneg.mpr (hright m hbm))

/-- **Discrete two-crossing criterion for `ConvexOrder`**: under the hypotheses of
`ProbabilityTheory.isCallConvexOrder_map_natCast_of_two_crossing`,
`ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))` holds. -/
theorem convexOrder_map_natCast_of_two_crossing {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    {a b : ℕ}
    (hleft : ∀ m < a, μ.real {m} ≤ ν.real {m})
    (hmid : ∀ m, a ≤ m → m < b → ν.real {m} ≤ μ.real {m})
    (hright : ∀ m, b ≤ m → μ.real {m} ≤ ν.real {m}) :
    ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) :=
  (isCallConvexOrder_map_natCast_of_two_crossing hμ_mean hν_mean hmean
    hleft hmid hright).convexOrder

/-- **Discrete two-crossing criterion for `IsConvexOrderLe`**: under the hypotheses of
`ProbabilityTheory.isCallConvexOrder_map_natCast_of_two_crossing`,
`IsConvexOrderLe (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))` holds. -/
theorem isConvexOrderLe_map_natCast_of_two_crossing {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    {a b : ℕ}
    (hleft : ∀ m < a, μ.real {m} ≤ ν.real {m})
    (hmid : ∀ m, a ≤ m → m < b → ν.real {m} ≤ μ.real {m})
    (hright : ∀ m, b ≤ m → μ.real {m} ≤ ν.real {m}) :
    IsConvexOrderLe (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) :=
  (isCallConvexOrder_map_natCast_of_two_crossing hμ_mean hν_mean hmean
    hleft hmid hright).isConvexOrderLe

/-- **Log-convex likelihood-ratio criterion for call-option convex order on `ℕ`**: if strictly
positive probability measures `μ, ν : Measure ℕ` have equal finite means and log-convex ratio
`m ↦ ν.real {m} / μ.real {m}`, then
`IsCallConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`. -/
theorem isCallConvexOrder_map_natCast_of_logConvex_ratio {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ m : ℕ, 0 < μ.real {m}) (hν_pos : ∀ m : ℕ, 0 < ν.real {m})
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    (hlog : IsLogConvexSeq (fun m ↦ ν.real {m} / μ.real {m})) :
    IsCallConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  obtain ⟨a, b, _, hleft, hmid, hright⟩ := exists_two_crossing_of_isLogConvexSeq
    hμ_pos hν_pos (summable_measureReal_singleton μ) (summable_measureReal_singleton ν)
    (by rw [tsum_measureReal_singleton μ, tsum_measureReal_singleton ν])
    hμ_mean hν_mean hmean hlog
  exact isCallConvexOrder_map_natCast_of_two_crossing hμ_mean hν_mean hmean hleft hmid hright

/-- **Log-convex likelihood-ratio criterion for `ConvexOrder` on `ℕ`**: if strictly positive
probability measures `μ, ν : Measure ℕ` have equal finite means and log-convex ratio
`m ↦ ν.real {m} / μ.real {m}`, then
`ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`. -/
theorem convexOrder_map_natCast_of_logConvex_ratio {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ m : ℕ, 0 < μ.real {m}) (hν_pos : ∀ m : ℕ, 0 < ν.real {m})
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    (hlog : IsLogConvexSeq (fun m ↦ ν.real {m} / μ.real {m})) :
    ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) :=
  (isCallConvexOrder_map_natCast_of_logConvex_ratio hμ_pos hν_pos
    hμ_mean hν_mean hmean hlog).convexOrder

/-- **Log-convex likelihood-ratio criterion for `IsConvexOrderLe` on `ℕ`**: if strictly positive
probability measures `μ, ν : Measure ℕ` have equal finite means and log-convex ratio
`m ↦ ν.real {m} / μ.real {m}`, then
`IsConvexOrderLe (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`. -/
theorem isConvexOrderLe_map_natCast_of_logConvex_ratio {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ m : ℕ, 0 < μ.real {m}) (hν_pos : ∀ m : ℕ, 0 < ν.real {m})
    (hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {m}))
    (hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * ν.real {m}))
    (hmean : ∑' m : ℕ, (m : ℝ) * μ.real {m} = ∑' m : ℕ, (m : ℝ) * ν.real {m})
    (hlog : IsLogConvexSeq (fun m ↦ ν.real {m} / μ.real {m})) :
    IsConvexOrderLe (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) :=
  (isCallConvexOrder_map_natCast_of_logConvex_ratio hμ_pos hν_pos
    hμ_mean hν_mean hmean hlog).isConvexOrderLe

end DiscreteConvexOrder

/-! ### Non-vacuity, strictness, and non-reversibility witnesses on `ℕ` -/

section Witnesses

private noncomputable def twoPointNatLaw : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private lemma isProbabilityMeasure_twoPointNatLaw : IsProbabilityMeasure twoPointNatLaw := by
  refine ⟨?_⟩
  simp [twoPointNatLaw, ENNReal.inv_two_add_inv_two]

private lemma twoPointNatLaw_real_singleton (m : ℕ) :
    twoPointNatLaw.real {m} =
      (if m = 0 then (1 / 2 : ℝ) else 0) + (if m = 2 then (1 / 2 : ℝ) else 0) := by
  rw [measureReal_def, twoPointNatLaw, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton m),
    Measure.dirac_apply' _ (measurableSet_singleton m), smul_eq_mul, smul_eq_mul]
  by_cases hm0 : m = 0 <;> by_cases hm2 : m = 2 <;> simp [hm0, hm2]

private lemma dirac_nat_real_singleton (k m : ℕ) :
    (Measure.dirac k).real {m} = if m = k then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton m)]
  by_cases h : m = k <;> simp [h]

/-- **Positive discrete two-crossing witness**: `Measure.dirac (1 : ℕ)` precedes the symmetric
two-point law `(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 2` in `ConvexOrder` after
pushforward along `(Nat.cast : ℕ → ℝ)`. -/
theorem convexOrder_map_natCast_dirac_one_two_point :
    ConvexOrder ((Measure.dirac (1 : ℕ)).map (Nat.cast : ℕ → ℝ))
      (((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac 2).map (Nat.cast : ℕ → ℝ)) := by
  have hν_prob : IsProbabilityMeasure twoPointNatLaw := isProbabilityMeasure_twoPointNatLaw
  change ConvexOrder ((Measure.dirac (1 : ℕ)).map (Nat.cast : ℕ → ℝ))
    (twoPointNatLaw.map (Nat.cast : ℕ → ℝ))
  have hμ_supp : ∀ m : ℕ, m ∉ ({1} : Finset ℕ) →
      (m : ℝ) * (Measure.dirac (1 : ℕ)).real {m} = 0 := by
    intro m hm
    rw [Finset.mem_singleton] at hm
    rw [dirac_nat_real_singleton, ite_eq_right hm, mul_zero]
  have hν_supp : ∀ m : ℕ, m ∉ ({0, 2} : Finset ℕ) →
      (m : ℝ) * twoPointNatLaw.real {m} = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [twoPointNatLaw_real_singleton, ite_eq_right hm.1, ite_eq_right hm.2, add_zero, mul_zero]
  have hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * (Measure.dirac (1 : ℕ)).real {m}) :=
    summable_of_ne_finset_zero hμ_supp
  have hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * twoPointNatLaw.real {m}) :=
    summable_of_ne_finset_zero hν_supp
  have hmean : ∑' m : ℕ, (m : ℝ) * (Measure.dirac (1 : ℕ)).real {m} =
      ∑' m : ℕ, (m : ℝ) * twoPointNatLaw.real {m} := by
    rw [tsum_eq_sum hμ_supp, tsum_eq_sum hν_supp]
    simp [twoPointNatLaw_real_singleton]
  refine convexOrder_map_natCast_of_two_crossing hμ_mean hν_mean hmean (a := 1) (b := 2)
    (fun m hm ↦ ?_) (fun m h1m hm2 ↦ ?_) (fun m h2m ↦ ?_)
  · obtain rfl : m = 0 := by omega
    simp [twoPointNatLaw_real_singleton]
  · obtain rfl : m = 1 := by omega
    simp [twoPointNatLaw_real_singleton]
  · have hm1 : m ≠ 1 := by omega
    rw [dirac_nat_real_singleton, ite_eq_right hm1]
    exact measureReal_nonneg

/-- **Negative (non-reversibility) discrete witness**: the convex order between `Measure.dirac 1`
and `(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 2` does not reverse. -/
theorem not_convexOrder_map_natCast_two_point_dirac_one :
    ¬ ConvexOrder
      (((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac 2).map (Nat.cast : ℕ → ℝ))
      ((Measure.dirac (1 : ℕ)).map (Nat.cast : ℕ → ℝ)) := by
  intro hrev
  have hν_prob : IsProbabilityMeasure twoPointNatLaw := isProbabilityMeasure_twoPointNatLaw
  change ConvexOrder (twoPointNatLaw.map (Nat.cast : ℕ → ℝ))
    ((Measure.dirac (1 : ℕ)).map (Nat.cast : ℕ → ℝ)) at hrev
  have hint_sq : ∀ η : Measure ℕ, [IsFiniteMeasure η] →
      (∀ m : ℕ, m ∉ ({0, 1, 2} : Finset ℕ) → η.real {m} = 0) →
      Integrable (fun x : ℝ ↦ x ^ 2) (η.map (Nat.cast : ℕ → ℝ)) ∧
        ∫ x, x ^ 2 ∂(η.map (Nat.cast : ℕ → ℝ)) =
          ∑ m ∈ ({0, 1, 2} : Finset ℕ), η.real {m} * (m : ℝ) ^ 2 := by
    intro η _ hsupp
    have hsum_norm : Summable (fun m : ℕ ↦ η.real {m} * ‖(m : ℝ) ^ 2‖) := by
      refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun m hm ↦ ?_
      rw [hsupp m hm, zero_mul]
    have hint := (integrable_map_natCast_iff (continuous_pow 2)).mpr hsum_norm
    refine ⟨hint, ?_⟩
    rw [integral_map_natCast (continuous_pow 2) hsum_norm]
    exact tsum_eq_sum fun m hm ↦ by rw [hsupp m hm, zero_mul]
  obtain ⟨hint_ν, hval_ν⟩ := hint_sq twoPointNatLaw fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [twoPointNatLaw_real_singleton, ite_eq_right hm.1, ite_eq_right hm.2.2, add_zero]
  obtain ⟨hint_μ, hval_μ⟩ := hint_sq (Measure.dirac 1) fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [dirac_nat_real_singleton, ite_eq_right hm.2.1]
  have hle := hrev.integral_le (f := fun x : ℝ ↦ x ^ 2) (Even.convexOn_pow (by decide : Even 2))
    (continuous_pow 2) hint_ν hint_μ
  rw [hval_ν, hval_μ] at hle
  simp [twoPointNatLaw_real_singleton] at hle
  norm_num at hle

private noncomputable def nbTwoThirdsWeight (m : ℕ) : ℝ :=
  (4 / 9 : ℝ) * ((m : ℝ) + 1) * (1 / 3 : ℝ) ^ m

private noncomputable def geomHalfWeight (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m

private lemma nbTwoThirdsWeight_pos (m : ℕ) : 0 < nbTwoThirdsWeight m := by
  dsimp only [nbTwoThirdsWeight]; positivity

private lemma geomHalfWeight_pos (m : ℕ) : 0 < geomHalfWeight m := by
  dsimp only [geomHalfWeight]; positivity

private lemma hasSum_nbTwoThirdsWeight : HasSum nbTwoThirdsWeight 1 := by
  have h0 := hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
  have hsum := (h1.add h0).mul_left (4 / 9 : ℝ)
  have hval : (4 / 9 : ℝ) * ((1 / 3 : ℝ) / (1 - 1 / 3) ^ 2 + (1 - (1 / 3 : ℝ))⁻¹) = 1 := by
    norm_num
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  dsimp only [nbTwoThirdsWeight]; ring

private lemma hasSum_geomHalfWeight : HasSum geomHalfWeight 1 := by
  have h0 := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hval] at h0
  exact h0

private noncomputable def nbTwoThirdsMeasure : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ ENNReal.ofReal (nbTwoThirdsWeight m) • Measure.dirac m)

private noncomputable def geomHalfMeasure : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ ENNReal.ofReal (geomHalfWeight m) • Measure.dirac m)

private lemma isProbabilityMeasure_nbTwoThirdsMeasure :
    IsProbabilityMeasure nbTwoThirdsMeasure :=
  hasSum_nbTwoThirdsWeight.isProbabilityMeasure_sum_dirac
    (fun m ↦ (nbTwoThirdsWeight_pos m).le)

private lemma isProbabilityMeasure_geomHalfMeasure :
    IsProbabilityMeasure geomHalfMeasure :=
  hasSum_geomHalfWeight.isProbabilityMeasure_sum_dirac
    (fun m ↦ (geomHalfWeight_pos m).le)

private lemma nbTwoThirdsMeasure_real_singleton (m : ℕ) :
    nbTwoThirdsMeasure.real {m} = nbTwoThirdsWeight m := by
  rw [measureReal_def, nbTwoThirdsMeasure, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (nbTwoThirdsWeight_pos m).le]

private lemma geomHalfMeasure_real_singleton (m : ℕ) :
    geomHalfMeasure.real {m} = geomHalfWeight m := by
  rw [measureReal_def, geomHalfMeasure, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (geomHalfWeight_pos m).le]

private lemma hasSum_coe_mul_nbTwoThirdsWeight :
    HasSum (fun m : ℕ ↦ (m : ℝ) * nbTwoThirdsWeight m) 1 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
  have hsum := (h2.add h1).mul_left (4 / 9 : ℝ)
  have hval : (4 / 9 : ℝ) * ((1 / 3 : ℝ) * (1 + 1 / 3) / (1 - 1 / 3) ^ 3 +
      (1 / 3 : ℝ) / (1 - 1 / 3) ^ 2) = 1 := by norm_num
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  dsimp only [nbTwoThirdsWeight]; ring

private lemma hasSum_coe_mul_geomHalfWeight :
    HasSum (fun m : ℕ ↦ (m : ℝ) * geomHalfWeight m) 1 := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_left
    (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) = 1 := by norm_num
  rw [hval] at h1
  refine h1.congr_fun fun m ↦ ?_
  dsimp only [geomHalfWeight]; ring

private lemma isLogConvexSeq_geomHalf_div_nbTwoThirds :
    IsLogConvexSeq (fun m : ℕ ↦ geomHalfWeight m / nbTwoThirdsWeight m) := by
  rw [isLogConvexSeq_iff]
  refine ⟨fun m ↦ (div_pos (geomHalfWeight_pos m) (nbTwoThirdsWeight_pos m)).le, fun m ↦ ?_⟩
  have hratio : ∀ k : ℕ, geomHalfWeight k / nbTwoThirdsWeight k =
      (9 / 8 : ℝ) * (3 / 2 : ℝ) ^ k / ((k : ℝ) + 1) := fun k ↦ by
    dsimp only [geomHalfWeight, nbTwoThirdsWeight]
    have hpow : (1 / 2 : ℝ) ^ k = (1 / 3 : ℝ) ^ k * (3 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [hpow]
    field_simp
    norm_num
  rw [hratio (m + 1), hratio m, hratio (m + 2)]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm3 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 := by positivity
  have hpow : ((3 / 2 : ℝ) ^ (m + 1)) ^ 2 = (3 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (m + 2) := by
    ring
  have hden : ((m : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  rw [div_pow, div_mul_div_comm]
  have hnum_eq : ((9 / 8 : ℝ) * (3 / 2 : ℝ) ^ (m + 1)) ^ 2 =
      ((9 / 8 : ℝ) * (3 / 2 : ℝ) ^ m) * ((9 / 8 : ℝ) * (3 / 2 : ℝ) ^ (m + 2)) := by
    linear_combination (81 / 64 : ℝ) * hpow
  rw [hnum_eq]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hm1 hm3) hden

/-- **Strictly positive infinite-support non-vacuity witness for log-convex ratio convex order**:
there exist strictly positive probability measures `μ, ν : Measure ℕ` with log-convex ratio
`m ↦ ν.real {m} / μ.real {m}` such that `μ.map (Nat.cast : ℕ → ℝ) ≠ ν.map (Nat.cast : ℕ → ℝ)`
and `ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`. -/
theorem exists_ne_convexOrder_map_natCast_logConvex_ratio :
    ∃ μ ν : Measure ℕ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ m : ℕ, 0 < μ.real {m}) ∧ (∀ m : ℕ, 0 < ν.real {m}) ∧
      IsLogConvexSeq (fun m ↦ ν.real {m} / μ.real {m}) ∧
      μ.map (Nat.cast : ℕ → ℝ) ≠ ν.map (Nat.cast : ℕ → ℝ) ∧
      ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  have hμ_prob : IsProbabilityMeasure nbTwoThirdsMeasure :=
    isProbabilityMeasure_nbTwoThirdsMeasure
  have hν_prob : IsProbabilityMeasure geomHalfMeasure :=
    isProbabilityMeasure_geomHalfMeasure
  have hμ_pos : ∀ m : ℕ, 0 < nbTwoThirdsMeasure.real {m} := fun m ↦ by
    rw [nbTwoThirdsMeasure_real_singleton]; exact nbTwoThirdsWeight_pos m
  have hν_pos : ∀ m : ℕ, 0 < geomHalfMeasure.real {m} := fun m ↦ by
    rw [geomHalfMeasure_real_singleton]; exact geomHalfWeight_pos m
  have hμ_mean : Summable (fun m : ℕ ↦ (m : ℝ) * nbTwoThirdsMeasure.real {m}) := by
    simpa only [nbTwoThirdsMeasure_real_singleton] using hasSum_coe_mul_nbTwoThirdsWeight.summable
  have hν_mean : Summable (fun m : ℕ ↦ (m : ℝ) * geomHalfMeasure.real {m}) := by
    simpa only [geomHalfMeasure_real_singleton] using hasSum_coe_mul_geomHalfWeight.summable
  have hmean : ∑' m : ℕ, (m : ℝ) * nbTwoThirdsMeasure.real {m} =
      ∑' m : ℕ, (m : ℝ) * geomHalfMeasure.real {m} := by
    simp only [nbTwoThirdsMeasure_real_singleton, geomHalfMeasure_real_singleton,
      hasSum_coe_mul_nbTwoThirdsWeight.tsum_eq, hasSum_coe_mul_geomHalfWeight.tsum_eq]
  have hlog : IsLogConvexSeq (fun m ↦ geomHalfMeasure.real {m} / nbTwoThirdsMeasure.real {m}) := by
    simpa only [nbTwoThirdsMeasure_real_singleton, geomHalfMeasure_real_singleton] using
      isLogConvexSeq_geomHalf_div_nbTwoThirds
  refine ⟨nbTwoThirdsMeasure, geomHalfMeasure, hμ_prob, hν_prob, hμ_pos, hν_pos, hlog, ?_,
    convexOrder_map_natCast_of_logConvex_ratio hμ_pos hν_pos hμ_mean hν_mean hmean hlog⟩
  intro heq
  have h0 : (nbTwoThirdsMeasure.map (Nat.cast : ℕ → ℝ)) {(0 : ℝ)} =
      (geomHalfMeasure.map (Nat.cast : ℕ → ℝ)) {(0 : ℝ)} := by rw [heq]
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {0} := by
    ext m; simp
  rw [Measure.map_apply hmeas (measurableSet_singleton 0),
    Measure.map_apply hmeas (measurableSet_singleton 0), hpre] at h0
  have h0' : nbTwoThirdsMeasure.real {0} = geomHalfMeasure.real {0} := by
    rw [measureReal_def, measureReal_def, h0]
  rw [nbTwoThirdsMeasure_real_singleton, geomHalfMeasure_real_singleton] at h0'
  dsimp only [nbTwoThirdsWeight, geomHalfWeight] at h0'
  norm_num at h0'

/-- **Strict non-reversibility witness for `ConvexOrder` on `ℕ`**: there exist probability
measures `μ, ν : Measure ℕ` with `ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))`
and `¬ ConvexOrder (ν.map (Nat.cast : ℕ → ℝ)) (μ.map (Nat.cast : ℕ → ℝ))`. -/
theorem exists_not_convexOrder_map_natCast_rev :
    ∃ μ ν : Measure ℕ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ConvexOrder (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) ∧
      ¬ ConvexOrder (ν.map (Nat.cast : ℕ → ℝ)) (μ.map (Nat.cast : ℕ → ℝ)) :=
  ⟨Measure.dirac 1, twoPointNatLaw, inferInstance, isProbabilityMeasure_twoPointNatLaw,
    convexOrder_map_natCast_dirac_one_two_point,
    not_convexOrder_map_natCast_two_point_dirac_one⟩

end Witnesses

end ProbabilityTheory
