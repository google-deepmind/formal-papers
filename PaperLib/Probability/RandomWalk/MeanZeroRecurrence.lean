module

public import PaperLib.Probability.RandomWalk.CauchyRecurrence
public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Mean-Zero Random Walk Recurrence and the Spitzer Series Dichotomy

Establishes the Spitzer series persistence/divergence dichotomy for arbitrary i.i.d. real-valued
random walks, positivity and exact exponential persistence probability under negative drift,
Chung–Fuchs visit-probability divergence and neighborhood recurrence for integrable mean-zero
walks (with only first-moment integrability `Integrable (X 0) P`, no `L^2` or `L^3` assumptions),
and almost-sure one-sided level crossing / unbounded upper recurrence and Spitzer series divergence
for nondegenerate mean-zero walks.

## Main declarations

* `ProbabilityTheory.tendsto_weakSurvivalProb_persistNonpos`: convergence of finite-horizon weak
  survival probabilities `weakSurvivalProb P X n` to `P.real {ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}`.
* `ProbabilityTheory.tendsto_one_sub_mul_tsum_weakSurvivalProb`: Abel boundary limit
  `(1 - s) * ∑' n, s ^ n * weakSurvivalProb P X n → P.real {ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}`
  as `s → 1⁻`.
* `ProbabilityTheory.measureReal_forall_walkSum_le_zero_le_exp_neg_sum`: finite-truncation
  Spitzer exponential upper bound on `P.real {ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}`.
* `ProbabilityTheory.measureReal_forall_walkSum_le_zero_eq_exp_neg_tsum`: exact Spitzer
  exponential persistence formula under summability of `P.real {0 < S_{k+1}} / (k + 1)`.
* `ProbabilityTheory.not_summable_spitzer_pos_of_persistNonpos_eq_zero`,
  `ProbabilityTheory.summable_spitzer_pos_of_persistNonpos_pos`,
  `ProbabilityTheory.persistNonpos_pos_iff_summable_spitzer_pos`: Spitzer series dichotomy
  relating `0 < P.real {ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}` to summability of
  `P.real {ω | 0 < walkSum X (k + 1) ω} / (k + 1)`.
* `ProbabilityTheory.negDrift_walk_persistNonpos_pos_and_summable`: strict positivity of
  non-positive persistence probability and Spitzer series convergence for negative-drift walks.
* `ProbabilityTheory.not_summable_visit_prob_of_integral_eq_zero`: divergence of visit
  probabilities `∑_m P.real {|walkSum X m| < δ}` for integrable mean-zero i.i.d. walks.
* `ProbabilityTheory.meanZero_walk_frequently_abs_lt`,
  `ProbabilityTheory.meanZero_walk_frequently_abs_lt_ae_forall`: Chung–Fuchs neighborhood
  recurrence for integrable mean-zero i.i.d. walks.
* `ProbabilityTheory.meanZero_walk_ae_exists_gt`, `ProbabilityTheory.meanZero_walk_prob_exists_gt`,
  `ProbabilityTheory.meanZero_walk_prob_forall_le`, `ProbabilityTheory.meanZero_walk_frequently_gt`,
  `ProbabilityTheory.not_summable_spitzer_pos_of_meanZero`: almost-sure unbounded upper
  excursions and Spitzer series divergence for nondegenerate mean-zero i.i.d. walks.
* `ProbabilityTheory.exists_meanZeroRecurrence_rademacher_witness`,
  `ProbabilityTheory.const_zero_walk_summable_spitzer`,
  `ProbabilityTheory.neg_const_walk_summable_spitzer`: canonical Rademacher witness and
  sharpness counterexamples for nondegeneracy and zero-mean hypotheses.

## References

* Andrius Grigutis, Arvydas Karbonskis, Jonas Šiaulys, *Ruin probability for renewal risk models
  with neutral net profit condition*, arXiv:2306.01502 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.Probability ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Survival limits and the Spitzer series dichotomy -/

section SpitzerDichotomy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_walkSum {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (walkSum X n) :=
  Finset.measurable_sum _ fun i _ ↦ hmeas i

private lemma indepFun_prefix_shift {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (r : ℕ) :
    IndepFun (fun ω (i : Fin r) ↦ X i.val ω) (fun ω (i : ℕ) ↦ X (r + i) ω) P := by
  have hind_set := hind.indepFun_set {i : ℕ | i < r} {i : ℕ | r ≤ i}
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      change _ < r at h1; change r ≤ _ at h2; omega) hmeas
  let φ₁ : ({i : ℕ | i < r} → ℝ) → (Fin r → ℝ) := fun u i ↦ u ⟨i.val, i.isLt⟩
  let φ₂ : ({i : ℕ | r ≤ i} → ℝ) → (ℕ → ℝ) := fun u i ↦ u ⟨r + i, Nat.le_add_right r i⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply (⟨i.val, i.isLt⟩ : {i : ℕ | i < r})
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply (⟨r + i, Nat.le_add_right r i⟩ : {i : ℕ | r ≤ i})
  exact hind_set.comp hφ₁ hφ₂

private lemma identDistrib_shift_seq {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (r : ℕ) :
    IdentDistrib (fun ω (i : ℕ) ↦ X (r + i) ω) (fun ω (i : ℕ) ↦ X i ω) P P :=
  IdentDistrib.pi (fun i ↦ (hident (r + i)).trans (hident i).symm)
    (hind.precomp fun _ _ h ↦ by omega) hind

private lemma tendsto_one_sub_mul_tsum_of_tendsto {q : ℕ → ℝ} {L C : ℝ}
    (hq_lim : Tendsto q atTop (𝓝 L)) (hq_bd : ∀ n, |q n| ≤ C) :
    Tendsto (fun s : ℝ ↦ (1 - s) * ∑' n : ℕ, s ^ n * q n) (𝓝[<] 1) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 2) (by positivity)
  let K : ℝ := ∑ n ∈ Finset.range N, |q n - L|
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := min (1 / 2) (ε / (2 * (K + 1)))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {s} hs_lt hs_dist ↦ ?_⟩
  rw [Set.mem_Iio] at hs_lt
  rw [Real.dist_eq, abs_sub_comm] at hs_dist
  rw [Real.dist_eq]
  have hs_pos : 0 < s := by
    have h1 : 1 - s < 1 / 2 :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hs_dist (min_le_left _ _))
    linarith
  have hsum_q : Summable fun n : ℕ ↦ s ^ n * q n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hs_pos.le hs_lt).mul_left C)
      fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs_pos, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hq_bd n) (pow_nonneg hs_pos.le n)
  have hsum_L : Summable fun n : ℕ ↦ s ^ n * L :=
    (summable_geometric_of_lt_one hs_pos.le hs_lt).mul_right L
  have hsum_diff : Summable fun n : ℕ ↦ s ^ n * (q n - L) := by
    simpa [mul_sub] using hsum_q.sub hsum_L
  have hL_eq : (1 - s) * ∑' n : ℕ, s ^ n * L = L := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hs_pos.le hs_lt]
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
    field_simp [h1s]
  have hrew : (1 - s) * (∑' n : ℕ, s ^ n * q n) - L =
      (1 - s) * ∑' n : ℕ, s ^ n * (q n - L) := by
    calc (1 - s) * (∑' n : ℕ, s ^ n * q n) - L
        = (1 - s) * (∑' n : ℕ, s ^ n * q n) - (1 - s) * ∑' n : ℕ, s ^ n * L := by rw [hL_eq]
      _ = (1 - s) * ((∑' n : ℕ, s ^ n * q n) - ∑' n : ℕ, s ^ n * L) := by ring
      _ = (1 - s) * ∑' n : ℕ, (s ^ n * q n - s ^ n * L) := by rw [← hsum_q.tsum_sub hsum_L]
      _ = (1 - s) * ∑' n : ℕ, s ^ n * (q n - L) := by congr 1; exact tsum_congr fun n ↦ by ring
  rw [hrew, abs_mul, abs_of_pos (sub_pos.mpr hs_lt), ← hsum_diff.sum_add_tsum_nat_add N]
  have hhead : |∑ n ∈ Finset.range N, s ^ n * (q n - L)| ≤ K :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
      rw [abs_mul, abs_pow, abs_of_pos hs_pos]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs_pos.le hs_lt.le)
  have htail_sum : Summable fun n : ℕ ↦ ‖s ^ (n + N) * (q (n + N) - L)‖ :=
    ((summable_nat_add_iff N).mpr hsum_diff).norm
  have htail : |∑' n : ℕ, s ^ (n + N) * (q (n + N) - L)| ≤ (ε / 2) / (1 - s) := by
    have h1 : |∑' n : ℕ, s ^ (n + N) * (q (n + N) - L)| ≤
        ∑' n : ℕ, s ^ (n + N) * (ε / 2) := by
      refine (norm_tsum_le_tsum_norm htail_sum).trans ?_
      refine htail_sum.tsum_le_tsum (fun n ↦ ?_)
        (((summable_geometric_of_lt_one hs_pos.le hs_lt).mul_right (s ^ N)).mul_right
          (ε / 2) |>.congr fun n ↦ by rw [pow_add])
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs_pos]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le _)
      exact (Real.dist_eq (q (n + N)) L ▸ hN (n + N) (Nat.le_add_left N n)).le
    have h2 : ∑' n : ℕ, s ^ (n + N) * (ε / 2) = s ^ N * (ε / 2) / (1 - s) := by
      simp_rw [pow_add s _ N, mul_assoc, tsum_mul_right,
        tsum_geometric_of_lt_one hs_pos.le hs_lt]
      ring
    exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs_pos.le hs_lt.le))
      (sub_pos.mpr hs_lt).le))
  have hsplit : |∑ n ∈ Finset.range N, s ^ n * (q n - L) +
      ∑' n : ℕ, s ^ (n + N) * (q (n + N) - L)| ≤ K + (ε / 2) / (1 - s) :=
    (abs_add_le _ _).trans (add_le_add hhead htail)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have h1s_lt : 1 - s < ε / (2 * (K + 1)) :=
    lt_of_lt_of_le (abs_of_pos h1s_pos ▸ hs_dist) (min_le_right _ _)
  have hK_lt : (1 - s) * K < ε / 2 := by
    calc (1 - s) * K ≤ (1 - s) * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) h1s_pos.le
      _ < (ε / (2 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_right h1s_lt (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
  calc (1 - s) * |∑ n ∈ Finset.range N, s ^ n * (q n - L) +
        ∑' n : ℕ, s ^ (n + N) * (q (n + N) - L)|
      ≤ (1 - s) * (K + (ε / 2) / (1 - s)) := mul_le_mul_of_nonneg_left hsplit h1s_pos.le
    _ = (1 - s) * K + ε / 2 := by rw [mul_add, mul_div_cancel₀ _ h1s_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_left hK_lt (ε / 2)
    _ = ε := add_halves ε

/-- Convergence of finite-horizon weak non-positivity survival probabilities `weakSurvivalProb`
to the infinite-horizon persistence probability `P.real {ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}`. -/
theorem tendsto_weakSurvivalProb_persistNonpos [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) :
    Tendsto (fun n ↦ weakSurvivalProb P X n) atTop
      (𝓝 (P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0})) := by
  let E (n : ℕ) : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0}
  have hE_anti : Antitone E := fun _ _ hmn _ hω k hk ↦ hω k (Finset.Icc_subset_Icc_right hmn hk)
  have hE_meas : ∀ n, NullMeasurableSet (E n) P := fun n ↦
    (measurableSet_weakSurvivalEvent hmeas n).nullMeasurableSet
  have hE_inter : (⋂ n : ℕ, E n) = {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} := by
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨fun h k hk ↦ h k k ⟨hk, le_rfl⟩, fun h _ k hk ↦ h k hk.1⟩
  have hlim : Tendsto (fun n ↦ P (E n)) atTop (𝓝 (P (⋂ n : ℕ, E n))) :=
    tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top P (E 0)⟩
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top P (⋂ n : ℕ, E n))).comp hlim
  rw [hE_inter] at hreal
  exact hreal.congr fun n ↦ rfl

/-- Abel boundary limit for the weak-survival generating function as `s → 1⁻`. -/
theorem tendsto_one_sub_mul_tsum_weakSurvivalProb [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) :
    Tendsto (fun s : ℝ ↦ (1 - s) * ∑' n : ℕ, s ^ n * weakSurvivalProb P X n)
      (𝓝[<] 1) (𝓝 (P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0})) := by
  refine tendsto_one_sub_mul_tsum_of_tendsto (tendsto_weakSurvivalProb_persistNonpos hmeas)
    (C := P.real Set.univ) fun n ↦ ?_
  rw [abs_of_nonneg (weakSurvivalProb_nonneg P X n)]
  exact measureReal_mono (Set.subset_univ _)

private lemma one_sub_mul_tsum_weakSurvivalProb_eq_exp [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - s) * ∑' n : ℕ, s ^ n * weakSurvivalProb P X n =
      Real.exp (- ∑' k : ℕ,
        s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω}) := by
  have hsp := tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hs
  have hlog : HasSum (fun k : ℕ ↦ s ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - s)) :=
    hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr hs)
  have h1s_exp : 1 - s = Real.exp (- ∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1)) := by
    rw [hlog.tsum_eq, neg_neg, Real.exp_log (sub_pos.mpr hs.2)]
  have hprob_add : ∀ k : ℕ,
      P.real {ω | walkSum X (k + 1) ω ≤ 0} + P.real {ω | 0 < walkSum X (k + 1) ω} = 1 :=
    fun k ↦ by
      have hm : MeasurableSet {ω | walkSum X (k + 1) ω ≤ 0} :=
        measurableSet_le (measurable_walkSum hmeas (k + 1)) measurable_const
      have hc : {ω | walkSum X (k + 1) ω ≤ 0}ᶜ = {ω | 0 < walkSum X (k + 1) ω} := by
        ext ω; simp
      rw [← hc, measureReal_add_measureReal_compl hm, probReal_univ]
  have hsum_neg : Summable fun k : ℕ ↦
      s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum X (k + 1) ω ≤ 0} := by
    refine Summable.of_norm_bounded hlog.summable.abs fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [h1s_exp, hsp, ← Real.exp_add]
  congr 1
  calc -(∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1)) +
        ∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum X (k + 1) ω ≤ 0}
      = -(∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1) -
          ∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum X (k + 1) ω ≤ 0}) := by ring
    _ = -(∑' k : ℕ, (s ^ (k + 1) / ((k : ℝ) + 1) -
          s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum X (k + 1) ω ≤ 0})) := by
        rw [hlog.summable.tsum_sub hsum_neg]
    _ = -∑' k : ℕ, s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω} := by
        congr 1; refine tsum_congr fun k ↦ ?_
        have h1 : P.real {ω | walkSum X (k + 1) ω ≤ 0} =
            1 - P.real {ω | 0 < walkSum X (k + 1) ω} := by linarith [hprob_add k]
        rw [h1]; ring

/-- **Finite-truncation Spitzer exponential upper bound**: for any i.i.d. real-valued random walk
and any truncation `N : ℕ`, the infinite-horizon persistence probability satisfies
`P.real {∀ k ≥ 1, walkSum X k ≤ 0} ≤ exp (- ∑ k < N, P.real {0 < walkSum X (k + 1)} / (k + 1))`.
-/
theorem measureReal_forall_walkSum_le_zero_le_exp_neg_sum [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (N : ℕ) :
    P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} ≤
      Real.exp (- ∑ k ∈ Finset.range N,
        P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) := by
  let f (s : ℝ) : ℝ := (1 - s) * ∑' n : ℕ, s ^ n * weakSurvivalProb P X n
  let g (s : ℝ) : ℝ := Real.exp (- ∑ k ∈ Finset.range N,
    s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω})
  have hf_lim : Tendsto f (𝓝[<] 1)
      (𝓝 (P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0})) :=
    tendsto_one_sub_mul_tsum_weakSurvivalProb hmeas
  have hg_lim : Tendsto g (𝓝[<] 1)
      (𝓝 (Real.exp (- ∑ k ∈ Finset.range N,
        P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)))) := by
    have hcont : Continuous g := by fun_prop
    have hev : g 1 = Real.exp (- ∑ k ∈ Finset.range N,
        P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) := by
      simp [g, div_eq_mul_inv, mul_comm]
    rw [← hev]
    exact hcont.continuousWithinAt.tendsto
  have hle : f ≤ᶠ[𝓝[<] 1] g := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hs_mem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hsum_pos : Summable fun k : ℕ ↦
        s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω} := by
      have hlog := (hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr hs_mem)).summable
      refine Summable.of_norm_bounded hlog.abs fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    dsimp only [f, g]
    rw [one_sub_mul_tsum_weakSurvivalProb_eq_exp hmeas hind hident hs_mem]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact hsum_pos.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (div_nonneg (pow_nonneg hs.1.le _) (by positivity)) measureReal_nonneg
  exact le_of_tendsto_of_tendsto hf_lim hg_lim hle

/-- **Exact Spitzer exponential persistence identity**: whenever the Spitzer series
`∑' k, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)` converges, the persistence
probability equals `exp (- ∑' k, P.real {0 < walkSum X (k + 1)} / (k + 1))`. -/
theorem measureReal_forall_walkSum_le_zero_eq_exp_neg_tsum [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hsum : Summable fun k : ℕ ↦
      P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) :
    P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} =
      Real.exp (- ∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) := by
  let f (s : ℝ) : ℝ := (1 - s) * ∑' n : ℕ, s ^ n * weakSurvivalProb P X n
  let h (s : ℝ) (k : ℕ) : ℝ :=
    s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω}
  have hf_lim : Tendsto f (𝓝[<] 1)
      (𝓝 (P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0})) :=
    tendsto_one_sub_mul_tsum_weakSurvivalProb hmeas
  have hsum_lim : Tendsto (fun s : ℝ ↦ ∑' k : ℕ, h s k) (𝓝[<] 1)
      (𝓝 (∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) ?_
    · have hcont : Continuous (fun s : ℝ ↦ h s k) := by fun_prop
      have hev : h 1 k = P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) := by
        simp [h, div_eq_mul_inv, mul_comm]
      rw [← hev]
      exact hcont.continuousWithinAt.tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs k
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (div_nonneg (pow_nonneg hs.1.le _) (by positivity)) measureReal_nonneg)]
      have hpow : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
      calc s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | 0 < walkSum X (k + 1) ω}
          = s ^ (k + 1) * (P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) := by ring
        _ ≤ 1 * (P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hpow (div_nonneg measureReal_nonneg (by positivity))
        _ = P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) := one_mul _
  have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (- ∑' k : ℕ, h s k)) (𝓝[<] 1)
      (𝓝 (Real.exp (- ∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)))) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hsum_lim
  have heq : f =ᶠ[𝓝[<] 1] fun s : ℝ ↦ Real.exp (- ∑' k : ℕ, h s k) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact one_sub_mul_tsum_weakSurvivalProb_eq_exp hmeas hind hident ⟨by linarith [hs.1], hs.2⟩
  exact tendsto_nhds_unique hf_lim (hexp_lim.congr' heq.symm)

/-- If the infinite-horizon non-positivity persistence probability vanishes, then the Spitzer series
`∑' k, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)` diverges. -/
theorem not_summable_spitzer_pos_of_persistNonpos_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hzero : P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 0) :
    ¬ Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) := by
  intro hsum
  have heq := measureReal_forall_walkSum_le_zero_eq_exp_neg_tsum hmeas hind hident hsum
  rw [hzero] at heq
  exact (Real.exp_pos _).ne heq

/-- If the infinite-horizon non-positivity persistence probability is strictly positive, then the
Spitzer series `∑' k, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)` converges. -/
theorem summable_spitzer_pos_of_persistNonpos_pos [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hpos : 0 < P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0}) :
    Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) := by
  refine summable_of_sum_range_le
    (c := -Real.log (P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0}))
    (fun k ↦ div_nonneg measureReal_nonneg (by positivity)) fun N ↦ ?_
  have hle := measureReal_forall_walkSum_le_zero_le_exp_neg_sum hmeas hind hident N
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_exp] at hlog
  linarith

/-- **Spitzer series dichotomy**: for any i.i.d. real-valued random walk, persistence in `(-∞, 0]`
has strictly positive probability if and only if the Spitzer series
`∑' k, P.real {0 < walkSum X (k + 1)} / (k + 1)` converges. -/
theorem persistNonpos_pos_iff_summable_spitzer_pos [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) :
    0 < P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} ↔
      Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) := by
  refine ⟨summable_spitzer_pos_of_persistNonpos_pos hmeas hind hident, fun hsum ↦ ?_⟩
  rw [measureReal_forall_walkSum_le_zero_eq_exp_neg_tsum hmeas hind hident hsum]
  exact Real.exp_pos _

end SpitzerDichotomy

/-! ### 2. Negative-drift walks: strict positivity and Spitzer series convergence -/

section NegativeDrift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For any integrable i.i.d. real-valued random walk with negative mean `∫ X 0 ∂P < 0`, the walk
stays forever in `(-∞, 0]` with strictly positive probability, the Spitzer series
`∑' k, P.real {0 < walkSum X (k + 1)} / (k + 1)` converges, and
`P.real {∀ k ≥ 1, walkSum X k ≤ 0} = exp (- ∑' k, P.real {0 < walkSum X (k + 1)} / (k + 1))`. -/
theorem negDrift_walk_persistNonpos_pos_and_summable [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hneg : ∫ ω, X 0 ω ∂P < 0) :
    0 < P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} ∧
      Summable (fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) ∧
      P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} =
        Real.exp (- ∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) := by
  have hslln : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂P)) :=
    strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij) hident
  let E (M : ℕ) : Set Ω := {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ (M : ℝ)}
  have hE_seq_meas : ∀ M : ℕ,
      MeasurableSet {v : ℕ → ℝ | ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range k, v i ≤ (M : ℝ)} :=
    fun M ↦ by
      rw [show {v : ℕ → ℝ | ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range k, v i ≤ (M : ℝ)} =
          ⋂ k : ℕ, {v : ℕ → ℝ | ∑ i ∈ Finset.range (k + 1), v i ≤ (M : ℝ)} by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k),
          fun h k hk ↦ by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact h j⟩]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ M : ℕ, E M := by
    filter_upwards [hslln] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (Iio_mem_nhds hneg))
    let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun k ↦ walkSum X k ω
    obtain ⟨M, hM⟩ := exists_nat_ge B
    refine Set.mem_iUnion.mpr ⟨M, fun k _ ↦ ?_⟩
    by_cases hkN : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ walkSum X j ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))).trans hM
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hdiv := hN k (by omega)
      have hnonpos : walkSum X k ω ≤ 0 := by
        have hlt := mul_neg_of_neg_of_pos hdiv hk_pos
        rw [← walkSum_def, div_mul_cancel₀ _ hk_pos.ne'] at hlt
        exact hlt.le
      exact hnonpos.trans (Nat.cast_nonneg M)
  obtain ⟨M, hM_pos⟩ : ∃ M : ℕ, 0 < P.real (E M) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ M : ℕ, P (E M) = 0 := fun M ↦
      (measureReal_eq_zero_iff (measure_ne_top P (E M))).mp
        (le_antisymm (hall M) measureReal_nonneg)
    have hm : MeasurableSet (⋃ M : ℕ, E M) := MeasurableSet.iUnion fun M ↦
      (hE_seq_meas M).preimage (measurable_pi_iff.mpr fun i ↦ hmeas i)
    have hc : P (⋃ M : ℕ, E M)ᶜ = 0 := ae_iff.mp hae_union
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← measure_univ (μ := P), ← measure_add_measure_compl hm, measure_iUnion_null hzero,
        hc, zero_add]
    exact one_ne_zero h1
  obtain ⟨δ, hδ_pos, hδ_prob⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < P.real {ω | X 0 ω ≤ -δ} := by
    by_contra hall
    push Not at hall
    have hzero_nat : ∀ n : ℕ, P {ω | X 0 ω ≤ -(1 / ((n : ℝ) + 1))} = 0 := fun n ↦
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (hall _ (by positivity)) measureReal_nonneg)
    have hsub : {ω | X 0 ω < 0} ⊆ ⋃ n : ℕ, {ω | X 0 ω ≤ -(1 / ((n : ℝ) + 1))} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hω)
      exact Set.mem_iUnion.mpr ⟨n, by simp only [Set.mem_ofPred_eq]; linarith⟩
    have hnull : P {ω | X 0 ω < 0} = 0 := measure_mono_null hsub (measure_iUnion_null hzero_nat)
    have hint_nonneg : 0 ≤ ∫ ω, X 0 ω ∂P := integral_nonneg_of_ae (by
      rw [EventuallyLE, ae_iff]; simpa only [Pi.zero_apply, not_le] using hnull)
    linarith
  obtain ⟨r, hr⟩ := exists_nat_ge ((M : ℝ) / δ)
  have hr_mul : (M : ℝ) ≤ (r : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hr
  let A : Set Ω := {ω | ∀ i ∈ Finset.range r, X i ω ≤ -δ}
  let B : Set Ω := {ω | ∀ j : ℕ, 1 ≤ j → walkSum (fun i ↦ X (r + i)) j ω ≤ (M : ℝ)}
  have hA_eq : A = ⋂ i ∈ Finset.range r, X i ⁻¹' Set.Iic (-δ) := by ext ω; simp [A]
  have hA_meas_eq : P A = ∏ i ∈ Finset.range r, P (X i ⁻¹' Set.Iic (-δ)) := by
    rw [hA_eq]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range r)
      fun _ _ ↦ measurableSet_Iic
  have hA_real : P.real A = (P.real {ω | X 0 ω ≤ -δ}) ^ r := by
    have hpow : P A = (P {ω | X 0 ω ≤ -δ}) ^ r := by
      rw [hA_meas_eq]
      calc ∏ i ∈ Finset.range r, P (X i ⁻¹' Set.Iic (-δ))
          = ∏ _i ∈ Finset.range r, P {ω | X 0 ω ≤ -δ} := Finset.prod_congr rfl fun i _ ↦
            (hident i).measure_mem_eq measurableSet_Iic
        _ = (P {ω | X 0 ω ≤ -δ}) ^ r := by rw [Finset.prod_const, Finset.card_range]
    simp only [measureReal_def, hpow, ENNReal.toReal_pow]
  have hA_pos : 0 < P.real A := by rw [hA_real]; exact pow_pos hδ_prob r
  have hB_eq : B = (fun ω (i : ℕ) ↦ X (r + i) ω) ⁻¹'
      {v : ℕ → ℝ | ∀ j : ℕ, 1 ≤ j → ∑ i ∈ Finset.range j, v i ≤ (M : ℝ)} := by
    ext ω; simp [B, walkSum_def]
  have hE_eq : E M = (fun ω (i : ℕ) ↦ X i ω) ⁻¹'
      {v : ℕ → ℝ | ∀ j : ℕ, 1 ≤ j → ∑ i ∈ Finset.range j, v i ≤ (M : ℝ)} := by
    ext ω; simp [E, walkSum_def]
  have hB_pos : 0 < P.real B := by
    have heq := (identDistrib_shift_seq hind hident r).measure_mem_eq (hE_seq_meas M)
    rw [← hB_eq, ← hE_eq] at heq
    simpa [measureReal_def, heq] using hM_pos
  have hA_pre : A = (fun ω (i : Fin r) ↦ X i.val ω) ⁻¹' {v : Fin r →
      ℝ | ∀ i : Fin r, v i ≤ -δ} := by
    ext ω
    simp only [A, Finset.mem_range, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩
  have hA_fin_meas : MeasurableSet {v : Fin r → ℝ | ∀ i : Fin r, v i ≤ -δ} := by
    rw [show {v : Fin r → ℝ | ∀ i : Fin r, v i ≤ -δ} = ⋂ i : Fin r, {v : Fin r → ℝ | v i ≤ -δ} by
      ext v; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  have hAB_mul : P.real (A ∩ B) = P.real A * P.real B := by
    change (P (A ∩ B)).toReal = _
    rw [hA_pre, hB_eq, (indepFun_prefix_shift hmeas hind r).measure_inter_preimage_eq_mul _ _
      hA_fin_meas (hE_seq_meas M), ENNReal.toReal_mul, ← hA_pre, ← hB_eq]
    rfl
  have hAB_sub : A ∩ B ⊆ {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} := by
    rintro ω ⟨hωA, hωB⟩ k hk
    by_cases hkr : k ≤ r
    · calc walkSum X k ω = ∑ i ∈ Finset.range k, X i ω := walkSum_def X k ω
        _ ≤ ∑ _i ∈ Finset.range k, (-δ) := Finset.sum_le_sum fun i hi ↦
            hωA i (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hkr))
        _ = -((k : ℝ) * δ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos]
    · have h1 : walkSum X r ω ≤ -((r : ℝ) * δ) := by
        calc walkSum X r ω = ∑ i ∈ Finset.range r, X i ω := walkSum_def X r ω
          _ ≤ ∑ _i ∈ Finset.range r, (-δ) := Finset.sum_le_sum fun i hi ↦ hωA i hi
          _ = -((r : ℝ) * δ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h2 : walkSum (fun i ↦ X (r + i)) (k - r) ω ≤ (M : ℝ) := hωB (k - r) (by omega)
      have hsum_split : walkSum X k ω =
          walkSum X r ω + walkSum (fun i ↦ X (r + i)) (k - r) ω := by
        rw [← walkSum_add, show r + (k - r) = k by omega]
      linarith
  have hpersist_pos : 0 < P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} :=
    (mul_pos hA_pos hB_pos).trans_le (hAB_mul.symm.trans_le (measureReal_mono hAB_sub))
  have hsummable : Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) :=
    summable_spitzer_pos_of_persistNonpos_pos hmeas hind hident hpersist_pos
  exact ⟨hpersist_pos, hsummable,
    measureReal_forall_walkSum_le_zero_eq_exp_neg_tsum hmeas hind hident hsummable⟩

end NegativeDrift

/-! ### 3. Visit-probability divergence and neighborhood recurrence for mean-zero walks -/

section MeanZeroVisitDivergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_range_mul_shift_le (a b : ℕ → ℝ) (N : ℕ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ j, 0 ≤ b j) (ha1 : ∑ k ∈ Finset.range (N + 1), a k ≤ 1) :
    ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), a k * b (m - k) ≤
      ∑ j ∈ Finset.range (N + 1), b j := by
  classical
  have hinner : ∀ k : ℕ,
      ∑ m ∈ Finset.Ico k (N + 1), b (m - k) ≤ ∑ j ∈ Finset.range (N + 1), b j := fun k ↦ by
    rw [Finset.sum_Ico_eq_sum_range]
    have hcongr : ∑ x ∈ Finset.range (N + 1 - k), b (k + x - k) =
        ∑ x ∈ Finset.range (N + 1 - k), b x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_sub_cancel_left]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      fun _ _ _ ↦ hb _
  calc ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), a k * b (m - k)
      = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if k ≤ m then a k * b (m - k) else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij id
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.range_mono hm_le hk,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
          (fun _ _ _ _ h ↦ h)
          (fun k hk ↦ ⟨k, Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2), rfl⟩)
          (fun k _ ↦ by simp)
    _ = ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          if k ≤ m then a k * b (m - k) else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (N + 1), a k * ∑ m ∈ Finset.Ico k (N + 1), b (m - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt_eq : (Finset.range (N + 1)).filter (fun m ↦ k ≤ m) = Finset.Ico k (N + 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt_eq]
    _ ≤ ∑ k ∈ Finset.range (N + 1), a k * ∑ j ∈ Finset.range (N + 1), b j :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hinner k) (ha k)
    _ = (∑ k ∈ Finset.range (N + 1), a k) * ∑ j ∈ Finset.range (N + 1), b j :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ∑ j ∈ Finset.range (N + 1), b j :=
        mul_le_mul_of_nonneg_right ha1 (Finset.sum_nonneg fun j _ ↦ hb j)
    _ = ∑ j ∈ Finset.range (N + 1), b j := one_mul _

private def firstVisitIcoBlock (k : ℕ) (x δ : ℝ) : Set (Fin k → ℝ) :=
  (⋂ j ∈ (Finset.univ : Finset (Fin k)),
    ({v : Fin k → ℝ | x ≤ finPrefSum v j.val} ∩ {v : Fin k → ℝ | finPrefSum v j.val < x + δ})ᶜ) ∩
  ({v : Fin k → ℝ | x ≤ finPrefSum v k} ∩ {v : Fin k → ℝ | finPrefSum v k < x + δ})

private lemma measurableSet_firstVisitIcoBlock (k : ℕ) (x δ : ℝ) :
    MeasurableSet (firstVisitIcoBlock k x δ) := by
  have hIco : ∀ r : ℕ, MeasurableSet
      ({v : Fin k → ℝ | x ≤ finPrefSum v r} ∩ {v : Fin k → ℝ | finPrefSum v r < x + δ}) :=
    fun r ↦ (measurableSet_le measurable_const (measurable_finPrefSum r)).inter
      (measurableSet_lt (measurable_finPrefSum r) measurable_const)
  dsimp only [firstVisitIcoBlock]
  exact (Finset.measurableSet_biInter _ fun j _ ↦ (hIco j.val).compl).inter (hIco k)

private lemma measureReal_firstVisit_inter_eq
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (x δ : ℝ) (k m : ℕ) (hkm : k ≤ m)
    (Ak : Set Ω)
    (hAk : Ak = {ω | (∀ j < k, walkSum X j ω ∉ Set.Ico x (x + δ)) ∧
      walkSum X k ω ∈ Set.Ico x (x + δ)}) :
    P.real (Ak ∩ {ω | |walkSum X m ω - walkSum X k ω| < δ}) =
      P.real Ak * P.real {ω | |walkSum X (m - k) ω| < δ} := by
  have hA_pre : Ak = (fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' (firstVisitIcoBlock k x δ) := by
    rw [hAk]
    ext ω
    simp only [firstVisitIcoBlock, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_compl_iff, ← Set.mem_Ico]
    have h0 : ∀ j ≤ k, finPrefSum (fun i : Fin k ↦ X i.val ω) j = walkSum X j ω := fun j hj ↦ by
      simpa using finPrefSum_eq_walkSum X 0 k j hj ω
    rw [h0 k le_rfl]
    exact and_congr
      ⟨fun h j ↦ by rw [h0 j.val j.isLt.le]; exact h j.val j.isLt,
       fun h j hj ↦ by rw [← h0 j hj.le]; exact h ⟨j, hj⟩⟩
      Iff.rfl
  let W : Set (ℕ → ℝ) := (fun v : ℕ → ℝ ↦ |∑ i ∈ Finset.range (m - k), v i|) ⁻¹' Set.Iio δ
  have hW_meas : MeasurableSet W := measurableSet_Iio.preimage
    (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  have hdiff_pre : {ω | |walkSum X m ω - walkSum X k ω| < δ} =
      (fun ω (i : ℕ) ↦ X (k + i) ω) ⁻¹' W := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, W]
    have hadd : walkSum X m ω = walkSum X k ω + walkSum (fun i ↦ X (k + i)) (m - k) ω := by
      rw [← walkSum_add, show k + (m - k) = m by omega]
    rw [hadd, add_sub_cancel_left, walkSum_def]
  have hW_eq : (fun ω (i : ℕ) ↦ X i ω) ⁻¹' W = {ω | |walkSum X (m - k) ω| < δ} := by
    ext ω; simp [W, walkSum_def]
  have hind_km := (indepFun_prefix_shift hmeas hind k).measure_inter_preimage_eq_mul
    (firstVisitIcoBlock k x δ) W (measurableSet_firstVisitIcoBlock k x δ) hW_meas
  have hid_km := (identDistrib_shift_seq hind hident k).measure_mem_eq hW_meas
  calc P.real (Ak ∩ {ω | |walkSum X m ω - walkSum X k ω| < δ})
      = (P (((fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' (firstVisitIcoBlock k x δ)) ∩
          ((fun ω (i : ℕ) ↦ X (k + i) ω) ⁻¹' W))).toReal := by
        rw [hA_pre, hdiff_pre]; rfl
    _ = (P ((fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' (firstVisitIcoBlock k x δ))).toReal *
          (P ((fun ω (i : ℕ) ↦ X i ω) ⁻¹' W)).toReal := by
        rw [hind_km, hid_km, ENNReal.toReal_mul]
    _ = P.real Ak * P.real {ω | |walkSum X (m - k) ω| < δ} := by
        rw [← hA_pre, hW_eq]; rfl

private lemma sum_range_measureReal_walkSum_mem_Ico_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (x δ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), P.real {ω | walkSum X m ω ∈ Set.Ico x (x + δ)} ≤
      ∑ j ∈ Finset.range (N + 1), P.real {ω | |walkSum X j ω| < δ} := by
  classical
  have hIco_walk : ∀ r : ℕ, MeasurableSet {ω | walkSum X r ω ∈ Set.Ico x (x + δ)} := fun r ↦ by
    rw [show {ω | walkSum X r ω ∈ Set.Ico x (x + δ)} =
        {ω | x ≤ walkSum X r ω} ∩ {ω | walkSum X r ω < x + δ} by ext; simp]
    exact (measurableSet_le measurable_const (measurable_walkSum hmeas r)).inter
      (measurableSet_lt (measurable_walkSum hmeas r) measurable_const)
  let A (k : ℕ) : Set Ω :=
    {ω | (∀ j < k, walkSum X j ω ∉ Set.Ico x (x + δ)) ∧ walkSum X k ω ∈ Set.Ico x (x + δ)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    rw [show A k = (⋂ j ∈ Finset.range k, {ω | walkSum X j ω ∈ Set.Ico x (x + δ)}ᶜ) ∩
        {ω | walkSum X k ω ∈ Set.Ico x (x + δ)} by ext ω; simp [A, Finset.mem_range]]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ (hIco_walk j).compl).inter (hIco_walk k)
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) A := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact h2.1 k₁ hlt h1.2
    · exact hne rfl
    · exact h1.1 k₂ hgt h2.2
  have hterm_le : ∀ m ∈ Finset.range (N + 1),
      P.real {ω | walkSum X m ω ∈ Set.Ico x (x + δ)} ≤
        ∑ k ∈ Finset.range (m + 1),
          P.real (A k) * P.real {ω | |walkSum X (m - k) ω| < δ} := fun m _ ↦ by
    let B (k : ℕ) : Set Ω := A k ∩ {ω | |walkSum X m ω - walkSum X k ω| < δ}
    have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
      (hA_meas k).inter (measurableSet_Iio.preimage (continuous_abs.measurable.comp
        ((measurable_walkSum hmeas m).sub (measurable_walkSum hmeas k))))
    have hB_disj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) B := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact h2.1.1 k₁ hlt h1.1.2
      · exact hne rfl
      · exact h1.1.1 k₂ hgt h2.1.2
    have hsub : {ω | walkSum X m ω ∈ Set.Ico x (x + δ)} ⊆
        ⋃ k ∈ Finset.range (m + 1), B k := by
      intro ω hω
      have hex : ∃ k, walkSum X k ω ∈ Set.Ico x (x + δ) := ⟨m, hω⟩
      let k := Nat.find hex
      have hk_mem : walkSum X k ω ∈ Set.Ico x (x + δ) := Nat.find_spec hex
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hω)),
          ⟨fun j hj ↦ Nat.find_min hex hj, hk_mem⟩, ?_⟩⟩
      rw [Set.mem_ofPred_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hω.2, hk_mem.1], by linarith [hω.1, hk_mem.2]⟩
    have hmono := measureReal_mono (μ := P) hsub (measure_ne_top P _)
    rw [measureReal_biUnion_finset hB_disj fun k _ ↦ hB_meas k] at hmono
    refine hmono.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    exact measureReal_firstVisit_inter_eq hmeas hind hident x δ k m
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (A k) rfl
  have hsum1 : ∑ m ∈ Finset.range (N + 1), P.real {ω | walkSum X m ω ∈ Set.Ico x (x + δ)} ≤
      ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1),
        P.real (A k) * P.real {ω | |walkSum X (m - k) ω| < δ} :=
    Finset.sum_le_sum hterm_le
  have hsum_A : ∑ k ∈ Finset.range (N + 1), P.real (A k) ≤ 1 := by
    rw [← measureReal_biUnion_finset hA_disj fun k _ ↦ hA_meas k]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact hsum1.trans (sum_range_mul_shift_le (fun k ↦ P.real (A k))
    (fun j ↦ P.real {ω | |walkSum X j ω| < δ}) N
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) hsum_A)

private lemma sum_range_measureReal_abs_walkSum_lt_mul_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} ≤
      (2 * (M : ℝ)) * ∑ j ∈ Finset.range (N + 1), P.real {ω | |walkSum X j ω| < δ} := by
  let S_ico := Finset.Ico (-(M : ℤ)) (M : ℤ)
  have hcover : ∀ m : ℕ, {ω | |walkSum X m ω| < (M : ℝ) * δ} ⊆
      ⋃ l ∈ S_ico, {ω | walkSum X m ω ∈ Set.Ico ((l : ℝ) * δ) ((l : ℝ) * δ + δ)} := by
    intro m ω hω
    rw [Set.mem_ofPred_eq, abs_lt] at hω
    let l : ℤ := Int.floor (walkSum X m ω / δ)
    have hl_ge : -(M : ℤ) ≤ l := Int.le_floor.mpr <| by
      rw [Int.cast_neg, Int.cast_natCast, le_div_iff₀ hδ]; linarith [hω.1]
    have hl_lt : l < (M : ℤ) := by
      rw [← Int.cast_lt (R := ℝ)]
      exact_mod_cast (Int.floor_le (walkSum X m ω / δ)).trans_lt ((div_lt_iff₀ hδ).mpr hω.2)
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hl_ge, hl_lt⟩, ?_⟩⟩
    have hfl := Int.floor_le (walkSum X m ω / δ)
    have hlt := Int.lt_floor_add_one (walkSum X m ω / δ)
    exact ⟨(le_div_iff₀ hδ).mp hfl, by linarith [(div_lt_iff₀ hδ).mp hlt]⟩
  have hterm : ∀ m ∈ Finset.range (N + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} ≤
      ∑ l ∈ S_ico, P.real {ω | walkSum X m ω ∈ Set.Ico ((l : ℝ) * δ) ((l : ℝ) * δ + δ)} :=
    fun m _ ↦ (measureReal_mono (hcover m) (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le S_ico _)
  have hcard : (S_ico.card : ℝ) = 2 * (M : ℝ) := by
    have h1 : S_ico.card = 2 * M := by simp only [S_ico, Int.card_Ico]; omega
    exact_mod_cast h1
  calc ∑ m ∈ Finset.range (N + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ}
      ≤ ∑ m ∈ Finset.range (N + 1),
          ∑ l ∈ S_ico, P.real {ω | walkSum X m ω ∈ Set.Ico ((l : ℝ) * δ) ((l : ℝ) * δ + δ)} :=
        Finset.sum_le_sum hterm
    _ = ∑ l ∈ S_ico, ∑ m ∈ Finset.range (N + 1),
          P.real {ω | walkSum X m ω ∈ Set.Ico ((l : ℝ) * δ) ((l : ℝ) * δ + δ)} :=
        Finset.sum_comm
    _ ≤ ∑ _l ∈ S_ico, ∑ j ∈ Finset.range (N + 1), P.real {ω | |walkSum X j ω| < δ} :=
        Finset.sum_le_sum fun l _ ↦
          sum_range_measureReal_walkSum_mem_Ico_le hmeas hind hident ((l : ℝ) * δ) δ N
    _ = (2 * (M : ℝ)) * ∑ j ∈ Finset.range (N + 1), P.real {ω | |walkSum X j ω| < δ} := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- **Visit-probability divergence for mean-zero walks**: for any integrable i.i.d. real-valued
random walk with `∫ ω, X 0 ω ∂P = 0` and any `δ > 0`, the visit probabilities
`P.real {ω | |walkSum X m ω| < δ}` are non-summable. -/
theorem not_summable_visit_prob_of_integral_eq_zero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) {δ : ℝ} (hδ : 0 < δ) :
    ¬ Summable fun m : ℕ ↦ P.real {ω | |walkSum X m ω| < δ} := by
  intro hsum
  let C : ℝ := ∑' m : ℕ, P.real {ω | |walkSum X m ω| < δ}
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ measureReal_nonneg
  let ε : ℝ := δ / (8 * (C + 1))
  have hε_pos : 0 < ε := by positivity
  have hslln : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 0) := by
    simpa only [hzero] using strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij) hident
  let F (K : ℕ) : Set Ω := {ω | ∀ m : ℕ, K + 1 ≤ m → |walkSum X m ω| < ε * (m : ℝ)}
  have hF_mono : Monotone F := fun _ _ hKL _ hω m hm ↦ hω m (by omega)
  have hF_union : ∀ᵐ ω ∂P, ω ∈ ⋃ K : ℕ, F K := by
    filter_upwards [hslln] with ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω.eventually (Metric.ball_mem_nhds 0 hε_pos))
    refine Set.mem_iUnion.mpr ⟨K, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hdiv := hK m (by omega)
    rw [Real.dist_eq, sub_zero, ← walkSum_def, abs_div, abs_of_pos hm_pos,
      div_lt_iff₀ hm_pos] at hdiv
    exact hdiv
  have huniv_eq : P (⋃ K : ℕ, F K) = 1 := by
    have hm : MeasurableSet (⋃ K : ℕ, F K) := MeasurableSet.iUnion fun K ↦ by
      rw [show F K = ⋂ m : ℕ, {ω | K + 1 ≤ m → |walkSum X m ω| < ε * (m : ℝ)} by ext; simp [F]]
      refine MeasurableSet.iInter fun m ↦ ?_
      by_cases hm_ge : K + 1 ≤ m
      · simp only [hm_ge, true_imp_iff]
        exact measurableSet_Iio.preimage
          (continuous_abs.measurable.comp (measurable_walkSum hmeas m))
      · simp [hm_ge]
    have hc : P (⋃ K : ℕ, F K)ᶜ = 0 := ae_iff.mp hF_union
    rw [← measure_univ (μ := P), ← measure_add_measure_compl hm, hc, add_zero]
  have hreal_lim : Tendsto (fun K ↦ P.real (F K)) atTop (𝓝 1) :=
    ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (huniv_eq ▸ tendsto_measure_iUnion_atTop hF_mono)).congr fun _ ↦ rfl
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hreal_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let K : ℕ := K₀ + 1
  have hFK : 1 / 2 ≤ P.real (F K₀) := (hK₀ K₀ le_rfl).le
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (8 * C + 2 * (K : ℝ) + 8)
  let n : ℕ := max n₀ (2 * K)
  have hn_K : K ≤ n := by omega
  have hn_ge : 8 * C + 2 * (K : ℝ) + 8 ≤ (n : ℝ) :=
    hn₀.trans (by exact_mod_cast le_max_left n₀ (2 * K))
  let M : ℕ := Nat.ceil (ε * (n : ℝ) / δ)
  have hM_lt : (M : ℝ) < ε * (n : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_mul : ε * (n : ℝ) ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hsub_m : ∀ m ∈ Finset.Icc K n, F K₀ ⊆ {ω | |walkSum X m ω| < (M : ℝ) * δ} :=
    fun m hm _ hω ↦ (hω m (Finset.mem_Icc.mp hm).1).trans_le
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
        hε_pos.le).trans hM_mul)
  have hIcc_sub : Finset.Icc K n ⊆ Finset.range (n + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
  have hcard_Icc : ((Finset.Icc K n).card : ℝ) = (n : ℝ) + 1 - (K : ℝ) := by
    rw [Nat.card_Icc K n, Nat.cast_sub (by omega)]; push_cast; rfl
  have hlower : ((n : ℝ) + 1 - (K : ℝ)) * (1 / 2) ≤
      ∑ m ∈ Finset.range (n + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} :=
    calc ((n : ℝ) + 1 - (K : ℝ)) * (1 / 2)
        = ∑ _m ∈ Finset.Icc K n, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
      _ ≤ ∑ m ∈ Finset.Icc K n, P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} :=
          Finset.sum_le_sum fun m hm ↦ hFK.trans (measureReal_mono (hsub_m m hm))
      _ ≤ ∑ m ∈ Finset.range (n + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦ measureReal_nonneg
  have hupper : ∑ m ∈ Finset.range (n + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ} ≤
      (n : ℝ) / 4 + 2 * (C + 1) := by
    have hcov := sum_range_measureReal_abs_walkSum_lt_mul_le hmeas hind hident M hδ n
    have hpartial : ∑ j ∈ Finset.range (n + 1), P.real {ω | |walkSum X j ω| < δ} ≤ C :=
      hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ measureReal_nonneg
    have hC_pos : 0 < C + 1 := by linarith
    have heps_eq : 2 * (ε * (n : ℝ) / δ + 1) * (C + 1) = (n : ℝ) / 4 + 2 * (C + 1) := by
      dsimp only [ε]; field_simp [hδ.ne', hC_pos.ne']; ring
    calc ∑ m ∈ Finset.range (n + 1), P.real {ω | |walkSum X m ω| < (M : ℝ) * δ}
        ≤ (2 * (M : ℝ)) * ∑ j ∈ Finset.range (n + 1), P.real {ω | |walkSum X j ω| < δ} := hcov
      _ ≤ (2 * (M : ℝ)) * C := mul_le_mul_of_nonneg_left hpartial (by positivity)
      _ ≤ (2 * (ε * (n : ℝ) / δ + 1)) * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_lt.le zero_le_two) hC_nn
      _ ≤ (2 * (ε * (n : ℝ) / δ + 1)) * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (n : ℝ) / 4 + 2 * (C + 1) := heps_eq
  linarith

/-- **Neighborhood recurrence for integrable mean-zero walks**: for any integrable i.i.d.
real-valued random walk with `∫ ω, X 0 ω ∂P = 0` and any `ε > 0`, almost surely the partial sums
return to `(-ε, ε)` infinitely often. -/
theorem meanZero_walk_frequently_abs_lt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |walkSum X n ω| < ε := by
  simpa only [walkSum_def] using
    frequently_abs_sum_lt_of_not_summable_visit_prob hmeas hind hident
      (fun _ hδ ↦ not_summable_visit_prob_of_integral_eq_zero hmeas hind hident hint hzero hδ) hε

/-- **Simultaneous neighborhood recurrence for integrable mean-zero walks**: almost surely `0` is a
cluster point of `n ↦ walkSum X n ω` simultaneously across all `ε > 0`. -/
theorem meanZero_walk_frequently_abs_lt_ae_forall [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, |walkSum X n ω| < ε := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∃ᶠ n in atTop, |walkSum X n ω| < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦
      meanZero_walk_frequently_abs_lt hmeas hind hident hint hzero (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun n hn ↦ lt_trans hn hk

end MeanZeroVisitDivergence

/-! ### 4. Unbounded upper excursions and Spitzer series divergence for nondegenerate walks -/

section MeanZeroUnboundedRecurrence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma exists_pos_prob_gt_of_integral_eq_zero_of_nondeg [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hmeas : Measurable Y) (hint : Integrable Y P)
    (hzero : ∫ ω, Y ω ∂P = 0) (hnondeg : P.real {ω | Y ω = 0} < 1) :
    ∃ a : ℝ, 0 < a ∧ 0 < P.real {ω | a < Y ω} := by
  by_contra hall
  push Not at hall
  have hzero_nat : ∀ n : ℕ, P {ω | 1 / ((n : ℝ) + 1) < Y ω} = 0 := fun n ↦
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp
      (le_antisymm (hall _ (by positivity)) measureReal_nonneg)
  have hsub : {ω | 0 < Y ω} ⊆ ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < Y ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hnull : P {ω | 0 < Y ω} = 0 := measure_mono_null hsub (measure_iUnion_null hzero_nat)
  have hae_nonneg : 0 ≤ᵐ[P] fun ω ↦ -Y ω := by
    rw [EventuallyLE, ae_iff]
    simpa only [Pi.zero_apply, neg_nonneg, not_le] using hnull
  have hae_neg_eq0 : (fun ω ↦ -Y ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint.neg).mp
      (by rw [integral_neg, hzero, neg_zero])
  have hcompl : P {ω | Y ω = 0}ᶜ = 0 :=
    ae_iff.mp (hae_neg_eq0.mono fun ω hω ↦ neg_eq_zero.mp hω)
  have hprob_one : P.real {ω | Y ω = 0} = 1 := by
    have hm : MeasurableSet {ω | Y ω = 0} := (measurableSet_singleton 0).preimage hmeas
    have hadd := measureReal_add_measureReal_compl (μ := P) hm
    rw [show P.real {ω | Y ω = 0}ᶜ = 0 by simp [measureReal_def, hcompl],
      add_zero, probReal_univ] at hadd
    exact hadd
  linarith

private lemma meanZero_walk_prob_forall_le_half_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) {a : ℝ} (ha_pos : 0 < a) (hp_pos : 0 < P.real {ω | a < X 0 ω}) :
    P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ a / 2} = 0 := by
  classical
  let δ : ℝ := a / 2
  have hδ_pos : 0 < δ := half_pos ha_pos
  let F₀ : Set Ω := {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ δ}
  let C (k : ℕ) (ω : Ω) : ℕ := ((Finset.range k).filter fun j ↦ |walkSum X j ω| < δ).card
  let U (M k : ℕ) : Set Ω :=
    {ω | C k ω = M ∧ |walkSum X k ω| < δ ∧ ∀ j < k, |walkSum X j ω| < δ → X j ω ≤ a}
  let V (M k : ℕ) : Set (Fin k → ℝ) :=
    ((fun v : Fin k → ℝ ↦ ∑ j ∈ Finset.range k,
      ({u : Fin k → ℝ | |finPrefSum u j| < δ}.indicator (fun _ ↦ (1 : ℕ)) v)) ⁻¹' {M}) ∩
      ((fun v : Fin k → ℝ ↦ |finPrefSum v k|) ⁻¹' Set.Iio δ) ∩
      ⋂ j : Fin k, (((fun v : Fin k → ℝ ↦ |finPrefSum v j.val|) ⁻¹' Set.Iio δ)ᶜ ∪
        ((fun v : Fin k → ℝ ↦ v j) ⁻¹' Set.Iic a))
  have hV_meas : ∀ M k, MeasurableSet (V M k) := fun M k ↦ by
    have hcnt_meas : Measurable (fun v : Fin k → ℝ ↦ ∑ j ∈ Finset.range k,
        ({u : Fin k → ℝ | |finPrefSum u j| < δ}.indicator (fun _ ↦ (1 : ℕ)) v)) :=
      Finset.measurable_sum _ fun j _ ↦ Measurable.indicator measurable_const
        (measurableSet_Iio.preimage (continuous_abs.measurable.comp (measurable_finPrefSum j)))
    exact ((measurableSet_singleton M).preimage hcnt_meas |>.inter
      (measurableSet_Iio.preimage (continuous_abs.measurable.comp
        (measurable_finPrefSum k)))).inter
      (MeasurableSet.iInter fun j ↦
        ((measurableSet_Iio.preimage (continuous_abs.measurable.comp
          (measurable_finPrefSum j.val))).compl).union
          (measurableSet_Iic.preimage (measurable_pi_apply j)))
  have hV_mem : ∀ M k (v : Fin k → ℝ), v ∈ V M k ↔
      ((Finset.range k).filter fun j ↦ |finPrefSum v j| < δ).card = M ∧
        |finPrefSum v k| < δ ∧ ∀ j : Fin k, |finPrefSum v j.val| < δ → v j ≤ a := fun M k v ↦ by
    have hcnt_eq : (∑ j ∈ Finset.range k,
        ({u : Fin k → ℝ | |finPrefSum u j| < δ}.indicator (fun _ ↦ (1 : ℕ)) v)) =
        ((Finset.range k).filter fun j ↦ |finPrefSum v j| < δ).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : |finPrefSum v j| < δ <;> simp [hj]
    simp only [V, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hcnt_eq,
      Set.mem_Iio, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_Iic]
    rw [and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact ⟨fun h j hj ↦ (h j).resolve_left (not_not.mpr hj), fun h j ↦
      if hj : |finPrefSum v j.val| < δ then Or.inr (h j hj) else Or.inl hj⟩
  have hU_pre : ∀ M k, U M k = (fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' (V M k) := fun M k ↦ by
    ext ω
    rw [Set.mem_preimage, hV_mem M k]
    simp only [U, C, Set.mem_ofPred_eq]
    have h0 : ∀ j ≤ k, finPrefSum (fun i : Fin k ↦ X i.val ω) j = walkSum X j ω := fun j hj ↦ by
      simpa using finPrefSum_eq_walkSum X 0 k j hj ω
    have hcard : ((Finset.range k).filter fun j ↦ |walkSum X j ω| < δ).card =
        ((Finset.range k).filter fun j ↦
          |finPrefSum (fun i : Fin k ↦ X i.val ω) j| < δ).card := by
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj, by rwa [h0 j hj.le]⟩,
        fun ⟨hj, hlt⟩ ↦ ⟨hj, by rwa [h0 j hj.le] at hlt⟩⟩
    rw [hcard, h0 k le_rfl]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact ⟨fun h j hj ↦ h j.val j.isLt (by rwa [← h0 j.val j.isLt.le]),
      fun h j hj hlt ↦ h ⟨j, hj⟩ (by rwa [h0 j hj.le])⟩
  have hU_meas : ∀ M k, MeasurableSet (U M k) := fun M k ↦ by
    rw [hU_pre M k]
    exact (hV_meas M k).preimage (measurable_pi_iff.mpr fun i ↦ hmeas i.val)
  have hU_disj : ∀ M, Pairwise fun k₁ k₂ ↦ Disjoint (U M k₁) (U M k₂) := fun M k₁ k₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hlt_sub : ∀ {a b : ℕ}, a < b → C a ω = M → C b ω = M → |walkSum X a ω| < δ → False :=
      fun {a b} hab ha hb ha_abs ↦ by
        have hsub : (Finset.range a).filter (fun j ↦ |walkSum X j ω| < δ) ⊂
            (Finset.range b).filter (fun j ↦ |walkSum X j ω| < δ) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, ha_abs⟩, ?_⟩
            simp [Finset.mem_filter, Finset.mem_range]
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact ⟨hj.1.trans hab, hj.2⟩
        have hclt : C a ω < C b ω := Finset.card_lt_card hsub
        rw [ha, hb] at hclt
        exact lt_irrefl M hclt
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_sub hlt h1.1 h2.1 h1.2.1
    · exact hlt_sub hlt h2.1 h1.1 h2.2.1
  have hind_Uk : ∀ k, IndepFun (fun ω (i : Fin k) ↦ X i.val ω) (X k) P := fun k ↦ by
    have hind_set := hind.indepFun_finset (Finset.range k) {k}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hmeas
    let φ₁ : (Finset.range k → ℝ) → (Fin k → ℝ) := fun u i ↦ u ⟨i.val, Finset.mem_range.mpr i.isLt⟩
    let φ₂ : (({k} : Finset ℕ) → ℝ) → ℝ := fun u ↦ u ⟨k, Finset.mem_singleton_self k⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range k)
    have hφ₂ : Measurable φ₂ :=
      measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
    exact hind_set.comp hφ₁ hφ₂
  let q : ℝ≥0∞ := P {ω | X 0 ω ≤ a}
  have hU_step : ∀ M r, U (M + 1) r ⊆ ⋃ k : ℕ, (U M k ∩ {ω | X k ω ≤ a}) := by
    intro M r ω hω
    let T : Finset ℕ := (Finset.range r).filter fun j ↦ |walkSum X j ω| < δ
    have hT_ne : T.Nonempty := by
      rw [← Finset.card_pos]
      change 0 < C r ω
      rw [hω.1]; exact Nat.succ_pos M
    let k : ℕ := T.max' hT_ne
    have hk_T : k ∈ T := Finset.max'_mem T hT_ne
    have hk_lt : k < r := Finset.mem_range.mp (Finset.mem_filter.mp hk_T).1
    have hk_abs : |walkSum X k ω| < δ := (Finset.mem_filter.mp hk_T).2
    have hT'_eq : (Finset.range k).filter (fun j ↦ |walkSum X j ω| < δ) = T.erase k := by
      ext j
      constructor
      · intro hj
        have hj' := Finset.mem_filter.mp hj
        have hjk : j < k := Finset.mem_range.mp hj'.1
        exact Finset.mem_erase.mpr
          ⟨hjk.ne, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans hk_lt), hj'.2⟩⟩
      · intro hj
        have hj' := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (lt_of_le_of_ne (Finset.le_max' T j hj'.2) hj'.1), (Finset.mem_filter.mp hj'.2).2⟩
    have hCk : C k ω = M := by
      change ((Finset.range k).filter fun j ↦ |walkSum X j ω| < δ).card = M
      rw [hT'_eq, Finset.card_erase_of_mem hk_T]
      change C r ω - 1 = M
      rw [hω.1, Nat.add_sub_cancel]
    refine Set.mem_iUnion.mpr ⟨k, ⟨hCk, hk_abs, fun j hj hlt ↦ hω.2.2 j (hj.trans hk_lt) hlt⟩,
      hω.2.2 k hk_lt hk_abs⟩
  have hU_bound : ∀ M : ℕ, P (⋃ k : ℕ, U M k) ≤ q ^ M := by
    intro M
    induction M with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ M ih =>
      calc P (⋃ k : ℕ, U (M + 1) k)
          ≤ P (⋃ k : ℕ, (U M k ∩ {ω | X k ω ≤ a})) :=
            measure_mono (Set.iUnion_subset (hU_step M))
        _ ≤ ∑' k : ℕ, P (U M k ∩ {ω | X k ω ≤ a}) := measure_iUnion_le _
        _ = ∑' k : ℕ, P (U M k) * q := by
            refine tsum_congr fun k ↦ ?_
            have hpre_a : X k ⁻¹' Set.Iic a = {ω | X k ω ≤ a} := rfl
            have hmul := (hind_Uk k).measure_inter_preimage_eq_mul (V M k) (Set.Iic a)
              (hV_meas M k) measurableSet_Iic
            have hid := (hident k).measure_mem_eq (measurableSet_Iic (a := a))
            rw [hU_pre M k, ← hpre_a, hmul, hid]
            rfl
        _ = (∑' k : ℕ, P (U M k)) * q := ENNReal.tsum_mul_right
        _ = P (⋃ k : ℕ, U M k) * q := by
            rw [measure_iUnion (hU_disj M) (hU_meas M)]
        _ ≤ q ^ M * q := by gcongr
        _ = q ^ (M + 1) := (pow_succ q M).symm
  have hF_sub : ∀ M : ℕ, F₀ ∩ {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ} ⊆ ⋃ k : ℕ, U M k := by
    intro M ω ⟨hF₀, hfreq⟩
    have hX_le : ∀ j : ℕ, |walkSum X j ω| < δ → X j ω ≤ a := fun j hj ↦ by
      by_contra hgt
      push Not at hgt
      have h1 : walkSum X (j + 1) ω ≤ δ := hF₀ (j + 1) (Nat.succ_pos j)
      rw [walkSum_succ] at h1
      have h2 := (abs_lt.mp hj).1
      dsimp only [δ] at h1 h2
      linarith
    have hex_M : ∃ k : ℕ, C k ω = M ∧ |walkSum X k ω| < δ := by
      induction M with
      | zero => exact ⟨0, by simp [C, walkSum_zero, hδ_pos]⟩
      | succ M ih =>
        obtain ⟨k, hCk, hk_abs⟩ := ih
        have hex_next : ∃ r : ℕ, k < r ∧ |walkSum X r ω| < δ := by
          obtain ⟨r, hr1, hr2⟩ := Filter.frequently_atTop.mp hfreq (k + 1)
          exact ⟨r, by omega, hr2⟩
        let k' := Nat.find hex_next
        have hk'_spec := Nat.find_spec hex_next
        have hfilt : (Finset.range k').filter (fun j ↦ |walkSum X j ω| < δ) =
            insert k ((Finset.range k).filter fun j ↦ |walkSum X j ω| < δ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hj_lt, hj_abs⟩
            rcases lt_trichotomy j k with hjk | rfl | hkj
            · exact Or.inr ⟨hjk, hj_abs⟩
            · exact Or.inl rfl
            · exact absurd ⟨hkj, hj_abs⟩ (Nat.find_min hex_next hj_lt)
          · rintro (rfl | ⟨hjk, hj_abs⟩)
            · exact ⟨hk'_spec.1, hk_abs⟩
            · exact ⟨hjk.trans hk'_spec.1, hj_abs⟩
        have hk_notMem : k ∉ (Finset.range k).filter fun j ↦ |walkSum X j ω| < δ := by
          simp [Finset.mem_filter, Finset.mem_range]
        refine ⟨k', ?_, hk'_spec.2⟩
        change ((Finset.range k').filter fun j ↦ |walkSum X j ω| < δ).card = M + 1
        rw [hfilt, Finset.card_insert_of_notMem hk_notMem]
        exact congrArg (· + 1) hCk
    obtain ⟨k, hCk, hk_abs⟩ := hex_M
    exact Set.mem_iUnion.mpr ⟨k, hCk, hk_abs, fun j _ hj ↦ hX_le j hj⟩
  have hq_lt1 : q.toReal < 1 := by
    have hm : MeasurableSet {ω | X 0 ω ≤ a} := measurableSet_le (hmeas 0) measurable_const
    have hc : {ω | X 0 ω ≤ a}ᶜ = {ω | a < X 0 ω} := by ext ω; simp
    have hadd := measureReal_add_measureReal_compl (μ := P) hm
    rw [hc, probReal_univ] at hadd
    change q.toReal + P.real {ω | a < X 0 ω} = 1 at hadd
    linarith
  have h_inter_zero : P.real (F₀ ∩ {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hq_lt1) ?_
    filter_upwards with M
    have hle1 : P.real (F₀ ∩ {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}) ≤
        P.real (⋃ k : ℕ, U M k) := measureReal_mono (hF_sub M) (measure_ne_top P _)
    have hle2 : P.real (⋃ k : ℕ, U M k) ≤ q.toReal ^ M := by
      have h := ENNReal.toReal_mono (ENNReal.pow_lt_top (measure_lt_top P _)).ne (hU_bound M)
      simpa only [measureReal_def, ENNReal.toReal_pow] using h
    exact hle1.trans hle2
  have hae_freq := meanZero_walk_frequently_abs_lt hmeas hind hident hint hzero hδ_pos
  have hcompl_zero : P {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}ᶜ = 0 := ae_iff.mp hae_freq
  have hF₀_sub : F₀ ⊆ (F₀ ∩ {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}) ∪
      {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}ᶜ := fun ω hω ↦
    if h : ∃ᶠ j in atTop, |walkSum X j ω| < δ then Or.inl ⟨hω, h⟩ else Or.inr h
  have hle_sum := (measureReal_mono hF₀_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [h_inter_zero, show P.real {ω | ∃ᶠ j in atTop, |walkSum X j ω| < δ}ᶜ = 0 by
    simp [measureReal_def, hcompl_zero], zero_add] at hle_sum
  exact le_antisymm hle_sum measureReal_nonneg

private lemma meanZero_walk_ae_forall_frequently_gt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ u : ℝ, ∃ᶠ n in atTop, u < walkSum X n ω := by
  obtain ⟨a, ha_pos, hp_pos⟩ :=
    exists_pos_prob_gt_of_integral_eq_zero_of_nondeg (hmeas 0) hint hzero hnondeg
  let δ : ℝ := a / 2
  have hδ_pos : 0 < δ := half_pos ha_pos
  have hbase_zero : P {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ δ} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp
      (meanZero_walk_prob_forall_le_half_eq_zero hmeas hind hident hint hzero ha_pos hp_pos)
  have hbase_ae : ∀ᵐ ω ∂P, ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum X r ω := by
    rw [ae_iff]
    convert hbase_zero using 2
    ext ω; simp
  have hshift_ae : ∀ s : ℕ,
      ∀ᵐ ω ∂P, ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum (fun i ↦ X (s + i)) r ω := fun s ↦ by
    let E_seq : Set (ℕ → ℝ) := {v | ∃ r : ℕ, 1 ≤ r ∧ δ < ∑ i ∈ Finset.range r, v i}
    have hE_seq_meas : MeasurableSet E_seq := by
      rw [show E_seq = ⋃ r : ℕ, {v : ℕ → ℝ | δ < ∑ i ∈ Finset.range (r + 1), v i} by
        ext v
        simp only [E_seq, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨r, hr1, hr2⟩ ↦ ⟨r - 1, by rwa [Nat.sub_add_cancel hr1]⟩,
          fun ⟨r, hr⟩ ↦ ⟨r + 1, Nat.succ_pos r, hr⟩⟩]
      exact MeasurableSet.iUnion fun r ↦
        measurableSet_lt measurable_const
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    have h0_full : P ((fun ω (i : ℕ) ↦ X i ω) ⁻¹' E_seq) = 1 := by
      have hpre : (fun ω (i : ℕ) ↦ X i ω) ⁻¹' E_seq =
          {ω | ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum X r ω} := by
        ext ω; simp [E_seq, walkSum_def]
      have hm : MeasurableSet ((fun ω (i : ℕ) ↦ X i ω) ⁻¹' E_seq) :=
        hE_seq_meas.preimage (measurable_pi_iff.mpr hmeas)
      have hc : P {ω | ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum X r ω}ᶜ = 0 := ae_iff.mp hbase_ae
      rw [← measure_univ (μ := P), ← measure_add_measure_compl hm, hpre, hc, add_zero]
    have hs_full : P ((fun ω (i : ℕ) ↦ X (s + i) ω) ⁻¹' E_seq) = 1 := by
      rw [(identDistrib_shift_seq hind hident s).measure_mem_eq hE_seq_meas]
      exact h0_full
    rw [ae_iff]
    have hpre_s : (fun ω (i : ℕ) ↦ X (s + i) ω) ⁻¹' E_seq =
        {ω | ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum (fun i ↦ X (s + i)) r ω} := by
      ext ω; simp [E_seq, walkSum_def]
    have hm_s : MeasurableSet ((fun ω (i : ℕ) ↦ X (s + i) ω) ⁻¹' E_seq) :=
      hE_seq_meas.preimage (measurable_pi_iff.mpr fun i ↦ hmeas (s + i))
    have hadd := measure_add_measure_compl (μ := P) hm_s
    rw [hs_full, measure_univ] at hadd
    have hc_zero : P ((fun ω (i : ℕ) ↦ X (s + i) ω) ⁻¹' E_seq)ᶜ = 0 := by
      simpa using (ENNReal.add_right_inj ENNReal.one_ne_top).mp
        (hadd.trans (add_zero (1 : ℝ≥0∞)).symm)
    have hpre_c : ((fun ω (i : ℕ) ↦ X (s + i) ω) ⁻¹' E_seq)ᶜ =
        {ω | ¬ ∃ r : ℕ, 1 ≤ r ∧ δ < walkSum (fun i ↦ X (s + i)) r ω} := by
      rw [hpre_s]; rfl
    rwa [← hpre_c]
  filter_upwards [ae_all_iff.mpr hshift_ae] with ω hω u
  have hmul : ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (m : ℝ) * δ < walkSum X k ω := by
    intro m
    induction m with
    | zero =>
      obtain ⟨r, hr1, hr2⟩ := hω 0
      refine ⟨r, hr1, ?_⟩
      simpa [walkSum_def] using lt_trans hδ_pos hr2
    | succ m ih =>
      obtain ⟨k, hk1, hk_gt⟩ := ih
      obtain ⟨r, hr1, hr2⟩ := hω k
      refine ⟨k + r, by omega, ?_⟩
      rw [walkSum_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_lt_add hk_gt hr2
  rw [Filter.frequently_atTop]
  intro N
  let B : ℝ := max u (walkMax X N ω)
  obtain ⟨m, hm⟩ := exists_nat_ge (B / δ)
  have hm_mul : B ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm
  obtain ⟨k, _, hk_gt⟩ := hmul m
  have hB_lt : B < walkSum X k ω := hm_mul.trans_lt hk_gt
  have hk_gt_N : N < k := by
    by_contra hle
    push Not at hle
    have hle_max := walkSum_le_walkMax X hle ω
    have hle_B : walkMax X N ω ≤ B := le_max_right u (walkMax X N ω)
    linarith
  exact ⟨k, hk_gt_N.le, (le_max_left u (walkMax X N ω)).trans_lt hB_lt⟩

/-- **Unbounded positive excursions of nondegenerate mean-zero walks**: for any integrable i.i.d.
real-valued walk with `∫ ω, X 0 ω ∂P = 0` and `P.real {ω | X 0 ω = 0} < 1`, and for any `u : ℝ`,
almost surely `walkSum X k ω > u` for some `k ≥ 1`. -/
theorem meanZero_walk_ae_exists_gt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω := by
  filter_upwards [meanZero_walk_ae_forall_frequently_gt hmeas hind hident hint hzero hnondeg] with
    ω hω
  obtain ⟨k, hk1, hk2⟩ := Filter.frequently_atTop.mp (hω u) 1
  exact ⟨k, hk1, hk2⟩

/-- **Unit probability of crossing any level** for nondegenerate integrable mean-zero walks. -/
theorem meanZero_walk_prob_exists_gt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) (u : ℝ) :
    P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω} = 1 := by
  have hae := meanZero_walk_ae_exists_gt hmeas hind hident hint hzero hnondeg u
  have hc_zero : P {ω | ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω}ᶜ = 0 := ae_iff.mp hae
  have hm : MeasurableSet {ω | ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω} := by
    rw [show {ω | ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω} =
        ⋃ k : ℕ, {ω | u < walkSum X (k + 1) ω} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨k - 1, by rwa [Nat.sub_add_cancel hk1]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, hk⟩⟩]
    exact MeasurableSet.iUnion fun k ↦
      measurableSet_lt measurable_const (measurable_walkSum hmeas (k + 1))
  have hadd := measureReal_add_measureReal_compl (μ := P) hm
  rw [show P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ u < walkSum X k ω}ᶜ = 0 by
    simp [measureReal_def, hc_zero], add_zero, probReal_univ] at hadd
  exact hadd

/-- **Zero persistence probability below any upper barrier** for nondegenerate integrable mean-zero
walks. -/
theorem meanZero_walk_prob_forall_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) (u : ℝ) :
    P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ u} = 0 := by
  have hae := meanZero_walk_ae_exists_gt hmeas hind hident hint hzero hnondeg u
  have hzero_p : P {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ u} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext ω
    simp [not_exists, not_and, not_lt]
  simp [measureReal_def, hzero_p]

/-- **Frequent crossing of every real threshold** for nondegenerate integrable mean-zero walks. -/
theorem meanZero_walk_frequently_gt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, u < walkSum X n ω := by
  filter_upwards [meanZero_walk_ae_forall_frequently_gt hmeas hind hident hint hzero hnondeg] with
    ω hω
  exact hω u

/-- **Spitzer series divergence for nondegenerate mean-zero walks**: for any integrable i.i.d.
real-valued walk with `∫ ω, X 0 ω ∂P = 0` and `P.real {ω | X 0 ω = 0} < 1`, the Spitzer series
`∑' k, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)` diverges. -/
theorem not_summable_spitzer_pos_of_meanZero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hzero : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P.real {ω | X 0 ω = 0} < 1) :
    ¬ Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) :=
  not_summable_spitzer_pos_of_persistNonpos_eq_zero hmeas hind hident
    (meanZero_walk_prob_forall_le hmeas hind hident hint hzero hnondeg 0)

end MeanZeroUnboundedRecurrence

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma iIndepFun_const_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) :
    iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, c ∈ sets i
  · have hl : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
    have hr : ∀ i ∈ S, P ((fun _ : Ω ↦ c) ⁻¹' sets i) = 1 := fun i hi ↦ by
      have : (fun _ : Ω ↦ c) ⁻¹' sets i = Set.univ := by ext ω; simp [hall i hi]
      rw [this, measure_univ]
    rw [hl, measure_univ, Finset.prod_eq_one hr]
  · push Not at hall
    obtain ⟨j, hjS, hj⟩ := hall
    have hl : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; exact hj (h j hjS)
    have hj0 : P ((fun _ : Ω ↦ c) ⁻¹' sets j) = 0 := by
      have : (fun _ : Ω ↦ c) ⁻¹' sets j = ∅ := by ext ω; simp [hj]
      rw [this, measure_empty]
    rw [hl, measure_empty,
      (Finset.prod_eq_zero (f := fun i ↦ P ((fun _ : Ω ↦ c) ⁻¹' sets i)) hjS hj0).symm]

/-- Positive witness: on the canonical Rademacher product probability space
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))`, the coordinate process is an i.i.d.
nondegenerate integrable mean-zero random walk witnessing neighborhood recurrence, unbounded upper
excursions, zero non-positivity persistence, and divergence of the Spitzer series. -/
theorem exists_meanZeroRecurrence_rademacher_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, Measurable (X n)) ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      Integrable (X 0) P ∧
      ∫ ω, X 0 ω ∂P = 0 ∧
      P.real {ω | X 0 ω = 1} = 1 / 2 ∧
      P.real {ω | X 0 ω = -1} = 1 / 2 ∧
      P.real {ω | X 0 ω = 0} = 0 ∧
      P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 0 ∧
      (¬ Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |walkSum X n ω| < ε) ∧
      (∀ u : ℝ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, u < walkSum X n ω) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hmeas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hmeas j).aemeasurable, (hmeas 0).aemeasurable, (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint : Integrable (X 0) P :=
    (integrable_map_measure aestronglyMeasurable_id (hmeas 0).aemeasurable).mp
      ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure id)
  have hzero : ∫ ω, X 0 ω ∂P = 0 := by
    have h := integral_map (μ := P) (φ := X 0) (hmeas 0).aemeasurable
      (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_id_rademacherMeasure] at h
    exact h.symm
  have hprob_val : ∀ c : ℝ, P.real {ω | X 0 ω = c} = ρ.real {c} := fun c ↦ by
    have hset : {ω | X 0 ω = c} = X 0 ⁻¹' {c} := rfl
    rw [hset, measureReal_def,
      (hmp 0).measure_preimage (measurableSet_singleton c).nullMeasurableSet]
    rfl
  have hprob1 : P.real {ω | X 0 ω = 1} = 1 / 2 := by
    rw [hprob_val 1, measureReal_def, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  have hprobm1 : P.real {ω | X 0 ω = -1} = 1 / 2 := by
    rw [hprob_val (-1), measureReal_def, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  have hprob0 : P.real {ω | X 0 ω = 0} = 0 := by
    rw [hprob_val 0, measureReal_def, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  have hnondeg : P.real {ω | X 0 ω = 0} < 1 := by rw [hprob0]; exact zero_lt_one
  refine ⟨P, X, inferInstance, hmeas, hind, hident, hint, hzero, hprob1, hprobm1, hprob0,
    meanZero_walk_prob_forall_le hmeas hind hident hint hzero hnondeg 0,
    not_summable_spitzer_pos_of_meanZero hmeas hind hident hint hzero hnondeg,
    fun _ hε ↦ meanZero_walk_frequently_abs_lt hmeas hind hident hint hzero hε,
    fun u ↦ meanZero_walk_frequently_gt hmeas hind hident hint hzero hnondeg u⟩

/-- Sharpness witness for nondegeneracy: the deterministic zero walk `X n _ = 0` is i.i.d. and
integrable with `∫ X 0 ∂P = 0`, yet `P.real {X 0 = 0} = 1`, its Spitzer series converges to `0`,
its persistence probability equals `1`, and it never crosses `0` strictly. -/
theorem const_zero_walk_summable_spitzer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 0
    (∀ n, Measurable (X n)) ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      Integrable (X 0) P ∧
      ∫ ω, X 0 ω ∂P = 0 ∧
      P.real {ω | X 0 ω = 0} = 1 ∧
      P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 1 ∧
      (Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < walkSum X k ω) := by
  let X : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hmeas : ∀ n, Measurable (X n) := fun _ ↦ measurable_const
  have hind : iIndepFun X P := iIndepFun_const_real P 0
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun _ ↦
    IdentDistrib.refl measurable_const.aemeasurable
  have hint : Integrable (X 0) P := integrable_zero _ _ P
  have hzero : ∫ ω, X 0 ω ∂P = 0 := integral_zero _ _
  have hprob0 : P.real {ω | X 0 ω = 0} = 1 := by
    rw [show {ω | X 0 ω = 0} = Set.univ by ext ω; simp [X], probReal_univ]
  have hpersist : P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 1 := by
    rw [show {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = Set.univ by ext ω; simp [X, walkSum_def],
      probReal_univ]
  have hterm : ∀ k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0 := fun k ↦ by
    rw [show {ω | 0 < walkSum X (k + 1) ω} = ∅ by ext ω; simp [X, walkSum_def],
      measureReal_empty, zero_div]
  have hsum : Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) :=
    summable_zero.congr fun k ↦ (hterm k).symm
  have htsum : ∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0 := by
    simp_rw [hterm, tsum_zero]
  have hnot : ¬ (∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < walkSum X k ω) := by
    intro hae
    have hnever : ∀ᵐ ω ∂P, ¬ ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < walkSum X k ω :=
      Filter.Eventually.of_forall fun ω ⟨k, _, hk⟩ ↦ by simp [X, walkSum_def] at hk
    have hfalse : ∀ᵐ _ω ∂P, False := by
      filter_upwards [hae, hnever] with _ h1 h2 using h2 h1
    simp [ae_iff] at hfalse
  exact ⟨hmeas, hind, hident, hint, hzero, hprob0, hpersist, hsum, htsum, hnot⟩

/-- Sharpness witness for zero mean: the deterministic unit negative-drift walk `X n _ = -1` is
i.i.d., integrable, and nondegenerate (`P.real {X 0 = 0} = 0 < 1`) with `∫ X 0 ∂P = -1 < 0`, yet
it stays forever non-positive with probability `1`, its Spitzer series converges to `0`, and it is
transient. -/
theorem neg_const_walk_summable_spitzer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ -1
    (∀ n, Measurable (X n)) ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      Integrable (X 0) P ∧
      ∫ ω, X 0 ω ∂P = -1 ∧
      P.real {ω | X 0 ω = 0} = 0 ∧
      P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 1 ∧
      (Summable fun k : ℕ ↦ P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, |walkSum X n ω| < 1) := by
  let X : ℕ → Ω → ℝ := fun _ _ ↦ -1
  have hmeas : ∀ n, Measurable (X n) := fun _ ↦ measurable_const
  have hind : iIndepFun X P := iIndepFun_const_real P (-1)
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun _ ↦
    IdentDistrib.refl measurable_const.aemeasurable
  have hint : Integrable (X 0) P := integrable_const (-1 : ℝ)
  have hmean : ∫ ω, X 0 ω ∂P = -1 := by simp [X]
  have hprob0 : P.real {ω | X 0 ω = 0} = 0 := by
    rw [show {ω | X 0 ω = 0} = ∅ by ext ω; norm_num [X], measureReal_empty]
  have hnd := negDrift_walk_persistNonpos_pos_and_summable hmeas hind hident hint
    (by rw [hmean]; norm_num)
  have hterm : ∀ k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0 := fun k ↦ by
    have hset : {ω | 0 < walkSum X (k + 1) ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, walkSum_def, X,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    rw [hset, measureReal_empty, zero_div]
  have htsum : ∑' k : ℕ, P.real {ω | 0 < walkSum X (k + 1) ω} / ((k : ℝ) + 1) = 0 := by
    simp_rw [hterm, tsum_zero]
  have hpersist : P.real {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 1 := by
    rw [hnd.2.2, htsum, neg_zero, Real.exp_zero]
  have hnot_rec : ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, |walkSum X n ω| < 1) := by
    intro hae
    have hnever : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, |walkSum X n ω| < 1 :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Filter.not_frequently, Filter.eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        simp only [walkSum_def, X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg,
          mul_one, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), not_lt]
        exact_mod_cast hn
    have hfalse : ∀ᵐ _ω ∂P, False := by
      filter_upwards [hae, hnever] with _ h1 h2 using h2 h1
    simp [ae_iff] at hfalse
  exact ⟨hmeas, hind, hident, hint, hmean, hprob0, hpersist, hnd.2.1, htsum, hnot_rec⟩

end Witnesses

end ProbabilityTheory
