module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.Ballot
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.PoissonBridge
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Mixed Poisson (Lefèvre–Picard) Finite-Time Zero-Reserve Ruin and Stop-Loss Formulas

This module extends the finite-time zero-reserve Cramér–Takács–Seal ruin formula and its
stop-loss premium representation to mixed Poisson (Cox) claim arrival processes:

* `ProbabilityTheory.mixedPoissonCount Λ E` defines the time-changed counting process
  `arrivalEpochCount (fun k ω' ↦ ∑ j < k, E j ω') ((Λ ω : ℝ) * t) ω` driven by an `ℝ≥0`-valued
  mixing rate `Λ` of law `ρ` independent of unit-rate exponential inter-arrivals `E` and
  nonnegative i.i.d. claims `U`. This avoids division-by-zero singularities and handles atoms at
  `Λ = 0` cleanly.
* `ProbabilityTheory.hasLaw_mixedPoissonCount`: `mixedPoissonCount Λ E T` has law
  `mixedPoissonMeasure (ρ.map (· * T.toNNReal))` for every `0 ≤ T`.
* `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_integral_min`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_one_sub_setIntegral_cdf`, and
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff`: exact
  Cramér–Takács–Seal and stop-loss formulas for `mixedPoissonCount Λ E`.

## Main declarations

* `ProbabilityTheory.mixedPoissonCount`, `ProbabilityTheory.mixedPoissonCount_def`,
  `ProbabilityTheory.mixedPoissonCount_apply`, `ProbabilityTheory.hasLaw_mixedPoissonCount`.
* `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_integral_min`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_one_sub_setIntegral_cdf`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private arrival and measurability helpers -/

section Helpers

private lemma mixed_integrable_max_one_sub_div_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX_meas : AEMeasurable X P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Integrable (fun ω ↦ max (1 - X ω / a) 0) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (((aemeasurable_const.sub (hX_meas.div_const a)).max aemeasurable_const).aestronglyMeasurable)
    ?_
  filter_upwards [hX_nn] with ω hω
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self 1 (div_nonneg hω ha.le)) zero_le_one

private lemma mixed_ae_nonneg_seq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {μU : Measure ℝ} (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ U i ω := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hμU_nn : ∀ᵐ x ∂μU, x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ Set.mem_Iio.mpr (not_le.mp hx)) h_supp
  exact ((hU_law i).ae_iff measurableSet_Ici.mem).mpr hμU_nn

private lemma mixed_arrival_surv_iff_F_arr {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    {w u : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (htop : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, w j) atTop atTop) :
    (∀ t ∈ Set.Icc 0 T,
      (∑ i ∈ Finset.range (sSup {k : ℕ | (∑ j ∈ Finset.range k, w j) ≤ t}), u i) ≤ c * t) ↔
      ∃ n : ℕ, (∑ j ∈ Finset.range n, w j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), w j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, u i) ≤ c * (∑ j ∈ Finset.range k, w j) := by
  let S_arr : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, w j
  let N_can : ℝ → ℕ := fun r ↦ sSup {k : ℕ | S_arr k ≤ r}
  have hsm : StrictMono S_arr := strictMono_nat_of_lt_succ fun k ↦ by
    simp only [S_arr, Finset.sum_range_succ]; linarith [hpos k]
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
  have hbdd : BddAbove {k : ℕ | S_arr k ≤ T} :=
    ⟨K, fun k (hk : S_arr k ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
  have h0_mem : 0 ∈ {k : ℕ | S_arr k ≤ T} := by simp [S_arr, hT]
  set n0 := N_can T
  have hn0_le : S_arr n0 ≤ T := Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
  have hn0_gt : T < S_arr (n0 + 1) := by
    by_contra! hle
    exact Nat.not_succ_le_self n0 (le_csSup hbdd hle)
  have hN_k : ∀ k : ℕ, N_can (S_arr k) = k := fun k ↦ by
    have hset : {m : ℕ | S_arr m ≤ S_arr k} = {m : ℕ | m ≤ k} := by
      ext m; simp [hsm.le_iff_le]
    rw [show N_can (S_arr k) = sSup {m : ℕ | S_arr m ≤ S_arr k} from rfl, hset]
    exact le_antisymm (csSup_le ⟨0, Nat.zero_le k⟩ fun _ hk ↦ hk)
      (le_csSup ⟨k, fun _ hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
  have hNk_mem : ∀ {r} (hr : r ∈ Set.Icc 0 T), N_can r ≤ n0 ∧ S_arr (N_can r) ≤ r :=
    fun {r} hr ↦ by
    have hbdd_r : BddAbove {k : ℕ | S_arr k ≤ r} :=
      ⟨K, fun k (hk : S_arr k ≤ r) ↦ by by_contra! hgt; linarith [hK k hgt.le, hr.2]⟩
    have h0_r : 0 ∈ {k : ℕ | S_arr k ≤ r} := by simp [S_arr, hr.1]
    exact ⟨csSup_le ⟨0, h0_r⟩ fun k hk ↦ le_csSup hbdd (hk.trans hr.2),
      Nat.sSup_mem ⟨0, h0_r⟩ hbdd_r⟩
  refine ⟨fun hsurv ↦ ⟨n0, hn0_le, hn0_gt, fun k hk ↦ ?_⟩,
    fun ⟨m, hle, hgt, hk_le⟩ r hr ↦ ?_⟩
  · have hk_nn : 0 ≤ S_arr k := by simpa [S_arr] using hsm.monotone (Nat.zero_le k)
    simpa [N_can, S_arr, hN_k k] using hsurv (S_arr k) ⟨hk_nn, (hsm.monotone hk).trans hn0_le⟩
  · have hm_eq : m = n0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [hgt, hn0_le, hsm.monotone (show m + 1 ≤ n0 by omega)]
      · linarith [hn0_gt, hle, hsm.monotone (show n0 + 1 ≤ m by omega)]
    subst hm_eq
    obtain ⟨hNle, hSle⟩ := hNk_mem hr
    exact (hk_le (N_can r) hNle).trans (mul_le_mul_of_nonneg_left hSle hc.le)

private lemma mixed_measurableSet_F_arr (c T : ℝ) :
    MeasurableSet (⋃ n : ℕ,
      {p : (ℕ → ℝ) × (ℕ → ℝ) | (∀ k, 0 < p.1 k) ∧
        (∑ j ∈ Finset.range n, p.1 j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), p.1 j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, p.2 i) ≤
          c * (∑ j ∈ Finset.range k, p.1 j)}) := by
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hpos_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} := by
    rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} =
        ⋂ k, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 < p.1 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst)
  have hle_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) |
      (∑ j ∈ Finset.range n, p.1 j) ≤ T} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
      measurable_const
  have hgt_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) |
      T < ∑ j ∈ Finset.range (n + 1), p.1 j} :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
  have hstep_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
      (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j} := by
    rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
          (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j} =
        ⋂ k : Fin (n + 1), {p : (ℕ → ℝ) × (ℕ → ℝ) |
          (∑ i ∈ Finset.range k.val, p.2 i) ≤ c * ∑ j ∈ Finset.range k.val, p.1 j} by
      ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h k ↦ h k.val (Nat.le_of_lt_succ k.isLt),
        fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le
      (Finset.measurable_sum (Finset.range k.val) fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd)
      (measurable_const.mul (Finset.measurable_sum (Finset.range k.val) fun j _ ↦
        (measurable_pi_apply j).comp measurable_fst))
  rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | (∀ k, 0 < p.1 k) ∧
        (∑ j ∈ Finset.range n, p.1 j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), p.1 j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, p.2 i) ≤
          c * (∑ j ∈ Finset.range k, p.1 j)} =
      {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} ∩
        ({p : (ℕ → ℝ) × (ℕ → ℝ) | (∑ j ∈ Finset.range n, p.1 j) ≤ T} ∩
          ({p : (ℕ → ℝ) × (ℕ → ℝ) | T < ∑ j ∈ Finset.range (n + 1), p.1 j} ∩
            {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
              (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j})) by
    ext p; simp]
  exact hpos_m.inter (hle_m.inter (hgt_m.inter hstep_m))

private lemma mixed_canonical_poisson_ae_pos_top {lam : ℝ} (hlam : 0 < lam) :
    let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
    ∀ᵐ w ∂P_Δ, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ S_arr k w) atTop atTop := by
  intro P_Δ S_arr
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hind_Δ : iIndepFun (fun k (w : ℕ → ℝ) ↦ S_arr (k + 1) w - S_arr k w) P_Δ := by
    simpa [S_arr, Finset.sum_range_succ] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure lam) (X := fun _ x ↦ x)
        fun _ ↦ measurable_id
  have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_Δ) (T_arr := S_arr) hlam
    (fun _ ↦ Finset.sum_range_zero _) hind_Δ
    (fun k ↦ by
      simpa [S_arr, Finset.sum_range_succ] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).hasLaw)
  filter_upwards [hstep] with w ⟨hpos, htop⟩
  exact ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩

private lemma mixed_measurableSet_pos_top_seq :
    MeasurableSet {w : ℕ → ℝ | (∀ k, 0 < w k) ∧
      Tendsto (fun k ↦ ∑ j ∈ Finset.range k, w j) atTop atTop} := by
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  have hm1 : MeasurableSet {w : ℕ → ℝ | ∀ k, 0 < w k} := by
    rw [show {w : ℕ → ℝ | ∀ k, 0 < w k} = ⋂ k, {w | 0 < w k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (measurable_pi_apply k)
  have hm2 : MeasurableSet {w : ℕ → ℝ | Tendsto (fun k ↦ S_arr k w) atTop atTop} := by
    rw [show {w : ℕ → ℝ | Tendsto (fun k ↦ S_arr k w) atTop atTop} =
        ⋂ M : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {w | (M : ℝ) ≤ S_arr k w} by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Filter.tendsto_atTop]
      refine ⟨fun h M ↦ ?_, fun h b ↦ ?_⟩
      · obtain ⟨N, hN⟩ := (h M).exists_forall_of_atTop
        exact ⟨N, fun k hk ↦ hN k hk⟩
      · obtain ⟨M, hM⟩ := exists_nat_ge b
        obtain ⟨N, hN⟩ := h M
        exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hM.trans (hN k hk)⟩]
    exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  exact hm1.inter hm2

private lemma mixed_canonical_exp_product_aemeasurable_sum {lam : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) {T : ℝ} (hT : 0 ≤ T) :
    let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
    let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
    let N_can : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
    AEMeasurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range (N_can T p.1), p.2 i)
      (P_Δ.prod P_U) := by
  intro P_Δ P_U S_arr N_can
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let A : ℕ → Set ((ℕ → ℝ) × (ℕ → ℝ)) := fun n ↦
    {p | (∀ k, 0 < p.1 k) ∧ S_arr n p.1 ≤ T ∧ T < S_arr (n + 1) p.1}
  have hpos_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} := by
    rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} =
        ⋂ k, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 < p.1 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst)
  have hS_m : ∀ k, Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ S_arr k p.1 := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    hpos_m.inter ((measurableSet_le (hS_m n) measurable_const).inter
      (measurableSet_lt measurable_const (hS_m (n + 1))))
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun p hm hn ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k p.1) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  let N_m : (ℕ → ℝ) × (ℕ → ℝ) → ℕ := fun p ↦ ⨆ n : ℕ, (A n).indicator (fun _ ↦ n) p
  have hNm_eq : ∀ n p, p ∈ A n → N_m p = n := fun n p hp ↦ by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      by_cases hk : p ∈ A k
      · obtain rfl : k = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) hk hp
        rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
    · have hbdd : BddAbove (Set.range fun k ↦ (A k).indicator (fun _ ↦ k) p) := by
        refine ⟨n, ?_⟩
        rintro y ⟨k, rfl⟩
        by_cases hk : p ∈ A k
        · obtain rfl : k = n := by
            by_contra hne
            exact Set.disjoint_left.mp (hA_disj hne) hk hp
          dsimp only; rw [Set.indicator_of_mem hk]
        · dsimp only; rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
      exact le_trans (by rw [Set.indicator_of_mem hp]) (le_ciSup hbdd n)
  have hNm_meas : Measurable N_m :=
    Measurable.iSup fun n ↦ measurable_const.indicator (hA_meas n)
  have hNT_ae : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ N_can T p.1) =ᵐ[P_Δ.prod P_U] N_m := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (mixed_canonical_poisson_ae_pos_top hlam)] with ⟨w, u⟩ ⟨hpos, htop⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | S_arr k w ≤ T} :=
      ⟨K, fun k (hk : S_arr k w ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | S_arr k w ≤ T} := by simp [S_arr, hT]
    set n := N_can T w
    have hn_def : n = sSup {k : ℕ | S_arr k w ≤ T} := arrivalEpochCount_apply S_arr T w
    have hn_le : S_arr n w ≤ T := hn_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
    have hn_gt : T < S_arr (n + 1) w := by
      by_contra! hle
      rw [hn_def] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    exact (hNm_eq n (w, u) ⟨hpos, hn_le, hn_gt⟩).symm
  have hsum_meas : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range (N_m p), p.2 i :=
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ ∑ i ∈ Finset.range q.1, q.2.2 i)
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd).comp
      (hNm_meas.prodMk measurable_id)
  exact hsum_meas.aemeasurable.congr (hNT_ae.symm.mono fun p hp ↦ by dsimp only; rw [hp])

end Helpers

/-! ### Mixed Poisson (Lefèvre–Picard) Cramér–Takács–Seal and stop-loss formulas -/

section MixedPoisson

/-- The Cox / time-changed mixed Poisson counting process
`mixedPoissonCount Λ E t ω = arrivalEpochCount (fun k ω' ↦ ∑ j < k, E j ω') ((Λ ω : ℝ) * t) ω`
driven by a nonnegative mixing rate `Λ : Ω → ℝ≥0` and unit-rate exponential inter-arrival times
`E : ℕ → Ω → ℝ`. Defining the time change at `Λ ω * t` avoids division-by-zero singularities
when `Λ` has an atom at `0`. -/
def mixedPoissonCount {Ω : Type*} (Λ : Ω → ℝ≥0) (E : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  arrivalEpochCount (fun k ω' ↦ ∑ j ∈ Finset.range k, E j ω') ((Λ ω : ℝ) * t) ω

/-- Function-level unfolding of `ProbabilityTheory.mixedPoissonCount`. -/
theorem mixedPoissonCount_def {Ω : Type*} (Λ : Ω → ℝ≥0) (E : ℕ → Ω → ℝ) :
    mixedPoissonCount Λ E = fun t ω ↦
      arrivalEpochCount (fun k ω' ↦ ∑ j ∈ Finset.range k, E j ω') ((Λ ω : ℝ) * t) ω := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.mixedPoissonCount`. -/
@[simp, grind =]
theorem mixedPoissonCount_apply {Ω : Type*} (Λ : Ω → ℝ≥0) (E : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    mixedPoissonCount Λ E t ω =
      arrivalEpochCount (fun k ω' ↦ ∑ j ∈ Finset.range k, E j ω') ((Λ ω : ℝ) * t) ω := (rfl)

private lemma aemeasurable_mixedPoissonCount_and_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ}
    {ρ : Measure ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) :
    AEMeasurable (mixedPoissonCount Λ E T) P ∧
      AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ρ := hΛ_law.isProbabilityMeasure_iff.mp inferInstance
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let A_can : ℕ → Set (ℝ≥0 × (ℕ → ℝ)) := fun n ↦
    {p | (∀ k, 0 < p.2 k) ∧ S_arr n p.2 ≤ (p.1 : ℝ) * T ∧ (p.1 : ℝ) * T < S_arr (n + 1) p.2}
  have hpos_m : MeasurableSet {p : ℝ≥0 × (ℕ → ℝ) | ∀ k, 0 < p.2 k} := by
    rw [show {p : ℝ≥0 × (ℕ → ℝ) | ∀ k, 0 < p.2 k} =
        ⋂ k, {p : ℝ≥0 × (ℕ → ℝ) | 0 < p.2 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hS_m : ∀ n, Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ S_arr n p.2 := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  have hΛT_m : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ (p.1 : ℝ) * T :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).mul_const T
  have hA_meas : ∀ n, MeasurableSet (A_can n) := fun n ↦
    hpos_m.inter ((measurableSet_le (hS_m n) hΛT_m).inter
      (measurableSet_lt hΛT_m (hS_m (n + 1))))
  have hA_disj : Pairwise (Disjoint on A_can) := fun m n hmn ↦
    Set.disjoint_left.mpr fun p hm hn ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k p.2) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  let N_can_m : ℝ≥0 × (ℕ → ℝ) → ℕ := fun p ↦ ⨆ n : ℕ, (A_can n).indicator (fun _ ↦ n) p
  have hNcan_eq : ∀ n p, p ∈ A_can n → N_can_m p = n := fun n p hp ↦ by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      by_cases hk : p ∈ A_can k
      · obtain rfl : k = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) hk hp
        rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
    · have hbdd : BddAbove (Set.range fun k ↦ (A_can k).indicator (fun _ ↦ k) p) := by
        refine ⟨n, ?_⟩
        rintro y ⟨k, rfl⟩
        by_cases hk : p ∈ A_can k
        · obtain rfl : k = n := by
            by_contra hne
            exact Set.disjoint_left.mp (hA_disj hne) hk hp
          dsimp only; rw [Set.indicator_of_mem hk]
        · dsimp only; rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
      exact le_trans (by rw [Set.indicator_of_mem hp]) (le_ciSup hbdd n)
  have hNcan_meas : Measurable N_can_m :=
    Measurable.iSup fun n ↦ measurable_const.indicator (hA_meas n)
  let Ψ : Ω → ℝ≥0 × (ℕ → ℝ) := fun ω ↦ (Λ ω, fun k ↦ E k ω)
  have hE_vec : Measurable (fun ω k ↦ E k ω) := measurable_pi_iff.mpr hE_meas
  have hΨ_meas : Measurable Ψ := hΛ_meas.prodMk hE_vec
  have hae_E : ∀ᵐ ω ∂P, (∀ k, 0 < E k ω) ∧
      Tendsto (fun k ↦ ∑ j ∈ Finset.range k, E j ω) atTop atTop :=
    (ae_map_iff hE_vec.aemeasurable mixed_measurableSet_pos_top_seq).mp
      ((hE_indep.hasLaw_infinitePi hE_law hE_vec.aemeasurable).map_eq.symm ▸
        mixed_canonical_poisson_ae_pos_top one_pos)
  have hNT_ae : mixedPoissonCount Λ E T =ᵐ[P] (N_can_m ∘ Ψ) := by
    filter_upwards [hae_E] with ω ⟨hpos, htop⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop ((Λ ω : ℝ) * T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} :=
      ⟨K, fun k (hk : ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T) ↦ by
        by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} := by
      simp [mul_nonneg (Λ ω).coe_nonneg hT]
    set n := mixedPoissonCount Λ E T ω
    have hn_def : n = sSup {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} :=
      (mixedPoissonCount_apply Λ E T ω).trans (arrivalEpochCount_apply _ _ _)
    have hn_le : S_arr n (fun k ↦ E k ω) ≤ (Λ ω : ℝ) * T :=
      hn_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
    have hn_gt : (Λ ω : ℝ) * T < S_arr (n + 1) (fun k ↦ E k ω) := by
      by_contra! hle
      rw [hn_def] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    rw [Function.comp_apply, hNcan_eq n (Ψ ω) ⟨hpos, hn_le, hn_gt⟩]
  have hNm_meas : Measurable (N_can_m ∘ Ψ) := hNcan_meas.comp hΨ_meas
  have hsum_meas : Measurable fun ω ↦ ∑ i ∈ Finset.range ((N_can_m ∘ Ψ) ω), U i ω :=
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × Ω ↦ ∑ i ∈ Finset.range q.1, U i q.2)
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦ hU_meas i).comp
      (hNm_meas.prodMk measurable_id)
  have hsum_ae : (fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.range ((N_can_m ∘ Ψ) ω), U i ω :=
    hNT_ae.mono fun ω hω ↦ by dsimp only; rw [hω]
  exact ⟨hNm_meas.aemeasurable.congr hNT_ae.symm,
    hsum_meas.aemeasurable.congr hsum_ae.symm⟩

private lemma mixedPoisson_sum_aemeasurable_and_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ}
    {ρ : Measure ℝ≥0} {μU : Measure ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0) :
    AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) P ∧
      ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω := by
  refine ⟨(aemeasurable_mixedPoissonCount_and_sum hT hΛ_meas hΛ_law hE_meas hE_indep hE_law
      hU_meas).2, ?_⟩
  filter_upwards [mixed_ae_nonneg_seq_of_hasLaw hU_law h_supp] with ω hω
  exact Finset.sum_nonneg fun i _ ↦ hω i

private lemma count_zero_exp1_prob (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ))
      {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range n, w j) ≤ (0 : ℝ) ∧
        (0 : ℝ) < ∑ j ∈ Finset.range (n + 1), w j} =
      (poissonMeasure (0 : ℝ≥0)) {n} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  have hae_pos : ∀ᵐ w ∂P_E, ∀ k, 0 < w k :=
    ae_all_iff.mpr fun k ↦
      ae_pos_of_hasLaw_expMeasure
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)) k).hasLaw
  cases n with
  | zero =>
      have h_ae : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range 0, w j) ≤ (0 : ℝ) ∧
          (0 : ℝ) < ∑ j ∈ Finset.range 1, w j} =ᵐ[P_E] Set.univ := by
        filter_upwards [hae_pos] with w hpos
        simp [hpos]
      rw [measure_congr h_ae, measure_univ, poissonMeasure_zero, Measure.dirac_apply' _
        (measurableSet_singleton 0)]
      simp
  | succ m =>
      have h_empty : {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range (m + 1), w j) ≤ (0 : ℝ) ∧
          (0 : ℝ) < ∑ j ∈ Finset.range (m + 2), w j} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpos hle _
        have hpos_sum : 0 < ∑ j ∈ Finset.range (m + 1), w j := by
          rw [Finset.sum_range_succ']
          linarith [hpos 0, Finset.sum_nonneg (s := Finset.range m) fun j _ ↦ (hpos (j + 1)).le]
        linarith
      rw [h_empty, measure_empty, poissonMeasure_zero, Measure.dirac_apply' _
        (measurableSet_singleton (m + 1))]
      simp

/-- **Mixed Poisson arrival count law**: for any mixing rate `Λ : Ω → ℝ≥0` of law `ρ` independent
of unit-rate exponential inter-arrivals `E` and any horizon `0 ≤ T`, the mixed Poisson count
`mixedPoissonCount Λ E T` has law `mixedPoissonMeasure (ρ.map (· * T.toNNReal))`. -/
theorem hasLaw_mixedPoissonCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Ω → ℝ≥0} {E : ℕ → Ω → ℝ} {ρ : Measure ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (h_indep : IndepFun Λ (fun ω k ↦ E k ω) P) :
    HasLaw (mixedPoissonCount Λ E T) (mixedPoissonMeasure (ρ.map (· * T.toNNReal))) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ρ := hΛ_law.isProbabilityMeasure_iff.mp inferInstance
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let Ψ : Ω → ℝ≥0 × (ℕ → ℝ) := fun ω ↦ (Λ ω, fun k ↦ E k ω)
  have hE_vec : Measurable (fun ω k ↦ E k ω) := measurable_pi_iff.mpr hE_meas
  have hΨ_meas : Measurable Ψ := hΛ_meas.prodMk hE_vec
  have hΨ_law : HasLaw Ψ (ρ.prod P_E) P := by
    refine ⟨hΨ_meas.aemeasurable, ?_⟩
    rw [h_indep.map_prod_eq_prod_map_map hΛ_meas.aemeasurable hE_vec.aemeasurable,
      hΛ_law.map_eq, (hE_indep.hasLaw_infinitePi hE_law hE_vec.aemeasurable).map_eq]
  have hmeas_N : AEMeasurable (mixedPoissonCount Λ E T) P :=
    (aemeasurable_mixedPoissonCount_and_sum (U := fun _ _ ↦ (0 : ℝ)) hT hΛ_meas hΛ_law hE_meas
      hE_indep hE_law (fun _ ↦ measurable_const)).1
  refine ⟨hmeas_N, Measure.ext_of_singleton fun n ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hmeas_N (measurableSet_singleton n),
    mixedPoissonMeasure_singleton,
    lintegral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ≥0 ↦ x * T.toNNReal)]
  have hpoi_rhs : (∫⁻ lam, ENNReal.ofReal
      (Real.exp (-((lam * T.toNNReal : ℝ≥0) : ℝ)) *
        ((lam * T.toNNReal : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ)) ∂ρ) =
      ∫⁻ lam, poissonMeasure (lam * T.toNNReal) {n} ∂ρ :=
    lintegral_congr fun lam ↦ (poissonMeasure_singleton _ _).symm
  rw [hpoi_rhs]
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let A_n : Set (ℝ≥0 × (ℕ → ℝ)) := {p | (∀ k, 0 < p.2 k) ∧
    S_arr n p.2 ≤ (p.1 : ℝ) * T ∧ (p.1 : ℝ) * T < S_arr (n + 1) p.2}
  have hpos_m : MeasurableSet {p : ℝ≥0 × (ℕ → ℝ) | ∀ k, 0 < p.2 k} := by
    rw [show {p : ℝ≥0 × (ℕ → ℝ) | ∀ k, 0 < p.2 k} =
        ⋂ k, {p : ℝ≥0 × (ℕ → ℝ) | 0 < p.2 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hS_m : ∀ m, Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ S_arr m p.2 := fun m ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  have hΛT_m : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ (p.1 : ℝ) * T :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).mul_const T
  have hAn_meas : MeasurableSet A_n :=
    hpos_m.inter ((measurableSet_le (hS_m n) hΛT_m).inter
      (measurableSet_lt hΛT_m (hS_m (n + 1))))
  have hae_E : ∀ᵐ ω ∂P, (∀ k, 0 < E k ω) ∧
      Tendsto (fun k ↦ ∑ j ∈ Finset.range k, E j ω) atTop atTop :=
    (ae_map_iff hE_vec.aemeasurable mixed_measurableSet_pos_top_seq).mp
      ((hE_indep.hasLaw_infinitePi hE_law hE_vec.aemeasurable).map_eq.symm ▸
        mixed_canonical_poisson_ae_pos_top one_pos)
  have hpre_ae : mixedPoissonCount Λ E T ⁻¹' {n} =ᵐ[P] Ψ ⁻¹' A_n := by
    filter_upwards [hae_E] with ω ⟨hpos, htop⟩
    have hsm : StrictMono (fun k ↦ ∑ j ∈ Finset.range k, E j ω) :=
      strictMono_nat_of_lt_succ fun k ↦ by simp only [Finset.sum_range_succ]; linarith [hpos k]
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop ((Λ ω : ℝ) * T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} :=
      ⟨K, fun k (hk : ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T) ↦ by
        by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} := by
      simp [mul_nonneg (Λ ω).coe_nonneg hT]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, A_n, Set.mem_ofPred_eq,
      Ψ, mixedPoissonCount_apply, arrivalEpochCount_apply, S_arr]
    constructor
    · rintro rfl
      refine ⟨hpos, Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, ?_⟩
      by_contra! hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    · rintro ⟨_, hle, hgt⟩
      have hset : {k : ℕ | ∑ j ∈ Finset.range k, E j ω ≤ (Λ ω : ℝ) * T} = {k : ℕ | k ≤ n} := by
        ext k; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hk ↦ ?_, fun hk ↦ (hsm.monotone hk).trans hle⟩
        by_contra! hk_gt
        exact (not_le.mpr (lt_of_lt_of_le hgt (hsm.monotone (show n + 1 ≤ k by omega)))) hk
      rw [hset]
      exact le_antisymm (csSup_le ⟨0, Nat.zero_le n⟩ fun _ hk ↦ hk)
        (le_csSup ⟨n, fun _ hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
  rw [measure_congr hpre_ae, ← Measure.map_apply hΨ_meas hAn_meas, hΨ_law.map_eq,
    Measure.prod_apply hAn_meas]
  refine lintegral_congr fun lam ↦ ?_
  have hpre_lam : Prod.mk lam ⁻¹' A_n =
      {w : ℕ → ℝ | (∀ k, 0 < w k) ∧ S_arr n w ≤ (lam : ℝ) * T ∧
        (lam : ℝ) * T < S_arr (n + 1) w} := rfl
  rw [hpre_lam]
  by_cases hprod_pos : 0 < (lam : ℝ) * T
  · rw [canonical_poisson_count_prob one_pos hprod_pos n, poissonMeasure_singleton]
    have hnn_eq : (lam * T.toNNReal : ℝ≥0) = ((lam : ℝ) * T).toNNReal := by
      ext; simp [Real.coe_toNNReal T hT, Real.coe_toNNReal _ hprod_pos.le]
    rw [hnn_eq]
    simp [hprod_pos.le]
  · have hlamT0 : (lam : ℝ) * T = 0 :=
      le_antisymm (not_lt.mp hprod_pos) (mul_nonneg lam.coe_nonneg hT)
    have hnn0 : lam * T.toNNReal = 0 := by
      ext; simp [Real.coe_toNNReal T hT, hlamT0]
    rw [hlamT0, count_zero_exp1_prob n, hnn0]

/-- **Lefèvre–Picard finite-time zero-reserve Cramér–Takács–Seal survival formula** for mixed
Poisson risk processes: for an arbitrary mixing rate `Λ : Ω → ℝ≥0` of law `ρ`, unit-rate
exponential inter-arrivals `E`, and nonnegative i.i.d. claims `U` of law `μU` that are mutually
independent,
`1 - strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T` equals
`∫ ω, max (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0 ∂P`. -/
theorem one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P) :
    1 - strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
      ∫ ω, max (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0 ∂P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure ρ := hΛ_law.isProbabilityMeasure_iff.mp inferInstance
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
  let E_vec : Ω → ℕ → ℝ := fun ω k ↦ E k ω
  let U_vec : Ω → ℕ → ℝ := fun ω i ↦ U i ω
  have hE_vec : Measurable E_vec := measurable_pi_iff.mpr hE_meas
  have hU_vec : Measurable U_vec := measurable_pi_iff.mpr hU_meas
  let Θ : Ω → ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) := fun ω ↦ (Λ ω, (E_vec ω, U_vec ω))
  have hΘ_meas : Measurable Θ := hΛ_meas.prodMk (hE_vec.prodMk hU_vec)
  have hEU_law : HasLaw (fun ω ↦ (E_vec ω, U_vec ω)) (P_E.prod P_U) P := by
    refine ⟨(hE_vec.prodMk hU_vec).aemeasurable, ?_⟩
    rw [h_indep_EU.map_prod_eq_prod_map_map hE_vec.aemeasurable hU_vec.aemeasurable,
      (hE_indep.hasLaw_infinitePi hE_law hE_vec.aemeasurable).map_eq,
      (hU_indep.hasLaw_infinitePi hU_law hU_vec.aemeasurable).map_eq]
  have hΘ_law : HasLaw Θ (ρ.prod (P_E.prod P_U)) P := by
    refine ⟨hΘ_meas.aemeasurable, ?_⟩
    rw [h_indep_Λ.map_prod_eq_prod_map_map hΛ_meas.aemeasurable
        (hE_vec.prodMk hU_vec).aemeasurable,
      hΛ_law.map_eq, hEU_law.map_eq]
  have h_indep_ΛE : IndepFun Λ E_vec P :=
    h_indep_Λ.comp measurable_id measurable_fst
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let N_1 : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
  let A_can : ℕ → Set (ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ))) := fun n ↦
    {q | (∀ k, 0 < q.2.1 k) ∧ S_arr n q.2.1 ≤ (q.1 : ℝ) * T ∧
      (q.1 : ℝ) * T < S_arr (n + 1) q.2.1}
  have hm1_df : MeasurableSet {q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) | ∀ k, 0 < q.2.1 k} := by
    rw [show {q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) | ∀ k, 0 < q.2.1 k} =
        ⋂ k, {q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) | 0 < q.2.1 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  have hS_m : ∀ k, Measurable fun q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ S_arr k q.2.1 := fun k ↦
    Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hΛT_m : Measurable fun q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) ↦ (q.1 : ℝ) * T :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).mul_const T
  have hAcan_meas : ∀ n, MeasurableSet (A_can n) := fun n ↦
    hm1_df.inter ((measurableSet_le (hS_m n) hΛT_m).inter
      (measurableSet_lt hΛT_m (hS_m (n + 1))))
  have hAcan_disj : Pairwise (Disjoint on A_can) := fun m n hmn ↦
    Set.disjoint_left.mpr fun q hm hn ↦ by
      have hsm : StrictMono (fun k ↦ S_arr k q.2.1) := strictMono_nat_of_lt_succ fun k ↦ by
        simp only [S_arr, Finset.sum_range_succ]; linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  let F_df : Set (ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ))) := ⋃ n : ℕ,
    A_can n ∩ {q | ∀ k ≤ n, (q.1 : ℝ) * (∑ i ∈ Finset.range k, q.2.2 i) ≤ c * S_arr k q.2.1}
  have hF_meas : MeasurableSet F_df := by
    refine MeasurableSet.iUnion fun n ↦ (hAcan_meas n).inter ?_
    rw [show {q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) | ∀ k ≤ n,
          (q.1 : ℝ) * (∑ i ∈ Finset.range k, q.2.2 i) ≤ c * S_arr k q.2.1} =
        ⋂ k : Fin (n + 1), {q : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) |
          (q.1 : ℝ) * (∑ i ∈ Finset.range k.val, q.2.2 i) ≤ c * S_arr k.val q.2.1} by
      ext q; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h k ↦ h k.val (Nat.le_of_lt_succ k.isLt),
        fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le
      ((NNReal.continuous_coe.measurable.comp measurable_fst).mul
        (Finset.measurable_sum (Finset.range k.val) fun i _ ↦
          (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      (measurable_const.mul (hS_m k.val))
  have hN1_zero : ∀ {w : ℕ → ℝ}, (∀ k, 0 < w k) → N_1 0 w = 0 := fun {w} hpos ↦ by
    rw [show N_1 0 w = sSup {k : ℕ | S_arr k w ≤ 0} from arrivalEpochCount_apply S_arr 0 w]
    have hset : {k : ℕ | S_arr k w ≤ 0} = {0} := by
      ext k
      cases k with
      | zero => simp [S_arr]
      | succ m =>
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.succ_ne_zero, iff_false,
            not_le, S_arr]
          rw [Finset.sum_range_succ']
          linarith [hpos 0, Finset.sum_nonneg (s := Finset.range m) fun j _ ↦ (hpos (j + 1)).le]
    rw [hset, csSup_singleton]
  have hsurv_iff_df : ∀ (lam : ℝ≥0) (w u : ℕ → ℝ),
      (∀ k, 0 < w k) → Tendsto (fun k ↦ S_arr k w) atTop atTop →
      ((∀ t ∈ Set.Icc 0 T, (∑ i ∈ Finset.range (N_1 ((lam : ℝ) * t) w), u i) ≤ c * t) ↔
        (lam, (w, u)) ∈ F_df) := by
    intro lam w u hpos htop
    by_cases hlam0 : lam = 0
    · subst hlam0
      simp only [NNReal.coe_zero, zero_mul, hN1_zero hpos, Finset.range_zero, Finset.sum_empty,
        F_df, Set.mem_iUnion, Set.mem_inter_iff, A_can, Set.mem_ofPred_eq]
      constructor
      · intro _
        refine ⟨0, ⟨hpos, by simp [S_arr], by simp [S_arr, Finset.sum_range_one, hpos 0]⟩,
          fun k hk ↦ ?_⟩
        obtain rfl : k = 0 := by omega
        simp [S_arr]
      · intro _ t ht
        exact mul_nonneg hc.le ht.1
    · have hlam_pos : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam0)
      let w' : ℕ → ℝ := fun k ↦ w k / (lam : ℝ)
      have hpos' : ∀ k, 0 < w' k := fun k ↦ div_pos (hpos k) hlam_pos
      have hS' : ∀ k, (∑ j ∈ Finset.range k, w' j) = S_arr k w / (lam : ℝ) := fun k ↦ by
        simp only [w', ← Finset.sum_div, S_arr]
      have htop' : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, w' j) atTop atTop := by
        simp_rw [hS']
        exact htop.atTop_div_const hlam_pos
      have hN_eq' : ∀ t : ℝ,
          N_1 ((lam : ℝ) * t) w = sSup {k : ℕ | (∑ j ∈ Finset.range k, w' j) ≤ t} :=
        fun t ↦ by
        simp only [N_1, arrivalEpochCount_apply, hS', div_le_iff₀' hlam_pos, S_arr]
      simp_rw [hN_eq']
      rw [mixed_arrival_surv_iff_F_arr hc hT.le hpos' htop']
      simp only [F_df, Set.mem_iUnion, Set.mem_inter_iff, A_can, Set.mem_ofPred_eq, hS']
      refine ⟨fun ⟨n, hle, hgt, hk⟩ ↦ ⟨n, ⟨hpos, (div_le_iff₀' hlam_pos).mp hle,
          (lt_div_iff₀' hlam_pos).mp hgt⟩, fun m hm ↦ ?_⟩,
        fun ⟨n, ⟨_, hle, hgt⟩, hk⟩ ↦ ⟨n, (div_le_iff₀' hlam_pos).mpr hle,
          (lt_div_iff₀' hlam_pos).mpr hgt, fun m hm ↦ ?_⟩⟩
      · have hstep := hk m hm
        rw [show c * (S_arr m w / (lam : ℝ)) = (c * S_arr m w) / (lam : ℝ) by ring,
          le_div_iff₀' hlam_pos] at hstep
        exact hstep
      · have hstep := hk m hm
        rw [show c * (S_arr m w / (lam : ℝ)) = (c * S_arr m w) / (lam : ℝ) by ring,
          le_div_iff₀' hlam_pos]
        exact hstep
  have hae_E_can : ∀ᵐ w ∂P_E, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ S_arr k w) atTop atTop :=
    mixed_canonical_poisson_ae_pos_top one_pos
  have hae_E_P : ∀ᵐ ω ∂P,
      (∀ k, 0 < E_vec ω k) ∧ Tendsto (fun k ↦ S_arr k (E_vec ω)) atTop atTop :=
    (ae_map_iff hE_vec.aemeasurable mixed_measurableSet_pos_top_seq).mp
      ((hE_indep.hasLaw_infinitePi hE_law hE_vec.aemeasurable).map_eq.symm ▸ hae_E_can)
  have hRuin_ae : strictRuinHorizonEvent 0 c (mixedPoissonCount Λ E) U T =ᵐ[P] (Θ ⁻¹' F_df)ᶜ := by
    filter_upwards [hae_E_P] with ω ⟨hpos, htop⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Θ]
    rw [← not_iff_not, not_not]
    simp only [mem_strictRuinHorizonEvent_iff, riskReserve_apply, zero_add, sub_lt_zero,
      not_exists, not_and, not_lt]
    simpa [mixedPoissonCount_apply, N_1] using hsurv_iff_df (Λ ω) (E_vec ω) (U_vec ω) hpos htop
  have hLHS_eq : 1 - strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
      ((ρ.prod (P_E.prod P_U)) F_df).toReal := by
    rw [strictRuinHorizonProb_apply, measureReal_congr hRuin_ae,
      probReal_compl_eq_one_sub (hF_meas.preimage hΘ_meas), sub_sub_cancel,
      measureReal_def, ← Measure.map_apply hΘ_meas hF_meas, hΘ_law.map_eq]
  let G_df : ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞ := fun q ↦
    ⨆ n : ℕ, (A_can n).indicator
      (fun r ↦ ENNReal.ofReal (max (1 - (∑ i ∈ Finset.range n, r.2.2 i) / (c * T)) 0)) q
  have hG_meas : Measurable G_df := by
    refine Measurable.iSup fun n ↦ Measurable.indicator ?_ (hAcan_meas n)
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.sub ((Finset.measurable_sum (Finset.range n) fun i _ ↦
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).div_const _)).max
        measurable_const)
  have hF_eq_G : (ρ.prod (P_E.prod P_U)) F_df = ∫⁻ q, G_df q ∂(ρ.prod (P_E.prod P_U)) := by
    rw [Measure.prod_apply hF_meas, lintegral_prod _ hG_meas.aemeasurable]
    refine lintegral_congr fun lam ↦ ?_
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hae_E_fst : ∀ᵐ p : (ℕ → ℝ) × (ℕ → ℝ) ∂(P_E.prod P_U),
          (∀ k, 0 < p.1 k) ∧ Tendsto (fun k ↦ S_arr k p.1) atTop atTop :=
        Measure.quasiMeasurePreserving_fst.ae hae_E_can
      have hslice_ae : Prod.mk (0 : ℝ≥0) ⁻¹' F_df =ᵐ[P_E.prod P_U] Set.univ := by
        filter_upwards [hae_E_fst] with ⟨w, u⟩ ⟨hpos, htop⟩
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        exact (hsurv_iff_df 0 w u hpos htop).mp fun t ht ↦ by
          simp [hN1_zero hpos, mul_nonneg hc.le ht.1]
      have hG_ae : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G_df (0, p)) =ᵐ[P_E.prod P_U] fun _ ↦ 1 := by
        filter_upwards [hae_E_fst] with ⟨w, u⟩ ⟨hpos, _⟩
        have h0mem : ((0 : ℝ≥0), (w, u)) ∈ A_can 0 :=
          ⟨hpos, by simp [S_arr], by simp [S_arr, Finset.sum_range_one, hpos 0]⟩
        refine le_antisymm ?_ ?_
        · refine iSup_le fun n ↦ ?_
          by_cases hn : ((0 : ℝ≥0), (w, u)) ∈ A_can n
          · obtain rfl : n = 0 := by
              by_contra hne
              exact Set.disjoint_left.mp (hAcan_disj hne) hn h0mem
            rw [Set.indicator_of_mem hn]
            simp
          · rw [Set.indicator_of_notMem hn]; exact zero_le_one
        · exact le_trans (by rw [Set.indicator_of_mem h0mem]; simp)
            (le_iSup (fun n ↦ (A_can n).indicator
              (fun r ↦ ENNReal.ofReal (max (1 - (∑ i ∈ Finset.range n, r.2.2 i) / (c * T)) 0))
              ((0 : ℝ≥0), (w, u))) 0)
      rw [measure_congr hslice_ae, measure_univ, lintegral_congr_ae hG_ae, lintegral_one,
        measure_univ]
    · have hlam_pos : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam0)
      let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure (lam : ℝ)
      let _ : IsProbabilityMeasure (expMeasure (lam : ℝ)) :=
        isProbabilityMeasure_expMeasure hlam_pos
      let scale : (ℕ → ℝ) → (ℕ → ℝ) := fun w k ↦ (lam : ℝ)⁻¹ * w k
      have hscale_mp : MeasurePreserving scale P_E P_Δ := by
        have hmeas_sc : Measurable scale :=
          measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
        refine ⟨hmeas_sc, ?_⟩
        refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure (lam : ℝ)) fun s t ht ↦ ?_
        rw [Measure.map_apply hmeas_sc (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi)]
        have hpre : scale ⁻¹' ((s : Set ℕ).pi t) =
            (s : Set ℕ).pi (fun i ↦ ((lam : ℝ)⁻¹ * ·) ⁻¹' t i) := by
          ext w; simp [scale]
        rw [hpre, Measure.infinitePi_pi _ fun i hi ↦ (ht i hi).preimage (measurable_const_mul _)]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [← Measure.map_apply (measurable_const_mul _) (ht i hi), expMeasure_map_const_mul
          (inv_pos.mpr hlam_pos), one_div, inv_inv]
      let Φ_lam : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) := Prod.map scale id
      have hΦlam_mp : MeasurePreserving Φ_lam (P_E.prod P_U) (P_Δ.prod P_U) :=
        hscale_mp.prod (MeasurePreserving.id P_U)
      let Surv_lam : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
        {p | ∀ t ∈ Set.Icc 0 T, (∑ i ∈ Finset.range (N_1 t p.1), p.2 i) ≤ c * t}
      have hpre_F : Prod.mk lam ⁻¹' F_df =ᵐ[P_E.prod P_U] Φ_lam ⁻¹' Surv_lam := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_E_can] with ⟨w, u⟩ ⟨hpos, htop⟩
        simp only [Set.mem_preimage, Surv_lam, Set.mem_ofPred_eq, Φ_lam, Prod.map_apply,
          id_eq]
        have hS' : ∀ k, S_arr k (scale w) = S_arr k w / (lam : ℝ) := fun k ↦ by
          simp only [S_arr, scale, ← Finset.mul_sum, div_eq_inv_mul]
        have hN_eq' : ∀ t : ℝ, N_1 t (scale w) = N_1 ((lam : ℝ) * t) w := fun t ↦ by
          simp only [N_1, arrivalEpochCount_apply, hS', div_le_iff₀' hlam_pos]
        rw [← hsurv_iff_df lam w u hpos htop]
        simp_rw [hN_eq']
      have hSurv_lam_meas : NullMeasurableSet Surv_lam (P_Δ.prod P_U) := by
        refine ⟨_, mixed_measurableSet_F_arr c T, ?_⟩
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (mixed_canonical_poisson_ae_pos_top hlam_pos)] with ⟨w, u⟩ ⟨hpos, htop⟩
        simpa [Surv_lam, N_1, arrivalEpochCount_apply, S_arr, hpos] using
          mixed_arrival_surv_iff_F_arr (u := u) hc hT.le hpos htop
      have hLHS_lam : (P_E.prod P_U) (Prod.mk lam ⁻¹' F_df) = (P_Δ.prod P_U) Surv_lam := by
        rw [measure_congr hpre_F, hΦlam_mp.measure_preimage hSurv_lam_meas]
      have hg_can_ae : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G_df (lam, p)) =ᵐ[P_E.prod P_U]
          fun p ↦ ENNReal.ofReal
            (max (1 - (∑ i ∈ Finset.range (N_1 T (scale p.1)), p.2 i) / (c * T)) 0) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_E_can] with ⟨w, u⟩ ⟨hpos, htop⟩
        have hS' : ∀ k, S_arr k (scale w) = S_arr k w / (lam : ℝ) := fun k ↦ by
          simp only [S_arr, scale, ← Finset.mul_sum, div_eq_inv_mul]
        have htop' : Tendsto (fun k ↦ S_arr k (scale w)) atTop atTop := by
          simp_rw [hS']; exact htop.atTop_div_const hlam_pos
        obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop' (T + 1)).exists_forall_of_atTop
        have hbdd' : BddAbove {k : ℕ | S_arr k (scale w) ≤ T} :=
          ⟨K, fun k (hk : S_arr k (scale w) ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
        have h0' : 0 ∈ {k : ℕ | S_arr k (scale w) ≤ T} := by simp [S_arr, hT.le]
        set n := N_1 T (scale w)
        have hn_def : n = sSup {k : ℕ | S_arr k (scale w) ≤ T} :=
          arrivalEpochCount_apply S_arr T (scale w)
        have hn_mem : (lam, (w, u)) ∈ A_can n := by
          have hn_le : S_arr n (scale w) ≤ T := hn_def ▸ Nat.sSup_mem ⟨0, h0'⟩ hbdd'
          have hn_gt : T < S_arr (n + 1) (scale w) := by
            by_contra! hle
            rw [hn_def] at hle
            exact Nat.not_succ_le_self _ (le_csSup hbdd' hle)
          rw [hS', div_le_iff₀' hlam_pos] at hn_le
          rw [hS', lt_div_iff₀' hlam_pos] at hn_gt
          exact ⟨hpos, by linarith, by linarith⟩
        refine le_antisymm ?_ ?_
        · refine iSup_le fun m ↦ ?_
          by_cases hm : (lam, (w, u)) ∈ A_can m
          · obtain rfl : m = n := by
              by_contra hne
              exact Set.disjoint_left.mp (hAcan_disj hne) hm hn_mem
            rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact bot_le
        · exact le_trans (by rw [Set.indicator_of_mem hn_mem])
            (le_iSup (fun m ↦ (A_can m).indicator
              (fun r ↦ ENNReal.ofReal (max (1 - (∑ i ∈ Finset.range m, r.2.2 i) / (c * T)) 0))
              (lam, (w, u))) n)
      have hcan_sum_meas := mixed_canonical_exp_product_aemeasurable_sum hlam_pos hT.le (μU := μU)
      have hΦ_meas_fun : AEMeasurable
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ENNReal.ofReal
            (max (1 - (∑ i ∈ Finset.range (N_1 T p.1), p.2 i) / (c * T)) 0))
          (P_Δ.prod P_U) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((aemeasurable_const.sub (hcan_sum_meas.div_const (c * T))).max aemeasurable_const)
      rw [hLHS_lam, canonical_poisson_surv_eq_lintegral hlam_pos hc hT h_supp,
        ← hΦlam_mp.hasLaw.lintegral_comp hΦ_meas_fun, lintegral_congr_ae hg_can_ae]
      rfl
  have ⟨hX_meas, hX_nn⟩ := mixedPoisson_sum_aemeasurable_and_nonneg hT.le hΛ_meas hΛ_law hE_meas
    hE_indep hE_law hU_meas hU_law h_supp
  have hG_comp : (fun ω ↦ G_df (Θ ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal
      (max (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0) := by
    filter_upwards [hae_E_P] with ω ⟨hpos, htop⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop ((Λ ω : ℝ) * T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | S_arr k (E_vec ω) ≤ (Λ ω : ℝ) * T} :=
      ⟨K, fun k (hk : S_arr k (E_vec ω) ≤ (Λ ω : ℝ) * T) ↦ by
        by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | S_arr k (E_vec ω) ≤ (Λ ω : ℝ) * T} := by
      simp [S_arr, mul_nonneg (Λ ω).coe_nonneg hT.le]
    set n := mixedPoissonCount Λ E T ω
    have hn_def : n = sSup {k : ℕ | S_arr k (E_vec ω) ≤ (Λ ω : ℝ) * T} :=
      (mixedPoissonCount_apply Λ E T ω).trans (arrivalEpochCount_apply _ _ _)
    have hn_mem : Θ ω ∈ A_can n := by
      refine ⟨hpos, hn_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, ?_⟩
      by_contra! hle
      change S_arr (n + 1) (E_vec ω) ≤ (Λ ω : ℝ) * T at hle
      rw [hn_def] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ?_
      by_cases hm : Θ ω ∈ A_can m
      · obtain rfl : m = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hAcan_disj hne) hm hn_mem
        rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    · exact le_trans (by rw [Set.indicator_of_mem hn_mem])
        (le_iSup (fun m ↦ (A_can m).indicator
          (fun r ↦ ENNReal.ofReal (max (1 - (∑ i ∈ Finset.range m, r.2.2 i) / (c * T)) 0))
          (Θ ω)) n)
  have hint_max : Integrable
      (fun ω ↦ max (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0) P :=
    mixed_integrable_max_one_sub_div_ae (mul_pos hc hT) hX_meas hX_nn
  have hmax_nn : ∀ᵐ ω ∂P, 0 ≤ max
      (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0 :=
    ae_of_all _ fun _ ↦ le_max_right _ _
  rw [hLHS_eq, hF_eq_G, ← hΘ_law.lintegral_comp hG_meas.aemeasurable,
    lintegral_congr_ae hG_comp, ← ofReal_integral_eq_lintegral_ofReal hint_max hmax_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hmax_nn)]

/-- **Lefèvre–Picard truncated-claim formula** for mixed Poisson risk processes:
`strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T` equals
`(c * T)⁻¹ * ∫ ω, min (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) (c * T) ∂P`. -/
theorem strictRuinHorizonProb_zero_mixedPoisson_eq_integral_min
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P) :
    strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
      (c * T)⁻¹ * ∫ ω, min (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) (c * T) ∂P := by
  have ⟨hX_meas, hX_nn⟩ := mixedPoisson_sum_aemeasurable_and_nonneg hT.le hΛ_meas hΛ_law hE_meas
    hE_indep hE_law hU_meas hU_law h_supp
  have h1 := one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max hc hT hΛ_meas hΛ_law
    hE_meas hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ
  have h2 := one_sub_integral_max_div_eq_integral_min (mul_pos hc hT) hX_meas hX_nn
  linarith

/-- **Lefèvre–Picard CDF-integral formula** for mixed Poisson risk processes:
`strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T` equals
`1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T), P.real {ω | S_T ω ≤ x}` where
`S_T ω = ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω`. -/
theorem strictRuinHorizonProb_zero_mixedPoisson_eq_one_sub_setIntegral_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P) :
    strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
      1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T),
        P.real {ω | ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω ≤ x} := by
  have ⟨hX_meas, hX_nn⟩ := mixedPoisson_sum_aemeasurable_and_nonneg hT.le hΛ_meas hΛ_law hE_meas
    hE_indep hE_law hU_meas hU_law h_supp
  have h1 := one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max hc hT hΛ_meas hΛ_law
    hE_meas hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ
  have h2 := integral_max_one_sub_div_eq_setIntegral_cdf (mul_pos hc hT) hX_meas hX_nn
  linarith

/-- **Lefèvre–Picard stop-loss connection formula** for mixed Poisson risk processes: whenever the
aggregate claim `S_T ω = ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω` is `P`-integrable,
`strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T` equals
`(c * T)⁻¹ * ((∫ ω, S_T ω ∂P) - ∫ ω, callPayoff (c * T) (S_T ω) ∂P)`. -/
theorem strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P)
    (h_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) P) :
    strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
      (c * T)⁻¹ * ((∫ ω, ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω ∂P) -
        ∫ ω, callPayoff (c * T) (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) ∂P) := by
  rw [strictRuinHorizonProb_zero_mixedPoisson_eq_integral_min hc hT hΛ_meas hΛ_law hE_meas hE_indep
      hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ,
    integral_min_eq_integral_sub_callPayoff h_int]

end MixedPoisson

end ProbabilityTheory

end
