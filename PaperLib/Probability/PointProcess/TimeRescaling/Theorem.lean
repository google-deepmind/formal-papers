/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.PointProcess.TimeRescaling.CanonicalIntensity

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Time-Rescaling Theorem for Stochastic-Intensity Counting Processes

Establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
Brown–Barbieri–Ventura–Kass–Frank (2002) time-rescaling theorem for arbitrary orderly counting
processes with history-determined linear-growth stochastic intensities, together with
homogeneous-Poisson positive and finite-integral sharpness witnesses.

## Main results

- `ProbabilityTheory.map_countingJumpTime_eq_invRescaleTime`: distributional identity between the
  counting jump-time process and `invRescaleTime Λ` under `Exp(1)^ℕ`.
- `ProbabilityTheory.ae_countingJumpTime_lt_top_of_history_intensity`: almost-sure non-explosion
  `∀ n, countingJumpTime (M ω) n < ∞`.
- `ProbabilityTheory.map_rescaledInterarrival_eq_infinitePi`: the rescaled inter-arrival sequence
  has exact law `Measure.infinitePi (fun _ ↦ nnrealExpMeasure 1)`.
- `ProbabilityTheory.hasLaw_rescaledInterarrival`,
  `ProbabilityTheory.hasLaw_coe_rescaledInterarrival_expMeasure`,
  `ProbabilityTheory.iIndepFun_rescaledInterarrival`,
  `ProbabilityTheory.isPoissonRandomMeasure_timeRescaled`: marginal unit-exponential laws,
  mutual independence, and unit-rate Poisson random measure theorem for the rescaled arrivals.
- `ProbabilityTheory.homogeneousPoisson_timeRescaled_witness`,
  `ProbabilityTheory.finiteIntegralIntensity_not_timeRescaled_witness`: positive homogeneous-Poisson
  realization and finite-integral sharpness counterexample showing the divergence condition
  cannot be dropped.

## References

- E. N. Brown, R. Barbieri, V. Ventura, R. E. Kass, and L. M. Frank, *The Time-Rescaling Theorem
  and Its Application to Neural Spike Train Data Analysis*, Neural Comput. **14** (2002), 325–346,
  `doi:10.1162/08997660252741149`.
- F. Papangelou, *Integrability of Expected Increments of Point Processes and a Related Random
  Change of Scale*, Trans. Amer. Math. Soc. **165** (1972), 483–506,
  `doi:10.1090/s0002-9947-1972-0314102-9`.
- S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*,
  Jpn. J. Math. **34** (1964), 53–70, `doi:10.4099/jjm1924.34.0_53`.
- D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2007, `doi:10.1007/978-0-387-49835-5`.
- P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer, 1981,
  `doi:10.1007/978-1-4684-9477-8`.
* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).

## Tags

point process, time-rescaling theorem, stochastic intensity, exponential distribution,
Poisson random measure
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Brown–Barbieri–Ventura–Kass–Frank (2002) Time-Rescaling Theorem -/

section TimeRescalingTheorem

private def rescaleByΛ (Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ) (v : ℕ → ℝ≥0∞) : ℕ → ℝ≥0
  | 0 => if v 0 = ∞ then 0 else (∫ u in Ioc 0 (v 0).toReal, Λ 0 u Fin.elim0).toNNReal
  | n + 1 => if v (n + 1) = ∞ then 0 else
      (∫ u in Ioc (v n).toReal (v (n + 1)).toReal,
        Λ (n + 1) u fun j : Fin (n + 1) ↦ v j.val).toNNReal

private lemma measurable_rescaleByΛ {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2)) :
    Measurable (rescaleByΛ Λ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | zero =>
    have h0 : Measurable (fun v : ℕ → ℝ≥0∞ ↦ v 0) := measurable_pi_apply 0
    have hlam : Measurable (uncurry fun u (_ : ℕ → ℝ≥0∞) ↦ Λ 0 u Fin.elim0) :=
      (hΛ_meas 0).comp (measurable_fst.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → ℝ≥0∞))))
    exact measurable_const.ite (measurableSet_eq_fun h0 measurable_const)
      (measurable_setIntegral_Ioc_endpoints measurable_const h0.ennreal_toReal hlam).real_toNNReal
  | succ n =>
    have hn : Measurable (fun v : ℕ → ℝ≥0∞ ↦ v n) := measurable_pi_apply n
    have hn1 : Measurable (fun v : ℕ → ℝ≥0∞ ↦ v (n + 1)) := measurable_pi_apply (n + 1)
    have hvec : Measurable (fun v : ℕ → ℝ≥0∞ ↦ fun j : Fin (n + 1) ↦ v j.val) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
    have hlam : Measurable (uncurry fun u (v : ℕ → ℝ≥0∞) ↦
        Λ (n + 1) u fun j : Fin (n + 1) ↦ v j.val) :=
      (hΛ_meas (n + 1)).comp (measurable_fst.prodMk (hvec.comp measurable_snd))
    exact measurable_const.ite (measurableSet_eq_fun hn1 measurable_const)
      (measurable_setIntegral_Ioc_endpoints hn.ennreal_toReal hn1.ennreal_toReal hlam).real_toNNReal

private lemma rescaleByΛ_invRescaleTime {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
    (e : ℕ → ℝ≥0) : rescaleByΛ Λ (invRescaleTime Λ e) = e := by
  ext n
  cases n with
  | zero =>
    simp [rescaleByΛ, invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e 0,
      integral_invRescaleTime_zero hΛ_pos hΛ_loc hΛ_div e]
  | succ m =>
    simp [rescaleByΛ, invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e (m + 1),
      integral_invRescaleTime_succ hΛ_pos hΛ_loc hΛ_div e m]

private lemma measurable_countingJumpTime_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    (hadap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s))) (k : ℕ) :
    Measurable[m] (fun ω ↦ countingJumpTime (M ω) k) := by
  refine measurable_of_Iio fun b ↦ ?_
  cases b with
  | top =>
    have heq : {ω | countingJumpTime (M ω) k < ∞} =
        ⋃ N : ℕ, {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal (N + 1 : ℝ)) <
          ENNReal.ofReal (N + 1 : ℝ)} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, min_lt_iff, lt_irrefl, or_false]
      exact ⟨fun hlt ↦ let ⟨N, hN⟩ := exists_nat_gt (countingJumpTime (M ω) k).toReal
        ⟨N, by rw [← ENNReal.ofReal_toReal hlt.ne]
               exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩,
        fun ⟨_, hN⟩ ↦ hN.trans_le le_top⟩
    change MeasurableSet {ω | countingJumpTime (M ω) k < ∞}
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ ℱ.le (N + 1 : ℝ) _
      ((measurable_min_countingJumpTime_of_adapted hadap k (by positivity)) measurableSet_Iio)
  | coe r =>
    have heq : {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)} =
        {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal ((r : ℝ) + 1)) < (r : ℝ≥0∞)} := by
      ext ω
      simp only [mem_ofPred_eq, min_lt_iff]
      have hr1 : ¬ (ENNReal.ofReal ((r : ℝ) + 1) < (r : ℝ≥0∞)) := by
        rw [not_lt, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      simp [hr1]
    change MeasurableSet {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)}
    rw [heq]
    exact ℱ.le ((r : ℝ) + 1) _ ((measurable_min_countingJumpTime_of_adapted hadap k
      (by positivity)) measurableSet_Iio)

private lemma setIntegral_Ioc_eq_of_eq_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Ioc a b)) (hg : IntegrableOn g (Ioc a b))
    (heq : ∀ r ∈ Ioo a b, ∫ u in Ioc a r, f u = ∫ u in Ioc a r, g u) :
    ∫ u in Ioc a b, f u = ∫ u in Ioc a b, g u := by
  let rseq (m : ℕ) : ℝ := b - (b - a) / ((m : ℝ) + 2)
  have hr_mem (m : ℕ) : rseq m ∈ Ioo a b :=
    ⟨by dsimp [rseq]; linarith [div_lt_self (sub_pos.mpr hab) (by linarith : (1 : ℝ) < m + 2)],
      by dsimp [rseq]; linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < m + 2)]⟩
  have hmono : Monotone fun m ↦ Ioc a (rseq m) := fun m n hmn ↦ Ioc_subset_Ioc_right <| by
    dsimp only [rseq]
    gcongr
  have hunion : (⋃ m, Ioc a (rseq m)) = Ioo a b := by
    ext u
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    refine ⟨fun ⟨m, ha, hu⟩ ↦ ⟨ha, hu.trans_lt (hr_mem m).2⟩, fun ⟨ha, hub⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (b - u))
    refine ⟨m, ha, ?_⟩
    have hbu : 0 < b - u := sub_pos.mpr hub
    have hdiv : (b - a) / ((m : ℝ) + 2) < b - u := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt : b - a < ↑m * (b - u) := (div_lt_iff₀ hbu).mp hm
      nlinarith
    dsimp only [rseq]
    linarith
  have hconv (h : ℝ → ℝ) (hh : IntegrableOn h (Ioc a b)) :
      Tendsto (fun m ↦ ∫ u in Ioc a (rseq m), h u) atTop (𝓝 (∫ u in Ioc a b, h u)) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hunion]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc) hmono
      (hunion.symm ▸ hh.mono_set Ioo_subset_Ioc_self)
  exact tendsto_nhds_unique (hconv f hf)
    ((hconv g hg).congr' (Eventually.of_forall fun m ↦ (heq _ (hr_mem m)).symm))

private lemma count_Ioc_eq_zero_of_lt_jumpTime {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (h0_ne : countingJumpTime μ 0 ≠ ∞) {r : ℝ} (hr : r ∈ Ioo 0 (countingJumpTime μ 0).toReal) :
    μ.real (Ioc 0 r) = (0 : ℕ) := by
  have h0_pos : 0 < (countingJumpTime μ 0).toReal :=
    ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' h0_ne
  have hlt_r : ENNReal.ofReal r < countingJumpTime μ 0 := by
    rw [← ENNReal.ofReal_toReal h0_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff h0_pos).mpr hr.2
  have hle0 : μ.real (Ioc 0 r) ≤ 0 := by
    simpa using (orderly_count_le_iff_lt hint hfin 0 hr.1.le).mpr hlt_r
  simpa using le_antisymm hle0 measureReal_nonneg

private lemma count_Ioc_eq_succ_between_jumpTimes {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (m : ℕ) (hm_ne : countingJumpTime μ m ≠ ∞) (hm1_ne : countingJumpTime μ (m + 1) ≠ ∞)
    {r : ℝ} (hr1 : (countingJumpTime μ m).toReal ≤ r)
    (hr2 : r < (countingJumpTime μ (m + 1)).toReal) :
    μ.real (Ioc 0 r) = (m + 1 : ℕ) := by
  have h1_pos : 0 < (countingJumpTime μ (m + 1)).toReal :=
    ENNReal.toReal_pos (countingJumpTime_pos hfin (m + 1)).ne' hm1_ne
  refine (orderly_count_eq_iff hint hfin (m + 1) (ENNReal.toReal_nonneg.trans hr1)).mpr
    ⟨fun j ↦ ?_, ?_⟩
  · refine (monotone_countingJumpTime μ (Nat.le_of_lt_succ j.isLt)).trans ?_
    rw [← ENNReal.ofReal_toReal hm_ne]
    exact ENNReal.ofReal_le_ofReal hr1
  · rw [← ENNReal.ofReal_toReal hm1_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff h1_pos).mpr hr2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ}
  {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
  (hord : IsOrderlyCountingMeasure M P)
  (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
  (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t))
  (hint : IsStochasticIntensity ℱ P H lam)
  (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
  (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
  (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
  (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
  (hΛ_lin : ∀ T ≥ 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n)
  (hagree : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
    (M ω).real (Ioc 0 a) = n → (M ω).real (Ioc 0 b) = n →
    ∫ u in Ioc a b, lam u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M ω) j))

include hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hagree

/-- **Equality in law of jump-time sequences** with `invRescaleTime Λ`. -/
theorem map_countingJumpTime_eq_invRescaleTime :
    P.map (fun ω k ↦ countingJumpTime (M ω) k) =
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).map (invRescaleTime Λ) := by
  let P_exp := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  obtain ⟨_, hS_emb, hProb_can, hP_map⟩ :=
    nonexplosivePosSeq_prob_data hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
  -- Step 1: Equip the canonical non-explosive space with its inverse-rescaled counting process.
  have _ : IsProbabilityMeasure (P_exp.comap Subtype.val) := hProb_can
  let P_can : Measure ↥(nonexplosivePosSeq Λ) := P_exp.comap Subtype.val
  let M_can : ↥(nonexplosivePosSeq Λ) → Measure ℝ := fun y ↦ invRescaleMeasure Λ y.val
  have hM_can_meas : Measurable M_can :=
    (measurable_invRescaleMeasure hΛ_meas hΛ_pos hΛ_loc hΛ_div).comp measurable_subtypeVal
  have hord_can : IsOrderlyCountingMeasure M_can P_can := Eventually.of_forall fun y ↦ by
    obtain ⟨h1, h2, h3, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.property
    exact ⟨h1, h2, h3⟩
  -- Step 2: Match pathwise history intensities on every inter-jump interval of `M_can`.
  have hagree_can : ∀ n : ℕ, ∀ᵐ y ∂P_can, ∀ a b, 0 ≤ a → a ≤ b →
      (M_can y).real (Ioc 0 a) = n → (M_can y).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, invRescaleIntensity Λ u y.val =
        ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M_can y) j) := fun n ↦
    Eventually.of_forall fun y a b ha hab hca hcb ↦ by
      obtain ⟨_, _, hfin, _⟩ := invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.property
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_cnt : (invRescaleMeasure Λ y.val).real (Ioc 0 u) = n := le_antisymm
        (hcb ▸ measureReal_mono (Ioc_subset_Ioc_right hu.2) (hfin b (ha.trans hab)).ne)
        (hca ▸ measureReal_mono (Ioc_subset_Ioc_right hu.1.le) (hfin u (ha.trans hu.1.le)).ne)
      dsimp only [M_can, invRescaleIntensity_def]
      rw [hu_cnt, Nat.floor_natCast]
  -- Step 3: Apply uniqueness in law of jump times and push forward along `Subtype.val`.
  have hmap_eq := map_countingJumpTime_eq_of_history_intensity hord hord_can hM_adap
    (fun s _ ↦ adapted_Ioc_poissonRestrictionFiltration hM_can_meas s)
    hH (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) hint
    (isStochasticIntensity_invRescale hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin) hΛ_meas
    (fun n t v ht ↦ (hΛ_pos n t v ht).le) hΛ_loc hagree hagree_can
  rw [hmap_eq, show (fun y : ↥(nonexplosivePosSeq Λ) ↦ fun k ↦ countingJumpTime (M_can y) k) =
      invRescaleTime Λ ∘ Subtype.val from funext fun y ↦ funext fun k ↦
        (invRescaleMeasure_path_orderly hΛ_pos hΛ_loc hΛ_div y.property).2.2.2 k,
    ← Measure.map_map (measurable_invRescaleTime_pi hΛ_meas hΛ_pos hΛ_loc hΛ_div)
      hS_emb.measurable, hP_map]

/-- **Almost-sure non-explosion of jump times** (`∀ n, countingJumpTime (M ω) n < ∞`). -/
theorem ae_countingJumpTime_lt_top_of_history_intensity :
    ∀ᵐ ω ∂P, ∀ n : ℕ, countingJumpTime (M ω) n < ∞ := by
  have hT_meas : Measurable (fun ω k ↦ countingJumpTime (M ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM_adap)
  have hS : MeasurableSet {v : ℕ → ℝ≥0∞ | ∀ n : ℕ, v n < ∞} := by
    rw [show {v : ℕ → ℝ≥0∞ | ∀ n : ℕ, v n < ∞} = ⋂ n : ℕ, {v | v n < ∞} by ext; simp]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt (measurable_pi_apply n) measurable_const
  rw [ae_iff, show {ω | ¬ ∀ n, countingJumpTime (M ω) n < ∞} =
      (fun ω k ↦ countingJumpTime (M ω) k) ⁻¹' {v | ∀ n, v n < ∞}ᶜ from rfl,
    ← Measure.map_apply hT_meas hS.compl,
    map_countingJumpTime_eq_invRescaleTime hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
      hagree,
    Measure.map_apply (measurable_invRescaleTime_pi hΛ_meas hΛ_pos hΛ_loc hΛ_div) hS.compl]
  exact measure_eq_zero_iff_ae_notMem.mpr (Eventually.of_forall fun e he ↦ he fun n ↦
    (invRescaleTime_ne_top hΛ_pos hΛ_loc hΛ_div e n).lt_top)

/-- **Brown–Barbieri–Ventura–Kass–Frank (2002) Time-Rescaling Theorem (sequence law):**
the rescaled inter-arrival sequence has the exact i.i.d. unit-exponential product law. -/
theorem map_rescaledInterarrival_eq_infinitePi :
    P.map (fun ω k ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) =
      Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1 := by
  have hT_meas : Measurable (fun ω k ↦ countingJumpTime (M ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM_adap)
  -- Step 1: Identify `rescaledInterarrival` almost surely with `rescaleByΛ Λ ∘ countingJumpTime`.
  have hae : (fun ω k ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) =ᵐ[P]
      (rescaleByΛ Λ ∘ fun ω k ↦ countingJumpTime (M ω) k) := by
    filter_upwards [hord, ae_countingJumpTime_lt_top_of_history_intensity hord hM_adap hH hint
      hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hagree, ae_all_iff.mpr hagree] with ω hord_ω hlt hagr
    ext n
    have hfin := hord_ω.2.2
    have hlim_eq {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hab : a < b)
        (hcnt_a : (M ω).real (Ioc 0 a) = k)
        (hcnt_mid : ∀ r ∈ Ioo a b, (M ω).real (Ioc 0 r) = k) :
        ∫ u in Ioc a b, lam u ω =
          ∫ u in Ioc a b, Λ k u (fun j ↦ countingJumpTime (M ω) j) :=
      setIntegral_Ioc_eq_of_eq_Ioo hab
        ((hint.integrableOn_Ioc (ha.trans hab.le) ω).mono_set (Ioc_subset_Ioc_left ha))
        ((hΛ_loc k _ b (ha.trans hab.le)).mono_set (Ioc_subset_Ioc_left ha))
        fun r hr ↦ hagr k a r ha hr.1.le hcnt_a (hcnt_mid r hr)
    cases n with
    | zero =>
      have h0_ne := (hlt 0).ne
      have h0_pos : 0 < (countingJumpTime (M ω) 0).toReal :=
        ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' h0_ne
      simp only [rescaledInterarrival_zero, Function.comp_apply, rescaleByΛ, h0_ne, ↓reduceIte]
      rw [hlim_eq (k := 0) le_rfl h0_pos (by simp)
          (fun r hr ↦ count_Ioc_eq_zero_of_lt_jumpTime hord_ω.1 hfin h0_ne hr),
        Subsingleton.elim (fun j : Fin 0 ↦ countingJumpTime (M ω) j.val) Fin.elim0]
    | succ m =>
      have hm1_ne := (hlt (m + 1)).ne
      have hm_ne := (hlt m).ne
      have hlt_m := (ENNReal.toReal_lt_toReal hm_ne hm1_ne).mpr
        (countingJumpTime_strictMono_of_lt_top hord_ω.1 hord_ω.2.1 hfin (Nat.lt_succ_self m) hm_ne)
      simp only [rescaledInterarrival_succ, Function.comp_apply, rescaleByΛ, hm1_ne, ↓reduceIte]
      rw [hlim_eq (k := m + 1) ENNReal.toReal_nonneg hlt_m
        (count_Ioc_eq_succ_between_jumpTimes hord_ω.1 hfin m hm_ne hm1_ne le_rfl hlt_m)
        (fun r hr ↦ count_Ioc_eq_succ_between_jumpTimes hord_ω.1 hfin m hm_ne hm1_ne
          hr.1.le hr.2)]
  -- Step 2: Push forward `map_countingJumpTime_eq_invRescaleTime` by `rescaleByΛ Λ`.
  rw [Measure.map_congr hae, ← Measure.map_map (measurable_rescaleByΛ hΛ_meas) hT_meas,
    map_countingJumpTime_eq_invRescaleTime hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
      hagree,
    Measure.map_map (measurable_rescaleByΛ hΛ_meas)
      (measurable_invRescaleTime_pi hΛ_meas hΛ_pos hΛ_loc hΛ_div),
    show rescaleByΛ Λ ∘ invRescaleTime Λ = id from funext (rescaleByΛ_invRescaleTime hΛ_pos hΛ_loc
      hΛ_div), Measure.map_id]

section InterarrivalConsequences
variable (hlam_meas : Measurable (uncurry lam))
include hlam_meas

/-- Each rescaled inter-arrival time has law `nnrealExpMeasure 1`. -/
theorem hasLaw_rescaledInterarrival (k : ℕ) :
    HasLaw (fun ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) (nnrealExpMeasure 1) P := by
  have _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hT_meas := measurable_countingJumpTime_of_adapted hM_adap
  refine ⟨(measurable_rescaledInterarrival hT_meas hlam_meas k).aemeasurable, ?_⟩
  rw [show (fun ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) =
      (fun w : ℕ → ℝ≥0 ↦ w k) ∘ fun ω j ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) j from rfl,
    ← Measure.map_map (measurable_pi_apply k)
      (measurable_rescaledInterarrival_pi hT_meas hlam_meas),
    map_rescaledInterarrival_eq_infinitePi hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
      hagree, Measure.infinitePi_map_eval]

/-- Each real-coerced rescaled inter-arrival time has the unit exponential law `expMeasure 1`. -/
theorem hasLaw_coe_rescaledInterarrival_expMeasure (k : ℕ) :
    HasLaw (fun ω ↦ (rescaledInterarrival (M ω) (fun u ↦ lam u ω) k : ℝ)) (expMeasure 1) P := by
  have _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hm := (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal)
    measurable_coe_nnreal_real.aemeasurable).fun_comp
      (hasLaw_rescaledInterarrival hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hagree
        hlam_meas k)
  rwa [map_nnrealExpMeasure_toReal] at hm

/-- Mutual independence of the rescaled inter-arrival times under `P`. -/
theorem iIndepFun_rescaledInterarrival :
    ProbabilityTheory.iIndepFun (fun k ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) P := by
  have hT_meas := measurable_countingJumpTime_of_adapted hM_adap
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun k ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k)
      (fun k ↦ measurable_rescaledInterarrival hT_meas hlam_meas k),
    map_rescaledInterarrival_eq_infinitePi hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin
      hagree]
  exact congrArg Measure.infinitePi (funext fun k ↦
    (hasLaw_rescaledInterarrival hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hagree
      hlam_meas k).map_eq.symm)

end InterarrivalConsequences
end TimeRescalingTheorem

/-- **Brown–Barbieri–Ventura–Kass–Frank (2002) Time-Rescaling Theorem (Poisson point process):**
the renewal arrival measure built from the rescaled inter-arrival times is a unit-rate Poisson
random measure on `[0, ∞)` with intensity `nnvolume`. -/
theorem isPoissonRandomMeasure_timeRescaled {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m}
    {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ} {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hord : IsOrderlyCountingMeasure M P)
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t))
    (hint : IsStochasticIntensity ℱ P H lam)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_pos : ∀ n t v, 0 ≤ t → 0 < Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hΛ_div : ∀ n v a, 0 ≤ a → Tendsto (fun t ↦ ∫ u in Ioc a t, Λ n u v) atTop atTop)
    (hΛ_lin : ∀ T ≥ 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n t v, t ∈ Ioc 0 T → Λ n t v ≤ A + B * n)
    (hagree : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
      (M ω).real (Ioc 0 a) = n → (M ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M ω) j))
    (hlam_meas : Measurable (Function.uncurry lam)) :
    IsPoissonRandomMeasure P (fun ω ↦ renewalArrivalMeasure
      (fun k ω' ↦ rescaledInterarrival (M ω') (fun u ↦ lam u ω') k) ω) TauCeti.nnvolume := by
  have hT_meas : ∀ k, Measurable (fun ω ↦ rescaledInterarrival (M ω) (fun u ↦ lam u ω) k) :=
    fun k ↦ measurable_rescaledInterarrival
      (measurable_countingJumpTime_of_adapted hM_adap) hlam_meas k
  simpa only [ENNReal.ofReal_one, one_smul] using isPoissonRandomMeasure_renewalArrivalMeasure
    zero_lt_one hT_meas
    (iIndepFun_rescaledInterarrival hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div hΛ_lin hagree
      hlam_meas)
    (hasLaw_coe_rescaledInterarrival_expMeasure hord hM_adap hH hint hΛ_meas hΛ_pos hΛ_loc hΛ_div
      hΛ_lin hagree hlam_meas)

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isOrderlyCountingMeasure_poissonLaw (μ₀ : Measure ℝ) [IsLocallyFiniteMeasure μ₀]
    [NullSingletonClass μ₀] : IsOrderlyCountingMeasure id μ₀.poissonLaw := by
  filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw μ₀] with μ ⟨hlf, hint, hsimp⟩
  have _ : IsLocallyFiniteMeasure μ := hlf
  exact ⟨hint.restrict, fun x _ ↦ hsimp x,
    fun T _ ↦ (measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := μ))⟩

private lemma degenerate_of_measure_Ioi_zero (r₀ : ℝ → ℝ) (ω : Measure ℝ) (hω : ω (Ioi 0) = 0) :
    countingJumpTime ω 0 = ∞ ∧ rescaledInterarrival ω r₀ 0 = 0 ∧
      renewalArrivalMeasure (fun k ω' ↦ rescaledInterarrival ω' r₀ k) ω {0} = ∞ := by
  have hτ : countingJumpTime ω 0 = ∞ := by
    rw [countingJumpTime_def, Measure.occurrenceTime_eq_top_iff]
    intro t
    rw [map_toNNReal_restrict_Ioi_Iic]
    exact (measure_mono Ioc_subset_Ioi_self).trans_lt (by rw [hω]; simp)
  refine ⟨hτ, by simp [hτ], ?_⟩
  have harr (n : ℕ) : arrival (fun k ω' ↦ rescaledInterarrival ω' r₀ k) (n + 1) ω = 0 := by
    have h0 (k : ℕ) : rescaledInterarrival ω r₀ k = 0 := by
      have hk := top_le_iff.mp (hτ ▸ monotone_countingJumpTime ω (Nat.zero_le k))
      cases k <;> simp [hk]
    simp [arrival_def, h0]
  rw [renewalArrivalMeasure_apply]
  simp [harr]

private lemma expDecayIntensity_props :
    let r₀ : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.exp (-t) else 0
    let μ₀ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (r₀ t)
    Measurable r₀ ∧ (∀ t, 0 ≤ r₀ t) ∧ μ₀ (Ioi 0) = 1 ∧
      IsFiniteMeasure μ₀ ∧ NullSingletonClass μ₀ := by
  intro r₀ μ₀
  have hr₀_meas : Measurable r₀ :=
    (Real.continuous_exp.measurable.comp measurable_neg).ite measurableSet_Ici measurable_const
  have hr₀_nn : ∀ t, 0 ≤ r₀ t := fun t ↦ by by_cases h : 0 ≤ t <;> simp [r₀, h, (Real.exp_pos _).le]
  have hr₀_int : IntegrableOn r₀ (Ioi 0) := (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun t ht ↦ by simp [r₀, (mem_Ioi.mp ht).le]) measurableSet_Ioi
  have hμ₀_Ioi : μ₀ (Ioi 0) = 1 := by
    rw [withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hr₀_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hr₀_nn t),
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ite_eq_left (mem_Ioi.mp ht).le,
      integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  have hμ₀_Iic : μ₀ (Iic 0) = 0 := by
    have h0 : ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (r₀ t) = ∫⁻ _ in Iio (0 : ℝ), (0 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by simp [r₀, (mem_Iio.mp ht).not_ge]
    rw [withDensity_apply _ measurableSet_Iic,
      show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq],
      Measure.restrict_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0),
      lintegral_add_measure, Measure.restrict_eq_zero.mpr Real.volume_singleton,
      lintegral_zero_measure, add_zero, h0, lintegral_zero]
  have hfin : IsFiniteMeasure μ₀ := ⟨by
    rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge h1 h2) measurableSet_Ioi, hμ₀_Iic, hμ₀_Ioi, zero_add]
    exact ENNReal.one_lt_top⟩
  have hns : NullSingletonClass μ₀ := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]⟩
  exact ⟨hr₀_meas, hr₀_nn, hμ₀_Ioi, hfin, hns⟩

/-- **Positive witness**: for any constant rate `r > 0`, the canonical homogeneous Poisson random
measure on `ℝ` satisfies the time-rescaling theorem. -/
theorem homogeneousPoisson_timeRescaled_witness {r : ℝ} (hr : 0 < r) :
    let μ₀ : Measure ℝ := volume.withDensity fun _ : ℝ ↦ ENNReal.ofReal r
    let P : Measure (Measure ℝ) := μ₀.poissonLaw
    IsProbabilityMeasure P ∧
      IsPoissonRandomMeasure P (fun ω ↦ renewalArrivalMeasure
        (fun k ω' ↦ rescaledInterarrival ω' (fun _ ↦ r) k) ω) TauCeti.nnvolume := by
  intro μ₀ P
  have hμ₀_eq : μ₀ = ENNReal.ofReal r • volume := by ext s _; simp [μ₀, smul_apply, smul_eq_mul]
  have _ : IsLocallyFiniteMeasure μ₀ :=
    hμ₀_eq ▸ volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have _ : NullSingletonClass μ₀ := ⟨fun x ↦ by rw [hμ₀_eq]; simp⟩
  have hprm : IsPoissonRandomMeasure P id μ₀ := isPoissonRandomMeasure_poissonLaw μ₀
  have hProb : IsProbabilityMeasure P := hprm.isProbabilityMeasure
  have hint := hprm.isStochasticIntensity_withDensity (fun _ _ ↦ hr.le)
    (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  refine ⟨hProb, isPoissonRandomMeasure_timeRescaled
    (isOrderlyCountingMeasure_poissonLaw μ₀)
    (fun s _ ↦ adapted_Ioc_poissonRestrictionFiltration measurable_id s)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) hint
    (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ hr)
    (fun _ _ _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne) (fun _ _ a _ ↦ ?_)
    (fun T _ ↦ ⟨r, 0, hr.le, le_rfl, fun _ _ _ _ ↦ by simp⟩)
    (fun _ ↦ Eventually.of_forall fun _ _ _ _ _ _ _ ↦ rfl) measurable_const⟩
  have hev : ∀ᶠ t in atTop, ∫ _ in Ioc a t, r = r * (t - a) := by
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ht),
      mul_comm]
  exact ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hr).congr'
    (hev.mono fun t ht ↦ by simpa [sub_eq_add_neg] using ht.symm)

/-- **Sharpness witness for intensity divergence `∫_0^∞ Λ = ∞`**: for `lam t = 1_{t ≥ 0} exp (-t)`,
the inhomogeneous Poisson process fails `∀ᵐ ω, ∀ n, countingJumpTime ω n < ∞` (`P(N_∞ = 0) = e⁻¹`)
and its rescaled arrivals do NOT form a unit-rate Poisson process. -/
theorem finiteIntegralIntensity_not_timeRescaled_witness :
    let r₀ : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.exp (-t) else 0
    let μ₀ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (r₀ t)
    let P : Measure (Measure ℝ) := μ₀.poissonLaw
    IsProbabilityMeasure P ∧ IsOrderlyCountingMeasure id P ∧
      IsStochasticIntensity (poissonRestrictionFiltration id) P
        (fun t ω ↦ ω.real (Ioc 0 t)) (fun s _ ↦ r₀ s) ∧
      ¬ (∀ᵐ ω ∂P, ∀ n : ℕ, countingJumpTime ω n < ∞) ∧
      P.map (fun ω k ↦ rescaledInterarrival ω r₀ k) ≠
        Measure.infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) ∧
      ¬ IsPoissonRandomMeasure P (fun ω ↦ renewalArrivalMeasure
        (fun k ω' ↦ rescaledInterarrival ω' r₀ k) ω) TauCeti.nnvolume := by
  intro r₀ μ₀ P
  -- Step 1: Verify finite diffuse intensity `μ₀` and canonical Poisson random measure properties.
  have _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  obtain ⟨hr₀_meas, hr₀_nn, hμ₀_Ioi, _hfin, _hns⟩ := expDecayIntensity_props
  have hprm : IsPoissonRandomMeasure P id μ₀ := isPoissonRandomMeasure_poissonLaw μ₀
  have hProb : IsProbabilityMeasure P := hprm.isProbabilityMeasure
  have hint : IsStochasticIntensity (poissonRestrictionFiltration id) P
      (fun t ω ↦ ω.real (Ioc 0 t)) (fun s _ ↦ r₀ s) :=
    hprm.isStochasticIntensity_withDensity (fun s _ ↦ hr₀_nn s) fun t _ ↦
      ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr_fun (fun s hs ↦ by simp [r₀, hs.1.le]) measurableSet_Ioc
  -- Step 2: Establish positive void probability `e⁻¹` on `{ω | ω (Ioi 0) = 0}`.
  have hvoid_pos : 0 < P {ω : Measure ℝ | ω (Ioi 0) = 0} := by
    have hvoid : P {ω : Measure ℝ | ω (Ioi 0) = 0} = (ENNReal.expNeg 1 : ℝ≥0∞) := by
      have hv := hprm.voidProb_eq (measurableSet_Ioi (a := (0 : ℝ)))
      simpa [Measure.voidProb_def, show μ₀ (Ioi 0) = 1 from hμ₀_Ioi] using hv
    rw [hvoid]
    simp [pos_iff_ne_zero]
  -- Step 3: Derive failure of non-explosion, product-exponential law, and Poisson rescaling.
  refine ⟨hProb, isOrderlyCountingMeasure_poissonLaw μ₀, hint, fun hlt ↦ ?_,
    fun hmap ↦ ?_, fun hprm_res ↦ ?_⟩
  · have hsub : {ω : Measure ℝ | ω (Ioi 0) = 0} ⊆ {ω | ¬ ∀ n, countingJumpTime ω n < ∞} :=
      fun ω hω h ↦ (h 0).ne (degenerate_of_measure_Ioi_zero r₀ ω hω).1
    exact hvoid_pos.ne' (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hlt)) bot_le)
  · have hmeas : Measurable (fun ω k ↦ rescaledInterarrival ω r₀ k) :=
      measurable_rescaledInterarrival_pi measurable_countingJumpTime (hr₀_meas.comp measurable_fst)
    have h1 := congrArg (· {w : ℕ → ℝ≥0 | w 0 = 0}) hmap
    rw [Measure.map_apply hmeas (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
      at h1
    have hle : P {ω : Measure ℝ | ω (Ioi 0) = 0} ≤ P {ω | rescaledInterarrival ω r₀ 0 = 0} :=
      measure_mono fun ω hω ↦ (degenerate_of_measure_Ioi_zero r₀ ω hω).2.1
    have hr0 : (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1)
        {w : ℕ → ℝ≥0 | w 0 = 0} = 0 := by
      rw [show {w : ℕ → ℝ≥0 | w 0 = 0} = (fun w : ℕ → ℝ≥0 ↦ w 0) ⁻¹' {0} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
        Measure.infinitePi_map_eval, nnrealExpMeasure_def,
        Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
        show Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Iic 0 by ext x; simp,
        show Iic (0 : ℝ) = {x | ¬ 0 < x} by ext x; simp]
      exact ae_iff.mp (ae_pos_expMeasure 1)
    exact hvoid_pos.ne' (le_antisymm (hle.trans (h1.trans hr0).le) bot_le)
  · have hvoid_res := hprm_res.voidProb_eq (measurableSet_singleton (0 : ℝ≥0))
    rw [Measure.voidProb_def, show TauCeti.nnvolume {0} = 0 by simp, ENNReal.expNeg_zero,
      ENNReal.coe_one] at hvoid_res
    have hnull_sing : P {ω | renewalArrivalMeasure
        (fun k ω' ↦ rescaledInterarrival ω' r₀ k) ω {0} ≠ 0} = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_eq_fun ((Measure.measurable_coe
        (measurableSet_singleton 0)).comp hprm_res.measurable) measurable_const)).mpr hvoid_res
    have hsub : {ω : Measure ℝ | ω (Ioi 0) = 0} ⊆ {ω | renewalArrivalMeasure
        (fun k ω' ↦ rescaledInterarrival ω' r₀ k) ω {0} ≠ 0} := fun ω hω ↦ by
      rw [mem_ofPred_eq, (degenerate_of_measure_Ioi_zero r₀ ω hω).2.2]
      exact ENNReal.top_ne_zero
    exact hvoid_pos.ne' (le_antisymm ((measure_mono hsub).trans_eq hnull_sing) bot_le)

end Witnesses

end ProbabilityTheory
