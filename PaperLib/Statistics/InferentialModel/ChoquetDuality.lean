module

public import PaperLib.Statistics.InferentialModel.Choquet

/-!
# Credal Upper-Expectation Envelope Duality for Possibilistic Choquet Integrals

This module proves exact credal upper-expectation duality between `possCredalSet q` and the
possibilistic Choquet integrals `possChoquetLIntegral` (`ℝ≥0∞`) and `possChoquetIntegral` (`ℝ`) on
arbitrary measurable spaces without topological assumptions:

1. **Upper bound and Riemann–dyadic attainment (`ℝ≥0∞`)**:
   `lintegral_le_possChoquetLIntegral_of_mem_possCredalSet` and
   `iSup_lintegral_possCredalSet_eq_possChoquetLIntegral`.
2. **Real upper-expectation envelope identity and strict credal gap witness**:
   `upperExpectation_possCredalSet_eq_possChoquetIntegral` and
   `exists_nontrivial_possChoquetIntegral_bool`.

## Main declarations

- `ProbabilityTheory.lintegral_le_possChoquetLIntegral_of_mem_possCredalSet`,
  `ProbabilityTheory.iSup_lintegral_possCredalSet_eq_possChoquetLIntegral`,
  `ProbabilityTheory.upperExpectation_possCredalSet_eq_possChoquetIntegral`,
  `ProbabilityTheory.exists_nontrivial_possChoquetIntegral_bool`.

## References

* Ryan Martin, *Regularized e-processes: anytime valid inference with knowledge-based efficiency
  gains*, arXiv:2410.01427 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PossibilisticChoquetDuality

private theorem volume_restrict_Ioi_setOf_ofReal_lt' (a : ℝ≥0∞) :
    volume.restrict (Ioi (0 : ℝ)) {t : ℝ | ENNReal.ofReal t < a} = a := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · have hset : {t : ℝ | ENNReal.ofReal t < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨ht, h0⟩ ↦ ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).mp ht⟩,
        fun ⟨h0, ht⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).mpr ht, h0⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

private theorem antitone_possSup' {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ≥0∞) :
    Antitone (fun s : ℝ ↦ ⨆ θ ∈ {θ | s < q θ}, g θ) := fun _ _ hle ↦
  iSup_le fun θ ↦ iSup_le fun hlt ↦ le_iSup_of_le θ (le_iSup_of_le (lt_of_le_of_lt hle hlt) le_rfl)

/-- Upper bound: for every `Q ∈ possCredalSet q`, measurable `g : Θ → ℝ≥0∞`, and sub-possibility
contour `q`, `∫⁻ θ, g θ ∂Q ≤ possChoquetLIntegral q g`. -/
public theorem lintegral_le_possChoquetLIntegral_of_mem_possCredalSet {Θ : Type*}
    [MeasurableSpace Θ] {q : Θ → ℝ} (hq : IsSubPossibilityContour q) {Q : Measure Θ}
    (hQ : Q ∈ possCredalSet q) {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂Q ≤ possChoquetLIntegral q g := by
  have := hQ.1
  let f : Θ → ℝ → ℝ≥0∞ := fun θ t ↦ if ENNReal.ofReal t < g θ then 1 else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hg.comp measurable_fst)) measurable_const measurable_const
  have hlayer : ∫⁻ θ, g θ ∂Q = ∫⁻ t in Ioi (0 : ℝ), Q {θ | ENNReal.ofReal t < g θ} := by
    calc ∫⁻ θ, g θ ∂Q
        = ∫⁻ θ, (∫⁻ t in Ioi (0 : ℝ), f θ t) ∂Q := by
          refine lintegral_congr fun θ ↦ ?_
          have hfun : (fun t ↦ f θ t) = {t : ℝ | ENNReal.ofReal t < g θ}.indicator 1 := by
            ext t; simp [f, indicator_apply]
          rw [hfun, lintegral_indicator_one
            (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
            volume_restrict_Ioi_setOf_ofReal_lt']
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ θ, f θ t ∂Q :=
          lintegral_lintegral_swap hf.aemeasurable
      _ = ∫⁻ t in Ioi (0 : ℝ), Q {θ | ENNReal.ofReal t < g θ} := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hfun : (fun θ ↦ f θ t) = {θ | ENNReal.ofReal t < g θ}.indicator 1 := by
            ext θ; simp [f, indicator_apply]
          rw [hfun, lintegral_indicator_one (measurableSet_lt measurable_const hg)]
  rw [hlayer, possChoquetLIntegral_eq_lintegral_possUpperProb_lt hq]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top Q _)]
  exact ENNReal.ofReal_le_ofReal (hQ.2 _ (measurableSet_lt measurable_const hg))

private theorem exists_finset_grid_credal_ge {Θ : Type*} [MeasurableSpace Θ]
    {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (hqm : Measurable q)
    {g : Θ → ℝ≥0∞} (hg : Measurable g) (m : ℕ) (hm : 0 < m)
    {ψ : ℕ → Θ} (hψ : ∀ j ∈ Finset.Ico 1 m, (j : ℝ) / (m : ℝ) < q (ψ j)) :
    ∃ Q ∈ possCredalSet q,
      ∑ j ∈ Finset.Ico 1 m, (ENNReal.ofReal (1 / (m : ℝ)) * g (ψ j)) ≤ ∫⁻ θ, g θ ∂Q := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let w : ℝ := 1 / (m : ℝ)
  have hw0 : 0 ≤ w := by positivity
  let r : ℝ := 1 - w
  have hr1 : r < 1 := by
    have hwp : 0 < w := by positivity
    linarith
  have hq_res := isNormalPossibilityContour_rescaledContour hq hr1
  obtain ⟨μ_res, hμ_mem⟩ := nonempty_possCredalSet_of_isNormalPossibilityContour hq_res
    (measurable_rescaledContour hqm r)
  have hμ_prob : IsProbabilityMeasure μ_res := hμ_mem.1
  let Q : Measure Θ :=
    (∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal w • Measure.dirac (ψ j)) + ENNReal.ofReal w • μ_res
  have hsum_w : ((m - 1 : ℕ) : ℝ) * w + w = 1 := by
    have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    calc ((m - 1 : ℕ) : ℝ) * w + w = (((m - 1 : ℕ) : ℝ) + 1) * w := by ring
      _ = 1 := by rw [this]; exact mul_one_div_cancel hm_pos.ne'
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hw0) hw0, hsum_w, ENNReal.ofReal_one]
  have hQ_mem : Q ∈ possCredalSet q := by
    rw [mem_possCredalSet_iff_sublevel hq.1 hqm]
    refine ⟨hQ_prob, fun α hα ↦ ?_⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact measureReal_le_one
    · have hL_meas : MeasurableSet {θ | q θ ≤ α} := hqm measurableSet_Iic
      have hQ_eval :
          Q.real {θ | q θ ≤ α} =
            (∑ j ∈ Finset.Ico 1 m, w * (Measure.dirac (ψ j)).real {θ | q θ ≤ α}) +
              w * μ_res.real {θ | q θ ≤ α} := by
        simp only [Q, measureReal_def, add_apply]
        have hsum_app :
            (∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal w • Measure.dirac (ψ j)) {θ | q θ ≤ α} =
              ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal w * (Measure.dirac (ψ j)) {θ | q θ ≤ α} := by
          rw [FunLike.coe_sum, Finset.sum_apply]; simp [smul_apply, smul_eq_mul]
        rw [hsum_app, smul_apply, smul_eq_mul, ENNReal.toReal_add
          (ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_sum fun _ _ ↦
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0]
      rw [hQ_eval]
      let k : ℕ := Nat.floor (α * (m : ℝ))
      have hk_le : (k : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (mul_nonneg hα.1 hm_pos.le)
      have hkm_le_α : (k : ℝ) * w ≤ α := by
        calc (k : ℝ) * w = (k : ℝ) / (m : ℝ) := by simp [w, div_eq_mul_inv]
          _ ≤ α := (div_le_iff₀ hm_pos).mpr hk_le
      have hα_lt_succ : α < ((k + 1 : ℕ) : ℝ) * w := by
        have hlt' : α * (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one (α * (m : ℝ))
        calc α < ((k + 1 : ℕ) : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr hlt'
          _ = ((k + 1 : ℕ) : ℝ) * w := by simp [w, div_eq_mul_inv]
      have hk_lt_m : k < m := by
        rw [← @Nat.cast_lt ℝ]; exact hk_le.trans_lt (by nlinarith [hα1, hm_pos])
      have hvanish : ∀ j ∈ Finset.Ico 1 m, j ∉ Finset.Ico 1 (k + 1) →
          w * (Measure.dirac (ψ j)).real {θ | q θ ≤ α} = 0 := by
        intro j hj hj_not; rw [Finset.mem_Ico] at hj hj_not
        have h1 : ((k + 1 : ℕ) : ℝ) * w ≤ (j : ℝ) / (m : ℝ) := by
          have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
          calc ((k + 1 : ℕ) : ℝ) * w = ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by simp [w, div_eq_mul_inv]
            _ ≤ (j : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hle hm_pos.le
        have h_lt_q : α < q (ψ j) := hα_lt_succ.trans (h1.trans_lt (hψ j (Finset.mem_Ico.mpr hj)))
        rw [measureReal_def, Measure.dirac_apply' _ hL_meas,
          indicator_of_notMem (not_le.mpr h_lt_q), ENNReal.toReal_zero, mul_zero]
      have hsum_le :
          (∑ j ∈ Finset.Ico 1 m, w * (Measure.dirac (ψ j)).real {θ | q θ ≤ α}) ≤ (k : ℝ) * w := by
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hk_lt_m)) hvanish]
        calc ∑ j ∈ Finset.Ico 1 (k + 1), w * (Measure.dirac (ψ j)).real {θ | q θ ≤ α}
            ≤ ∑ _j ∈ Finset.Ico 1 (k + 1), w :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right hw0 measureReal_le_one
          _ = (k : ℝ) * w := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_right, nsmul_eq_mul]
      have hμ_sub := (mem_possCredalSet_iff_sublevel hq_res.1
        (measurable_rescaledContour hqm r)).mp hμ_mem
      by_cases hαr : α < r
      · have hsub0 : {θ | q θ ≤ α} ⊆ {θ | rescaledContour q r θ ≤ 0} := fun θ hθ ↦ by
          rw [mem_ofPred_eq, rescaledContour_le_iff hr1 le_rfl]
          linarith [mem_ofPred_eq.mp hθ]
        have hμ0 : μ_res.real {θ | q θ ≤ α} = 0 := le_antisymm
          ((measureReal_mono hsub0).trans (hμ_sub.2 0 ⟨le_rfl, zero_le_one⟩)) measureReal_nonneg
        rw [hμ0, mul_zero, add_zero]; exact hsum_le.trans hkm_le_α
      · push Not at hαr
        let β : ℝ := (α - r) / (1 - r)
        have hβ : β ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hαr) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hα.2])⟩
        have hset_eq : {θ | q θ ≤ α} = {θ | rescaledContour q r θ ≤ β} := by
          ext θ; simp only [mem_ofPred_eq, rescaledContour_le_iff hr1 hβ.1]
          have heq : r + (1 - r) * β = α := by
            dsimp only [β]; rw [mul_div_cancel₀ _ (by linarith)]; ring
          rw [heq]
        have hμ_le : μ_res.real {θ | q θ ≤ α} ≤ β := hset_eq ▸ hμ_sub.2 β hβ
        have htail : w * μ_res.real {θ | q θ ≤ α} ≤ α - r :=
          calc w * μ_res.real {θ | q θ ≤ α} ≤ (1 - r) * β := by
                simpa [r] using mul_le_mul_of_nonneg_left hμ_le hw0
            _ = α - r := mul_div_cancel₀ _ (by linarith)
        have hsum_le_r : (k : ℝ) * w ≤ r :=
          calc (k : ℝ) * w ≤ ((m - 1 : ℕ) : ℝ) * w :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hk_lt_m) hw0
            _ = r := by linarith [hsum_w]
        linarith
  refine ⟨Q, hQ_mem, ?_⟩
  simp only [Q, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac' _ hg]
  exact le_self_add

private theorem exists_finset_lt_sum_of_lt_sum_biSup {ι α : Type*} (s : Finset ι)
    (P : ι → α → Prop) (hP_ne : ∀ i ∈ s, ∃ a, P i a) (f : ∀ _ : ι, α → ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c < ∑ i ∈ s, ⨆ a, ⨆ (_ : P i a), f i a) :
    ∃ ψ : ι → α, (∀ i ∈ s, P i (ψ i)) ∧ c < ∑ i ∈ s, f i (ψ i) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp at hc
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hc
    have hi_ne : ∃ a, P i a := hP_ne i (Finset.mem_insert_self i t)
    have ht_ne : ∀ j ∈ t, ∃ a, P j a := fun j hj ↦ hP_ne j (Finset.mem_insert_of_mem hj)
    rcases eq_or_ne (⨆ a, ⨆ (_ : P i a), f i a) 0 with hi0 | hi_pos
    · obtain ⟨ψ, hψP, hψc⟩ := ih ht_ne (by simpa [hi0] using hc)
      obtain ⟨ai, hai⟩ := hi_ne
      refine ⟨fun j ↦ if j = i then ai else ψ j, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · simpa using hai
        · simp only [ne_of_mem_of_not_mem hjt hi, ↓reduceIte]; exact hψP j hjt
      · have hsum_eq : ∑ j ∈ t, f j (if j = i then ai else ψ j) = ∑ j ∈ t, f j (ψ j) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
        rw [Finset.sum_insert hi, hsum_eq]
        exact lt_of_lt_of_le hψc le_add_self
    · rcases eq_or_ne (∑ j ∈ t, ⨆ a, ⨆ (_ : P j a), f j a) 0 with ht0 | ht_pos
      · obtain ⟨ai, hai⟩ := lt_iSup_iff.mp (by simpa [ht0] using hc)
        obtain ⟨hPai, hfi⟩ := lt_iSup_iff.mp hai
        choose ψ₀ hψ₀ using fun j (hj : j ∈ t) ↦ ht_ne j hj
        refine ⟨fun j ↦ if hj : j = i then ai else if hjt : j ∈ t then ψ₀ j hjt else ai,
          fun j hj ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hjt
          · simpa using hPai
          · simp only [ne_of_mem_of_not_mem hjt hi, ↓reduceDIte, hjt]; exact hψ₀ j hjt
        · rw [Finset.sum_insert hi]; simp only [↓reduceDIte]
          exact lt_of_lt_of_le hfi le_self_add
      · obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hc hi_pos ht_pos
        obtain ⟨ai, hai⟩ := lt_iSup_iff.mp ha
        obtain ⟨hPai, hfi⟩ := lt_iSup_iff.mp hai
        obtain ⟨ψ, hψP, hψc⟩ := ih ht_ne hb
        refine ⟨fun j ↦ if j = i then ai else ψ j, fun j hj ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hjt
          · simpa using hPai
          · simp only [ne_of_mem_of_not_mem hjt hi, ↓reduceIte]; exact hψP j hjt
        · have hsum_eq : ∑ j ∈ t, f j (if j = i then ai else ψ j) = ∑ j ∈ t, f j (ψ j) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
          rw [Finset.sum_insert hi, hsum_eq]; simp only [↓reduceIte]
          exact lt_of_lt_of_le hab (add_le_add hfi.le hψc.le)

private theorem tendsto_lintegral_Ioo_inv_add_two {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Tendsto (fun n : ℕ ↦ ∫⁻ s in Ioo (1 / ((n : ℝ) + 2)) 1, F s) atTop
      (𝓝 (∫⁻ s in Ioo (0 : ℝ) 1, F s)) := by
  have heq : (fun n : ℕ ↦ ∫⁻ s in Ioo (1 / ((n : ℝ) + 2)) 1, F s) =
      fun n : ℕ ↦ ∫⁻ s, (Ioo (1 / ((n : ℝ) + 2)) 1).indicator F s := by
    ext n; rw [lintegral_indicator measurableSet_Ioo]
  rw [heq, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hF.indicator measurableSet_Ioo).aemeasurable)
    (ae_of_all _ fun s n₁ n₂ hn ↦ ?_) (ae_of_all _ fun s ↦ ?_)
  · dsimp only
    by_cases hs₁ : s ∈ Ioo (1 / ((n₁ : ℝ) + 2)) 1
    · have hs₂ : s ∈ Ioo (1 / ((n₂ : ℝ) + 2)) 1 :=
        ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hs₁.1, hs₁.2⟩
      rw [indicator_of_mem hs₁, indicator_of_mem hs₂]
    · rw [indicator_of_notMem hs₁]; exact bot_le
  · by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hs_mem : s ∈ Ioo (1 / ((n : ℝ) + 2)) 1 := by
        refine ⟨?_, hs.2⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * s := (div_lt_iff₀ hs.1).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [hs.1]
      rw [indicator_of_mem hs_mem]
    · have hnot : ∀ n : ℕ, s ∉ Ioo (1 / ((n : ℝ) + 2)) 1 := fun n ⟨h1, h2⟩ ↦
        hs ⟨lt_trans (by positivity) h1, h2⟩
      simp only [indicator_of_notMem hs]
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦
        indicator_of_notMem (hnot n) (f := F)

private theorem setLIntegral_Ioo_le_grid_sum {F : ℝ → ℝ≥0∞} (hF_anti : Antitone F)
    {a : ℝ} (ha0 : 0 < a) (m : ℕ) (hm : 0 < m) :
    ∫⁻ s in Ioo a 1, F s ≤
      ENNReal.ofReal (1 / (m : ℝ)) * F a +
        ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : Ioo a 1 ⊆
      (Ioo a 1 ∩ Ico 0 (1 / (m : ℝ))) ∪
        (⋃ j ∈ Finset.Ico 1 m,
          Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))) := by
    intro s hs
    let j : ℕ := Nat.floor (s * (m : ℝ))
    have h0s : 0 ≤ s * (m : ℝ) := mul_nonneg (ha0.trans hs.1).le hm_pos.le
    have hjs : s ∈ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
      ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le h0s),
        (lt_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.lt_floor_add_one (s * (m : ℝ)))⟩
    have hj_lt : j < m := by
      rw [← @Nat.cast_lt ℝ]; exact (Nat.floor_le h0s).trans_lt (by nlinarith [hs.2])
    rcases eq_or_lt_of_le (Nat.zero_le j) with h0 | hj1
    · exact Or.inl ⟨hs, by simpa [← h0] using hjs⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩, hs, hjs⟩)
  have hstep0 :
      ∫⁻ s in (Ioo a 1 ∩ Ico 0 (1 / (m : ℝ))), F s ≤ ENNReal.ofReal (1 / (m : ℝ)) * F a := by
    calc ∫⁻ s in (Ioo a 1 ∩ Ico 0 (1 / (m : ℝ))), F s
        ≤ ∫⁻ _ in (Ioo a 1 ∩ Ico 0 (1 / (m : ℝ))), F a :=
          setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Ico)
            fun _ hs ↦ hF_anti hs.1.1.le
      _ = F a * volume (Ioo a 1 ∩ Ico 0 (1 / (m : ℝ))) := setLIntegral_const _ _
      _ ≤ F a * volume (Ico (0 : ℝ) (1 / (m : ℝ))) :=
          mul_le_mul_right (measure_mono (inter_subset_right :
            Ioo a 1 ∩ Ico 0 (1 / (m : ℝ)) ⊆ Ico 0 (1 / (m : ℝ)))) (F a)
      _ = ENNReal.ofReal (1 / (m : ℝ)) * F a := by rw [Real.volume_Ico, sub_zero, mul_comm]
  have hstepj : ∀ j ∈ Finset.Ico 1 m,
      ∫⁻ s in (Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))), F s ≤
        ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) := fun j _ ↦ by
    calc ∫⁻ s in (Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))), F s
        ≤ ∫⁻ _ in (Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))),
            F ((j : ℝ) / (m : ℝ)) :=
          setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Ico) fun _ hs ↦ hF_anti hs.2.1
      _ = F ((j : ℝ) / (m : ℝ)) *
            volume (Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))) :=
          setLIntegral_const _ _
      _ ≤ F ((j : ℝ) / (m : ℝ)) *
            volume (Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))) :=
          mul_le_mul_right (measure_mono (inter_subset_right :
            Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆
              Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)))) (F ((j : ℝ) / (m : ℝ)))
      _ = ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) := by
          rw [Real.volume_Ico, Nat.cast_add, Nat.cast_one, add_div]
          have hsub_eq : (j : ℝ) / (m : ℝ) + 1 / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
            ring
          rw [hsub_eq, mul_comm]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 m : Set ℕ) fun j ↦
      Ioo a 1 ∩ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    intro i _ j _ hij
    refine disjoint_iff_forall_ne.mpr fun x hxi y hyj hxy ↦ ?_; subst hxy
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hm_pos.le
      linarith [hxi.2.2, hyj.2.1]
    · have : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (i : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hm_pos.le
      linarith [hyj.2.2, hxi.2.1]
  calc ∫⁻ s in Ioo a 1, F s ≤ _ := (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (1 / (m : ℝ)) * F a +
          ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) := by
        rw [lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo.inter measurableSet_Ico)]
        exact add_le_add hstep0 (Finset.sum_le_sum hstepj)

/-- **Credal Upper-Expectation Envelope Identity (`ℝ≥0∞`)**: for any measurable possibility contour
`q` on any measurable space `Θ` and any measurable `g : Θ → ℝ≥0∞`,
`⨆ Q ∈ possCredalSet q, ∫⁻ θ, g θ ∂Q = possChoquetLIntegral q g`. -/
public theorem iSup_lintegral_possCredalSet_eq_possChoquetLIntegral {Θ : Type*}
    [MeasurableSpace Θ] {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (hqm : Measurable q)
    {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ⨆ Q ∈ possCredalSet q, ∫⁻ θ, g θ ∂Q = possChoquetLIntegral q g := by
  classical
  apply le_antisymm
  · exact iSup₂_le fun Q hQ ↦ lintegral_le_possChoquetLIntegral_of_mem_possCredalSet hq.1 hQ hg
  · let F : ℝ → ℝ≥0∞ := fun s ↦ ⨆ θ ∈ {θ | s < q θ}, g θ
    have hF_anti : Antitone F := antitone_possSup' q g
    have hF_meas : Measurable F := hF_anti.measurable
    by_cases htop : ∃ s ∈ Ioo (0 : ℝ) 1, F s = ∞
    · obtain ⟨s, hs, hFs⟩ := htop
      have hCtop : possChoquetLIntegral q g = ∞ := by
        rw [eq_top_iff]
        calc ∞ = F s * volume (Ioo (0 : ℝ) s) := by
              rw [hFs, Real.volume_Ioo, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hs.1).ne']
          _ = ∫⁻ _ in Ioo (0 : ℝ) s, F s := (setLIntegral_const (Ioo (0 : ℝ) s) (F s)).symm
          _ ≤ ∫⁻ u in Ioo (0 : ℝ) s, F u :=
              setLIntegral_mono' measurableSet_Ioo fun u hu ↦ hF_anti hu.2.le
          _ ≤ possChoquetLIntegral q g := lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le)
      rw [hCtop, top_le_iff, eq_top_iff]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hs_pos : 0 < ENNReal.ofReal s := ENNReal.ofReal_pos.mpr hs.1
      have hdiv_ne : c / ENNReal.ofReal s ≠ ∞ :=
        ENNReal.div_ne_top hc.ne hs_pos.ne'
      obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hdiv_ne
      obtain ⟨θ, hlt_θ⟩ := lt_iSup_iff.mp (hFs ▸ ENNReal.natCast_lt_top C)
      obtain ⟨hsq, hCg⟩ := lt_iSup_iff.mp hlt_θ
      obtain ⟨μ, _, hQ_mem⟩ := exists_mem_possCredalSet_dirac_part hq hqm θ
      let Q : Measure Θ := ENNReal.ofReal (q θ) • Measure.dirac θ + ENNReal.ofReal (1 - q θ) • μ
      have hpt : ENNReal.ofReal (q θ) * g θ ≤ ∫⁻ θ', g θ' ∂Q := by
        simp only [Q, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
          lintegral_dirac' _ hg]
        exact le_self_add
      have h1 : c < ENNReal.ofReal (q θ) * g θ := by
        have hmul1 : c < (C : ℝ≥0∞) * ENNReal.ofReal s := by
          rwa [ENNReal.div_lt_iff (Or.inl hs_pos.ne') (Or.inl ENNReal.ofReal_ne_top)] at hC
        have hmul2 : (C : ℝ≥0∞) * ENNReal.ofReal s < g θ * ENNReal.ofReal s :=
          ENNReal.mul_lt_mul_left hs_pos.ne' ENNReal.ofReal_ne_top hCg
        have hmul3 : g θ * ENNReal.ofReal s ≤ g θ * ENNReal.ofReal (q θ) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hsq.le) (g θ)
        exact hmul1.trans ((hmul2.trans_le hmul3).trans_eq (mul_comm _ _))
      exact (h1.trans_le hpt).trans_le
        (le_iSup₂ (f := fun Q (_ : Q ∈ possCredalSet q) ↦ ∫⁻ θ', g θ' ∂Q) Q hQ_mem)
    · push Not at htop
      refine le_of_forall_lt fun c hc ↦ ?_
      rw [possChoquetLIntegral_apply] at hc
      have hsup_eq : ⨆ n : ℕ, ∫⁻ s in Ioo (1 / ((n : ℝ) + 2)) 1, F s =
          ∫⁻ s in Ioo (0 : ℝ) 1, F s :=
        tendsto_nhds_unique (tendsto_atTop_iSup fun n₁ n₂ hn ↦ lintegral_mono_set
          (Ioo_subset_Ioo_left (one_div_le_one_div_of_le (by positivity) (by gcongr))))
          (tendsto_lintegral_Ioo_inv_add_two hF_meas)
      obtain ⟨N, hc_lt⟩ := lt_iSup_iff.mp (hsup_eq.symm ▸ hc)
      let a : ℝ := 1 / ((N : ℝ) + 2)
      have ha_pos : 0 < a := by positivity
      have ha_lt : a < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hFa_top : F a < ∞ := lt_top_iff_ne_top.mpr (htop a ⟨ha_pos, ha_lt⟩)
      have h_int_lt_top : ∫⁻ s in Ioo a 1, F s < ∞ := by
        calc ∫⁻ s in Ioo a 1, F s ≤ ∫⁻ _ in Ioo a 1, F a :=
              setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hF_anti hs.1.le
          _ = F a * volume (Ioo a 1) := setLIntegral_const _ _
          _ < ∞ := ENNReal.mul_lt_top hFa_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      let ε : ℝ≥0∞ := (∫⁻ s in Ioo a 1, F s) - c
      have hε_pos : 0 < ε := tsub_pos_of_lt hc_lt
      have hm_ex : ∃ m : ℕ, 0 < m ∧ ENNReal.ofReal (1 / (m : ℝ)) * F a < ε / 2 := by
        rcases eq_or_ne (F a) 0 with hFa0 | hFa_pos
        · exact ⟨1, Nat.one_pos, by simp [hFa0, hε_pos.ne']⟩
        · have hε' : 0 < ε / (2 * F a) :=
            ENNReal.div_pos hε_pos.ne' (ENNReal.mul_ne_top (by norm_num) hFa_top.ne)
          have h_lt_top : min 1 (ε / (2 * F a)) < ∞ :=
            lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
          have h_rpos : 0 < (min 1 (ε / (2 * F a))).toReal :=
            ENNReal.toReal_pos (lt_min one_pos hε').ne' h_lt_top.ne
          obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / (min 1 (ε / (2 * F a))).toReal)
          have hm0 : 0 < m := by rw [← @Nat.cast_pos ℝ]; exact lt_trans (by positivity) hm_gt
          have h1m : ENNReal.ofReal (1 / (m : ℝ)) < min 1 (ε / (2 * F a)) := by
            rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h_lt_top.ne]
            rwa [div_lt_iff₀ (Nat.cast_pos.mpr hm0), ← div_lt_iff₀' h_rpos]
          have hlt_div : ENNReal.ofReal (1 / (m : ℝ)) < ε / (2 * F a) :=
            h1m.trans_le (min_le_right _ _)
          have hm2 : ENNReal.ofReal (1 / (m : ℝ)) * F a * 2 < ε := by
            have := ENNReal.mul_lt_of_lt_div hlt_div
            simpa [mul_comm, mul_assoc, mul_left_comm] using this
          exact ⟨m, hm0, (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
            (Or.inl (by norm_num))).mpr hm2⟩
      obtain ⟨m, hm_pos, hm_small⟩ := hm_ex
      have h2 : c + ε / 2 < ∫⁻ s in Ioo a 1, F s := by
        rw [← add_tsub_cancel_of_le hc_lt.le]
        exact ENNReal.add_lt_add_left (ne_top_of_le_ne_top h_int_lt_top.ne hc_lt.le)
          (ENNReal.half_lt_self hε_pos.ne' (ne_top_of_le_ne_top h_int_lt_top.ne tsub_le_self))
      have h3 : c + ENNReal.ofReal (1 / (m : ℝ)) * F a <
          ENNReal.ofReal (1 / (m : ℝ)) * F a +
            ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) :=
        lt_of_lt_of_le (lt_trans (ENNReal.add_lt_add_left
          (ne_top_of_le_ne_top h_int_lt_top.ne hc_lt.le) hm_small) h2)
          (setLIntegral_Ioo_le_grid_sum hF_anti ha_pos m hm_pos)
      have hc_lt_sum : c < ∑ j ∈ Finset.Ico 1 m,
          ⨆ θ, ⨆ (_ : (j : ℝ) / (m : ℝ) < q θ), ENNReal.ofReal (1 / (m : ℝ)) * g θ := by
        have h_top : ENNReal.ofReal (1 / (m : ℝ)) * F a ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFa_top.ne
        have hlt := (ENNReal.add_lt_add_iff_left h_top).mp (by rwa [add_comm c _] at h3)
        have hsum_eq :
            ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal (1 / (m : ℝ)) * F ((j : ℝ) / (m : ℝ)) =
              ∑ j ∈ Finset.Ico 1 m,
                ⨆ θ, ⨆ (_ : (j : ℝ) / (m : ℝ) < q θ), ENNReal.ofReal (1 / (m : ℝ)) * g θ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [F, mem_ofPred_eq, ENNReal.mul_iSup]
        exact hsum_eq ▸ hlt
      have hP_ne : ∀ j ∈ Finset.Ico 1 m, ∃ θ : Θ, (j : ℝ) / (m : ℝ) < q θ := fun j hj ↦
        hq.exists_gt ((div_lt_one (Nat.cast_pos.mpr hm_pos)).mpr
          (by exact_mod_cast (Finset.mem_Ico.mp hj).2))
      obtain ⟨ψ, hψ_q, hψ_c⟩ := exists_finset_lt_sum_of_lt_sum_biSup (Finset.Ico 1 m)
        (fun j θ ↦ (j : ℝ) / (m : ℝ) < q θ) hP_ne
        (fun _ θ ↦ ENNReal.ofReal (1 / (m : ℝ)) * g θ) hc_lt_sum
      obtain ⟨Q, hQ_mem, hQ_le⟩ := exists_finset_grid_credal_ge hq hqm hg m hm_pos hψ_q
      exact lt_of_lt_of_le (hψ_c.trans_le hQ_le)
        (le_iSup₂ (f := fun Q (_ : Q ∈ possCredalSet q) ↦ ∫⁻ θ, g θ ∂Q) Q hQ_mem)

/-- **Credal Upper-Expectation Envelope Identity (`ℝ`)**: for any measurable possibility contour
`q`, any bounded measurable nonnegative function `g : Θ → ℝ`,
`upperExpectation (possCredalSet q) g = possChoquetIntegral q g`. -/
public theorem upperExpectation_possCredalSet_eq_possChoquetIntegral {Θ : Type*}
    [MeasurableSpace Θ] {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (hqm : Measurable q)
    {g : Θ → ℝ} (hg : Measurable g) (hg_nn : ∀ θ, 0 ≤ g θ) (hg_bdd : BddAbove (range g)) :
    upperExpectation (possCredalSet q) g = possChoquetIntegral q g := by
  have hne := nonempty_possCredalSet_of_isNormalPossibilityContour hq hqm
  obtain ⟨M, hM⟩ := hg_bdd; have := hq.nonempty
  have hM0 : 0 ≤ M := (hg_nn (Classical.arbitrary Θ)).trans (hM (mem_range_self _))
  have h_le : ∀ Q ∈ possCredalSet q, ∫ θ, g θ ∂Q = (∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal :=
    fun Q hQ ↦ by
      have := hQ.1
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all Q hg_nn) hg.aestronglyMeasurable
  have htop : possChoquetLIntegral q (fun θ ↦ ENNReal.ofReal (g θ)) ≤ ENNReal.ofReal M := by
    rw [possChoquetLIntegral_apply]
    calc ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal M :=
          setLIntegral_mono' measurableSet_Ioo fun _ _ ↦
            iSup₂_le fun θ _ ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self θ))
      _ = ENNReal.ofReal M := by rw [setLIntegral_const, Real.volume_Ioo]; simp
  have hsup_eq := iSup_lintegral_possCredalSet_eq_possChoquetLIntegral hq hqm
    (ENNReal.measurable_ofReal.comp hg)
  rw [upperExpectation_apply, possChoquetIntegral_apply]
  rw [show possChoquetLIntegral q (fun θ ↦ ENNReal.ofReal (g θ)) =
      ⨆ Q ∈ possCredalSet q, ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q from hsup_eq.symm]
  have hne_top : ∀ Q : Measure Θ,
      (⨆ (_ : Q ∈ possCredalSet q), ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q) ≠ ⊤ := fun Q ↦ by
    by_cases hQ : Q ∈ possCredalSet q
    · rw [ciSup_pos hQ]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_le_possChoquetLIntegral_of_mem_possCredalSet hq.1 hQ
          (ENNReal.measurable_ofReal.comp hg)).trans htop)
    · simp [hQ]
  rw [ENNReal.toReal_iSup hne_top]
  have hbdd_im : BddAbove ((fun Q : Measure Θ ↦ ∫ θ, g θ ∂Q) '' possCredalSet q) := by
    refine ⟨M, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; rw [h_le Q hQ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((lintegral_le_possChoquetLIntegral_of_mem_possCredalSet hq.1 hQ
        (ENNReal.measurable_ofReal.comp hg)).trans htop)).trans_eq (ENNReal.toReal_ofReal hM0)
  have hbdd_range : BddAbove (range fun Q : Measure Θ ↦
      (⨆ (_ : Q ∈ possCredalSet q), ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal) := by
    refine ⟨M, ?_⟩; rintro _ ⟨Q, rfl⟩; dsimp only
    by_cases hQ : Q ∈ possCredalSet q
    · rw [ciSup_pos hQ]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((lintegral_le_possChoquetLIntegral_of_mem_possCredalSet hq.1 hQ
          (ENNReal.measurable_ofReal.comp hg)).trans htop)).trans_eq (ENNReal.toReal_ofReal hM0)
    · simp [hQ, hM0]
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; rw [h_le Q hQ]
    have hle_sup : (∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal =
        (⨆ (_ : Q ∈ possCredalSet q), ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal := by rw [ciSup_pos hQ]
    rw [hle_sup]; exact le_ciSup hbdd_range Q
  · refine ciSup_le fun Q ↦ ?_
    by_cases hQ : Q ∈ possCredalSet q
    · rw [ciSup_pos hQ, ← h_le Q hQ]; exact le_csSup hbdd_im (mem_image_of_mem _ hQ)
    · simp only [hQ, iSup_false]; obtain ⟨Q₀, hQ₀⟩ := hne
      simpa using (integral_nonneg hg_nn).trans (le_csSup hbdd_im (mem_image_of_mem _ hQ₀))

/-- Non-vacuity and strict credal gap witness on `Bool`: there exist a normal possibility contour
`q : Bool → ℝ` and a non-constant nonnegative gamble `g : Bool → ℝ` with finite positive Choquet
integral `possChoquetIntegral q g = 2`, exact credal upper-expectation duality, and a credal
measure `Q ∈ possCredalSet q` whose expectation is strictly below the Choquet upper envelope. -/
public theorem exists_nontrivial_possChoquetIntegral_bool :
    ∃ (q : Bool → ℝ) (g : Bool → ℝ), IsNormalPossibilityContour q ∧
      g true ≠ g false ∧ (∀ θ, 0 ≤ g θ) ∧
      possChoquetIntegral q g = 2 ∧
      upperExpectation (possCredalSet q) g = possChoquetIntegral q g ∧
      ∃ Q ∈ possCredalSet q, ∫ θ, g θ ∂Q < possChoquetIntegral q g := by
  let q : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  have hq : IsNormalPossibilityContour q :=
    isNormalPossibilityContour_of_eq_one (fun b ↦ by cases b <;> norm_num [q])
      (θ₀ := true) (by norm_num [q])
  let g : Bool → ℝ := fun b ↦ if b then 1 else 3
  have hg_nn : ∀ θ, 0 ≤ g θ := fun b ↦ by cases b <;> norm_num [g]
  have hg_bdd : BddAbove (range g) := ⟨3, by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [g]⟩
  have hchoq : possChoquetIntegral q g = 2 := by
    rw [possChoquetIntegral_apply, possChoquetLIntegral_apply]
    have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
      disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦ by subst hxy; linarith [hx.2, hy.1]
    rw [hsplit, lintegral_union measurableSet_Ico hdisj]
    have h1 :
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ) =
          ENNReal.ofReal (3 / 2) := by
      have heq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
          (⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ)) = ENNReal.ofReal 3 := by
        intro s hs; apply le_antisymm
        · exact iSup₂_le fun b _ ↦ by cases b <;> norm_num [g]
        · exact le_iSup₂_of_le false (by simpa [q] using hs.2) (by norm_num [g])
      rw [setLIntegral_congr_fun measurableSet_Ioo heq, setLIntegral_const, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h2 :
        ∫⁻ s in Ico (1 / 2 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ) =
          ENNReal.ofReal (1 / 2) := by
      have heq : ∀ s ∈ Ico (1 / 2 : ℝ) 1,
          (⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ)) = ENNReal.ofReal 1 := by
        intro s hs; apply le_antisymm
        · refine iSup₂_le fun b hb ↦ ?_
          cases b
          · exact False.elim ((not_lt.mpr hs.1) (by simpa [q] using hb))
          · norm_num [g]
        · exact le_iSup₂_of_le true (by simpa [q] using hs.2) (by norm_num [g])
      rw [setLIntegral_congr_fun measurableSet_Ico heq, setLIntegral_const, Real.volume_Ico,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hdir_mem : Measure.dirac true ∈ possCredalSet q := by
    rw [mem_possCredalSet_iff]
    refine ⟨inferInstance, fun H _ ↦ ?_⟩
    by_cases ht : true ∈ H
    · calc (Measure.dirac true).real H ≤ 1 := measureReal_le_one
        _ = q true := by simp [q]
        _ ≤ possUpperProb q H := le_possUpperProb_of_mem hq.1 ht
    · have hzero : (Measure.dirac true).real H = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ .of_discrete, indicator_of_notMem ht,
          ENNReal.toReal_zero]
      rw [hzero]; exact possUpperProb_nonneg hq.1 H
  refine ⟨q, g, hq, by norm_num [g], hg_nn, hchoq,
    upperExpectation_possCredalSet_eq_possChoquetIntegral hq .of_discrete .of_discrete hg_nn hg_bdd,
    Measure.dirac true, hdir_mem, ?_⟩
  rw [integral_dirac, hchoq]; norm_num [g]

end PossibilisticChoquetDuality

end ProbabilityTheory
